module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuming Chen, Daniel Sanz-Alonso, Rebecca
   Willett, "Reduced-order autodifferentiable ensemble Kalman filters", arXiv:2301.11961,
   https://arxiv.org/abs/2301.11961, DOI: https://doi.org/10.1088/1361-6420/acff14. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Spark

import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# 1D Spatial Discrete Fourier Transform, Conjugate Symmetry, and Spectral Convolution

Formalizes the 1D spatial DFT/IDFT operators, `Matrix.dftMatrix` inversion and Plancherel bridges,
modular Hermitian conjugate symmetry of real signals, channel-mixing spectral convolution
(`specChannelMix`, `extendHalfSpectrum`, `specConvLayer`), spatial circular-shift equivariance,
and a compiling counterexample and sharp `↔` repair for Footnote 1 of Yuming Chen, Daniel
Sanz-Alonso, and Rebecca Willett, *Reduced-Order Autodifferentiable Ensemble Kalman Filters*
(`ROAD-EnKF.tex`, Section 4.1).

## Main declarations

- `Papers.arxiv_2301_11961.spatialDFT`, `Papers.arxiv_2301_11961.spatialIDFT`,
  `Papers.arxiv_2301_11961.spatialDFTLinearEquiv`,
  `Papers.arxiv_2301_11961.spatialIDFT_spatialDFT`,
  `Papers.arxiv_2301_11961.spatialDFT_spatialIDFT`,
  `Papers.arxiv_2301_11961.sum_norm_sq_eq_inv_mul_sum_norm_spatialDFT_sq`.
- `Papers.arxiv_2301_11961.conjFreqIndex`, `Papers.arxiv_2301_11961.IsConjugateSymmetric`,
  `Papers.arxiv_2301_11961.forall_im_eq_zero_iff_isConjugateSymmetric_spatialDFT`,
  `Papers.arxiv_2301_11961.forall_im_spatialIDFT_eq_zero_iff`.
- `Papers.arxiv_2301_11961.specChannelMix`,
  `Papers.arxiv_2301_11961.IsFootnoteOneWeightSymmetric`,
  `Papers.arxiv_2301_11961.IsWeightConjugateSymmetric`,
  `Papers.arxiv_2301_11961.isWeightConjugateSymmetric_iff_footnoteOne_and_dc_real`,
  `Papers.arxiv_2301_11961.exists_footnoteOneWeightSymmetric_im_idft_ne_zero`,
  `Papers.arxiv_2301_11961.forall_im_channelIDFT_specChannelMix_eq_zero_iff`,
  `Papers.arxiv_2301_11961.extendHalfSpectrum`, `Papers.arxiv_2301_11961.specConvLayer`,
  `Papers.arxiv_2301_11961.spatialCircularShift`,
  `Papers.arxiv_2301_11961.spatialDFT_spatialCircularShift`,
  `Papers.arxiv_2301_11961.spatialIDFT_phase_mul`.

## Source correspondence

Corresponds to `ROAD-EnKF.tex`:
- Section 4.1 (`\label{ssec:decoder_design}`, lines 380–387, Footnote 1): `spatialDFT`,
  `spatialIDFT`, `conjFreqIndex`, `IsConjugateSymmetric`, `specChannelMix`,
  `IsFootnoteOneWeightSymmetric`, `IsWeightConjugateSymmetric`, `extendHalfSpectrum`,
  `specConvLayer`.

## Formalization Notes

- **Section 4.1, line 382, Footnote 1 (`ROAD-EnKF.tex`)**:
  1. *Location*: Section 4.1, line 382, Footnote 1 states
     $W_{i,j,k} = \overline{W}_{i,j,d_u+2-k}$ $\forall i,j$ and $\forall k \ge 2$ ensures real IDFT.
  2. *Counterexample*: Quantifying only over 1-based $k \ge 2$ (`1 ≤ k.val`) omits DC mode $k_1 = 1$
     (`k = 0`). Setting $W_{0,0,0} = i$ and $0$ elsewhere satisfies Footnote 1's symmetry yet maps
     the real signal $v_{\mathrm{in}} \equiv 1$ to constant imaginary output $i \notin \mathbb{R}$.
  3. *Lean disproof*:
  `Papers.arxiv_2301_11961.exists_footnoteOneWeightSymmetric_im_idft_ne_zero` and
     `Papers.arxiv_2301_11961.exists_footnoteOneWeightSymmetric_im_idft_ne_zero_finTwo`.
  4. *Sharp repair*:
  `Papers.arxiv_2301_11961.isWeightConjugateSymmetric_iff_footnoteOne_and_dc_real` and
     `Papers.arxiv_2301_11961.forall_im_channelIDFT_specChannelMix_eq_zero_iff` prove modular
  conjugate
     symmetry `IsWeightConjugateSymmetric W` (Footnote 1 plus real DC weights) is necessary and
     sufficient for real IDFT outputs on all real multi-channel inputs.
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace Papers.arxiv_2301_11961

/-! ### Section 1: 1D Spatial Discrete Fourier Transform & `Matrix.dftMatrix` Bridge -/

/-- Unnormalized 1D spatial discrete Fourier transform `k ↦ ∑ x, v x * exp (-2πi k x / du)`. -/
noncomputable def spatialDFT {du : ℕ} (v : Fin du → ℂ) (k : Fin du) : ℂ :=
  ∑ x : Fin du,
    v x * Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * (x.val : ℂ) / (du : ℂ))
theorem spatialDFT_def {du : ℕ} (v : Fin du → ℂ) :
    spatialDFT v = fun k : Fin du ↦ ∑ x : Fin du,
      v x * Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * (x.val : ℂ) / (du : ℂ)) := rfl
@[simp, grind =] theorem spatialDFT_apply {du : ℕ} (v : Fin du → ℂ) (k : Fin du) :
    spatialDFT v k = ∑ x : Fin du,
      v x * Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * (x.val : ℂ) / (du : ℂ)) := rfl

/-- 1D spatial inverse discrete Fourier transform `x ↦ du⁻¹ * ∑ k, lam k * exp (2πi k x / du)`. -/
noncomputable def spatialIDFT {du : ℕ} (lam : Fin du → ℂ) (x : Fin du) : ℂ :=
  (du : ℂ)⁻¹ * ∑ k : Fin du,
    lam k * Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (x.val : ℂ) / (du : ℂ))
theorem spatialIDFT_def {du : ℕ} (lam : Fin du → ℂ) :
    spatialIDFT lam = fun x : Fin du ↦ (du : ℂ)⁻¹ * ∑ k : Fin du,
      lam k * Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (x.val : ℂ) / (du : ℂ)) := rfl
@[simp, grind =] theorem spatialIDFT_apply {du : ℕ} (lam : Fin du → ℂ) (x : Fin du) :
    spatialIDFT lam x = (du : ℂ)⁻¹ * ∑ k : Fin du,
      lam k * Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (x.val : ℂ) / (du : ℂ)) := rfl

@[simp] theorem spatialDFT_zero {du : ℕ} : spatialDFT (0 : Fin du → ℂ) = 0 := by ext k; simp

/-- Additivity of `spatialDFT`. -/
theorem spatialDFT_add {du : ℕ} (u v : Fin du → ℂ) :
    spatialDFT (u + v) = spatialDFT u + spatialDFT v := by
  ext k; simp only [spatialDFT_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `spatialDFT` over `ℂ`. -/
theorem spatialDFT_smul {du : ℕ} (c : ℂ) (v : Fin du → ℂ) :
    spatialDFT (c • v) = c • spatialDFT v := by
  ext k; simp only [spatialDFT_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

@[simp] theorem spatialIDFT_zero {du : ℕ} : spatialIDFT (0 : Fin du → ℂ) = 0 := by ext x; simp

/-- Additivity of `spatialIDFT`. -/
theorem spatialIDFT_add {du : ℕ} (lam mu : Fin du → ℂ) :
    spatialIDFT (lam + mu) = spatialIDFT lam + spatialIDFT mu := by
  ext x; simp only [spatialIDFT_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

/-- Scalar homogeneity of `spatialIDFT` over `ℂ`. -/
theorem spatialIDFT_smul {du : ℕ} (c : ℂ) (lam : Fin du → ℂ) :
    spatialIDFT (c • lam) = c • spatialIDFT lam := by
  ext x
  simp only [spatialIDFT_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

/-- Bridge to normalized `Matrix.dftMatrix du`:
`spatialDFT v = √du • (Matrix.dftMatrix du).mulVec v`. -/
theorem spatialDFT_eq_sqrt_smul_dftMatrix_mulVec {du : ℕ} (hdu : 0 < du) (v : Fin du → ℂ) :
    spatialDFT v = (Real.sqrt du : ℂ) • ((Matrix.dftMatrix du).mulVec v) := by
  have hsqrt : (Real.sqrt du : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hdu))
  ext k; simp only [spatialDFT_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.dftMatrix_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  set e := Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * (x.val : ℂ) / (du : ℂ))
  calc v x * e = ((Real.sqrt du : ℂ) * (Real.sqrt du : ℂ)⁻¹) * (v x * e) := by
        rw [mul_inv_cancel₀ hsqrt, one_mul]
    _ = (Real.sqrt du : ℂ) * ((Real.sqrt du : ℂ)⁻¹ * e * v x) := by ring

/-- Bridge to `(Matrix.dftMatrix du)ᴴ`:
`spatialIDFT lam = (√du)⁻¹ • (Matrix.dftMatrix du)ᴴ.mulVec lam`. -/
theorem spatialIDFT_eq_inv_sqrt_smul_dftMatrix_conjTranspose_mulVec {du : ℕ} (lam : Fin du → ℂ) :
    spatialIDFT lam = ((Real.sqrt du : ℂ)⁻¹) • ((Matrix.dftMatrix du)ᴴ.mulVec lam) := by
  have hsqrt_sq : ((Real.sqrt du : ℂ)⁻¹) * ((Real.sqrt du : ℂ)⁻¹) = (du : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg du),
      Complex.ofReal_natCast]
  ext x; simp only [spatialIDFT_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.conjTranspose_apply, Matrix.dftMatrix_apply, RCLike.star_def, map_mul, map_inv₀,
    Complex.conj_ofReal, ← Complex.exp_conj, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hexp : conj (-2 * Real.pi * Complex.I * (k.val : ℂ) * (x.val : ℂ) / (du : ℂ)) =
      2 * Real.pi * Complex.I * (k.val : ℂ) * (x.val : ℂ) / (du : ℂ) := by
    simp [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  rw [hexp, ← hsqrt_sq]; ring

/-- Left Fourier inversion (`0 < du`): `spatialIDFT (spatialDFT v) = v`. -/
@[simp] theorem spatialIDFT_spatialDFT {du : ℕ} (hdu : 0 < du) (v : Fin du → ℂ) :
    spatialIDFT (spatialDFT v) = v := by
  let _ : NeZero du := ⟨hdu.ne'⟩
  have hsqrt : (Real.sqrt du : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hdu))
  rw [spatialDFT_eq_sqrt_smul_dftMatrix_mulVec hdu,
    spatialIDFT_eq_inv_sqrt_smul_dftMatrix_conjTranspose_mulVec, Matrix.mulVec_smul, smul_smul,
    inv_mul_cancel₀ hsqrt, one_smul, Matrix.mulVec_mulVec, Matrix.dftMatrix_conjTranspose_mul_self,
    Matrix.one_mulVec]

/-- Right Fourier inversion (`0 < du`): `spatialDFT (spatialIDFT lam) = lam`. -/
@[simp] theorem spatialDFT_spatialIDFT {du : ℕ} (hdu : 0 < du) (lam : Fin du → ℂ) :
    spatialDFT (spatialIDFT lam) = lam := by
  let _ : NeZero du := ⟨hdu.ne'⟩
  have hsqrt : (Real.sqrt du : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hdu))
  have hmul : Matrix.dftMatrix du * (Matrix.dftMatrix du)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (Matrix.dftMatrix_mem_unitaryGroup du)
  rw [spatialIDFT_eq_inv_sqrt_smul_dftMatrix_conjTranspose_mulVec,
    spatialDFT_eq_sqrt_smul_dftMatrix_mulVec hdu, Matrix.mulVec_smul, smul_smul,
    mul_inv_cancel₀ hsqrt, one_smul, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]

/-- Bundled `ℂ`-linear equivalence between spatial grid signals and Fourier spectra for `0 < du`. -/
noncomputable def spatialDFTLinearEquiv {du : ℕ} (hdu : 0 < du) :
    (Fin du → ℂ) ≃ₗ[ℂ] (Fin du → ℂ) :=
  { toFun := spatialDFT, map_add' := spatialDFT_add, map_smul' := spatialDFT_smul,
    invFun := spatialIDFT, left_inv := spatialIDFT_spatialDFT hdu,
    right_inv := spatialDFT_spatialIDFT hdu }

@[simp] theorem spatialDFTLinearEquiv_apply {du : ℕ} (hdu : 0 < du) (v : Fin du → ℂ) :
    spatialDFTLinearEquiv hdu v = spatialDFT v := rfl

@[simp] theorem spatialDFTLinearEquiv_symm_apply {du : ℕ} (hdu : 0 < du) (lam : Fin du → ℂ) :
    (spatialDFTLinearEquiv hdu).symm lam = spatialIDFT lam := rfl

private lemma sum_norm_sq_eq_re_star_dotProduct {du : ℕ} (w : Fin du → ℂ) :
    ∑ i : Fin du, ‖w i‖ ^ 2 = (star w ⬝ᵥ w).re := by
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Unscaled Plancherel identity: `∑ k, ‖spatialDFT v k‖ ^ 2 = du * ∑ x, ‖v x‖ ^ 2`. -/
theorem sum_norm_spatialDFT_sq {du : ℕ} (v : Fin du → ℂ) :
    ∑ k : Fin du, ‖spatialDFT v k‖ ^ 2 = (du : ℝ) * ∑ x : Fin du, ‖v x‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos du with rfl | hdu
  · simp
  · let _ : NeZero du := ⟨hdu.ne'⟩
    rw [spatialDFT_eq_sqrt_smul_dftMatrix_mulVec hdu]
    have hterm (k : Fin du) :
        ‖((Real.sqrt du : ℂ) • ((Matrix.dftMatrix du).mulVec v)) k‖ ^ 2 =
          (du : ℝ) * ‖(Matrix.dftMatrix du).mulVec v k‖ ^ 2 := by
      rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg du), Real.sq_sqrt (Nat.cast_nonneg du)]
    simp_rw [hterm, ← Finset.mul_sum]; congr 1
    rw [sum_norm_sq_eq_re_star_dotProduct, sum_norm_sq_eq_re_star_dotProduct]; congr 1
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      Matrix.dftMatrix_conjTranspose_mul_self, Matrix.vecMul_one]

/-- Plancherel identity (`0 < du`): `∑ x, ‖v x‖ ^ 2 = du⁻¹ * ∑ k, ‖spatialDFT v k‖ ^ 2`. -/
theorem sum_norm_sq_eq_inv_mul_sum_norm_spatialDFT_sq {du : ℕ} (hdu : 0 < du) (v : Fin du → ℂ) :
    ∑ x : Fin du, ‖v x‖ ^ 2 = (du : ℝ)⁻¹ * ∑ k : Fin du, ‖spatialDFT v k‖ ^ 2 := by
  rw [sum_norm_spatialDFT_sq, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hdu.ne')]

/-! ### Section 2: Hermitian Conjugate Symmetry of Real Spatial Signals -/

/-- Modular frequency reflection `k ↦ (du - k) mod du` on `Fin du`. -/
def conjFreqIndex {du : ℕ} (k : Fin du) : Fin du := ⟨(du - k.val) % du, Nat.mod_lt _ k.pos⟩
theorem conjFreqIndex_def {du : ℕ} (k : Fin du) :
    conjFreqIndex k = ⟨(du - k.val) % du, Nat.mod_lt _ k.pos⟩ := rfl
@[simp, grind =] theorem val_conjFreqIndex {du : ℕ} (k : Fin du) :
    (conjFreqIndex k).val = (du - k.val) % du := rfl

/-- Modular frequency reflection fixes the DC mode `⟨0, hdu⟩`. -/
@[simp] theorem conjFreqIndex_zero {du : ℕ} (hdu : 0 < du) :
    conjFreqIndex ⟨0, hdu⟩ = ⟨0, hdu⟩ := by ext; simp

/-- For nonzero frequency modes `1 ≤ k.val`, `(conjFreqIndex k).val = du - k.val`. -/
theorem val_conjFreqIndex_of_one_le {du : ℕ} {k : Fin du} (hk : 1 ≤ k.val) :
    (conjFreqIndex k).val = du - k.val := Nat.mod_eq_of_lt (Nat.sub_lt k.pos hk)

/-- 1-based Footnote 1 reflection formula: `(conjFreqIndex k).val + 1 = du + 2 - (k.val + 1)`. -/
theorem val_conjFreqIndex_add_one {du : ℕ} {k : Fin du} (hk : 1 ≤ k.val) :
    (conjFreqIndex k).val + 1 = du + 2 - (k.val + 1) := by
  rw [val_conjFreqIndex_of_one_le hk]; omega

/-- Modular frequency reflection is an involution on `Fin du`. -/
@[simp] theorem conjFreqIndex_conjFreqIndex {du : ℕ} (k : Fin du) :
    conjFreqIndex (conjFreqIndex k) = k := by
  ext; rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
  · simp [hk0]
  · rw [val_conjFreqIndex, val_conjFreqIndex_of_one_le hkpos,
      Nat.sub_sub_self k.isLt.le, Nat.mod_eq_of_lt k.isLt]

/-- Modular frequency reflection bundled as `Equiv.Perm (Fin du)`. -/
def conjFreqPerm (du : ℕ) : Equiv.Perm (Fin du) :=
  { toFun := conjFreqIndex, invFun := conjFreqIndex,
    left_inv := conjFreqIndex_conjFreqIndex, right_inv := conjFreqIndex_conjFreqIndex }

@[simp] theorem conjFreqPerm_apply {du : ℕ} (k : Fin du) :
    conjFreqPerm du k = conjFreqIndex k := rfl

private lemma exp_neg_conjFreqIndex {du : ℕ} (k x : Fin du) :
    Complex.exp (-2 * Real.pi * Complex.I * ((conjFreqIndex k).val : ℂ) * (x.val : ℂ) / (du : ℂ)) =
      conj (Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * (x.val : ℂ) / (du : ℂ))) := by
  have hdu_ne : (du : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.pos.ne'
  rw [← Complex.exp_conj, show conj (-2 * Real.pi * Complex.I * (k.val : ℂ) * (x.val : ℂ) / du) =
    2 * Real.pi * Complex.I * (k.val : ℂ) * (x.val : ℂ) / du by
      simp [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]]
  rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
  · simp [hk0]
  · rw [val_conjFreqIndex_of_one_le hkpos, Nat.cast_sub k.isLt.le]
    have hsplit : -2 * Real.pi * Complex.I * ((du : ℂ) - k.val) * x.val / du =
        ((-(x.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
          2 * Real.pi * Complex.I * k.val * x.val / du := by push_cast; field_simp [hdu_ne]; ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]

private lemma exp_pos_conjFreqIndex {du : ℕ} (k x : Fin du) :
    Complex.exp (2 * Real.pi * Complex.I * ((conjFreqIndex k).val : ℂ) * (x.val : ℂ) / (du : ℂ)) =
      conj (Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (x.val : ℂ) / (du : ℂ))) := by
  have h := congrArg conj (exp_neg_conjFreqIndex k x)
  rw [RingHomCompTriple.comp_apply, RingHom.id_apply, ← Complex.exp_conj] at h
  have hc1 : conj (-2 * Real.pi * Complex.I * ((conjFreqIndex k).val : ℂ) * x.val / du) =
      2 * Real.pi * Complex.I * ((conjFreqIndex k).val : ℂ) * x.val / du := by
    simp [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  have hc2 : conj (2 * Real.pi * Complex.I * (k.val : ℂ) * x.val / du) =
      -2 * Real.pi * Complex.I * (k.val : ℂ) * x.val / du := by
    simp [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  rw [hc1] at h; rw [← Complex.exp_conj, hc2, h]

/-- Conjugate (Hermitian) symmetry of a 1D complex Fourier spectrum `lam : Fin du → ℂ`. -/
def IsConjugateSymmetric {du : ℕ} (lam : Fin du → ℂ) : Prop :=
  ∀ k : Fin du, lam (conjFreqIndex k) = conj (lam k)
theorem isConjugateSymmetric_def {du : ℕ} (lam : Fin du → ℂ) :
    IsConjugateSymmetric lam ↔ ∀ k : Fin du, lam (conjFreqIndex k) = conj (lam k) := Iff.rfl
@[simp] theorem isConjugateSymmetric_zero {du : ℕ} : IsConjugateSymmetric (0 : Fin du → ℂ) :=
  fun _ ↦ by simp

/-- Conjugating `spatialIDFT lam` in space conjugates and reflects `lam` in frequency. -/
theorem conj_spatialIDFT {du : ℕ} (lam : Fin du → ℂ) (x : Fin du) :
    conj (spatialIDFT lam x) = spatialIDFT (fun k ↦ conj (lam (conjFreqIndex k))) x := by
  simp only [spatialIDFT_apply, map_mul, map_inv₀, Complex.conj_natCast, map_sum,
    ← exp_pos_conjFreqIndex]
  congr 1
  have hterm (k : Fin du) :
      conj (lam k) *
          Complex.exp (2 * Real.pi * Complex.I * ((conjFreqIndex k).val : ℂ) * x.val / du) =
        conj (lam (conjFreqIndex (conjFreqPerm du k))) *
          Complex.exp (2 * Real.pi * Complex.I * ((conjFreqPerm du k).val : ℂ) * x.val / du) := by
    simp
  simp_rw [hterm]
  exact Equiv.sum_comp (conjFreqPerm du) fun k : Fin du ↦
    conj (lam (conjFreqIndex k)) *
      Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (x.val : ℂ) / (du : ℂ))

/-- Every conjugate-symmetric spectrum has a purely real spatial inverse DFT. -/
theorem im_spatialIDFT_eq_zero_of_isConjugateSymmetric {du : ℕ} {lam : Fin du → ℂ}
    (hlam : IsConjugateSymmetric lam) (x : Fin du) :
    (spatialIDFT lam x).im = 0 := by
  refine Complex.conj_eq_iff_im.mp ?_
  rw [conj_spatialIDFT]; congr 1; ext k
  rw [hlam k, RingHomCompTriple.comp_apply, RingHom.id_apply]

/-- For `0 < du`, `spatialIDFT lam` is real-valued everywhere iff `IsConjugateSymmetric lam`. -/
theorem forall_im_spatialIDFT_eq_zero_iff {du : ℕ} (hdu : 0 < du) (lam : Fin du → ℂ) :
    (∀ x : Fin du, (spatialIDFT lam x).im = 0) ↔ IsConjugateSymmetric lam := by
  refine ⟨fun him k ↦ ?_, fun hsym x ↦ im_spatialIDFT_eq_zero_of_isConjugateSymmetric hsym x⟩
  have heq : spatialIDFT (fun m ↦ conj (lam (conjFreqIndex m))) = spatialIDFT lam := by
    ext x; rw [← conj_spatialIDFT]; exact Complex.conj_eq_iff_im.mpr (him x)
  have hspec := congrArg spatialDFT heq
  rw [spatialDFT_spatialIDFT hdu, spatialDFT_spatialIDFT hdu] at hspec
  simpa only [RingHomCompTriple.comp_apply, RingHom.id_apply] using congrArg conj (congrFun hspec k)

/-- Every real-valued spatial signal `v : Fin du → ℂ` has a conjugate-symmetric DFT. -/
theorem isConjugateSymmetric_spatialDFT_of_im_eq_zero {du : ℕ} {v : Fin du → ℂ}
    (hv : ∀ x : Fin du, (v x).im = 0) : IsConjugateSymmetric (spatialDFT v) := by
  intro k; simp only [spatialDFT_apply, exp_neg_conjFreqIndex, map_sum, map_mul]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [Complex.conj_eq_iff_im.mpr (hv x)]

/-- For `0 < du`, `v : Fin du → ℂ` is real-valued everywhere iff `spatialDFT v` is
conjugate-symmetric. -/
theorem forall_im_eq_zero_iff_isConjugateSymmetric_spatialDFT {du : ℕ} (hdu : 0 < du)
    (v : Fin du → ℂ) :
    (∀ x : Fin du, (v x).im = 0) ↔ IsConjugateSymmetric (spatialDFT v) := by
  rw [← forall_im_spatialIDFT_eq_zero_iff hdu (spatialDFT v), spatialIDFT_spatialDFT hdu]

/-! ### Section 3: Spectral Convolutional Layer (`SpecConv`) & Footnote 1 Erratum -/

/-- Complex embedding of a real multi-channel spatial signal `v : Fin nc → Fin du → ℝ`. -/
def realToComplexChannels {nc du : ℕ} (v : Fin nc → Fin du → ℝ) : Fin nc → Fin du → ℂ :=
  fun c x ↦ (v c x : ℂ)
theorem realToComplexChannels_def {nc du : ℕ} (v : Fin nc → Fin du → ℝ) :
    realToComplexChannels v = fun c x ↦ (v c x : ℂ) := rfl
@[simp, grind =] theorem realToComplexChannels_apply {nc du : ℕ} (v : Fin nc → Fin du → ℝ)
    (c : Fin nc) (x : Fin du) : realToComplexChannels v c x = (v c x : ℂ) := rfl

/-- Channelwise 1D spatial discrete Fourier transform on `Fin nc → Fin du → ℂ`. -/
noncomputable def channelDFT {nc du : ℕ} (v : Fin nc → Fin du → ℂ) : Fin nc → Fin du → ℂ :=
  fun c ↦ spatialDFT (v c)
theorem channelDFT_def {nc du : ℕ} (v : Fin nc → Fin du → ℂ) :
    channelDFT v = fun c ↦ spatialDFT (v c) := rfl
@[simp, grind =] theorem channelDFT_apply {nc du : ℕ} (v : Fin nc → Fin du → ℂ)
    (c : Fin nc) (k : Fin du) : channelDFT v c k = spatialDFT (v c) k := rfl

/-- Channelwise 1D spatial inverse discrete Fourier transform on `Fin nc → Fin du → ℂ`. -/
noncomputable def channelIDFT {nc du : ℕ} (lam : Fin nc → Fin du → ℂ) : Fin nc → Fin du → ℂ :=
  fun c ↦ spatialIDFT (lam c)
theorem channelIDFT_def {nc du : ℕ} (lam : Fin nc → Fin du → ℂ) :
    channelIDFT lam = fun c ↦ spatialIDFT (lam c) := rfl
@[simp, grind =] theorem channelIDFT_apply {nc du : ℕ} (lam : Fin nc → Fin du → ℂ)
    (c : Fin nc) (x : Fin du) : channelIDFT lam c x = spatialIDFT (lam c) x := rfl

@[simp] theorem channelIDFT_channelDFT {nc du : ℕ} (hdu : 0 < du) (v : Fin nc → Fin du → ℂ) :
    channelIDFT (channelDFT v) = v := by ext c x; exact congrFun (spatialIDFT_spatialDFT hdu _) x

@[simp] theorem channelDFT_channelIDFT {nc du : ℕ} (hdu : 0 < du) (lam : Fin nc → Fin du → ℂ) :
    channelDFT (channelIDFT lam) = lam := by
  ext c k; exact congrFun (spatialDFT_spatialIDFT hdu _) k

/-- Mode-wise spectral channel mixing `(W × λ)_{i,k} = ∑ j, W_{i,j,k} λ_{j,k}`. -/
def specChannelMix {nout nin du : ℕ} (W : Fin nout → Fin nin → Fin du → ℂ)
    (lam : Fin nin → Fin du → ℂ) : Fin nout → Fin du → ℂ :=
  fun i k ↦ ∑ j : Fin nin, W i j k * lam j k
theorem specChannelMix_def {nout nin du : ℕ} (W : Fin nout → Fin nin → Fin du → ℂ)
    (lam : Fin nin → Fin du → ℂ) :
    specChannelMix W lam = fun i k ↦ ∑ j : Fin nin, W i j k * lam j k := rfl
@[simp, grind =] theorem specChannelMix_apply {nout nin du : ℕ}
    (W : Fin nout → Fin nin → Fin du → ℂ) (lam : Fin nin → Fin du → ℂ)
    (i : Fin nout) (k : Fin du) : specChannelMix W lam i k = ∑ j : Fin nin, W i j k * lam j k := rfl

/-- Footnote 1's literal partial weight symmetry (`ROAD-EnKF.tex`, line 382), quantifying only over
1-based modes `k ≥ 2` (`1 ≤ k.val`) and omitting DC mode `k = 0`. -/
def IsFootnoteOneWeightSymmetric {nout nin du : ℕ} (W : Fin nout → Fin nin → Fin du → ℂ) : Prop :=
  ∀ (i : Fin nout) (j : Fin nin) (k : Fin du), 1 ≤ k.val → W i j k = conj (W i j (conjFreqIndex k))
theorem isFootnoteOneWeightSymmetric_def {nout nin du : ℕ} (W : Fin nout → Fin nin → Fin du → ℂ) :
    IsFootnoteOneWeightSymmetric W ↔ ∀ (i : Fin nout) (j : Fin nin) (k : Fin du),
      1 ≤ k.val → W i j k = conj (W i j (conjFreqIndex k)) := Iff.rfl

/-- Repaired full modular conjugate symmetry on `W : Fin nout → Fin nin → Fin du → ℂ`. -/
def IsWeightConjugateSymmetric {nout nin du : ℕ} (W : Fin nout → Fin nin → Fin du → ℂ) : Prop :=
  ∀ (i : Fin nout) (j : Fin nin) (k : Fin du), W i j (conjFreqIndex k) = conj (W i j k)
theorem isWeightConjugateSymmetric_def {nout nin du : ℕ} (W : Fin nout → Fin nin → Fin du → ℂ) :
    IsWeightConjugateSymmetric W ↔
      ∀ (i : Fin nout) (j : Fin nin) (k : Fin du), W i j (conjFreqIndex k) = conj (W i j k) :=
  Iff.rfl

/-- Exact equivalence (`0 < du`): `IsWeightConjugateSymmetric W` holds iff
`IsFootnoteOneWeightSymmetric W` holds AND every DC weight `W i j ⟨0, hdu⟩` is real. -/
theorem isWeightConjugateSymmetric_iff_footnoteOne_and_dc_real {nout nin du : ℕ} (hdu : 0 < du)
    (W : Fin nout → Fin nin → Fin du → ℂ) :
    IsWeightConjugateSymmetric W ↔
      IsFootnoteOneWeightSymmetric W ∧
        ∀ (i : Fin nout) (j : Fin nin), (W i j ⟨0, hdu⟩).im = 0 := by
  refine ⟨fun hW ↦ ⟨fun i j k _ ↦ ?_, fun i j ↦ ?_⟩, fun ⟨hfoot, hdc⟩ i j k ↦ ?_⟩
  · simpa only [RingHomCompTriple.comp_apply, RingHom.id_apply] using
      (congrArg conj (hW i j k)).symm
  · have h0 := hW i j ⟨0, hdu⟩; rw [conjFreqIndex_zero hdu] at h0
    exact Complex.conj_eq_iff_im.mp h0.symm
  · rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
    · rw [show k = ⟨0, hdu⟩ from Fin.ext hk0, conjFreqIndex_zero hdu]
      exact (Complex.conj_eq_iff_im.mpr (hdc i j)).symm
    · simpa only [RingHomCompTriple.comp_apply, RingHom.id_apply] using
        (congrArg conj (hfoot i j k hkpos)).symm

/-- **Erratum disproof for Footnote 1** (`ROAD-EnKF.tex`, line 382): for all `2 ≤ du`, `0 < nout`,
`0 < nin`, there exist `W` satisfying `IsFootnoteOneWeightSymmetric W` and real constant input `v`
whose mixed inverse DFT has imaginary part `1 ≠ 0` at `⟨0, _⟩`. -/
theorem exists_footnoteOneWeightSymmetric_im_idft_ne_zero {nout nin du : ℕ}
    (hdu : 2 ≤ du) (hnout : 0 < nout) (hnin : 0 < nin) :
    ∃ (W : Fin nout → Fin nin → Fin du → ℂ) (v : Fin nin → Fin du → ℝ),
      IsFootnoteOneWeightSymmetric W ∧
      (spatialIDFT (specChannelMix W (channelDFT (realToComplexChannels v)) ⟨0, hnout⟩)
        ⟨0, Nat.zero_lt_of_lt hdu⟩).im ≠ 0 := by
  let i₀ : Fin nout := ⟨0, hnout⟩
  let j₀ : Fin nin := ⟨0, hnin⟩
  let k₀ : Fin du := ⟨0, Nat.zero_lt_of_lt hdu⟩
  let W : Fin nout → Fin nin → Fin du → ℂ :=
    fun i j k ↦ if i = i₀ ∧ j = j₀ ∧ k = k₀ then Complex.I else 0
  let v : Fin nin → Fin du → ℝ := fun _ _ ↦ 1
  refine ⟨W, v, fun i j k hk ↦ ?_, ?_⟩
  · have hk_ne : k ≠ k₀ := fun h ↦ by have hv := congrArg Fin.val h; dsimp [k₀] at hv; omega
    have hck_ne : conjFreqIndex k ≠ k₀ := fun h ↦ by
      have hv := congrArg Fin.val h
      rw [val_conjFreqIndex_of_one_le hk] at hv; dsimp [k₀] at hv; have := k.isLt; omega
    simp [W, hk_ne, hck_ne]
  · have hdu_ne : (du : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt hdu).ne'
    have hdft_k0 : channelDFT (realToComplexChannels v) j₀ k₀ = (du : ℂ) := by
      simp [channelDFT_apply, spatialDFT_apply, v, k₀]
    have hmix (k : Fin du) : specChannelMix W (channelDFT (realToComplexChannels v)) i₀ k =
        if k = k₀ then Complex.I * (du : ℂ) else 0 := by
      rw [specChannelMix_apply, Finset.sum_eq_single j₀]
      · by_cases hk : k = k₀
        · rw [hk, hdft_k0]; simp [W]
        · simp [W, hk]
      · intro j _ hj; simp [W, hj]
      · intro hj₀; exact absurd (Finset.mem_univ j₀) hj₀
    have hidft : spatialIDFT (specChannelMix W (channelDFT (realToComplexChannels v)) i₀) k₀ =
        Complex.I := by
      rw [spatialIDFT_apply, Finset.sum_eq_single k₀]
      · rw [hmix k₀]; simp only [↓reduceIte, k₀, Nat.cast_zero, mul_zero, zero_div,
          Complex.exp_zero, mul_one]
        field_simp [hdu_ne]
      · intro k _ hk; rw [hmix k]; simp [hk]
      · intro hk₀; exact absurd (Finset.mem_univ k₀) hk₀
    rw [hidft, Complex.I_im]; exact one_ne_zero

/-- Concrete `(nout, nin, du) = (1, 1, 2)` instance of the Footnote 1 counterexample. -/
theorem exists_footnoteOneWeightSymmetric_im_idft_ne_zero_finTwo :
    ∃ (W : Fin 1 → Fin 1 → Fin 2 → ℂ) (v : Fin 1 → Fin 2 → ℝ),
      IsFootnoteOneWeightSymmetric W ∧
      (spatialIDFT (specChannelMix W (channelDFT (realToComplexChannels v)) 0) 0).im ≠ 0 :=
  exists_footnoteOneWeightSymmetric_im_idft_ne_zero (by decide) (by decide) (by decide)

/-- Conjugate-symmetric weight tensors map real inputs to conjugate-symmetric mixed spectra. -/
theorem isConjugateSymmetric_specChannelMix_of_real {nout nin du : ℕ}
    {W : Fin nout → Fin nin → Fin du → ℂ} (hW : IsWeightConjugateSymmetric W)
    (v : Fin nin → Fin du → ℝ) (i : Fin nout) :
    IsConjugateSymmetric (specChannelMix W (channelDFT (realToComplexChannels v)) i) := by
  intro k; simp only [specChannelMix_apply, channelDFT_apply, map_sum, map_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hlam : IsConjugateSymmetric (spatialDFT (realToComplexChannels v j)) :=
    isConjugateSymmetric_spatialDFT_of_im_eq_zero fun x ↦ Complex.ofReal_im (v j x)
  rw [hW i j k, hlam k]

/-- **Sharp repaired Footnote 1 theorem**: for `0 < du`, the inverse DFT of `W × DFT(v)` is
real-valued for all real inputs `v` iff `IsWeightConjugateSymmetric W`. -/
theorem forall_im_channelIDFT_specChannelMix_eq_zero_iff {nout nin du : ℕ} (hdu : 0 < du)
    (W : Fin nout → Fin nin → Fin du → ℂ) :
    (∀ (v : Fin nin → Fin du → ℝ) (i : Fin nout) (x : Fin du),
      (spatialIDFT (specChannelMix W (channelDFT (realToComplexChannels v)) i) x).im = 0) ↔
      IsWeightConjugateSymmetric W := by
  refine ⟨fun hall i j₀ k ↦ ?_, fun hW v i x ↦
    im_spatialIDFT_eq_zero_of_isConjugateSymmetric
      (isConjugateSymmetric_specChannelMix_of_real hW v i) x⟩
  let x₀ : Fin du := ⟨0, hdu⟩
  let v : Fin nin → Fin du → ℝ := fun j x ↦ if j = j₀ ∧ x = x₀ then 1 else 0
  have hdft (j : Fin nin) (m : Fin du) :
      channelDFT (realToComplexChannels v) j m = if j = j₀ then 1 else 0 := by
    rw [channelDFT_apply]
    by_cases hj : j = j₀
    · subst hj; simp only [↓reduceIte]; rw [spatialDFT_apply, Finset.sum_eq_single x₀]
      · simp [v, x₀]
      · intro x _ hx; simp [v, hx]
      · intro hx₀; exact absurd (Finset.mem_univ x₀) hx₀
    · simp only [hj, ↓reduceIte]; rw [spatialDFT_apply]
      exact Finset.sum_eq_zero fun x _ ↦ by simp [v, hj]
  have hmix : specChannelMix W (channelDFT (realToComplexChannels v)) i = W i j₀ := by
    ext m; rw [specChannelMix_apply, Finset.sum_eq_single j₀]
    · rw [hdft]; simp
    · intro j _ hj; rw [hdft]; simp [hj]
    · intro hj₀; exact absurd (Finset.mem_univ j₀) hj₀
  have hsym := (forall_im_spatialIDFT_eq_zero_iff hdu
    (specChannelMix W (channelDFT (realToComplexChannels v)) i)).mp (hall v i)
  rw [hmix] at hsym; exact hsym k

/-- 1D Hermitian spectrum extension from `(⌊du / 2⌋ + 1)` non-negative modes to `Fin du`. -/
def extendHalfSpectrum1D {du : ℕ} (c : Fin (du / 2 + 1) → ℂ) (k : Fin du) : ℂ :=
  if hk : k.val ≤ du / 2 then c ⟨k.val, Nat.lt_succ_of_le hk⟩ else conj (c ⟨du - k.val, by omega⟩)
theorem extendHalfSpectrum1D_def {du : ℕ} (c : Fin (du / 2 + 1) → ℂ) :
    extendHalfSpectrum1D c = fun k : Fin du ↦
      if hk : k.val ≤ du / 2 then c ⟨k.val, Nat.lt_succ_of_le hk⟩
      else conj (c ⟨du - k.val, by omega⟩) := rfl
@[simp, grind =] theorem extendHalfSpectrum1D_apply {du : ℕ} (c : Fin (du / 2 + 1) → ℂ)
    (k : Fin du) : extendHalfSpectrum1D c k =
      if hk : k.val ≤ du / 2 then c ⟨k.val, Nat.lt_succ_of_le hk⟩
      else conj (c ⟨du - k.val, by omega⟩) := rfl

/-- Multi-channel `(⌊du / 2⌋ + 1)`-mode weight parameterization from Footnote 1. -/
def extendHalfSpectrum {nout nin du : ℕ}
    (Whalf : Fin nout → Fin nin → Fin (du / 2 + 1) → ℂ) : Fin nout → Fin nin → Fin du → ℂ :=
  fun i j ↦ extendHalfSpectrum1D (Whalf i j)
theorem extendHalfSpectrum_def {nout nin du : ℕ}
    (Whalf : Fin nout → Fin nin → Fin (du / 2 + 1) → ℂ) :
    extendHalfSpectrum Whalf = fun i j ↦ extendHalfSpectrum1D (Whalf i j) := rfl
@[simp, grind =] theorem extendHalfSpectrum_apply {nout nin du : ℕ}
    (Whalf : Fin nout → Fin nin → Fin (du / 2 + 1) → ℂ)
    (i : Fin nout) (j : Fin nin) (k : Fin du) :
    extendHalfSpectrum Whalf i j k = extendHalfSpectrum1D (Whalf i j) k := rfl

/-- `extendHalfSpectrum1D c` is conjugate-symmetric whenever DC mode `0` (and Nyquist mode `du / 2`
when `Even du`) have zero imaginary part. -/
theorem isConjugateSymmetric_extendHalfSpectrum1D {du : ℕ} {c : Fin (du / 2 + 1) → ℂ}
    (hdc : (c ⟨0, Nat.zero_lt_succ _⟩).im = 0)
    (hnyq : Even du → (c ⟨du / 2, Nat.lt_succ_self _⟩).im = 0) :
    IsConjugateSymmetric (extendHalfSpectrum1D c) := by
  intro k; rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
  · have hck0 : (conjFreqIndex k).val = 0 := by simp [hk0]
    have hle1 : (conjFreqIndex k).val ≤ du / 2 := by omega
    have hle2 : k.val ≤ du / 2 := by omega
    simp only [extendHalfSpectrum1D_apply, hle1, hle2, ↓reduceDIte]
    rw [show (⟨_, Nat.lt_succ_of_le hle1⟩ : Fin (du / 2 + 1)) = ⟨0, _⟩ from Fin.ext hck0,
        show (⟨_, Nat.lt_succ_of_le hle2⟩ : Fin (du / 2 + 1)) = ⟨0, _⟩ from Fin.ext hk0]
    exact (Complex.conj_eq_iff_im.mpr hdc).symm
  · have hck := val_conjFreqIndex_of_one_le hkpos; have hklt := k.isLt
    by_cases hle : k.val ≤ du / 2
    · by_cases heq_nyq : 2 * k.val = du
      · have hk_div : k.val = du / 2 := by omega
        have hck_div : (conjFreqIndex k).val = du / 2 := by omega
        have hck_le : (conjFreqIndex k).val ≤ du / 2 := hck_div.le
        simp only [extendHalfSpectrum1D_apply, hck_le, hle, ↓reduceDIte]
        rw [show (⟨_, Nat.lt_succ_of_le hck_le⟩ : Fin (du / 2 + 1)) = ⟨du / 2, _⟩ from
              Fin.ext hck_div,
            show (⟨_, Nat.lt_succ_of_le hle⟩ : Fin (du / 2 + 1)) = ⟨du / 2, _⟩ from Fin.ext hk_div]
        exact (Complex.conj_eq_iff_im.mpr (hnyq ⟨k.val, by omega⟩)).symm
      · have hck_gt : ¬ (conjFreqIndex k).val ≤ du / 2 := by omega
        simp only [extendHalfSpectrum1D_apply, hck_gt, hle, ↓reduceDIte]
        congr 2; ext; dsimp only; rw [hck]; omega
    · have hck_le : (conjFreqIndex k).val ≤ du / 2 := by omega
      simp only [extendHalfSpectrum1D_apply, hck_le, hle, ↓reduceDIte,
        RingHomCompTriple.comp_apply, RingHom.id_apply]; congr 1; exact Fin.ext hck

/-- Exact characterization (`0 < du`): `extendHalfSpectrum Whalf` is conjugate-symmetric iff every
DC entry (and every Nyquist entry when `Even du`) has zero imaginary part. -/
theorem isWeightConjugateSymmetric_extendHalfSpectrum_iff {nout nin du : ℕ} (hdu : 0 < du)
    (Whalf : Fin nout → Fin nin → Fin (du / 2 + 1) → ℂ) :
    IsWeightConjugateSymmetric (extendHalfSpectrum Whalf) ↔
      ∀ (i : Fin nout) (j : Fin nin), (Whalf i j ⟨0, Nat.zero_lt_succ _⟩).im = 0 ∧
        (Even du → (Whalf i j ⟨du / 2, Nat.lt_succ_self _⟩).im = 0) := by
  refine ⟨fun hW i j ↦ ⟨?_, fun heven ↦ ?_⟩,
    fun h i j ↦ isConjugateSymmetric_extendHalfSpectrum1D (h i j).1 (h i j).2⟩
  · have h0 := hW i j ⟨0, hdu⟩; have hz : (0 : ℕ) ≤ du / 2 := Nat.zero_le _
    simp only [conjFreqIndex_zero hdu, extendHalfSpectrum_apply, extendHalfSpectrum1D_apply,
      hz, ↓reduceDIte] at h0; exact Complex.conj_eq_iff_im.mp h0.symm
  · let knyq : Fin du := ⟨du / 2, Nat.div_lt_self hdu (by decide)⟩
    have hk_fixed : conjFreqIndex knyq = knyq := by
      ext; obtain ⟨m, rfl⟩ := heven; rcases Nat.eq_zero_or_pos m with rfl | hm
      · omega
      · rw [val_conjFreqIndex_of_one_le (by dsimp [knyq]; omega)]; dsimp [knyq]; omega
    have hnyq := hW i j knyq; have hle : du / 2 ≤ du / 2 := le_refl _
    simp only [hk_fixed, extendHalfSpectrum_apply, extendHalfSpectrum1D_apply, knyq,
      hle, ↓reduceDIte] at hnyq; exact Complex.conj_eq_iff_im.mp hnyq.symm

/-- Sufficiency form of `(⌊du / 2⌋ + 1)`-mode weight parameterization for all `du : ℕ`. -/
theorem isWeightConjugateSymmetric_extendHalfSpectrum {nout nin du : ℕ}
    {Whalf : Fin nout → Fin nin → Fin (du / 2 + 1) → ℂ}
    (hdc : ∀ i j, (Whalf i j ⟨0, Nat.zero_lt_succ _⟩).im = 0)
    (hnyq : Even du → ∀ i j, (Whalf i j ⟨du / 2, Nat.lt_succ_self _⟩).im = 0) :
    IsWeightConjugateSymmetric (extendHalfSpectrum Whalf) :=
  fun i j ↦ isConjugateSymmetric_extendHalfSpectrum1D (hdc i j) fun he ↦ hnyq he i j

/-- Real-valued spectral convolutional layer (`SpecConv`, Section 4.1, lines 382–387). -/
noncomputable def specConvLayer {nout nin du : ℕ} (W : Fin nout → Fin nin → Fin du → ℂ)
    (v : Fin nin → Fin du → ℝ) : Fin nout → Fin du → ℝ :=
  fun i x ↦ (spatialIDFT (specChannelMix W (channelDFT (realToComplexChannels v)) i) x).re
theorem specConvLayer_def {nout nin du : ℕ} (W : Fin nout → Fin nin → Fin du → ℂ)
    (v : Fin nin → Fin du → ℝ) : specConvLayer W v = fun i x ↦
      (spatialIDFT (specChannelMix W (channelDFT (realToComplexChannels v)) i) x).re := rfl
@[simp, grind =] theorem specConvLayer_apply {nout nin du : ℕ}
    (W : Fin nout → Fin nin → Fin du → ℂ) (v : Fin nin → Fin du → ℝ) (i : Fin nout) (x : Fin du) :
    specConvLayer W v i x =
      (spatialIDFT (specChannelMix W (channelDFT (realToComplexChannels v)) i) x).re := rfl

@[simp] theorem specConvLayer_zero {nout nin du : ℕ} (W : Fin nout → Fin nin → Fin du → ℂ) :
    specConvLayer W 0 = 0 := by
  ext i x
  have h0 : realToComplexChannels (0 : Fin nin → Fin du → ℝ) = 0 := by ext; simp
  have h1 : channelDFT (0 : Fin nin → Fin du → ℂ) = 0 := by ext c k; simp
  have h2 : specChannelMix W 0 i = 0 := by ext k; simp
  simp [h0, h1, h2]

/-- Additivity of `specConvLayer` in `v`. -/
theorem specConvLayer_add {nout nin du : ℕ} (W : Fin nout → Fin nin → Fin du → ℂ)
    (u v : Fin nin → Fin du → ℝ) :
    specConvLayer W (u + v) = specConvLayer W u + specConvLayer W v := by
  ext i x; have hrc : realToComplexChannels (u + v) =
      realToComplexChannels u + realToComplexChannels v := by ext; simp [Complex.ofReal_add]
  have hdft : channelDFT (realToComplexChannels u + realToComplexChannels v) =
      channelDFT (realToComplexChannels u) + channelDFT (realToComplexChannels v) := by
    ext c k; exact congrFun (spatialDFT_add _ _) k
  have hmix : specChannelMix W
      (channelDFT (realToComplexChannels u) + channelDFT (realToComplexChannels v)) i =
      specChannelMix W (channelDFT (realToComplexChannels u)) i +
        specChannelMix W (channelDFT (realToComplexChannels v)) i := by
    ext k; simp [specChannelMix_apply, mul_add, Finset.sum_add_distrib]
  simp only [specConvLayer_apply, Pi.add_apply, hrc, hdft, hmix, spatialIDFT_add, Complex.add_re]

/-- Real scalar homogeneity of `specConvLayer` in `v`. -/
theorem specConvLayer_smul {nout nin du : ℕ} (W : Fin nout → Fin nin → Fin du → ℂ)
    (c : ℝ) (v : Fin nin → Fin du → ℝ) : specConvLayer W (c • v) = c • specConvLayer W v := by
  ext i x; have hrc : realToComplexChannels (c • v) = (c : ℂ) • realToComplexChannels v := by
    ext; simp [Complex.ofReal_mul]
  have hdft : channelDFT ((c : ℂ) • realToComplexChannels v) =
      (c : ℂ) • channelDFT (realToComplexChannels v) := by
    ext j k; exact congrFun (spatialDFT_smul (c : ℂ) _) k
  have hmix : specChannelMix W ((c : ℂ) • channelDFT (realToComplexChannels v)) i =
      (c : ℂ) • specChannelMix W (channelDFT (realToComplexChannels v)) i := by
    ext k; simp only [specChannelMix_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp only [specConvLayer_apply, Pi.smul_apply, smul_eq_mul, hrc, hdft, hmix,
    spatialIDFT_smul, Complex.re_ofReal_mul]

/-- `specConvLayer W` bundled as an `ℝ`-linear map on multi-channel grid signals. -/
noncomputable def specConvLinearMap {nout nin du : ℕ} (W : Fin nout → Fin nin → Fin du → ℂ) :
    (Fin nin → Fin du → ℝ) →ₗ[ℝ] (Fin nout → Fin du → ℝ) :=
  { toFun := specConvLayer W, map_add' := specConvLayer_add W, map_smul' := specConvLayer_smul W }

@[simp] theorem specConvLinearMap_apply {nout nin du : ℕ} (W : Fin nout → Fin nin → Fin du → ℂ)
    (v : Fin nin → Fin du → ℝ) : specConvLinearMap W v = specConvLayer W v := rfl

/-- When `IsWeightConjugateSymmetric W` holds, `specConvLayer W v` lifts without loss of imaginary
part to `channelIDFT (specChannelMix W (channelDFT (realToComplexChannels v)))`. -/
theorem realToComplexChannels_specConvLayer {nout nin du : ℕ}
    {W : Fin nout → Fin nin → Fin du → ℂ} (hW : IsWeightConjugateSymmetric W)
    (v : Fin nin → Fin du → ℝ) :
    realToComplexChannels (specConvLayer W v) =
      channelIDFT (specChannelMix W (channelDFT (realToComplexChannels v))) := by
  ext i x; simp only [realToComplexChannels_apply, specConvLayer_apply, channelIDFT_apply]
  have him := im_spatialIDFT_eq_zero_of_isConjugateSymmetric
    (isConjugateSymmetric_specChannelMix_of_real hW v i) x
  exact Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans him.symm)

/-- Spatial circular shift index `x ↦ (x + s) mod du` on `Fin du`. -/
def circularShiftIndex {du : ℕ} (s : ℕ) (x : Fin du) : Fin du :=
  ⟨(x.val + s) % du, Nat.mod_lt _ x.pos⟩
theorem circularShiftIndex_def {du : ℕ} (s : ℕ) (x : Fin du) :
    circularShiftIndex s x = ⟨(x.val + s) % du, Nat.mod_lt _ x.pos⟩ := rfl
@[simp, grind =] theorem val_circularShiftIndex {du : ℕ} (s : ℕ) (x : Fin du) :
    (circularShiftIndex s x).val = (x.val + s) % du := rfl

private def circularShiftPerm {du : ℕ} (s : ℕ) : Equiv.Perm (Fin du) where
  toFun := circularShiftIndex s
  invFun y := ⟨(y.val + (du - s % du)) % du, Nat.mod_lt _ y.pos⟩
  left_inv x := by
    ext; dsimp [circularShiftIndex]
    have hs : (s + (du - s % du)) % du = 0 := by
      rw [← Nat.mod_add_mod, Nat.add_sub_of_le (Nat.mod_lt s x.pos).le, Nat.mod_self]
    rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_mod, hs, Nat.add_zero,
      Nat.mod_mod_of_dvd _ (dvd_refl du), Nat.mod_eq_of_lt x.isLt]
  right_inv y := by
    ext; dsimp [circularShiftIndex]
    have hs : (du - s % du + s) % du = 0 := by
      rw [Nat.add_comm, ← Nat.mod_add_mod, Nat.add_sub_of_le (Nat.mod_lt s y.pos).le, Nat.mod_self]
    rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_mod, hs, Nat.add_zero,
      Nat.mod_mod_of_dvd _ (dvd_refl du), Nat.mod_eq_of_lt y.isLt]

/-- 1D spatial circular shift `(spatialCircularShift s f) x = f ((x + s) mod du)`. -/
def spatialCircularShift {α : Type*} {du : ℕ} (s : ℕ) (f : Fin du → α) : Fin du → α :=
  fun x ↦ f (circularShiftIndex s x)
theorem spatialCircularShift_def {α : Type*} {du : ℕ} (s : ℕ) (f : Fin du → α) :
    spatialCircularShift s f = fun x ↦ f (circularShiftIndex s x) := rfl
@[simp, grind =] theorem spatialCircularShift_apply {α : Type*} {du : ℕ} (s : ℕ) (f : Fin du → α)
    (x : Fin du) : spatialCircularShift s f x = f (circularShiftIndex s x) := rfl

private lemma circularShiftPerm_apply {du : ℕ} (s : ℕ) (x : Fin du) :
    circularShiftPerm s x = circularShiftIndex s x := rfl

/-- Discrete Fourier shift theorem: circularly shifting `f` by `s` multiplies mode `k` by
`exp (2πi k s / du)`. -/
theorem spatialDFT_spatialCircularShift {du : ℕ} (s : ℕ) (f : Fin du → ℂ) (k : Fin du) :
    spatialDFT (spatialCircularShift s f) k =
      Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (s : ℂ) / (du : ℂ)) *
        spatialDFT f k := by
  have hdu_ne : (du : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.pos.ne'
  simp only [spatialDFT_apply, spatialCircularShift_apply, Finset.mul_sum]
  have hterm (x : Fin du) :
      f (circularShiftIndex s x) *
          Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * (x.val : ℂ) / (du : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (s : ℂ) / (du : ℂ)) *
          (f (circularShiftPerm s x) * Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) *
            ((circularShiftPerm s x).val : ℂ) / (du : ℂ))) := by
    rw [circularShiftPerm_apply]
    let q : ℕ := (x.val + s) / du
    have hdivC : (du : ℂ) * (q : ℂ) + ((circularShiftIndex s x).val : ℂ) =
        (x.val : ℂ) + (s : ℂ) := by exact_mod_cast Nat.div_add_mod (x.val + s) du
    have hexp : Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * (x.val : ℂ) / (du : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (s : ℂ) / (du : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) *
            ((circularShiftIndex s x).val : ℂ) / (du : ℂ)) := by
      rw [← Complex.exp_add]
      have hdiff : -2 * Real.pi * Complex.I * (k.val : ℂ) * (x.val : ℂ) / (du : ℂ) =
          ((-(k.val * q : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
            (2 * Real.pi * Complex.I * (k.val : ℂ) * (s : ℂ) / (du : ℂ) +
              -2 * Real.pi * Complex.I * (k.val : ℂ) *
                ((circularShiftIndex s x).val : ℂ) / (du : ℂ)) := by
        rw [show (x.val : ℂ) = (du : ℂ) * q + (circularShiftIndex s x).val - s by
          linear_combination -hdivC]
        push_cast; field_simp [hdu_ne]; ring
      rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
    rw [hexp]; ring
  simp_rw [hterm]
  exact Equiv.sum_comp (circularShiftPerm s) fun y : Fin du ↦
    Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (s : ℂ) / (du : ℂ)) *
      (f y * Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * (y.val : ℂ) / (du : ℂ)))

/-- Inverse discrete Fourier shift theorem. -/
theorem spatialIDFT_phase_mul {du : ℕ} (s : ℕ) (lam : Fin du → ℂ) (x : Fin du) :
    spatialIDFT (fun k : Fin du ↦
        Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (s : ℂ) / (du : ℂ)) * lam k) x =
      spatialCircularShift s (spatialIDFT lam) x := by
  have hshift : (fun k : Fin du ↦
        Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (s : ℂ) / (du : ℂ)) * lam k) =
      spatialDFT (spatialCircularShift s (spatialIDFT lam)) := by
    ext k; rw [spatialDFT_spatialCircularShift, spatialDFT_spatialIDFT x.pos]
  rw [hshift, spatialIDFT_spatialDFT x.pos]


end Papers.arxiv_2301_11961

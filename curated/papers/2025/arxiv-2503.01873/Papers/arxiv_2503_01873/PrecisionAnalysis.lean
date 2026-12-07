module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Long Cheng, Qichen Liao, Fan Wu, Junlin Mu,
   Tengfei Han, Zhe Qiu, Lianqiang Li, Tianyi Liu, Fangzheng Miao, Keming Gao, Liang Wang, Zhen
   Zhang, Qiande Yin, "Online Pseudo-average Shifting Attention(PASA) for Robust Low-precision
   LLM Inference: Algorithms and Numerical Analysis", arXiv:2503.01873 (v1),
   https://arxiv.org/abs/2503.01873. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FloatingPoint.Binade
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Low-Precision Rounding Analysis and Fixed-Point Invariance Condition for PASA

This module formalizes the finite-precision numerical analysis of Online Pseudo-average Shifting
Attention (PASA):

- IEEE-754 significand precision constants for FP8 (E4M3), FP16, BF16, and FP32 and their exact
  `FloatingPoint.unitRoundoff` values (`2 ^ (-4)`, `2 ^ (-11)`, `2 ^ (-8)`, `2 ^ (-24)`).
- Rounded shifting matrix parameters `roundedParamB`, `roundedParamA`, the quantized shifting
  matrix `roundedShiftingMatrix`, its exact two-sided inverse `roundedShiftingInv`, and the
  row-mean recovery identity.
- Ideal invariance `idealInvariance`, practical rounded invariance `practicalInvariance`, the
  Jacobi fixed-point iteration `jacobiStep`, residual norm scaling, and fixed-point equivalence.
- Exact FP16 (`p = 11`, `n = 128`) verification that `β = 1 - 2 ^ (-4) = 15 / 16` is an exact
  fixed point with zero invariance discrepancy (`practicalInvariance = idealInvariance = 15`).
- Matrix Frobenius norm `frobeniusNorm` and relative root-mean-square error `relativeRMSE`,
  together with nonnegativity, self-vanishing, definiteness, and triangle inequalities.
-/

public section

namespace Papers.arxiv_2503_01873

/-! ### IEEE-754 Format Precisions and Unit Roundoffs -/

/-- Significand precision `p = 11` (10 explicit fraction bits) of IEEE-754 binary16 (FP16). -/
def fp16Precision : ℕ := 11

/-- Definitional unfolding of `fp16Precision`. -/
theorem fp16Precision_def : fp16Precision = 11 := by rfl

/-- Significand precision `p = 8` (7 explicit fraction bits) of bfloat16 (BF16). -/
def bf16Precision : ℕ := 8

/-- Definitional unfolding of `bf16Precision`. -/
theorem bf16Precision_def : bf16Precision = 8 := by rfl

/-- Significand precision `p = 24` (23 explicit fraction bits) of IEEE-754 binary32 (FP32). -/
def fp32Precision : ℕ := 24

/-- Definitional unfolding of `fp32Precision`. -/
theorem fp32Precision_def : fp32Precision = 24 := by rfl

/-- Significand precision `p = 4` (3 explicit fraction bits) of FP8 E4M3. -/
def fp8E4M3Precision : ℕ := 4

/-- Definitional unfolding of `fp8E4M3Precision`. -/
theorem fp8E4M3Precision_def : fp8E4M3Precision = 4 := by rfl

/-- Exact unit roundoff `2 ^ (-11)` for FP16 (`p = 11`). -/
theorem unitRoundoff_fp16 :
    FloatingPoint.unitRoundoff fp16Precision = (2 : ℝ) ^ (-11 : ℤ) := by
  rw [fp16Precision_def, FloatingPoint.unitRoundoff_def]; norm_num

/-- Rational value `1 / 2048` of the FP16 unit roundoff. -/
theorem unitRoundoff_fp16_eq_rat :
    FloatingPoint.unitRoundoff fp16Precision = 1 / 2048 := by
  rw [unitRoundoff_fp16]; norm_num

/-- Exact unit roundoff `2 ^ (-8)` for BF16 (`p = 8`). -/
theorem unitRoundoff_bf16 :
    FloatingPoint.unitRoundoff bf16Precision = (2 : ℝ) ^ (-8 : ℤ) := by
  rw [bf16Precision_def, FloatingPoint.unitRoundoff_def]; norm_num

/-- Rational value `1 / 256` of the BF16 unit roundoff. -/
theorem unitRoundoff_bf16_eq_rat :
    FloatingPoint.unitRoundoff bf16Precision = 1 / 256 := by
  rw [unitRoundoff_bf16]; norm_num

/-- Exact unit roundoff `2 ^ (-24)` for FP32 (`p = 24`). -/
theorem unitRoundoff_fp32 :
    FloatingPoint.unitRoundoff fp32Precision = (2 : ℝ) ^ (-24 : ℤ) := by
  rw [fp32Precision_def, FloatingPoint.unitRoundoff_def]; norm_num

/-- Rational value `1 / 16777216` of the FP32 unit roundoff. -/
theorem unitRoundoff_fp32_eq_rat :
    FloatingPoint.unitRoundoff fp32Precision = 1 / 16777216 := by
  rw [unitRoundoff_fp32]; norm_num

/-- Exact unit roundoff `2 ^ (-4)` for FP8 E4M3 (`p = 4`). -/
theorem unitRoundoff_fp8E4M3 :
    FloatingPoint.unitRoundoff fp8E4M3Precision = (2 : ℝ) ^ (-4 : ℤ) := by
  rw [fp8E4M3Precision_def, FloatingPoint.unitRoundoff_def]; norm_num

/-- Rational value `1 / 16` of the FP8 E4M3 unit roundoff. -/
theorem unitRoundoff_fp8E4M3_eq_rat :
    FloatingPoint.unitRoundoff fp8E4M3Precision = 1 / 16 := by
  rw [unitRoundoff_fp8E4M3]; norm_num

/-! ### Rounded Shifting Matrix and Exact Inverse -/

/-- Rounded off-diagonal shift parameter `b = fl_p(β / n)` in precision-`p` binary arithmetic. -/
noncomputable def roundedParamB (p n : ℕ) (beta : ℝ) : ℝ :=
  FloatingPoint.rnBinade p (beta / (n : ℝ))

/-- Definitional unfolding of `roundedParamB`. -/
theorem roundedParamB_def (p n : ℕ) (beta : ℝ) :
    roundedParamB p n beta = FloatingPoint.rnBinade p (beta / (n : ℝ)) := by rfl

/-- Rounded effective diagonal parameter `a = fl_p(1 - β / n) + b` in precision-`p` binary
arithmetic. -/
noncomputable def roundedParamA (p n : ℕ) (beta : ℝ) : ℝ :=
  FloatingPoint.rnBinade p (1 - beta / (n : ℝ)) + roundedParamB p n beta

/-- Definitional unfolding of `roundedParamA`. -/
theorem roundedParamA_def (p n : ℕ) (beta : ℝ) :
    roundedParamA p n beta =
      FloatingPoint.rnBinade p (1 - beta / (n : ℝ)) + roundedParamB p n beta := by rfl

/-- Quantized `n × n` shifting matrix `M_fp = a • I - b • J` where `J` is the all-ones matrix. -/
noncomputable def roundedShiftingMatrix (p n : ℕ) (beta : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  roundedParamA p n beta • 1 - roundedParamB p n beta • Matrix.of (fun _ _ ↦ (1 : ℝ))

/-- Definitional unfolding of `roundedShiftingMatrix`. -/
theorem roundedShiftingMatrix_def (p n : ℕ) (beta : ℝ) :
    roundedShiftingMatrix p n beta =
      roundedParamA p n beta • 1 - roundedParamB p n beta • Matrix.of (fun _ _ ↦ (1 : ℝ)) := by rfl

/-- Exact algebraic inverse `(1 / a) • I + (b / (a * (a - b * n))) • J` of `roundedShiftingMatrix`
(with the corrected `+` sign on the rank-one all-ones correction). -/
noncomputable def roundedShiftingInv (p n : ℕ) (beta : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  let a := roundedParamA p n beta
  let b := roundedParamB p n beta
  (1 / a) • 1 + (b / (a * (a - b * (n : ℝ)))) • Matrix.of (fun _ _ ↦ (1 : ℝ))

/-- Definitional unfolding of `roundedShiftingInv`. -/
theorem roundedShiftingInv_def (p n : ℕ) (beta : ℝ) :
    roundedShiftingInv p n beta =
      (1 / roundedParamA p n beta) • 1 +
        (roundedParamB p n beta /
          (roundedParamA p n beta * (roundedParamA p n beta - roundedParamB p n beta * (n : ℝ)))) •
          Matrix.of (fun _ _ ↦ (1 : ℝ)) := by rfl

private lemma allOnes_mul_allOnes (n : ℕ) :
    (Matrix.of (fun _ _ ↦ (1 : ℝ)) : Matrix (Fin n) (Fin n) ℝ) *
      Matrix.of (fun _ _ ↦ (1 : ℝ)) =
      (n : ℝ) • Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
  ext i j
  simp [Matrix.mul_apply]

/-- Right inverse identity `roundedShiftingMatrix p n beta * roundedShiftingInv p n beta = 1`
whenever `a ≠ 0` and `a - b * n ≠ 0`. -/
theorem roundedShiftingMatrix_mul_inv (p n : ℕ) (beta : ℝ)
    (ha : roundedParamA p n beta ≠ 0)
    (hab : roundedParamA p n beta - roundedParamB p n beta * (n : ℝ) ≠ 0) :
    roundedShiftingMatrix p n beta * roundedShiftingInv p n beta = 1 := by
  rw [roundedShiftingMatrix_def, roundedShiftingInv_def]
  set a := roundedParamA p n beta
  set b := roundedParamB p n beta
  set c := b / (a * (a - b * (n : ℝ)))
  set J : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun _ _ ↦ (1 : ℝ))
  have hJJ : J * J = (n : ℝ) • J := allOnes_mul_allOnes n
  have hmul : (a • (1 : Matrix (Fin n) (Fin n) ℝ) - b • J) * ((1 / a) • 1 + c • J) =
      (a * (1 / a)) • 1 + (a * c - b * (1 / a) - b * c * (n : ℝ)) • J := by
    rw [sub_mul, mul_add, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      one_mul, mul_one, one_mul, hJJ, smul_smul, smul_smul, smul_smul,
      smul_smul, smul_smul, sub_smul, sub_smul]
    abel
  have hdiag : a * (1 / a) = 1 := by field_simp [ha]
  have hoff : a * c - b * (1 / a) - b * c * (n : ℝ) = 0 := by
    dsimp [c]; field_simp [ha, hab]; ring
  rw [hmul, hdiag, hoff, one_smul, zero_smul, add_zero]

/-- Left inverse identity `roundedShiftingInv p n beta * roundedShiftingMatrix p n beta = 1`
whenever `a ≠ 0` and `a - b * n ≠ 0`. -/
theorem inv_mul_roundedShiftingMatrix (p n : ℕ) (beta : ℝ)
    (ha : roundedParamA p n beta ≠ 0)
    (hab : roundedParamA p n beta - roundedParamB p n beta * (n : ℝ) ≠ 0) :
    roundedShiftingInv p n beta * roundedShiftingMatrix p n beta = 1 := by
  rw [roundedShiftingMatrix_def, roundedShiftingInv_def]
  set a := roundedParamA p n beta
  set b := roundedParamB p n beta
  set c := b / (a * (a - b * (n : ℝ)))
  set J : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun _ _ ↦ (1 : ℝ))
  have hJJ : J * J = (n : ℝ) • J := allOnes_mul_allOnes n
  have hmul : ((1 / a) • (1 : Matrix (Fin n) (Fin n) ℝ) + c • J) * (a • 1 - b • J) =
      ((1 / a) * a) • 1 + (c * a - (1 / a) * b - c * b * (n : ℝ)) • J := by
    rw [add_mul, mul_sub, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      one_mul, mul_one, one_mul, hJJ, smul_smul, smul_smul, smul_smul,
      smul_smul, smul_smul, sub_smul, sub_smul]
    abel
  have hdiag : (1 / a) * a = 1 := by field_simp [ha]
  have hoff : c * a - (1 / a) * b - c * b * (n : ℝ) = 0 := by
    dsimp [c]; field_simp [ha, hab]; ring
  rw [hmul, hdiag, hoff, one_smul, zero_smul, add_zero]

/-! ### Ideal and Practical Invariance and Jacobi Fixed-Point Iteration -/

/-- Ideal unrounded invariance multiplier `Inva(β) = β / (1 - β)`. -/
noncomputable def idealInvariance (beta : ℝ) : ℝ := beta / (1 - beta)

/-- Definitional unfolding of `idealInvariance`. -/
theorem idealInvariance_def (beta : ℝ) : idealInvariance beta = beta / (1 - beta) := by rfl

/-- Practical rounded invariance multiplier `f(β) = b * n / (a * (a - b * n)) + (1 - a) / a`
induced by precision-`p` quantization of the `n × n` shifting matrix. -/
noncomputable def practicalInvariance (p n : ℕ) (beta : ℝ) : ℝ :=
  let a := roundedParamA p n beta
  let b := roundedParamB p n beta
  b * (n : ℝ) / (a * (a - b * (n : ℝ))) + (1 - a) / a

/-- Definitional unfolding of `practicalInvariance`. -/
theorem practicalInvariance_def (p n : ℕ) (beta : ℝ) :
    practicalInvariance p n beta =
      roundedParamB p n beta * (n : ℝ) /
          (roundedParamA p n beta * (roundedParamA p n beta - roundedParamB p n beta * (n : ℝ))) +
        (1 - roundedParamA p n beta) / roundedParamA p n beta := by rfl

/-- Jacobi fixed-point iteration step `β_{k+1} = f(β_k) / (1 + f(β_k))`. -/
noncomputable def jacobiStep (p n : ℕ) (beta : ℝ) : ℝ :=
  practicalInvariance p n beta / (1 + practicalInvariance p n beta)

/-- Definitional unfolding of `jacobiStep`. -/
theorem jacobiStep_def (p n : ℕ) (beta : ℝ) :
    jacobiStep p n beta =
      practicalInvariance p n beta / (1 + practicalInvariance p n beta) := by rfl

/-- Exact residual norm identity between the practical and ideal invariance multipliers acting on
any vector `v` in a real normed space. -/
theorem invariance_recovery_residual {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (p n : ℕ) (beta : ℝ) (v : V) :
    ‖practicalInvariance p n beta • v - idealInvariance beta • v‖ =
      |practicalInvariance p n beta - idealInvariance beta| * ‖v‖ := by
  rw [← sub_smul, norm_smul, Real.norm_eq_abs]

/-- Exact row-mean scaling identity under `roundedShiftingInv`: multiplying a shifted block score
matrix `S` on the right by `roundedShiftingInv p n beta` scales each row mean by
`1 + practicalInvariance p n beta` whenever `roundedParamA p n beta ≠ 0`. -/
theorem rowMean_mul_roundedShiftingInv {m : ℕ} (p n : ℕ) (beta : ℝ)
    (ha : roundedParamA p n beta ≠ 0) (S : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    (∑ k : Fin n, (S * roundedShiftingInv p n beta) i k) / (n : ℝ) =
      (1 + practicalInvariance p n beta) * ((∑ j : Fin n, S i j) / (n : ℝ)) := by
  rw [roundedShiftingInv_def, practicalInvariance_def]
  set a := roundedParamA p n beta
  set b := roundedParamB p n beta
  set c := b / (a * (a - b * (n : ℝ)))
  set R : Matrix (Fin n) (Fin n) ℝ :=
    (1 / a) • 1 + c • Matrix.of (fun _ _ ↦ (1 : ℝ))
  have hentry : ∀ k : Fin n, (S * R) i k = (1 / a) * S i k + c * ∑ j : Fin n, S i j := by
    intro k
    simp only [R, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.of_apply, smul_eq_mul, mul_one, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul]
    ring
  have hsum : (∑ k : Fin n, (S * R) i k) = (1 / a + c * (n : ℝ)) * ∑ j : Fin n, S i j := by
    simp_rw [hentry, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    ring
  have hfactor : 1 + (b * (n : ℝ) / (a * (a - b * (n : ℝ))) + (1 - a) / a) =
      1 / a + c * (n : ℝ) := by
    dsimp [c]; field_simp [ha]; ring
  change (∑ k : Fin n, (S * R) i k) / (n : ℝ) = _
  rw [hsum, hfactor]
  ring

/-- Fixed-point characterization of the Jacobi iteration: for `β ≠ 1` and
`1 + practicalInvariance p n beta ≠ 0`, `jacobiStep p n beta = beta` if and only if
`practicalInvariance p n beta = idealInvariance beta`. -/
theorem jacobiStep_eq_self_iff (p n : ℕ) (beta : ℝ) (hbeta : beta ≠ 1)
    (hf : 1 + practicalInvariance p n beta ≠ 0) :
    jacobiStep p n beta = beta ↔ practicalInvariance p n beta = idealInvariance beta := by
  rw [jacobiStep_def, idealInvariance_def]
  have h1 : 1 - beta ≠ 0 := sub_ne_zero.mpr hbeta.symm
  rw [div_eq_iff hf, eq_div_iff h1]
  constructor <;> intro h <;> linarith

/-! ### Exact FP16 (`p = 11`, `n = 128`) Verification at `β = 1 - 2 ^ (-4) = 15 / 16` -/

/-- Exact rational form `1 - 2 ^ (-4) = 15 / 16`. -/
theorem one_sub_two_pow_neg_four : 1 - (2 : ℝ) ^ (-4 : ℤ) = 15 / 16 := by norm_num

/-- `15 / 2048` is an exact FP16 (`p = 11`) binary float. -/
theorem isBinaryFloat_fp16_fifteen_div_2048 : FloatingPoint.IsBinaryFloat 11 (15 / 2048) := by
  rw [FloatingPoint.isBinaryFloat_iff]
  refine Or.inr ⟨-8, 1920, ?_, ?_, ?_⟩ <;> norm_num

/-- `2033 / 2048` is an exact FP16 (`p = 11`) binary float. -/
theorem isBinaryFloat_fp16_2033_div_2048 : FloatingPoint.IsBinaryFloat 11 (2033 / 2048) := by
  rw [FloatingPoint.isBinaryFloat_iff]
  refine Or.inr ⟨-1, 2033, ?_, ?_, ?_⟩ <;> norm_num

/-- Exact FP16 rounded off-diagonal parameter `roundedParamB 11 128 (15 / 16) = 15 / 2048`. -/
theorem roundedParamB_fp16_128_fifteen_sixteenths :
    roundedParamB 11 128 (15 / 16) = 15 / 2048 := by
  rw [roundedParamB_def, show (15 / 16 : ℝ) / (128 : ℕ) = 15 / 2048 by norm_num]
  exact FloatingPoint.rnBinade_eq_self_of_isBinaryFloat (by decide)
    isBinaryFloat_fp16_fifteen_div_2048

/-- Exact FP16 rounded effective diagonal parameter `roundedParamA 11 128 (15 / 16) = 1`. -/
theorem roundedParamA_fp16_128_fifteen_sixteenths :
    roundedParamA 11 128 (15 / 16) = 1 := by
  rw [roundedParamA_def, show 1 - (15 / 16 : ℝ) / (128 : ℕ) = 2033 / 2048 by norm_num,
    FloatingPoint.rnBinade_eq_self_of_isBinaryFloat (by decide) isBinaryFloat_fp16_2033_div_2048,
    roundedParamB_fp16_128_fifteen_sixteenths]
  norm_num

/-- Exact FP16 practical invariance `practicalInvariance 11 128 (15 / 16) = 15`. -/
theorem practicalInvariance_fp16_128_fifteen_sixteenths :
    practicalInvariance 11 128 (15 / 16) = 15 := by
  rw [practicalInvariance_def, roundedParamA_fp16_128_fifteen_sixteenths,
    roundedParamB_fp16_128_fifteen_sixteenths]
  norm_num

/-- Exact ideal invariance `idealInvariance (15 / 16) = 15`. -/
theorem idealInvariance_fifteen_sixteenths : idealInvariance (15 / 16) = 15 := by
  rw [idealInvariance_def]; norm_num

/-- Exact FP16 fixed-point verification: `jacobiStep 11 128 (15 / 16) = 15 / 16`. -/
theorem jacobiStep_fp16_128_fifteen_sixteenths :
    jacobiStep 11 128 (15 / 16) = 15 / 16 := by
  rw [jacobiStep_def, practicalInvariance_fp16_128_fifteen_sixteenths]
  norm_num

/-- Exact FP16 fixed-point verification written directly at `β = 1 - 2 ^ (-4)`. -/
theorem jacobiStep_fp16_128_one_sub_two_pow_neg_four :
    jacobiStep 11 128 (1 - (2 : ℝ) ^ (-4 : ℤ)) = 1 - (2 : ℝ) ^ (-4 : ℤ) := by
  rw [one_sub_two_pow_neg_four, jacobiStep_fp16_128_fifteen_sixteenths]

/-! ### Frobenius Norm and Relative RMSE -/

/-- Entrywise Frobenius (`ℓ₂`) norm `√(∑ᵢ ∑ⱼ A_{i,j}²)` of a real matrix. -/
noncomputable def frobeniusNorm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ℝ :=
  Real.sqrt (∑ i : m, ∑ j : n, (A i j) ^ 2)

/-- Definitional unfolding of `frobeniusNorm`. -/
theorem frobeniusNorm_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobeniusNorm A = Real.sqrt (∑ i : m, ∑ j : n, (A i j) ^ 2) := by rfl

/-- Nonnegativity of `frobeniusNorm`. -/
theorem frobeniusNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ frobeniusNorm A := Real.sqrt_nonneg _

/-- `frobeniusNorm` of the zero matrix is `0`. -/
@[simp] theorem frobeniusNorm_zero {m n : Type*} [Fintype m] [Fintype n] :
    frobeniusNorm (0 : Matrix m n ℝ) = 0 := by simp [frobeniusNorm_def]

private lemma sum_sq_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ ∑ i : m, ∑ j : n, (A i j) ^ 2 :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Definiteness of `frobeniusNorm`: `frobeniusNorm A = 0 ↔ A = 0`. -/
theorem frobeniusNorm_eq_zero_iff {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobeniusNorm A = 0 ↔ A = 0 := by
  rw [frobeniusNorm_def, Real.sqrt_eq_zero (sum_sq_nonneg A),
    Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (f := fun i : m ↦ ∑ j : n, (A i j) ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp only [Finset.mem_univ, forall_true_left,
    Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (f := fun j : n ↦ (A _ j) ^ 2)
      (fun _ _ ↦ sq_nonneg _), sq_eq_zero_iff]
  exact ⟨fun h ↦ Matrix.ext h, fun h i j ↦ by simp [h]⟩

private lemma frobenius_cauchy_schwarz {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) :
    ∑ i : m, ∑ j : n, A i j * B i j ≤ frobeniusNorm A * frobeniusNorm B := by
  by_cases hA : frobeniusNorm A = 0
  · rw [(frobeniusNorm_eq_zero_iff A).mp hA]; simp
  by_cases hB : frobeniusNorm B = 0
  · rw [(frobeniusNorm_eq_zero_iff B).mp hB]; simp
  set u := frobeniusNorm A
  set v := frobeniusNorm B
  have hu : 0 < u := lt_of_le_of_ne (frobeniusNorm_nonneg A) (Ne.symm hA)
  have hv : 0 < v := lt_of_le_of_ne (frobeniusNorm_nonneg B) (Ne.symm hB)
  have hu2 : u ^ 2 = ∑ i : m, ∑ j : n, (A i j) ^ 2 := Real.sq_sqrt (sum_sq_nonneg A)
  have hv2 : v ^ 2 = ∑ i : m, ∑ j : n, (B i j) ^ 2 := Real.sq_sqrt (sum_sq_nonneg B)
  have hpoint : ∀ i : m, ∀ j : n,
      2 * u * v * (A i j * B i j) ≤ v ^ 2 * (A i j) ^ 2 + u ^ 2 * (B i j) ^ 2 := by
    intro i j
    have hsq : 0 ≤ (v * A i j - u * B i j) ^ 2 := sq_nonneg _
    nlinarith
  have hsum : 2 * u * v * (∑ i : m, ∑ j : n, A i j * B i j) ≤ 2 * u ^ 2 * v ^ 2 := by
    calc 2 * u * v * (∑ i : m, ∑ j : n, A i j * B i j)
        = ∑ i : m, ∑ j : n, 2 * u * v * (A i j * B i j) := by
          simp_rw [Finset.mul_sum]
      _ ≤ ∑ i : m, ∑ j : n, (v ^ 2 * (A i j) ^ 2 + u ^ 2 * (B i j) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpoint i j
      _ = v ^ 2 * (∑ i : m, ∑ j : n, (A i j) ^ 2) +
            u ^ 2 * (∑ i : m, ∑ j : n, (B i j) ^ 2) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = 2 * u ^ 2 * v ^ 2 := by rw [← hu2, ← hv2]; ring
  nlinarith [mul_pos hu hv]

/-- Subadditivity (triangle inequality) of `frobeniusNorm`. -/
theorem frobeniusNorm_add_le {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frobeniusNorm (A + B) ≤ frobeniusNorm A + frobeniusNorm B := by
  rw [frobeniusNorm_def, Real.sqrt_le_iff]
  refine ⟨add_nonneg (frobeniusNorm_nonneg A) (frobeniusNorm_nonneg B), ?_⟩
  have hexp : (∑ i : m, ∑ j : n, ((A + B) i j) ^ 2) =
      (∑ i : m, ∑ j : n, (A i j) ^ 2) + 2 * (∑ i : m, ∑ j : n, A i j * B i j) +
        (∑ i : m, ∑ j : n, (B i j) ^ 2) := by
    have hterm : ∀ i : m, ∀ j : n,
        ((A + B) i j) ^ 2 = (A i j) ^ 2 + 2 * (A i j * B i j) + (B i j) ^ 2 := by
      intro i j; dsimp; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexp, ← Real.sq_sqrt (sum_sq_nonneg A), ← Real.sq_sqrt (sum_sq_nonneg B),
    ← frobeniusNorm_def A, ← frobeniusNorm_def B]
  nlinarith [frobenius_cauchy_schwarz A B]

/-- Relative root-mean-square error `‖O_comp - O_gold‖_F / ‖O_gold‖_F` comparing a computed
attention output matrix `O_comp` against a reference matrix `O_gold`. -/
noncomputable def relativeRMSE {m n : Type*} [Fintype m] [Fintype n]
    (O_comp O_gold : Matrix m n ℝ) : ℝ :=
  frobeniusNorm (O_comp - O_gold) / frobeniusNorm O_gold

/-- Definitional unfolding of `relativeRMSE`. -/
theorem relativeRMSE_def {m n : Type*} [Fintype m] [Fintype n]
    (O_comp O_gold : Matrix m n ℝ) :
    relativeRMSE O_comp O_gold = frobeniusNorm (O_comp - O_gold) / frobeniusNorm O_gold := by rfl

/-- Nonnegativity of `relativeRMSE`. -/
theorem relativeRMSE_nonneg {m n : Type*} [Fintype m] [Fintype n]
    (O_comp O_gold : Matrix m n ℝ) :
    0 ≤ relativeRMSE O_comp O_gold :=
  div_nonneg (frobeniusNorm_nonneg _) (frobeniusNorm_nonneg _)

/-- Self-error vanishes: `relativeRMSE O_gold O_gold = 0`. -/
@[simp] theorem relativeRMSE_self {m n : Type*} [Fintype m] [Fintype n]
    (O_gold : Matrix m n ℝ) :
    relativeRMSE O_gold O_gold = 0 := by
  simp [relativeRMSE_def]

/-- Definiteness of `relativeRMSE` for a nonzero reference matrix `O_gold`:
`relativeRMSE O_comp O_gold = 0 ↔ O_comp = O_gold`. -/
theorem relativeRMSE_eq_zero_iff {m n : Type*} [Fintype m] [Fintype n]
    {O_comp O_gold : Matrix m n ℝ} (hgold : O_gold ≠ 0) :
    relativeRMSE O_comp O_gold = 0 ↔ O_comp = O_gold := by
  rw [relativeRMSE_def, div_eq_zero_iff, frobeniusNorm_eq_zero_iff, frobeniusNorm_eq_zero_iff,
    sub_eq_zero]
  exact ⟨fun h ↦ h.resolve_right hgold, fun h ↦ Or.inl h⟩

/-- Fixed-reference triangle inequality for `relativeRMSE`: relative error against `O_gold` is
bounded by the normalized intermediate step plus the relative error of `O_2` against `O_gold`. -/
theorem relativeRMSE_triangle {m n : Type*} [Fintype m] [Fintype n]
    (O_1 O_2 O_gold : Matrix m n ℝ) :
    relativeRMSE O_1 O_gold ≤
      frobeniusNorm (O_1 - O_2) / frobeniusNorm O_gold + relativeRMSE O_2 O_gold := by
  rw [relativeRMSE_def, relativeRMSE_def, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (frobeniusNorm_nonneg O_gold)
  have hsub : O_1 - O_gold = (O_1 - O_2) + (O_2 - O_gold) := by abel
  rw [hsub]
  exact frobeniusNorm_add_le (O_1 - O_2) (O_2 - O_gold)

/-- Chained relative error bound across an intermediate nonzero reference `O_2`. -/
theorem relativeRMSE_triangle_mul {m n : Type*} [Fintype m] [Fintype n]
    {O_1 O_2 O_gold : Matrix m n ℝ} (hO2 : O_2 ≠ 0) :
    relativeRMSE O_1 O_gold ≤
      relativeRMSE O_1 O_2 * (1 + relativeRMSE O_2 O_gold) + relativeRMSE O_2 O_gold := by
  by_cases hgold : O_gold = 0
  · subst hgold
    simp only [relativeRMSE_def, frobeniusNorm_zero, div_zero, add_zero, mul_one]
    exact relativeRMSE_nonneg O_1 O_2
  have hng : frobeniusNorm O_gold ≠ 0 := mt (frobeniusNorm_eq_zero_iff O_gold).mp hgold
  have hn2 : frobeniusNorm O_2 ≠ 0 := mt (frobeniusNorm_eq_zero_iff O_2).mp hO2
  have hnorm2 : frobeniusNorm O_2 ≤ (1 + relativeRMSE O_2 O_gold) * frobeniusNorm O_gold := by
    rw [relativeRMSE_def, one_add_div hng, div_mul_cancel₀ _ hng, add_comm]
    have hdecomp : O_2 = (O_2 - O_gold) + O_gold := by abel
    calc frobeniusNorm O_2 = frobeniusNorm ((O_2 - O_gold) + O_gold) := by rw [← hdecomp]
      _ ≤ frobeniusNorm (O_2 - O_gold) + frobeniusNorm O_gold := frobeniusNorm_add_le _ _
  have hstep : frobeniusNorm (O_1 - O_2) / frobeniusNorm O_gold ≤
      relativeRMSE O_1 O_2 * (1 + relativeRMSE O_2 O_gold) := by
    calc frobeniusNorm (O_1 - O_2) / frobeniusNorm O_gold
        = relativeRMSE O_1 O_2 * frobeniusNorm O_2 / frobeniusNorm O_gold := by
          rw [relativeRMSE_def, div_mul_cancel₀ _ hn2]
      _ ≤ relativeRMSE O_1 O_2 * ((1 + relativeRMSE O_2 O_gold) * frobeniusNorm O_gold) /
            frobeniusNorm O_gold := by
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hnorm2 (relativeRMSE_nonneg O_1 O_2))
            (frobeniusNorm_nonneg O_gold)
      _ = relativeRMSE O_1 O_2 * (1 + relativeRMSE O_2 O_gold) := by
          field_simp [hng]
  linarith [relativeRMSE_triangle O_1 O_2 O_gold]

end Papers.arxiv_2503_01873

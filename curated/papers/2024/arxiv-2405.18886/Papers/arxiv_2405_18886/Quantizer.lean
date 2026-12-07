module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajarshi Saha, Naomi Sagan, Varun
   Srivastava, Andrea J. Goldsmith, Mert Pilanci, "Compressing Large Language Models using Low
   Rank and Low Precision Decomposition", arXiv:2405.18886 (v1),
   https://arxiv.org/abs/2405.18886. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SymmVec
public import PaperLib.LinearAlgebra.Matrix.MatrixSpectral
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Uniformly Dithered Scalar and Matrix Quantizers and Per-Parameter Bit Budgets

Formalizes discrete uniform codebooks, saturation predicates, entrywise and spectral norm bridges,
uniformly dithered scalar and matrix quantizers, unbiasedness and variance bounds, product-measure
independence, quadratic Frobenius expectation identities, and per-parameter bit-budget formulas
for `arXiv:2405.18886v1`.

## Main declarations

* `Papers.arxiv_2405_18886.quantizerResolution`, `Papers.arxiv_2405_18886.quantizerGridPoint`,
  `Papers.arxiv_2405_18886.quantizerCodebook`,
  `Papers.arxiv_2405_18886.card_quantizerCodebook_le`,
  `Papers.arxiv_2405_18886.logb_two_card_quantizerCodebook_le`.
* `Papers.arxiv_2405_18886.IsMatrixInCodebook`, `Papers.arxiv_2405_18886.IsScalarUnsaturated`,
  `Papers.arxiv_2405_18886.IsScalarSaturated`, `Papers.arxiv_2405_18886.IsMatrixUnsaturated`,
  `Papers.arxiv_2405_18886.isMatrixUnsaturated_iff_norm_le`,
  `Papers.arxiv_2405_18886.abs_entry_le_l2_opNorm`.
* `Papers.arxiv_2405_18886.ditheredScalarQuantize`,
  `Papers.arxiv_2405_18886.ditheredScalarError`,
  `Papers.arxiv_2405_18886.integral_ditheredScalarQuantize_eq`,
  `Papers.arxiv_2405_18886.integral_ditheredScalarError_eq_zero`,
  `Papers.arxiv_2405_18886.variance_ditheredScalarError_le`.
* `Papers.arxiv_2405_18886.uniformMatrixMeasure`,
  `Papers.arxiv_2405_18886.ditheredMatrixQuantize`,
  `Papers.arxiv_2405_18886.ditheredMatrixError`,
  `Papers.arxiv_2405_18886.iIndepFun_ditheredMatrixError`,
  `Papers.arxiv_2405_18886.integral_frobeniusNorm_ditheredMatrixQuantize_mul_sub_sq`,
  `Papers.arxiv_2405_18886.integral_frobeniusNorm_mul_ditheredMatrixQuantize_sub_mul_sq`,
  `Papers.arxiv_2405_18886.integral_frobeniusNorm_ditheredMatrixError_sq_le`,
  `Papers.arxiv_2405_18886.integral_frobeniusNorm_mul_ditheredMatrixError_sq_le`,
  `Papers.arxiv_2405_18886.integral_frobeniusNorm_ditheredMatrixError_mul_sq_le`.
* `Papers.arxiv_2405_18886.avgBitsPerParam`, `Papers.arxiv_2405_18886.avgBitsPerParamFineTuned`.

## Source correspondence

* `main.tex` (`arXiv:2405.18886v1`):
  `\label{eq:caldera_minimization_problem}` (lines 358--372),
  `\label{eq:approx-error-data-aware-lplr-2}` and `\label{eq:approx-error-data-aware-lplr-8}`
  (lines 1550--1623), `\label{subapp:computation_of_per_parameter_bit_budget}` (lines 2003--2019),
  and `\label{lem:uniformly-dithered-scalar-quantizer-mean-variance}` (lines 2210--2280).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2405_18886

open MeasureTheory PaperLib ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal

/-! ### 1. Codebooks, resolution, saturation, and norm bridges -/

/-- Step resolution `Δ = 2 R / (2^B - 1)` of a uniform `B`-bit scalar quantizer on `[-R, R]`. -/
def quantizerResolution (R : ℝ) (B : ℕ) : ℝ := 2 * R / ((2 : ℝ) ^ B - 1)

theorem quantizerResolution_def (R : ℝ) (B : ℕ) :
    quantizerResolution R B = 2 * R / ((2 : ℝ) ^ B - 1) := by rfl

@[simp, grind =]
theorem quantizerResolution_zero_left (B : ℕ) : quantizerResolution 0 B = 0 := by
  simp [quantizerResolution]

private lemma one_le_two_pow_sub_one {B : ℕ} (hB : 1 ≤ B) : (1 : ℝ) ≤ (2 : ℝ) ^ B - 1 := by
  linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hB]

/-- Nonnegativity of `quantizerResolution R B` for `0 ≤ R` and `1 ≤ B`. -/
theorem quantizerResolution_nonneg {R : ℝ} {B : ℕ} (hR : 0 ≤ R) (hB : 1 ≤ B) :
    0 ≤ quantizerResolution R B :=
  div_nonneg (by positivity) (by linarith [one_le_two_pow_sub_one hB])

/-- Strict positivity of `quantizerResolution R B` for `0 < R` and `1 ≤ B`. -/
theorem quantizerResolution_pos {R : ℝ} {B : ℕ} (hR : 0 < R) (hB : 1 ≤ B) :
    0 < quantizerResolution R B :=
  div_pos (by positivity) (by linarith [one_le_two_pow_sub_one hB])

/-- Algebraic identity `Δ² / 4 = R² / (2^B - 1)²` relating resolution and dynamic range. -/
theorem quantizerResolution_sq_div_four (R : ℝ) (B : ℕ) :
    quantizerResolution R B ^ 2 / 4 = R ^ 2 / ((2 : ℝ) ^ B - 1) ^ 2 := by
  rw [quantizerResolution_def, div_pow]; ring

/-- The `j`-th uniform quantization grid point `q_j = -R + j * Δ` for `j : Fin (2 ^ B)`. -/
def quantizerGridPoint (R : ℝ) (B : ℕ) (j : Fin (2 ^ B)) : ℝ :=
  -R + (j : ℝ) * quantizerResolution R B

theorem quantizerGridPoint_def (R : ℝ) (B : ℕ) (j : Fin (2 ^ B)) :
    quantizerGridPoint R B j = -R + (j : ℝ) * quantizerResolution R B := by rfl

@[simp, grind =]
theorem quantizerGridPoint_zero (R : ℝ) (B : ℕ) : quantizerGridPoint R B 0 = -R := by
  simp [quantizerGridPoint]

/-- For `1 ≤ B`, the top grid point `j = 2^B - 1` equals `R`. -/
theorem quantizerGridPoint_last (R : ℝ) {B : ℕ} (hB : 1 ≤ B) :
    quantizerGridPoint R B ⟨2 ^ B - 1, Nat.sub_lt (by positivity) zero_lt_one⟩ = R := by
  have hne : (2 : ℝ) ^ B - 1 ≠ 0 := by linarith [one_le_two_pow_sub_one hB]
  have h1 : 1 ≤ 2 ^ B := Nat.one_le_pow B 2 (by decide)
  rw [quantizerGridPoint_def, quantizerResolution_def]
  simp only [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  field_simp; ring

/-- Consecutive uniform grid points are separated by `quantizerResolution R B`. -/
theorem quantizerGridPoint_succ (R : ℝ) (B : ℕ) (k : ℕ) (hk : k + 1 < 2 ^ B) :
    quantizerGridPoint R B ⟨k + 1, hk⟩ =
      quantizerGridPoint R B ⟨k, Nat.lt_of_succ_lt hk⟩ + quantizerResolution R B := by
  simp only [quantizerGridPoint_def, Nat.cast_add, Nat.cast_one]; ring

/-- Every uniform grid point lies in `[-R, R]` when `0 ≤ R` and `1 ≤ B`. -/
theorem abs_quantizerGridPoint_le {R : ℝ} {B : ℕ} (hR : 0 ≤ R) (hB : 1 ≤ B)
    (j : Fin (2 ^ B)) : |quantizerGridPoint R B j| ≤ R := by
  have hΔ : 0 ≤ quantizerResolution R B := quantizerResolution_nonneg hR hB
  have hj_le : (j : ℝ) ≤ (2 : ℝ) ^ B - 1 := by
    have hcast : ((j : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ B := by exact_mod_cast j.isLt
    linarith
  have h1 : 1 ≤ 2 ^ B := Nat.one_le_pow B 2 (by decide)
  have htop : -R + ((2 : ℝ) ^ B - 1) * quantizerResolution R B = R := by
    simpa [quantizerGridPoint_def, Nat.cast_sub h1] using quantizerGridPoint_last R hB
  rw [abs_le, quantizerGridPoint_def]
  exact ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) j],
    by linarith [mul_le_mul_of_nonneg_right hj_le hΔ]⟩

/-- Finite codebook `ℚ_{R, B} ⊂ ℝ` consisting of the `2^B` uniform quantization grid points. -/
def quantizerCodebook (R : ℝ) (B : ℕ) : Finset ℝ := Finset.univ.image (quantizerGridPoint R B)

theorem quantizerCodebook_def (R : ℝ) (B : ℕ) :
    quantizerCodebook R B = Finset.univ.image (quantizerGridPoint R B) := by rfl

/-- Every uniform quantization grid point belongs to `quantizerCodebook R B`. -/
theorem quantizerGridPoint_mem_codebook (R : ℝ) (B : ℕ) (j : Fin (2 ^ B)) :
    quantizerGridPoint R B j ∈ quantizerCodebook R B :=
  Finset.mem_image_of_mem _ (Finset.mem_univ j)

/-- The cardinality of `quantizerCodebook R B` is at most `2 ^ B`. -/
theorem card_quantizerCodebook_le (R : ℝ) (B : ℕ) : (quantizerCodebook R B).card ≤ 2 ^ B :=
  Finset.card_image_le.trans (by simp)

/-- Base-`2` logarithm cardinality bound `log₂ |ℚ_{R, B}| ≤ B` for a `B`-bit codebook. -/
theorem logb_two_card_quantizerCodebook_le (R : ℝ) (B : ℕ) :
    Real.logb 2 ((quantizerCodebook R B).card : ℝ) ≤ B := by
  have hpos : 0 < (quantizerCodebook R B).card :=
    Finset.card_pos.mpr ⟨_, quantizerGridPoint_mem_codebook R B 0⟩
  rw [Real.logb_le_iff_le_rpow (by norm_num) (Nat.cast_pos.mpr hpos), Real.rpow_natCast]
  exact_mod_cast card_quantizerCodebook_le R B

/-- Entrywise codebook membership `∀ i j, M i j ∈ Qset`, modeling `M ∈ ℚ^{m × n}`. -/
def IsMatrixInCodebook {m n : Type*} (Qset : Finset ℝ) (M : Matrix m n ℝ) : Prop :=
  ∀ i j, M i j ∈ Qset

theorem isMatrixInCodebook_def {m n : Type*} (Qset : Finset ℝ) (M : Matrix m n ℝ) :
    IsMatrixInCodebook Qset M ↔ ∀ i j, M i j ∈ Qset := Iff.rfl

@[simp, grind =]
theorem isMatrixInCodebook_iff {m n : Type*} {Qset : Finset ℝ} {M : Matrix m n ℝ} :
    IsMatrixInCodebook Qset M ↔ ∀ i j, M i j ∈ Qset := Iff.rfl

/-- The zero matrix lies in `Qset^{m × n}` whenever `0 ∈ Qset`. -/
theorem isMatrixInCodebook_zero {m n : Type*} {Qset : Finset ℝ} (h0 : (0 : ℝ) ∈ Qset) :
    IsMatrixInCodebook Qset (0 : Matrix m n ℝ) := fun _ _ ↦ h0

/-- Scalar unsaturation predicate `|x| ≤ R` for dynamic range `R`. -/
def IsScalarUnsaturated (R x : ℝ) : Prop := |x| ≤ R

theorem isScalarUnsaturated_def (R x : ℝ) : IsScalarUnsaturated R x ↔ |x| ≤ R := Iff.rfl

@[simp, grind =]
theorem isScalarUnsaturated_iff {R x : ℝ} : IsScalarUnsaturated R x ↔ |x| ≤ R := Iff.rfl

/-- Scalar saturation predicate `R < |x|` for dynamic range `R`. -/
def IsScalarSaturated (R x : ℝ) : Prop := R < |x|

theorem isScalarSaturated_def (R x : ℝ) : IsScalarSaturated R x ↔ R < |x| := Iff.rfl

@[simp, grind =]
theorem isScalarSaturated_iff {R x : ℝ} : IsScalarSaturated R x ↔ R < |x| := Iff.rfl

/-- Saturation is the exact negation of unsaturation. -/
theorem isScalarSaturated_iff_not_isScalarUnsaturated (R x : ℝ) :
    IsScalarSaturated R x ↔ ¬ IsScalarUnsaturated R x := not_le.symm

/-- Entrywise matrix unsaturation predicate `∀ i j, |A i j| ≤ R`. -/
def IsMatrixUnsaturated (R : ℝ) {m n : Type*} (A : Matrix m n ℝ) : Prop := ∀ i j, |A i j| ≤ R

theorem isMatrixUnsaturated_def (R : ℝ) {m n : Type*} (A : Matrix m n ℝ) :
    IsMatrixUnsaturated R A ↔ ∀ i j, |A i j| ≤ R := Iff.rfl

@[simp, grind =]
theorem isMatrixUnsaturated_iff {R : ℝ} {m n : Type*} {A : Matrix m n ℝ} :
    IsMatrixUnsaturated R A ↔ ∀ i j, |A i j| ≤ R := Iff.rfl

/-- Equivalence between `IsMatrixUnsaturated R A` and `A.entryMaxNorm ≤ R` for `0 ≤ R`. -/
theorem isMatrixUnsaturated_iff_entryMaxNorm_le {m n : Type*} [Finite m] [Finite n]
    {R : ℝ} (hR : 0 ≤ R) (A : Matrix m n ℝ) :
    IsMatrixUnsaturated R A ↔ A.entryMaxNorm ≤ R := by
  rw [A.entryMaxNorm_le_iff, isMatrixUnsaturated_iff, and_iff_right hR]

section ElementwiseNormBridge

open scoped Matrix.Norms.Elementwise

/-- `Matrix.entryMaxNorm` agrees with the scoped `Matrix.Norms.Elementwise` norm. -/
theorem entryMaxNorm_eq_elementwise_norm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : A.entryMaxNorm = ‖A‖ :=
  le_antisymm
    ((A.entryMaxNorm_le_iff).mpr ⟨norm_nonneg A, fun i j ↦ by
      simpa only [Real.norm_eq_abs] using A.norm_apply_le_norm (i := i) (j := j)⟩)
    ((Matrix.norm_le_iff A.entryMaxNorm_nonneg).mpr fun i j ↦ by
      simpa only [Real.norm_eq_abs] using A.abs_entry_le_entryMaxNorm i j)

/-- Equivalence between `IsMatrixUnsaturated R A` and `‖A‖ ≤ R` in `Matrix.Norms.Elementwise`
for `0 ≤ R`. -/
theorem isMatrixUnsaturated_iff_norm_le {m n : Type*} [Fintype m] [Fintype n]
    {R : ℝ} (hR : 0 ≤ R) (A : Matrix m n ℝ) :
    IsMatrixUnsaturated R A ↔ ‖A‖ ≤ R := by
  simp_rw [Matrix.norm_le_iff hR, Real.norm_eq_abs, isMatrixUnsaturated_iff]

end ElementwiseNormBridge

section L2OpNormBridge

open scoped Matrix.Norms.L2Operator

/-- Every entry of a real matrix is bounded in absolute value by its `ℓ²` operator norm `‖A‖`. -/
theorem abs_entry_le_l2_opNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (i : m) (j : n) : |A i j| ≤ ‖A‖ := by
  simpa only [Real.norm_eq_abs] using A.norm_apply_le_l2_opNorm i j

/-- `Matrix.entryMaxNorm A` is bounded by the Euclidean `ℓ²` operator norm `‖A‖`. -/
theorem entryMaxNorm_le_l2_opNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : A.entryMaxNorm ≤ ‖A‖ :=
  (A.entryMaxNorm_le_iff).mpr ⟨norm_nonneg A, abs_entry_le_l2_opNorm A⟩

/-- Choosing dynamic range `R = ‖A‖` (`ℓ²` operator norm) guarantees `A` is unsaturated. -/
theorem isMatrixUnsaturated_l2_opNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : IsMatrixUnsaturated ‖A‖ A := abs_entry_le_l2_opNorm A

end L2OpNormBridge

/-! ### 2. Uniformly dithered scalar quantizer, unbiasedness, and variance -/

private lemma uniformMeasure_zero_one_lt {r : ℝ} (hr1 : r ≤ 1) :
    (TauCeti.Probability.uniformMeasure 0 1) {u : ℝ | u < r} = ENNReal.ofReal r := by
  change (TauCeti.Probability.uniformMeasure 0 1) (Set.Iio r) = ENNReal.ofReal r
  simpa using TauCeti.Probability.uniformMeasure_Iio (a := 0) (b := 1) zero_lt_one hr1

private lemma uniformMeasure_zero_one_real_lt {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (TauCeti.Probability.uniformMeasure 0 1).real {u : ℝ | u < r} = r := by
  rw [measureReal_def, uniformMeasure_zero_one_lt hr1, ENNReal.toReal_ofReal hr0]

private lemma uniformMeasure_zero_one_real_not_lt {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (TauCeti.Probability.uniformMeasure 0 1).real {u : ℝ | ¬ u < r} = 1 - r := by
  have hcompl : {u : ℝ | ¬ u < r} = (Set.Iio r)ᶜ := rfl
  rw [measureReal_def, hcompl, prob_compl_eq_one_sub measurableSet_Iio,
    show (TauCeti.Probability.uniformMeasure 0 1) (Set.Iio r) = ENNReal.ofReal r from
      uniformMeasure_zero_one_lt hr1,
    ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_one.mpr hr1) ENNReal.one_ne_top,
    ENNReal.toReal_one, ENNReal.toReal_ofReal hr0]

private lemma integral_ite_lt_uniformMeasure_zero_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (a b : ℝ) :
    ∫ u, (if u < r then a else b) ∂(TauCeti.Probability.uniformMeasure 0 1) =
      r * a + (1 - r) * b := by
  have hfun : (fun u : ℝ ↦ if u < r then a else b) =
      fun u : ℝ ↦ b + (Set.Iio r).indicator (fun _ ↦ a - b) u := by
    ext u; by_cases hu : u < r <;> simp [Set.mem_Iio, hu]
  rw [hfun, integral_add (integrable_const b) ((integrable_const _).indicator measurableSet_Iio),
    integral_const, probReal_univ, one_smul, integral_indicator_const _ measurableSet_Iio,
    show (TauCeti.Probability.uniformMeasure 0 1).real (Set.Iio r) = r from
      uniformMeasure_zero_one_real_lt hr0 hr1,
    smul_eq_mul]
  ring

/-- Constructive uniformly dithered `B`-bit scalar quantizer with dynamic range `R` and
dither `u`. -/
def ditheredScalarQuantize (R : ℝ) (B : ℕ) (x u : ℝ) : ℝ :=
  if R ≤ 0 ∨ B = 0 then 0
  else if x ≤ -R then -R
  else if R ≤ x then R
  else
    let Δ := quantizerResolution R B
    let k : ℕ := Int.toNat ⌊(x + R) / Δ⌋
    let qk := -R + (k : ℝ) * Δ
    if u < (x - qk) / Δ then qk + Δ else qk

theorem ditheredScalarQuantize_def (R : ℝ) (B : ℕ) (x u : ℝ) :
    ditheredScalarQuantize R B x u =
      if R ≤ 0 ∨ B = 0 then 0
      else if x ≤ -R then -R
      else if R ≤ x then R
      else
        let Δ := quantizerResolution R B
        let k : ℕ := Int.toNat ⌊(x + R) / Δ⌋
        let qk := -R + (k : ℝ) * Δ
        if u < (x - qk) / Δ then qk + Δ else qk := by rfl

private lemma ditheredScalarQuantize_of_le_neg {R x : ℝ} {B : ℕ} (hR : 0 < R) (hB : 1 ≤ B)
    (hx : x ≤ -R) (u : ℝ) : ditheredScalarQuantize R B x u = -R := by
  have hRB : ¬ (R ≤ 0 ∨ B = 0) := by push Not; exact ⟨hR, by omega⟩
  rw [ditheredScalarQuantize_def, ite_eq_right hRB, ite_eq_left hx]

private lemma ditheredScalarQuantize_of_ge {R x : ℝ} {B : ℕ} (hR : 0 < R) (hB : 1 ≤ B)
    (hx : R ≤ x) (u : ℝ) : ditheredScalarQuantize R B x u = R := by
  have hRB : ¬ (R ≤ 0 ∨ B = 0) := by push Not; exact ⟨hR, by omega⟩
  have hx1 : ¬ x ≤ -R := by linarith
  rw [ditheredScalarQuantize_def, ite_eq_right hRB, ite_eq_right hx1, ite_eq_left hx]

private lemma ditheredScalarQuantize_of_mem_Ioo {R x : ℝ} {B : ℕ} (hR : 0 < R) (hB : 1 ≤ B)
    (hx1 : -R < x) (hx2 : x < R) (u : ℝ) :
    ditheredScalarQuantize R B x u =
      if u < (x - (-R + (Int.toNat ⌊(x + R) / quantizerResolution R B⌋ : ℝ) *
          quantizerResolution R B)) / quantizerResolution R B then
        -R + (Int.toNat ⌊(x + R) / quantizerResolution R B⌋ : ℝ) * quantizerResolution R B +
          quantizerResolution R B
      else
        -R + (Int.toNat ⌊(x + R) / quantizerResolution R B⌋ : ℝ) * quantizerResolution R B := by
  have hRB : ¬ (R ≤ 0 ∨ B = 0) := by push Not; exact ⟨hR, by omega⟩
  rw [ditheredScalarQuantize_def, ite_eq_right hRB, ite_eq_right (not_le.mpr hx1),
    ite_eq_right (not_le.mpr hx2)]

private lemma interior_bin_bounds {R x : ℝ} {B : ℕ} (hR : 0 < R) (hB : 1 ≤ B)
    (hx_lo : -R < x) (hx_hi : x < R) :
    let Δ := quantizerResolution R B
    let k : ℕ := Int.toNat ⌊(x + R) / Δ⌋
    let qk := -R + (k : ℝ) * Δ
    let r := (x - qk) / Δ
    k + 1 < 2 ^ B ∧ qk ≤ x ∧ x < qk + Δ ∧ 0 ≤ r ∧ r < 1 := by
  intro Δ k qk r
  have hΔ : 0 < Δ := quantizerResolution_pos hR hB
  have h1 : 1 ≤ 2 ^ B := Nat.one_le_pow B 2 (by decide)
  have hs_pos : 0 < (x + R) / Δ := div_pos (by linarith) hΔ
  have hs_lt : (x + R) / Δ < ((2 ^ B - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, div_lt_iff₀ hΔ]
    have hne : (2 : ℝ) ^ B - 1 ≠ 0 := by linarith [one_le_two_pow_sub_one hB]
    have h2R : ((2 : ℝ) ^ B - 1) * Δ = 2 * R := by
      dsimp [Δ]; rw [quantizerResolution_def]; field_simp
    linarith
  have hk_cast : (k : ℝ) = (⌊(x + R) / Δ⌋ : ℝ) := by
    dsimp [k]; exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr hs_pos.le)
  have hk_lt_sub : k < 2 ^ B - 1 := by
    exact_mod_cast (hk_cast.trans_le (Int.floor_le _)).trans_lt hs_lt
  have hqk_le : qk ≤ x := by
    have hle : (k : ℝ) * Δ ≤ x + R := by rw [← le_div_iff₀ hΔ, hk_cast]; exact Int.floor_le _
    dsimp [qk]; linarith
  have hx_lt_qk : x < qk + Δ := by
    have hlt : x + R < ((k : ℝ) + 1) * Δ := by
      rw [← div_lt_iff₀ hΔ, hk_cast]; exact Int.lt_floor_add_one _
    dsimp [qk]; linarith
  exact ⟨by omega, hqk_le, hx_lt_qk, div_nonneg (by linarith) hΔ.le,
    (div_lt_one hΔ).mpr (by linarith)⟩

/-- Joint measurability of `(x, u) ↦ ditheredScalarQuantize R B x u` on `ℝ × ℝ`. -/
@[fun_prop]
theorem measurable_uncurry_ditheredScalarQuantize (R : ℝ) (B : ℕ) :
    Measurable fun p : ℝ × ℝ ↦ ditheredScalarQuantize R B p.1 p.2 := by
  by_cases hRB : R ≤ 0 ∨ B = 0
  · simp only [ditheredScalarQuantize_def, hRB, ↓reduceIte]; exact measurable_const
  · simp only [ditheredScalarQuantize_def, hRB, ↓reduceIte]
    let Δ := quantizerResolution R B
    have hm_k : Measurable fun x : ℝ ↦ ((Int.toNat ⌊(x + R) / Δ⌋ : ℕ) : ℝ) :=
      (measurable_of_countable fun z : ℤ ↦ ((Int.toNat z : ℕ) : ℝ)).comp
        (Int.measurable_floor.comp (by fun_prop))
    have hm_qk : Measurable fun x : ℝ ↦ -R + ((Int.toNat ⌊(x + R) / Δ⌋ : ℕ) : ℝ) * Δ :=
      measurable_const.add (hm_k.mul measurable_const)
    have hm_r : Measurable fun x : ℝ ↦ (x - (-R + ((Int.toNat ⌊(x + R) / Δ⌋ : ℕ) : ℝ) * Δ)) / Δ :=
      (measurable_id.sub hm_qk).div_const Δ
    refine Measurable.ite (measurableSet_le measurable_fst measurable_const) measurable_const
      (Measurable.ite (measurableSet_le measurable_const measurable_fst) measurable_const ?_)
    exact Measurable.ite (measurableSet_lt measurable_snd (hm_r.comp measurable_fst))
      ((hm_qk.comp measurable_fst).add measurable_const) (hm_qk.comp measurable_fst)

/-- Measurability of `u ↦ ditheredScalarQuantize R B x u` for fixed `x`. -/
@[fun_prop]
theorem measurable_ditheredScalarQuantize (R : ℝ) (B : ℕ) (x : ℝ) :
    Measurable (ditheredScalarQuantize R B x) :=
  (measurable_uncurry_ditheredScalarQuantize R B).comp (measurable_const.prodMk measurable_id)

/-- Every output of `ditheredScalarQuantize R B` lies in `quantizerCodebook R B`
for `0 ≤ R` and `1 ≤ B`. -/
theorem ditheredScalarQuantize_mem_codebook {R : ℝ} {B : ℕ} (hR : 0 ≤ R) (hB : 1 ≤ B)
    (x u : ℝ) : ditheredScalarQuantize R B x u ∈ quantizerCodebook R B := by
  rcases eq_or_lt_of_le hR with rfl | hRpos
  · simp only [ditheredScalarQuantize_def, le_refl, true_or, ↓reduceIte]
    simpa [quantizerGridPoint_zero] using quantizerGridPoint_mem_codebook 0 B 0
  · by_cases hx1 : x ≤ -R
    · rw [ditheredScalarQuantize_of_le_neg hRpos hB hx1]
      simpa [quantizerGridPoint_zero] using quantizerGridPoint_mem_codebook R B 0
    · by_cases hx2 : R ≤ x
      · rw [ditheredScalarQuantize_of_ge hRpos hB hx2]
        have hmem := quantizerGridPoint_mem_codebook R B
          ⟨2 ^ B - 1, Nat.sub_lt (by positivity) zero_lt_one⟩
        rwa [quantizerGridPoint_last R hB] at hmem
      · rw [ditheredScalarQuantize_of_mem_Ioo hRpos hB (not_le.mp hx1) (not_le.mp hx2)]
        obtain ⟨hk_lt, _, _, _, _⟩ := interior_bin_bounds hRpos hB (not_le.mp hx1) (not_le.mp hx2)
        split_ifs
        · have hmem := quantizerGridPoint_mem_codebook R B ⟨_, hk_lt⟩
          rwa [quantizerGridPoint_succ R B _ hk_lt, quantizerGridPoint_def] at hmem
        · simpa [quantizerGridPoint_def] using quantizerGridPoint_mem_codebook R B
            ⟨_, Nat.lt_of_succ_lt hk_lt⟩

/-- Global magnitude bound `|ditheredScalarQuantize R B x u| ≤ max R 0` for all inputs. -/
theorem abs_ditheredScalarQuantize_le_max (R : ℝ) (B : ℕ) (x u : ℝ) :
    |ditheredScalarQuantize R B x u| ≤ max R 0 := by
  by_cases hRB : R ≤ 0 ∨ B = 0
  · simp [ditheredScalarQuantize_def, hRB]
  · push Not at hRB
    have hB : 1 ≤ B := Nat.one_le_iff_ne_zero.mpr hRB.2
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (ditheredScalarQuantize_mem_codebook hRB.1.le hB x u)
    rw [← hj]
    exact (abs_quantizerGridPoint_le hRB.1.le hB j).trans (le_max_left R 0)

/-- Every unsaturated input `|x| ≤ R` has quantization error at most `quantizerResolution R B`. -/
theorem abs_ditheredScalarQuantize_sub_le {R x : ℝ} {B : ℕ} (hR : 0 ≤ R) (hB : 1 ≤ B)
    (hx : |x| ≤ R) (u : ℝ) :
    |ditheredScalarQuantize R B x u - x| ≤ quantizerResolution R B := by
  have hΔ : 0 ≤ quantizerResolution R B := quantizerResolution_nonneg hR hB
  rcases abs_le.mp hx with ⟨hx_lo, hx_hi⟩
  rcases eq_or_lt_of_le hR with rfl | hRpos
  · simp [show x = 0 by linarith, ditheredScalarQuantize_def]
  · by_cases h1 : x ≤ -R
    · rw [ditheredScalarQuantize_of_le_neg hRpos hB h1, show x = -R by linarith, sub_self, abs_zero]
      exact hΔ
    · by_cases h2 : R ≤ x
      · rw [ditheredScalarQuantize_of_ge hRpos hB h2, show x = R by linarith, sub_self, abs_zero]
        exact hΔ
      · rw [ditheredScalarQuantize_of_mem_Ioo hRpos hB (not_le.mp h1) (not_le.mp h2)]
        obtain ⟨_, hqk_le, hx_lt, _, _⟩ :=
          interior_bin_bounds hRpos hB (not_le.mp h1) (not_le.mp h2)
        split_ifs <;> (rw [abs_le]; constructor <;> linarith)

/-- Exact upper-grid-point Bernoulli probability `ℙ(Q_{R,B}(x) = q_k + Δ) = r` on `[-R, R)`. -/
theorem uniformMeasure_real_ditheredScalarQuantize_eq_add {R x : ℝ} {B : ℕ}
    (hR : 0 < R) (hB : 1 ≤ B) (hx : x ∈ Set.Ico (-R) R) :
    let Δ := quantizerResolution R B
    let k : ℕ := Int.toNat ⌊(x + R) / Δ⌋
    let qk := -R + (k : ℝ) * Δ
    let r := (x - qk) / Δ
    (TauCeti.Probability.uniformMeasure 0 1).real
      {u : ℝ | ditheredScalarQuantize R B x u = qk + Δ} = r := by
  intro Δ k qk r
  have hΔ : 0 < Δ := quantizerResolution_pos hR hB
  rcases eq_or_lt_of_le hx.1 with rfl | hlt
  · have hqk : qk = -R := by simp [qk, k]
    have hset : {u : ℝ | ditheredScalarQuantize R B (-R) u = qk + Δ} = ∅ := by
      ext u; simp [ditheredScalarQuantize_of_le_neg hR hB le_rfl, hqk, hΔ.ne']
    rw [hset]; simp [r, hqk]
  · obtain ⟨_, _, _, hr0, hr1⟩ := interior_bin_bounds hR hB hlt hx.2
    have hset : {u : ℝ | ditheredScalarQuantize R B x u = qk + Δ} = {u : ℝ | u < r} := by
      ext u; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq,
        ditheredScalarQuantize_of_mem_Ioo hR hB hlt hx.2]
      by_cases hu : u < r <;> simp [hu, qk, r, k, Δ, hΔ.ne']
    rw [hset, uniformMeasure_zero_one_real_lt hr0 hr1.le]

/-- Exact lower-grid-point Bernoulli probability `ℙ(Q_{R,B}(x) = q_k) = 1 - r` on `[-R, R)`. -/
theorem uniformMeasure_real_ditheredScalarQuantize_eq_base {R x : ℝ} {B : ℕ}
    (hR : 0 < R) (hB : 1 ≤ B) (hx : x ∈ Set.Ico (-R) R) :
    let Δ := quantizerResolution R B
    let k : ℕ := Int.toNat ⌊(x + R) / Δ⌋
    let qk := -R + (k : ℝ) * Δ
    let r := (x - qk) / Δ
    (TauCeti.Probability.uniformMeasure 0 1).real
      {u : ℝ | ditheredScalarQuantize R B x u = qk} = 1 - r := by
  intro Δ k qk r
  have hΔ : 0 < Δ := quantizerResolution_pos hR hB
  rcases eq_or_lt_of_le hx.1 with rfl | hlt
  · have hqk : qk = -R := by simp [qk, k]
    have hset : {u : ℝ | ditheredScalarQuantize R B (-R) u = qk} = Set.univ := by
      ext u; simp [ditheredScalarQuantize_of_le_neg hR hB le_rfl, hqk]
    rw [hset]; simp [r, hqk]
  · obtain ⟨_, _, _, hr0, hr1⟩ := interior_bin_bounds hR hB hlt hx.2
    have hset : {u : ℝ | ditheredScalarQuantize R B x u = qk} = {u : ℝ | ¬ u < r} := by
      ext u; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq,
        ditheredScalarQuantize_of_mem_Ioo hR hB hlt hx.2]
      by_cases hu : u < r
      · simp [hu, qk, r, k, Δ, hΔ.ne']
      · have hnot : ¬ (u < (x - (-R + (Int.toNat ⌊(x + R) / quantizerResolution R B⌋ : ℝ) *
            quantizerResolution R B)) / quantizerResolution R B) := hu
        rw [ite_eq_right hnot]
        exact ⟨fun _ ↦ hu, fun _ ↦ rfl⟩
    rw [hset, uniformMeasure_zero_one_real_not_lt hr0 hr1.le]

/-- Scalar quantization error `ε(x, u) = Q_{R, B}(x, u) - x`. -/
def ditheredScalarError (R : ℝ) (B : ℕ) (x u : ℝ) : ℝ := ditheredScalarQuantize R B x u - x

theorem ditheredScalarError_def (R : ℝ) (B : ℕ) (x u : ℝ) :
    ditheredScalarError R B x u = ditheredScalarQuantize R B x u - x := by rfl

/-- Joint measurability of `(x, u) ↦ ditheredScalarError R B x u` on `ℝ × ℝ`. -/
@[fun_prop]
theorem measurable_uncurry_ditheredScalarError (R : ℝ) (B : ℕ) :
    Measurable fun p : ℝ × ℝ ↦ ditheredScalarError R B p.1 p.2 :=
  (measurable_uncurry_ditheredScalarQuantize R B).sub measurable_fst

/-- Measurability of `u ↦ ditheredScalarError R B x u` for fixed `x`. -/
@[fun_prop]
theorem measurable_ditheredScalarError (R : ℝ) (B : ℕ) (x : ℝ) :
    Measurable (ditheredScalarError R B x) :=
  (measurable_ditheredScalarQuantize R B x).sub measurable_const

/-- `ditheredScalarError R B x` belongs to `L^p(uniformMeasure 0 1)` for every exponent `p`. -/
theorem memLp_ditheredScalarError (R : ℝ) (B : ℕ) (x : ℝ) (p : ℝ≥0∞) :
    MemLp (ditheredScalarError R B x) p (TauCeti.Probability.uniformMeasure 0 1) :=
  MemLp.of_bound (measurable_ditheredScalarError R B x).aestronglyMeasurable (max R 0 + |x|)
    (.of_forall fun u ↦ by
      rw [Real.norm_eq_abs, ditheredScalarError_def]
      exact (abs_sub _ _).trans (add_le_add (abs_ditheredScalarQuantize_le_max R B x u) le_rfl))

/-- Unbiasedness `𝔼[Q_{R, B}(x)] = x` for unsaturated scalar inputs `|x| ≤ R`. -/
theorem integral_ditheredScalarQuantize_eq {R x : ℝ} {B : ℕ} (hR : 0 ≤ R) (hB : 1 ≤ B)
    (hx : |x| ≤ R) :
    ∫ u, ditheredScalarQuantize R B x u ∂(TauCeti.Probability.uniformMeasure 0 1) = x := by
  rcases abs_le.mp hx with ⟨hx_lo, hx_hi⟩
  rcases eq_or_lt_of_le hR with rfl | hRpos
  · simp [show x = 0 by linarith, ditheredScalarQuantize_def]
  · by_cases h1 : x ≤ -R
    · have hxeq : x = -R := by linarith
      subst hxeq; simp [ditheredScalarQuantize_of_le_neg hRpos hB le_rfl]
    · by_cases h2 : R ≤ x
      · have hxeq : x = R := by linarith
        subst hxeq; simp [ditheredScalarQuantize_of_ge hRpos hB le_rfl]
      · have hΔ : 0 < quantizerResolution R B := quantizerResolution_pos hRpos hB
        obtain ⟨_, _, _, hr0, hr1⟩ := interior_bin_bounds hRpos hB (not_le.mp h1) (not_le.mp h2)
        simp_rw [ditheredScalarQuantize_of_mem_Ioo hRpos hB (not_le.mp h1) (not_le.mp h2)]
        rw [integral_ite_lt_uniformMeasure_zero_one hr0 hr1.le]
        field_simp [hΔ.ne']; ring

/-- Zero-mean quantization error `𝔼[Q_{R, B}(x) - x] = 0` for unsaturated inputs `|x| ≤ R`. -/
theorem integral_ditheredScalarError_eq_zero {R x : ℝ} {B : ℕ} (hR : 0 ≤ R) (hB : 1 ≤ B)
    (hx : |x| ≤ R) :
    ∫ u, ditheredScalarError R B x u ∂(TauCeti.Probability.uniformMeasure 0 1) = 0 := by
  have hint : Integrable (ditheredScalarQuantize R B x)
      (TauCeti.Probability.uniformMeasure 0 1) :=
    Integrable.of_bound (measurable_ditheredScalarQuantize R B x).aestronglyMeasurable (max R 0)
      (.of_forall fun u ↦ by
        simpa only [Real.norm_eq_abs] using abs_ditheredScalarQuantize_le_max R B x u)
  simp_rw [ditheredScalarError_def]
  rw [integral_sub hint (integrable_const x), integral_ditheredScalarQuantize_eq hR hB hx,
    integral_const, probReal_univ, one_smul, sub_self]

/-- Second-moment bound `𝔼[(Q_{R, B}(x) - x)²] ≤ Δ² / 4` for unsaturated inputs `|x| ≤ R`. -/
theorem integral_ditheredScalarError_sq_le {R x : ℝ} {B : ℕ} (hR : 0 ≤ R) (hB : 1 ≤ B)
    (hx : |x| ≤ R) :
    ∫ u, ditheredScalarError R B x u ^ 2 ∂(TauCeti.Probability.uniformMeasure 0 1) ≤
      quantizerResolution R B ^ 2 / 4 := by
  have hnonneg : 0 ≤ quantizerResolution R B ^ 2 / 4 := by positivity
  rcases abs_le.mp hx with ⟨hx_lo, hx_hi⟩
  rcases eq_or_lt_of_le hR with rfl | hRpos
  · simp [ditheredScalarError_def, ditheredScalarQuantize_def, show x = 0 by linarith]
  · by_cases h1 : x ≤ -R
    · have hxeq : x = -R := by linarith
      subst hxeq
      simpa [ditheredScalarError_def, ditheredScalarQuantize_of_le_neg hRpos hB le_rfl]
        using hnonneg
    · by_cases h2 : R ≤ x
      · have hxeq : x = R := by linarith
        subst hxeq
        simpa [ditheredScalarError_def, ditheredScalarQuantize_of_ge hRpos hB le_rfl]
          using hnonneg
      · let Δ := quantizerResolution R B
        have hΔ : 0 < Δ := quantizerResolution_pos hRpos hB
        obtain ⟨_, _, _, hr0, hr1⟩ := interior_bin_bounds hRpos hB (not_le.mp h1) (not_le.mp h2)
        let qk := -R + (Int.toNat ⌊(x + R) / Δ⌋ : ℝ) * Δ
        let r := (x - qk) / Δ
        have hsq : ∀ u : ℝ, ditheredScalarError R B x u ^ 2 =
            if u < r then (qk + Δ - x) ^ 2 else (qk - x) ^ 2 := fun u ↦ by
          rw [ditheredScalarError_def,
            ditheredScalarQuantize_of_mem_Ioo hRpos hB (not_le.mp h1) (not_le.mp h2)]
          by_cases hu : u < r <;> simp [hu, qk, r, Δ]
        simp_rw [hsq]
        rw [integral_ite_lt_uniformMeasure_zero_one hr0 hr1.le]
        have hxr : x = qk + r * Δ := by dsimp [r]; field_simp [hΔ.ne']; ring
        have hval : r * (qk + Δ - x) ^ 2 + (1 - r) * (qk - x) ^ 2 = r * (1 - r) * Δ ^ 2 := by
          rw [hxr]; ring
        rw [hval]; change r * (1 - r) * Δ ^ 2 ≤ Δ ^ 2 / 4
        nlinarith [sq_nonneg ((r - 1 / 2) * Δ)]

/-- Equality between variance and second moment of `ditheredScalarError R B x` for `|x| ≤ R`. -/
theorem variance_ditheredScalarError_eq_integral_sq {R x : ℝ} {B : ℕ} (hR : 0 ≤ R) (hB : 1 ≤ B)
    (hx : |x| ≤ R) :
    ProbabilityTheory.variance (ditheredScalarError R B x)
      (TauCeti.Probability.uniformMeasure 0 1) =
      ∫ u, ditheredScalarError R B x u ^ 2 ∂(TauCeti.Probability.uniformMeasure 0 1) :=
  ProbabilityTheory.variance_of_integral_eq_zero (measurable_ditheredScalarError R B x).aemeasurable
    (integral_ditheredScalarError_eq_zero hR hB hx)

/-- Variance bound `Var(Q_{R, B}(x) - x) ≤ R² / (2^B - 1)²` for unsaturated inputs `|x| ≤ R`. -/
theorem variance_ditheredScalarError_le {R x : ℝ} {B : ℕ} (hR : 0 ≤ R) (hB : 1 ≤ B)
    (hx : |x| ≤ R) :
    ProbabilityTheory.variance (ditheredScalarError R B x)
      (TauCeti.Probability.uniformMeasure 0 1) ≤
      R ^ 2 / ((2 : ℝ) ^ B - 1) ^ 2 := by
  rw [variance_ditheredScalarError_eq_integral_sq hR hB hx, ← quantizerResolution_sq_div_four]
  exact integral_ditheredScalarError_sq_le hR hB hx

/-! ### 3. Entrywise matrix quantizer, product dither law, and Frobenius expectations -/

/-- Product probability measure of independent `Unif([0, 1])` entries on `Matrix m n ℝ`. -/
def uniformMatrixMeasure (m n : Type*) [Fintype m] [Fintype n] : Measure (Matrix m n ℝ) :=
  (Measure.pi fun _ : m × n ↦ TauCeti.Probability.uniformMeasure 0 1).map
    (fun f ↦ Matrix.of fun i j ↦ f (i, j))

theorem uniformMatrixMeasure_def (m n : Type*) [Fintype m] [Fintype n] :
    uniformMatrixMeasure m n =
      (Measure.pi fun _ : m × n ↦ TauCeti.Probability.uniformMeasure 0 1).map
        (fun f ↦ Matrix.of fun i j ↦ f (i, j)) := by rfl

private lemma measurable_matrixOfProd (m n : Type*) :
    Measurable (fun f : m × n → ℝ ↦ Matrix.of fun i j ↦ f (i, j)) :=
  Matrix.measurable_iff.mpr fun i j ↦ measurable_pi_apply (i, j)

/-- `uniformMatrixMeasure m n` is a probability measure on `Matrix m n ℝ`. -/
instance instIsProbabilityMeasureUniformMatrixMeasure (m n : Type*) [Fintype m] [Fintype n] :
    IsProbabilityMeasure (uniformMatrixMeasure m n) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_matrixOfProd m n).aemeasurable).mpr
    inferInstance

/-- Coordinate projection `U ↦ U i j` on `uniformMatrixMeasure m n` is measure-preserving. -/
theorem measurePreserving_apply_uniformMatrixMeasure (m n : Type*) [Fintype m] [Fintype n]
    (i : m) (j : n) :
    MeasurePreserving (fun U : Matrix m n ℝ ↦ U i j) (uniformMatrixMeasure m n)
      (TauCeti.Probability.uniformMeasure 0 1) where
  measurable := Matrix.measurable_apply
  map_eq := by
    rw [uniformMatrixMeasure_def,
      Measure.map_map Matrix.measurable_apply (measurable_matrixOfProd m n)]
    exact (MeasureTheory.measurePreserving_eval
      (fun _ : m × n ↦ TauCeti.Probability.uniformMeasure 0 1) (i, j)).map_eq

private lemma integral_apply_uniformMatrixMeasure {m n : Type*} [Fintype m] [Fintype n]
    (i : m) (j : n) {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ U, g (U i j) ∂uniformMatrixMeasure m n =
      ∫ u, g u ∂(TauCeti.Probability.uniformMeasure 0 1) := by
  have hmp := measurePreserving_apply_uniformMatrixMeasure m n i j
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
    (by rw [hmp.map_eq]; exact hg.aestronglyMeasurable)]

/-- All entries `(p.1, p.2) ↦ U p.1 p.2` are mutually independent under `uniformMatrixMeasure`. -/
theorem iIndepFun_apply_uniformMatrixMeasure (m n : Type*) [Fintype m] [Fintype n] :
    iIndepFun (fun (p : m × n) (U : Matrix m n ℝ) ↦ U p.1 p.2) (uniformMatrixMeasure m n) := by
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun _ ↦ Matrix.measurable_apply.aemeasurable)]
  have hmp : Measurable (fun (U : Matrix m n ℝ) (p : m × n) ↦ U p.1 p.2) :=
    measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply
  rw [uniformMatrixMeasure_def, Measure.map_map hmp (measurable_matrixOfProd m n)]
  have hid : (fun (U : Matrix m n ℝ) (p : m × n) ↦ U p.1 p.2) ∘
      (fun f : m × n → ℝ ↦ Matrix.of fun i j ↦ f (i, j)) = id := by ext f p; rfl
  rw [hid, Measure.map_id]; congr 1; ext p : 1
  exact ((measurePreserving_apply_uniformMatrixMeasure m n p.1 p.2).map_eq).symm

/-- Entrywise uniformly dithered matrix quantizer `Q_{R, B}(X, U)`. -/
def ditheredMatrixQuantize (R : ℝ) (B : ℕ) {m n : Type*} (X U : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ ditheredScalarQuantize R B (X i j) (U i j)

theorem ditheredMatrixQuantize_def (R : ℝ) (B : ℕ) {m n : Type*} (X U : Matrix m n ℝ) :
    ditheredMatrixQuantize R B X U =
      Matrix.of fun i j ↦ ditheredScalarQuantize R B (X i j) (U i j) := by rfl

@[simp, grind =]
theorem ditheredMatrixQuantize_apply (R : ℝ) (B : ℕ) {m n : Type*} (X U : Matrix m n ℝ)
    (i : m) (j : n) :
    ditheredMatrixQuantize R B X U i j = ditheredScalarQuantize R B (X i j) (U i j) := by rfl

/-- Entrywise matrix quantization error `E = Q_{R, B}(X, U) - X`. -/
def ditheredMatrixError (R : ℝ) (B : ℕ) {m n : Type*} (X U : Matrix m n ℝ) : Matrix m n ℝ :=
  ditheredMatrixQuantize R B X U - X

theorem ditheredMatrixError_def (R : ℝ) (B : ℕ) {m n : Type*} (X U : Matrix m n ℝ) :
    ditheredMatrixError R B X U = ditheredMatrixQuantize R B X U - X := by rfl

@[simp, grind =]
theorem ditheredMatrixError_apply (R : ℝ) (B : ℕ) {m n : Type*} (X U : Matrix m n ℝ)
    (i : m) (j : n) :
    ditheredMatrixError R B X U i j = ditheredScalarError R B (X i j) (U i j) := by rfl

/-- Additive decomposition `Q_{R, B}(X, U) = X + E(X, U)`. -/
theorem ditheredMatrixQuantize_eq_add_error (R : ℝ) (B : ℕ) {m n : Type*} (X U : Matrix m n ℝ) :
    ditheredMatrixQuantize R B X U = X + ditheredMatrixError R B X U := by
  rw [ditheredMatrixError_def, add_sub_cancel]

/-- Every quantized matrix lies in `quantizerCodebook R B` entrywise when `0 ≤ R` and `1 ≤ B`. -/
theorem ditheredMatrixQuantize_mem_codebook {R : ℝ} {B : ℕ} (hR : 0 ≤ R) (hB : 1 ≤ B)
    {m n : Type*} (X U : Matrix m n ℝ) :
    IsMatrixInCodebook (quantizerCodebook R B) (ditheredMatrixQuantize R B X U) :=
  fun i j ↦ ditheredScalarQuantize_mem_codebook hR hB (X i j) (U i j)

/-- Joint measurability of `(X, U) ↦ ditheredMatrixQuantize R B X U`. -/
@[fun_prop]
theorem measurable_uncurry_ditheredMatrixQuantize (R : ℝ) (B : ℕ) {m n : Type*} :
    Measurable fun p : Matrix m n ℝ × Matrix m n ℝ ↦ ditheredMatrixQuantize R B p.1 p.2 :=
  Matrix.measurable_iff.mpr fun _ _ ↦ (measurable_uncurry_ditheredScalarQuantize R B).comp
    ((Matrix.measurable_apply.comp measurable_fst).prodMk
      (Matrix.measurable_apply.comp measurable_snd))

/-- Measurability of `U ↦ ditheredMatrixQuantize R B X U` for deterministic `X`. -/
@[fun_prop]
theorem measurable_ditheredMatrixQuantize (R : ℝ) (B : ℕ) {m n : Type*} (X : Matrix m n ℝ) :
    Measurable (ditheredMatrixQuantize R B X) :=
  (measurable_uncurry_ditheredMatrixQuantize R B).comp (measurable_const.prodMk measurable_id)

/-- Joint measurability of `(X, U) ↦ ditheredMatrixError R B X U`. -/
@[fun_prop]
theorem measurable_uncurry_ditheredMatrixError (R : ℝ) (B : ℕ) {m n : Type*} :
    Measurable fun p : Matrix m n ℝ × Matrix m n ℝ ↦ ditheredMatrixError R B p.1 p.2 :=
  Matrix.measurable_iff.mpr fun _ _ ↦ (measurable_uncurry_ditheredScalarError R B).comp
    ((Matrix.measurable_apply.comp measurable_fst).prodMk
      (Matrix.measurable_apply.comp measurable_snd))

/-- Measurability of `U ↦ ditheredMatrixError R B X U` for deterministic `X`. -/
@[fun_prop]
theorem measurable_ditheredMatrixError (R : ℝ) (B : ℕ) {m n : Type*} (X : Matrix m n ℝ) :
    Measurable (ditheredMatrixError R B X) :=
  (measurable_uncurry_ditheredMatrixError R B).comp (measurable_const.prodMk measurable_id)

/-- Mutual independence of all entries of `ditheredMatrixError R B X` under
`uniformMatrixMeasure m n`. -/
theorem iIndepFun_ditheredMatrixError (R : ℝ) (B : ℕ) {m n : Type*} [Fintype m] [Fintype n]
    (X : Matrix m n ℝ) :
    iIndepFun (fun (p : m × n) (U : Matrix m n ℝ) ↦ ditheredMatrixError R B X U p.1 p.2)
      (uniformMatrixMeasure m n) :=
  (iIndepFun_apply_uniformMatrixMeasure m n).comp
    (fun p u ↦ ditheredScalarError R B (X p.1 p.2) u)
    (fun p ↦ measurable_ditheredScalarError R B (X p.1 p.2))

/-- Pointwise entrywise error bound `|E_{i j}| ≤ Δ` for unsaturated `X`. -/
theorem abs_ditheredMatrixError_le {R : ℝ} {B : ℕ} (hR : 0 ≤ R) (hB : 1 ≤ B)
    {m n : Type*} {X : Matrix m n ℝ} (hX : IsMatrixUnsaturated R X)
    (U : Matrix m n ℝ) (i : m) (j : n) :
    |ditheredMatrixError R B X U i j| ≤ quantizerResolution R B :=
  abs_ditheredScalarQuantize_sub_le hR hB (hX i j) (U i j)

/-- Almost-everywhere entrywise error bound `∀ i j, |E_{i j}| ≤ Δ` for unsaturated `X`. -/
theorem ae_abs_ditheredMatrixError_le {R : ℝ} {B : ℕ} (hR : 0 ≤ R) (hB : 1 ≤ B)
    {m n : Type*} [Fintype m] [Fintype n] {X : Matrix m n ℝ} (hX : IsMatrixUnsaturated R X) :
    ∀ᵐ U ∂uniformMatrixMeasure m n,
      ∀ i j, |ditheredMatrixError R B X U i j| ≤ quantizerResolution R B :=
  .of_forall fun U i j ↦ abs_ditheredMatrixError_le hR hB hX U i j

/-- Entrywise zero mean `𝔼[E_{i j}] = 0` under `uniformMatrixMeasure m n` for unsaturated `X`. -/
theorem integral_ditheredMatrixError_eq_zero {R : ℝ} {B : ℕ} (hR : 0 ≤ R) (hB : 1 ≤ B)
    {m n : Type*} [Fintype m] [Fintype n] {X : Matrix m n ℝ} (hX : IsMatrixUnsaturated R X)
    (i : m) (j : n) : ∫ U, ditheredMatrixError R B X U i j ∂uniformMatrixMeasure m n = 0 := by
  simp_rw [ditheredMatrixError_apply]
  rw [integral_apply_uniformMatrixMeasure i j (measurable_ditheredScalarError R B (X i j)),
    integral_ditheredScalarError_eq_zero hR hB (hX i j)]

/-- Entrywise second-moment bound `𝔼[E_{i j}²] ≤ Δ² / 4` for unsaturated `X`. -/
theorem integral_ditheredMatrixError_sq_le {R : ℝ} {B : ℕ} (hR : 0 ≤ R) (hB : 1 ≤ B)
    {m n : Type*} [Fintype m] [Fintype n] {X : Matrix m n ℝ} (hX : IsMatrixUnsaturated R X)
    (i : m) (j : n) :
    ∫ U, ditheredMatrixError R B X U i j ^ 2 ∂uniformMatrixMeasure m n ≤
      quantizerResolution R B ^ 2 / 4 := by
  simp_rw [ditheredMatrixError_apply]
  rw [integral_apply_uniformMatrixMeasure i j
    ((measurable_ditheredScalarError R B (X i j)).pow_const 2)]
  exact integral_ditheredScalarError_sq_le hR hB (hX i j)

/-- Distinct entries `(i₁, j₁) ≠ (i₂, j₂)` of `ditheredMatrixError` have zero covariance. -/
theorem integral_ditheredMatrixError_mul_eq_zero {R : ℝ} {B : ℕ} (hR : 0 ≤ R) (hB : 1 ≤ B)
    {m n : Type*} [Fintype m] [Fintype n] {X : Matrix m n ℝ} (hX : IsMatrixUnsaturated R X)
    {i₁ i₂ : m} {j₁ j₂ : n} (hne : (i₁, j₁) ≠ (i₂, j₂)) :
    ∫ U, ditheredMatrixError R B X U i₁ j₁ * ditheredMatrixError R B X U i₂ j₂
      ∂uniformMatrixMeasure m n = 0 := by
  have hind := (iIndepFun_ditheredMatrixError R B X).indepFun hne
  have hm : ∀ i j, AEStronglyMeasurable (fun U ↦ ditheredMatrixError R B X U i j)
      (uniformMatrixMeasure m n) := fun _ _ ↦
    (Matrix.measurable_apply.comp (measurable_ditheredMatrixError R B X)).aestronglyMeasurable
  rw [hind.integral_fun_mul_eq_mul_integral (hm i₁ j₁) (hm i₂ j₂),
    integral_ditheredMatrixError_eq_zero hR hB hX i₁ j₁, zero_mul]

private lemma integrable_of_measurable_bounded {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ ω, |f ω| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using hC ω)

private lemma bounded_ditheredMatrixError_entry (R : ℝ) (B : ℕ) {m n : Type*}
    (X : Matrix m n ℝ) (i : m) (j : n) :
    ∃ C : ℝ, ∀ U : Matrix m n ℝ, |ditheredMatrixError R B X U i j| ≤ C :=
  ⟨max R 0 + |X i j|, fun U ↦ (abs_sub _ _).trans
    (add_le_add (abs_ditheredScalarQuantize_le_max R B (X i j) (U i j)) le_rfl)⟩

private lemma integral_frobeniusNorm_add_sq_of_mean_zero
    {q p Ω : Type*} [Fintype q] [Fintype p] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (D : Matrix q p ℝ) (Z : Ω → Matrix q p ℝ)
    (hZ_meas : ∀ a b, Measurable fun ω ↦ Z ω a b) (hZ_bdd : ∀ a b, ∃ C, ∀ ω, |Z ω a b| ≤ C)
    (hZ_zero : ∀ a b, ∫ ω, Z ω a b ∂μ = 0) :
    ∫ ω, Matrix.frobNorm (D + Z ω) ^ 2 ∂μ =
      Matrix.frobNorm D ^ 2 + ∫ ω, Matrix.frobNorm (Z ω) ^ 2 ∂μ := by
  have hint_sq : ∀ a b, Integrable (fun ω ↦ Z ω a b ^ 2) μ := fun a b ↦ by
    obtain ⟨C, hC⟩ := hZ_bdd a b
    exact integrable_of_measurable_bounded ((hZ_meas a b).pow_const 2) fun ω ↦ by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hC ω) 2
  have hint_lin : ∀ a b, Integrable (fun ω ↦ Z ω a b) μ := fun a b ↦ by
    obtain ⟨C, hC⟩ := hZ_bdd a b; exact integrable_of_measurable_bounded (hZ_meas a b) hC
  have haff : ∀ a b, Integrable (fun ω ↦ D a b ^ 2 + 2 * D a b * Z ω a b) μ := fun a b ↦
    (integrable_const (D a b ^ 2)).add ((hint_lin a b).const_mul (2 * D a b))
  have hexp : ∀ a b, (fun ω ↦ (D + Z ω) a b ^ 2) =
      fun ω ↦ (D a b ^ 2 + 2 * D a b * Z ω a b) + Z ω a b ^ 2 := fun a b ↦ by
    ext ω; rw [Matrix.add_apply]; ring
  have hint_entry : ∀ a b, Integrable (fun ω ↦ (D + Z ω) a b ^ 2) μ := fun a b ↦ by
    rw [hexp a b]; exact (haff a b).add (hint_sq a b)
  simp_rw [Matrix.frobNorm_sq_eq_sum_sq]
  rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hint_entry a b,
    integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hint_sq a b,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_finsetSum _ fun b _ ↦ hint_entry a b,
    integral_finsetSum _ fun b _ ↦ hint_sq a b, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [hexp a b, integral_add (haff a b) (hint_sq a b),
    integral_add (integrable_const (D a b ^ 2)) ((hint_lin a b).const_mul (2 * D a b)),
    integral_const, probReal_univ, one_smul, integral_const_mul, hZ_zero a b, mul_zero, add_zero]

private lemma integral_frobeniusNorm_add_mul_error_mul_sq
    {R : ℝ} {B : ℕ} (hR : 0 ≤ R) (hB : 1 ≤ B)
    {q m n p : Type*} [Fintype q] [Fintype m] [Fintype n] [Fintype p]
    {X : Matrix m n ℝ} (hX : IsMatrixUnsaturated R X)
    (D : Matrix q p ℝ) (N : Matrix q m ℝ) (M : Matrix n p ℝ) :
    ∫ U, Matrix.frobNorm (D + N * ditheredMatrixError R B X U * M) ^ 2
        ∂uniformMatrixMeasure m n =
      Matrix.frobNorm D ^ 2 +
        ∫ U, Matrix.frobNorm (N * ditheredMatrixError R B X U * M) ^ 2
          ∂uniformMatrixMeasure m n := by
  have hentry : ∀ U a b, (N * ditheredMatrixError R B X U * M) a b =
      ∑ i : m, ∑ j : n, (N a i * M j b) * ditheredMatrixError R B X U i j := fun U a b ↦ by
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  refine integral_frobeniusNorm_add_sq_of_mean_zero D
    (fun U ↦ N * ditheredMatrixError R B X U * M)
    (fun a b ↦ by
      simp_rw [hentry _ a b]
      exact Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
        measurable_const.mul (Matrix.measurable_apply.comp (measurable_ditheredMatrixError R B X)))
    (fun a b ↦ ⟨∑ i : m, ∑ j : n, |N a i * M j b| * (max R 0 + |X i j|), fun U ↦ by
      rw [hentry U a b]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left
        ((abs_sub _ _).trans (add_le_add
          (abs_ditheredScalarQuantize_le_max R B (X i j) (U i j)) le_rfl)) (abs_nonneg _)⟩)
    (fun a b ↦ ?_)
  simp_rw [hentry _ a b]
  have hint : ∀ i j, Integrable (fun U ↦ (N a i * M j b) * ditheredMatrixError R B X U i j)
      (uniformMatrixMeasure m n) := fun i j ↦ by
    obtain ⟨C₀, hC₀⟩ := bounded_ditheredMatrixError_entry R B X i j
    exact (integrable_of_measurable_bounded
      (Matrix.measurable_apply.comp (measurable_ditheredMatrixError R B X)) hC₀).const_mul _
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hint i j]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [integral_const_mul, integral_ditheredMatrixError_eq_zero hR hB hX i j, mul_zero]

/-- Two-sided Pythagorean unbiasedness identity
`𝔼‖(N Q_{R,B}(X) - C) M‖_F² = ‖(N X - C) M‖_F² + 𝔼‖N (Q_{R,B}(X) - X) M‖_F²`
for unsaturated `X`. -/
theorem integral_frobeniusNorm_mul_ditheredMatrixQuantize_sub_mul_sq
    {R : ℝ} {B : ℕ} (hR : 0 ≤ R) (hB : 1 ≤ B)
    {q m n p : Type*} [Fintype q] [Fintype m] [Fintype n] [Fintype p]
    {X : Matrix m n ℝ} (hX : IsMatrixUnsaturated R X)
    (N : Matrix q m ℝ) (C : Matrix q n ℝ) (M : Matrix n p ℝ) :
    ∫ U, Matrix.frobNorm ((N * ditheredMatrixQuantize R B X U - C) * M) ^ 2
        ∂uniformMatrixMeasure m n =
      Matrix.frobNorm ((N * X - C) * M) ^ 2 +
        ∫ U, Matrix.frobNorm (N * ditheredMatrixError R B X U * M) ^ 2
          ∂uniformMatrixMeasure m n := by
  have hrew : ∀ U, (N * ditheredMatrixQuantize R B X U - C) * M =
      (N * X - C) * M + N * ditheredMatrixError R B X U * M := fun U ↦ by
    rw [ditheredMatrixQuantize_eq_add_error, Matrix.mul_add, add_sub_right_comm, Matrix.add_mul]
  simp_rw [hrew]
  exact integral_frobeniusNorm_add_mul_error_mul_sq hR hB hX ((N * X - C) * M) N M

/-- Left-factor Pythagorean unbiasedness identity
`𝔼‖Q_{R,B}(X) M - C‖_F² = ‖X M - C‖_F² + 𝔼‖(Q_{R,B}(X) - X) M‖_F²` for unsaturated `X`. -/
theorem integral_frobeniusNorm_ditheredMatrixQuantize_mul_sub_sq
    {R : ℝ} {B : ℕ} (hR : 0 ≤ R) (hB : 1 ≤ B)
    {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    {X : Matrix m n ℝ} (hX : IsMatrixUnsaturated R X)
    (M : Matrix n p ℝ) (C : Matrix m p ℝ) :
    ∫ U, Matrix.frobNorm (ditheredMatrixQuantize R B X U * M - C) ^ 2
        ∂uniformMatrixMeasure m n =
      Matrix.frobNorm (X * M - C) ^ 2 +
        ∫ U, Matrix.frobNorm (ditheredMatrixError R B X U * M) ^ 2
          ∂uniformMatrixMeasure m n := by
  classical
  have hrew : ∀ U, ditheredMatrixQuantize R B X U * M - C =
      (X * M - C) + (1 : Matrix m m ℝ) * ditheredMatrixError R B X U * M := fun U ↦ by
    rw [ditheredMatrixQuantize_eq_add_error, Matrix.add_mul, Matrix.one_mul, add_sub_right_comm]
  simp_rw [hrew]
  simpa only [Matrix.one_mul] using
    integral_frobeniusNorm_add_mul_error_mul_sq hR hB hX (X * M - C) (1 : Matrix m m ℝ) M

private lemma measurable_ditheredMatrixError_apply (R : ℝ) (B : ℕ) {m n : Type*}
    (X : Matrix m n ℝ) (i : m) (j : n) :
    Measurable fun U : Matrix m n ℝ ↦ ditheredMatrixError R B X U i j :=
  Matrix.measurable_apply.comp (measurable_ditheredMatrixError R B X)

private lemma integrable_mul_of_measurable_bounded {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf_bdd : ∃ C, ∀ ω, |f ω| ≤ C) (hg_bdd : ∃ C, ∀ ω, |g ω| ≤ C) :
    Integrable (fun ω ↦ f ω * g ω) μ := by
  obtain ⟨Cf, hCf⟩ := hf_bdd; obtain ⟨Cg, hCg⟩ := hg_bdd
  refine integrable_of_measurable_bounded (hf.mul hg) (C := max Cf 0 * max Cg 0) fun ω ↦ ?_
  rw [abs_mul]
  exact mul_le_mul ((hCf ω).trans (le_max_left _ _)) ((hCg ω).trans (le_max_left _ _))
    (abs_nonneg _) (le_max_right _ _)

private lemma integrable_ditheredMatrixError_sq (R : ℝ) (B : ℕ) {m n : Type*}
    [Fintype m] [Fintype n] (X : Matrix m n ℝ) (i : m) (j : n) :
    Integrable (fun U ↦ ditheredMatrixError R B X U i j ^ 2) (uniformMatrixMeasure m n) := by
  simpa only [← sq] using integrable_mul_of_measurable_bounded
    (measurable_ditheredMatrixError_apply R B X i j)
    (measurable_ditheredMatrixError_apply R B X i j)
    (bounded_ditheredMatrixError_entry R B X i j)
    (bounded_ditheredMatrixError_entry R B X i j)

private lemma integrable_sum_mul_sq {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (c : ι → ℝ) (Y : ι → Ω → ℝ)
    (hY_meas : ∀ i, Measurable (Y i)) (hY_bdd : ∀ i, ∃ C, ∀ ω, |Y i ω| ≤ C) :
    Integrable (fun ω ↦ (∑ i, c i * Y i ω) ^ 2) μ := by
  refine integrable_of_measurable_bounded
    ((Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (hY_meas i)).pow_const 2)
    (C := (∑ i, |c i| * max (hY_bdd i).choose 0) ^ 2) fun ω ↦ ?_
  rw [abs_pow]
  refine pow_le_pow_left₀ (abs_nonneg _)
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)) 2
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left
    (((hY_bdd i).choose_spec ω).trans (le_max_left _ _)) (abs_nonneg _)

private lemma integral_sum_mul_sq_le {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (c : ι → ℝ) (Y : ι → Ω → ℝ)
    (hY_meas : ∀ i, Measurable (Y i)) (hY_bdd : ∀ i, ∃ C, ∀ ω, |Y i ω| ≤ C)
    (hY_orth : ∀ i j, i ≠ j → ∫ ω, Y i ω * Y j ω ∂μ = 0)
    {v : ℝ} (hY_var : ∀ i, ∫ ω, Y i ω ^ 2 ∂μ ≤ v) :
    ∫ ω, (∑ i, c i * Y i ω) ^ 2 ∂μ ≤ v * ∑ i, c i ^ 2 := by
  classical
  have hint_prod : ∀ i j, Integrable (fun ω ↦ (c i * c j) * (Y i ω * Y j ω)) μ := fun i j ↦
    (integrable_mul_of_measurable_bounded (hY_meas i) (hY_meas j) (hY_bdd i) (hY_bdd j)).const_mul _
  have hexp : (fun ω ↦ (∑ i, c i * Y i ω) ^ 2) =
      fun ω ↦ ∑ i, ∑ j, (c i * c j) * (Y i ω * Y j ω) := by
    ext ω; rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexp, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_prod i j,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hint_prod i j,
    Finset.sum_eq_single i (fun j _ hji ↦ by
      rw [integral_const_mul, hY_orth i j hji.symm, mul_zero])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  simp_rw [← sq]; rw [integral_const_mul, mul_comm v (c i ^ 2)]
  exact mul_le_mul_of_nonneg_left (hY_var i) (sq_nonneg _)

/-- Expected squared Frobenius norm bound `𝔼‖Q_{R,B}(X) - X‖_F² ≤ |m| * |n| * (Δ² / 4)`. -/
theorem integral_frobeniusNorm_ditheredMatrixError_sq_le
    {R : ℝ} {B : ℕ} (hR : 0 ≤ R) (hB : 1 ≤ B)
    {m n : Type*} [Fintype m] [Fintype n] {X : Matrix m n ℝ} (hX : IsMatrixUnsaturated R X) :
    ∫ U, Matrix.frobNorm (ditheredMatrixError R B X U) ^ 2 ∂uniformMatrixMeasure m n ≤
      (Fintype.card m : ℝ) * (Fintype.card n : ℝ) * (quantizerResolution R B ^ 2 / 4) := by
  simp_rw [Matrix.frobNorm_sq_eq_sum_sq]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    integrable_ditheredMatrixError_sq R B X i j]
  calc ∑ i : m, ∫ U, ∑ j : n, ditheredMatrixError R B X U i j ^ 2 ∂uniformMatrixMeasure m n
      ≤ ∑ _i : m, ∑ _j : n, (quantizerResolution R B ^ 2 / 4) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [integral_finsetSum _ fun j _ ↦ integrable_ditheredMatrixError_sq R B X i j]
        exact Finset.sum_le_sum fun j _ ↦ integral_ditheredMatrixError_sq_le hR hB hX i j
    _ = (Fintype.card m : ℝ) * (Fintype.card n : ℝ) * (quantizerResolution R B ^ 2 / 4) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- Left-multiplied Frobenius expectation bound `𝔼‖N E‖_F² ≤ |n| * (Δ² / 4) * ‖N‖_F²`. -/
theorem integral_frobeniusNorm_mul_ditheredMatrixError_sq_le
    {R : ℝ} {B : ℕ} (hR : 0 ≤ R) (hB : 1 ≤ B)
    {q m n : Type*} [Fintype q] [Fintype m] [Fintype n]
    {X : Matrix m n ℝ} (hX : IsMatrixUnsaturated R X) (N : Matrix q m ℝ) :
    ∫ U, Matrix.frobNorm (N * ditheredMatrixError R B X U) ^ 2 ∂uniformMatrixMeasure m n ≤
      (Fintype.card n : ℝ) * (quantizerResolution R B ^ 2 / 4) * Matrix.frobNorm N ^ 2 := by
  have hint_entry : ∀ a j, Integrable (fun U ↦ (N * ditheredMatrixError R B X U) a j ^ 2)
      (uniformMatrixMeasure m n) := fun a j ↦ by
    simp_rw [Matrix.mul_apply]
    exact integrable_sum_mul_sq (fun i ↦ N a i) (fun i U ↦ ditheredMatrixError R B X U i j)
      (fun i ↦ measurable_ditheredMatrixError_apply R B X i j)
      (fun i ↦ bounded_ditheredMatrixError_entry R B X i j)
  simp_rw [Matrix.frobNorm_sq_eq_sum_sq]
  rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun j _ ↦ hint_entry a j]
  calc ∑ a : q, ∫ U, ∑ j : n, (N * ditheredMatrixError R B X U) a j ^ 2 ∂uniformMatrixMeasure m n
      ≤ ∑ a : q, ∑ _j : n, ((quantizerResolution R B ^ 2 / 4) * ∑ i : m, N a i ^ 2) := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        rw [integral_finsetSum _ fun j _ ↦ hint_entry a j]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        simp_rw [Matrix.mul_apply]
        exact integral_sum_mul_sq_le (fun i ↦ N a i) (fun i U ↦ ditheredMatrixError R B X U i j)
          (fun i ↦ measurable_ditheredMatrixError_apply R B X i j)
          (fun i ↦ bounded_ditheredMatrixError_entry R B X i j)
          (fun i₁ i₂ hne ↦ integral_ditheredMatrixError_mul_eq_zero hR hB hX fun h ↦
            hne (Prod.mk.inj h).1)
          (fun i ↦ integral_ditheredMatrixError_sq_le hR hB hX i j)
    _ = (Fintype.card n : ℝ) * (quantizerResolution R B ^ 2 / 4) * ∑ a : q, ∑ i : m, N a i ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]; ring

/-- Right-multiplied Frobenius expectation bound `𝔼‖E M‖_F² ≤ |m| * (Δ² / 4) * ‖M‖_F²`. -/
theorem integral_frobeniusNorm_ditheredMatrixError_mul_sq_le
    {R : ℝ} {B : ℕ} (hR : 0 ≤ R) (hB : 1 ≤ B)
    {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    {X : Matrix m n ℝ} (hX : IsMatrixUnsaturated R X) (M : Matrix n p ℝ) :
    ∫ U, Matrix.frobNorm (ditheredMatrixError R B X U * M) ^ 2 ∂uniformMatrixMeasure m n ≤
      (Fintype.card m : ℝ) * (quantizerResolution R B ^ 2 / 4) * Matrix.frobNorm M ^ 2 := by
  have hmul : ∀ U i b, (ditheredMatrixError R B X U * M) i b =
      ∑ j : n, M j b * ditheredMatrixError R B X U i j := fun U i b ↦ by
    rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hint_entry : ∀ i b, Integrable (fun U ↦ (ditheredMatrixError R B X U * M) i b ^ 2)
      (uniformMatrixMeasure m n) := fun i b ↦ by
    simp_rw [hmul _ i b]
    exact integrable_sum_mul_sq (fun j ↦ M j b) (fun j U ↦ ditheredMatrixError R B X U i j)
      (fun j ↦ measurable_ditheredMatrixError_apply R B X i j)
      (fun j ↦ bounded_ditheredMatrixError_entry R B X i j)
  simp_rw [Matrix.frobNorm_sq_eq_sum_sq]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun b _ ↦ hint_entry i b]
  calc ∑ i : m, ∫ U, ∑ b : p, (ditheredMatrixError R B X U * M) i b ^ 2 ∂uniformMatrixMeasure m n
      ≤ ∑ _i : m, ∑ b : p, ((quantizerResolution R B ^ 2 / 4) * ∑ j : n, M j b ^ 2) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [integral_finsetSum _ fun b _ ↦ hint_entry i b]
        refine Finset.sum_le_sum fun b _ ↦ ?_
        simp_rw [hmul _ i b]
        exact integral_sum_mul_sq_le (fun j ↦ M j b) (fun j U ↦ ditheredMatrixError R B X U i j)
          (fun j ↦ measurable_ditheredMatrixError_apply R B X i j)
          (fun j ↦ bounded_ditheredMatrixError_entry R B X i j)
          (fun j₁ j₂ hne ↦ integral_ditheredMatrixError_mul_eq_zero hR hB hX fun h ↦
            hne (Prod.mk.inj h).2)
          (fun j ↦ integral_ditheredMatrixError_sq_le hR hB hX i j)
    _ = (Fintype.card m : ℝ) * (quantizerResolution R B ^ 2 / 4) * ∑ j : n, ∑ b : p, M j b ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
        rw [Finset.sum_comm]; ring

/-- Off-diagonal entries of `𝔼[Eᵀ E]` vanish for unsaturated `X`. -/
theorem integral_transpose_mul_self_ditheredMatrixError_offDiag
    {R : ℝ} {B : ℕ} (hR : 0 ≤ R) (hB : 1 ≤ B)
    {m n : Type*} [Fintype m] [Fintype n] {X : Matrix m n ℝ} (hX : IsMatrixUnsaturated R X)
    {j₁ j₂ : n} (hne : j₁ ≠ j₂) :
    ∫ U, ((ditheredMatrixError R B X U)ᵀ * ditheredMatrixError R B X U) j₁ j₂
      ∂uniformMatrixMeasure m n = 0 := by
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply]
  rw [integral_finsetSum _ fun i _ ↦ integrable_mul_of_measurable_bounded
    (measurable_ditheredMatrixError_apply R B X i j₁)
    (measurable_ditheredMatrixError_apply R B X i j₂)
    (bounded_ditheredMatrixError_entry R B X i j₁)
    (bounded_ditheredMatrixError_entry R B X i j₂)]
  exact Finset.sum_eq_zero fun i _ ↦
    integral_ditheredMatrixError_mul_eq_zero hR hB hX fun h ↦ hne (Prod.mk.inj h).2

/-- Diagonal entries of `𝔼[Eᵀ E]` are bounded by `|m| * (Δ² / 4)` for unsaturated `X`. -/
theorem integral_transpose_mul_self_ditheredMatrixError_diag_le
    {R : ℝ} {B : ℕ} (hR : 0 ≤ R) (hB : 1 ≤ B)
    {m n : Type*} [Fintype m] [Fintype n] {X : Matrix m n ℝ} (hX : IsMatrixUnsaturated R X)
    (j : n) :
    ∫ U, ((ditheredMatrixError R B X U)ᵀ * ditheredMatrixError R B X U) j j
      ∂uniformMatrixMeasure m n ≤
      (Fintype.card m : ℝ) * (quantizerResolution R B ^ 2 / 4) := by
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply, ← sq]
  rw [integral_finsetSum _ fun i _ ↦ integrable_ditheredMatrixError_sq R B X i j]
  calc ∑ i : m, ∫ U, ditheredMatrixError R B X U i j ^ 2 ∂uniformMatrixMeasure m n
      ≤ ∑ _i : m, (quantizerResolution R B ^ 2 / 4) :=
        Finset.sum_le_sum fun i _ ↦ integral_ditheredMatrixError_sq_le hR hB hX i j
    _ = (Fintype.card m : ℝ) * (quantizerResolution R B ^ 2 / 4) := by
        simp [Finset.sum_const, nsmul_eq_mul]

/-! ### 4. Average bit-budget per parameter across matrix families -/

/-- Average bit-budget per parameter across a finite family of `n_i × d_i` weight matrices
decomposed with full-rank `B_Q`-bit backbone and rank-`k` `B_LR`-bit low-rank factors. -/
def avgBitsPerParam {ι : Type*} [Fintype ι] (n d : ι → ℕ) (B_Q B_LR : ℝ) (k : ℕ) : ℝ :=
  (∑ i, (B_Q * (n i : ℝ) * (d i : ℝ) + (k : ℝ) * B_LR * ((n i : ℝ) + (d i : ℝ)))) /
    (∑ i, (n i : ℝ) * (d i : ℝ))

theorem avgBitsPerParam_def {ι : Type*} [Fintype ι] (n d : ι → ℕ) (B_Q B_LR : ℝ) (k : ℕ) :
    avgBitsPerParam n d B_Q B_LR k =
      (∑ i, (B_Q * (n i : ℝ) * (d i : ℝ) + (k : ℝ) * B_LR * ((n i : ℝ) + (d i : ℝ)))) /
        (∑ i, (n i : ℝ) * (d i : ℝ)) := by rfl

/-- Affine decomposition `B_Q + k * B_LR * (∑ i, (n_i + d_i)) / (∑ i, n_i * d_i)` when the
total parameter count `∑ i, n_i * d_i` is positive. -/
theorem avgBitsPerParam_eq_add {ι : Type*} [Fintype ι] {n d : ι → ℕ}
    (hpos : 0 < ∑ i, n i * d i) (B_Q B_LR : ℝ) (k : ℕ) :
    avgBitsPerParam n d B_Q B_LR k =
      B_Q + (k : ℝ) * B_LR * (∑ i, ((n i : ℝ) + (d i : ℝ))) / (∑ i, (n i : ℝ) * (d i : ℝ)) := by
  have hne : (∑ i, (n i : ℝ) * (d i : ℝ)) ≠ 0 := by
    have hcast : (0 : ℝ) < ((∑ i, n i * d i : ℕ) : ℝ) := Nat.cast_pos.mpr hpos
    simpa [Nat.cast_sum, Nat.cast_mul] using hcast.ne'
  rw [avgBitsPerParam_def, Finset.sum_add_distrib, add_div]
  have h1 : (∑ i, B_Q * (n i : ℝ) * (d i : ℝ)) = B_Q * ∑ i, (n i : ℝ) * (d i : ℝ) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : (∑ i, (k : ℝ) * B_LR * ((n i : ℝ) + (d i : ℝ))) =
      (k : ℝ) * B_LR * ∑ i, ((n i : ℝ) + (d i : ℝ)) := by rw [Finset.mul_sum]
  rw [h1, h2, mul_div_cancel_right₀ B_Q hne]

/-- Single-matrix specialization `B_Q + k * B_LR * (n₀ + d₀) / (n₀ * d₀)` when `0 < n₀ * d₀`. -/
theorem avgBitsPerParam_unique {ι : Type*} [Unique ι] {n₀ d₀ : ℕ} (hpos : 0 < n₀ * d₀)
    (B_Q B_LR : ℝ) (k : ℕ) :
    avgBitsPerParam (fun _ : ι ↦ n₀) (fun _ : ι ↦ d₀) B_Q B_LR k =
      B_Q + (k : ℝ) * B_LR * ((n₀ : ℝ) + (d₀ : ℝ)) / ((n₀ : ℝ) * (d₀ : ℝ)) := by
  rw [avgBitsPerParam_eq_add (by simpa [Fintype.sum_unique] using hpos),
    Fintype.sum_unique, Fintype.sum_unique]

/-- Average bit-budget per parameter when `r` of the `k` low-rank factors are stored in 16-bit
precision for fine-tuning and the remaining `k - r` in `B_LR`-bit precision. -/
def avgBitsPerParamFineTuned {ι : Type*} [Fintype ι] (n d : ι → ℕ) (B_Q B_LR : ℝ)
    (k r : ℕ) : ℝ :=
  (∑ i, (B_Q * (n i : ℝ) * (d i : ℝ) + ((k : ℝ) - (r : ℝ)) * B_LR * ((n i : ℝ) + (d i : ℝ)) +
      16 * (r : ℝ) * ((n i : ℝ) + (d i : ℝ)))) /
    (∑ i, (n i : ℝ) * (d i : ℝ))

theorem avgBitsPerParamFineTuned_def {ι : Type*} [Fintype ι] (n d : ι → ℕ) (B_Q B_LR : ℝ)
    (k r : ℕ) :
    avgBitsPerParamFineTuned n d B_Q B_LR k r =
      (∑ i, (B_Q * (n i : ℝ) * (d i : ℝ) +
          ((k : ℝ) - (r : ℝ)) * B_LR * ((n i : ℝ) + (d i : ℝ)) +
          16 * (r : ℝ) * ((n i : ℝ) + (d i : ℝ)))) /
        (∑ i, (n i : ℝ) * (d i : ℝ)) := by rfl

@[simp, grind =]
theorem avgBitsPerParamFineTuned_zero_right {ι : Type*} [Fintype ι] (n d : ι → ℕ)
    (B_Q B_LR : ℝ) (k : ℕ) :
    avgBitsPerParamFineTuned n d B_Q B_LR k 0 = avgBitsPerParam n d B_Q B_LR k := by
  simp [avgBitsPerParamFineTuned, avgBitsPerParam]

/-- Monotonicity of `avgBitsPerParamFineTuned` in `r` whenever `B_LR ≤ 16`. -/
theorem avgBitsPerParamFineTuned_mono_right {ι : Type*} [Fintype ι] (n d : ι → ℕ) (B_Q : ℝ)
    {B_LR : ℝ} (hBLR : B_LR ≤ 16) (k : ℕ) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    avgBitsPerParamFineTuned n d B_Q B_LR k r₁ ≤
      avgBitsPerParamFineTuned n d B_Q B_LR k r₂ := by
  rw [avgBitsPerParamFineTuned_def, avgBitsPerParamFineTuned_def]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_)
    (Finset.sum_nonneg fun i _ ↦ by positivity)
  have hnd : 0 ≤ (n i : ℝ) + (d i : ℝ) := by positivity
  have hr_cast : (r₁ : ℝ) ≤ (r₂ : ℝ) := Nat.cast_le.mpr hr
  have hmul : 0 ≤ (16 - B_LR) * ((r₂ : ℝ) - (r₁ : ℝ)) * ((n i : ℝ) + (d i : ℝ)) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) hnd
  linarith

end Papers.arxiv_2405_18886

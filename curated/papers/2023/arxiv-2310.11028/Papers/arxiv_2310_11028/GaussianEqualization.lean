module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajarshi Saha, Varun Srivastava, Mert
   Pilanci, "Matrix Compression via Randomized Low Rank and Low Precision Factorization",
   arXiv:2310.11028 (v1), https://arxiv.org/abs/2310.11028. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2310_11028.Defs

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Order.Compact
/-!
# Matrix Quantization Error Moments and Gaussian Equalization (`arXiv:2310.11028v1`)

Matrix quantization-error moments, naive uniform baseline, unclipped vector quantizer MSE, clipped
Gaussian `erfc` and Mills-ratio bounds, Gaussian equalization, reconstruction inequality, and
non-vacuity witness under standard Lean axioms.

## Source correspondence
- `\label{eq:E'E_is_diagonal}`, `\label{subsec:comparison-with-baselines}` (`arXiv:2310.11028v1`):
  `abs_ditheredMatrixQuant_sub_apply_le`, `ae_abs_ditheredMatrixQuant_sub_apply_le`,
  `integral_ditheredMatrixQuant_sub_apply`, `integral_ditheredMatrixQuant_sub_eq_zero`,
  `integral_ditheredMatrixQuant_sub_mul_apply`,
  `integral_ditheredMatrixQuant_sub_mul_transpose_apply`,
  `integral_frobenius_add_mul_ditheredMatrixQuant_sub_sq`,
  `integral_frobenius_mul_ditheredMatrixQuant_sub_sq`,
  `integral_frobenius_add_ditheredMatrixQuant_sub_mul_sq`,
  `integral_frobenius_mul_ditheredMatrixQuant_sub_sq_le`,
  `integral_frobenius_mul_ditheredMatrixQuant_zero_sq`,
  `integral_frobenius_ditheredMatrixQuant_sub_mul_sq_le`,
  `integral_frobenius_ditheredMatrixQuant_sub_sq_le`,
  `integral_frobenius_ditheredMatrixQuant_sub_sq_le_eps`.
- `\label{eq:uniform_vector_quantizer_error}`–`\label{prop:gaussian-quantizer-error}`
  (`arXiv:2310.11028v1`): `abs_ofLp_le_of_norm_le`, `integral_ditheredVectorQuant_sub_sq_le`,
  `abs_clippedDitheredScalarQuant_le`, `integral_clippedDitheredScalarQuant_sub_sq_le_pointwise`,
  `integral_gaussianReal_clip_excess_le_erfc`, `integral_gaussianReal_clip_excess_le_exp`,
  `integral_clippedDitheredScalarQuant_gaussian_le`, `map_mulVec_apply_leftSketchMeasure`,
  `integral_clippedDitheredVectorQuant_leftSketch_le`, `norm_transpose_mulVec_sub_sq`,
  `integral_clippedDitheredVectorQuant_leftSketch_sub_sq_le`,
  `integral_clippedDitheredVectorQuant_scaledSketch_transpose_sub_sq_le`,
  `reconstruction_clippedDitheredVectorQuant_sub_sq_le`,
  `exists_fin_two_gaussianEqualization_witness`.
-/
public section
namespace Papers.arxiv_2310_11028
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology RealInnerProductSpace Matrix Matrix.Norms.Frobenius
private lemma integral_comp_measurePreserving {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hf : MeasurePreserving f μ ν) {g : β → ℝ}
    (hg : Measurable g) : ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hf.map_eq, integral_map hf.measurable.aemeasurable hg.aestronglyMeasurable]
private lemma frobenius_sq_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (sq _).symm

/-! ### 1. Matrix quantization error moments and naive baseline -/
private def matrixTransposeMeasurableEquiv (n m : ℕ) :
    Matrix (Fin n) (Fin m) ℝ ≃ᵐ Matrix (Fin m) (Fin n) ℝ :=
  ⟨⟨Matrix.transpose, Matrix.transpose, Matrix.transpose_transpose, Matrix.transpose_transpose⟩,
    by rw [Matrix.measurable_iff]; intro _ _; exact Matrix.measurable_apply,
    by rw [Matrix.measurable_iff]; intro _ _; exact Matrix.measurable_apply⟩
private lemma measurePreserving_transpose_matrixDitherMeasure (n m : ℕ) : MeasurePreserving
    (matrixTransposeMeasurableEquiv n m) (matrixDitherMeasure n m) (matrixDitherMeasure m n) :=
  ⟨(matrixTransposeMeasurableEquiv n m).measurable, map_transpose_matrixDitherMeasure n m⟩
private lemma ditheredMatrixQuant_transpose_sub (R : ℝ) (B n m : ℕ) (X U : Matrix (Fin n) (Fin m) ℝ)
    : ditheredMatrixQuant R B Xᵀ Uᵀ - Xᵀ = (ditheredMatrixQuant R B X U - X)ᵀ := by ext _ _; simp

/-- Entrywise quantization error bound `|(Q_{R, B}(X; U) - X) i j| ≤ quantStep R B` when
`X.entryMaxNorm ≤ R`. -/
theorem abs_ditheredMatrixQuant_sub_apply_le {R : ℝ} {B n m : ℕ} {X : Matrix (Fin n) (Fin m) ℝ}
    (hR : 0 < R) (hB : 1 ≤ B) (hX : X.entryMaxNorm ≤ R) (U : Matrix (Fin n) (Fin m) ℝ) (i : Fin n)
    (j : Fin m) : |(ditheredMatrixQuant R B X U - X) i j| ≤ quantStep R B := by
  simpa only [Matrix.sub_apply, ditheredMatrixQuant_apply] using
    (ditheredScalarQuant_mem_Icc_and_abs_sub_le (u := U i j) hR hB
      ((Matrix.abs_entry_le_entryMaxNorm X i j).trans hX)).2

/-- Almost-everywhere entrywise quantization error bound `|(Q_{R, B}(X; U) - X) i j| ≤ quantStep
R B` under `matrixDitherMeasure n m`. -/
theorem ae_abs_ditheredMatrixQuant_sub_apply_le {R : ℝ} {B n m : ℕ} {X : Matrix (Fin n) (Fin m) ℝ}
    (hR : 0 < R) (hB : 1 ≤ B) (hX : X.entryMaxNorm ≤ R) : ∀ᵐ U ∂matrixDitherMeasure n m, ∀ i j,
      |(ditheredMatrixQuant R B X U - X) i j| ≤ quantStep R B :=
  Eventually.of_forall fun U i j ↦ abs_ditheredMatrixQuant_sub_apply_le hR hB hX U i j
private lemma memLp_ditheredMatrixQuant_sub_apply {R : ℝ} {B n m : ℕ} {X : Matrix (Fin n) (Fin m) ℝ}
    (hR : 0 < R) (hB : 1 ≤ B) (hX : X.entryMaxNorm ≤ R) (i : Fin n) (j : Fin m) (p : ℝ≥0∞) :
    MemLp (fun U ↦ (ditheredMatrixQuant R B X U - X) i j) p (matrixDitherMeasure n m) := by
  have hm : Measurable fun U : Matrix (Fin n) (Fin m) ℝ ↦ (ditheredMatrixQuant R B X U - X) i j :=
    by simp only [Matrix.sub_apply, ditheredMatrixQuant_apply]; fun_prop
  exact MemLp.of_bound hm.aestronglyMeasurable (quantStep R B) (Eventually.of_forall
    fun U ↦ Real.norm_eq_abs _ ▸ abs_ditheredMatrixQuant_sub_apply_le hR hB hX U i j)
private lemma integrable_mul_ditheredMatrixQuant_sub {R : ℝ} {B n m : ℕ}
    {X : Matrix (Fin n) (Fin m) ℝ} (hR : 0 < R) (hB : 1 ≤ B) (hX : X.entryMaxNorm ≤ R)
    (p q : Fin n × Fin m) : Integrable (fun U ↦ (ditheredMatrixQuant R B X U - X) p.1 p.2 *
      (ditheredMatrixQuant R B X U - X) q.1 q.2) (matrixDitherMeasure n m) :=
  (memLp_ditheredMatrixQuant_sub_apply hR hB hX p.1 p.2 2).integrable_mul
    (memLp_ditheredMatrixQuant_sub_apply hR hB hX q.1 q.2 2)

/-- Entrywise unbiasedness `𝔼[(Q_{R, B}(X; U) - X) i j] = 0` under `matrixDitherMeasure n m`.
-/
theorem integral_ditheredMatrixQuant_sub_apply {R : ℝ} {B n m : ℕ} {X : Matrix (Fin n) (Fin m) ℝ}
    (hR : 0 < R) (hB : 1 ≤ B) (hX : X.entryMaxNorm ≤ R) (i : Fin n) (j : Fin m) :
    ∫ U, (ditheredMatrixQuant R B X U - X) i j ∂matrixDitherMeasure n m = 0 := by
  have hp : MeasurePreserving (fun U : Matrix (Fin n) (Fin m) ℝ ↦ U i j)
      (matrixDitherMeasure n m) unitUniformMeasure :=
    ⟨Matrix.measurable_apply, map_apply_matrixDitherMeasure i j⟩
  simpa only [Matrix.sub_apply, ditheredMatrixQuant_apply] using (integral_comp_measurePreserving
    hp (g := fun u ↦ ditheredScalarQuant R B (X i j) u - X i j) (by fun_prop)).trans
    (integral_ditheredScalarQuant_sub_self hR hB
      ((Matrix.abs_entry_le_entryMaxNorm X i j).trans hX))

/-- Matrix-valued unbiasedness `𝔼[Q_{R, B}(X; U) - X] = 0` under `matrixDitherMeasure n m`. -/
theorem integral_ditheredMatrixQuant_sub_eq_zero {R : ℝ} {B n m : ℕ} {X : Matrix (Fin n) (Fin m) ℝ}
    (hR : 0 < R) (hB : 1 ≤ B) (hX : X.entryMaxNorm ≤ R) :
    ∫ U, (ditheredMatrixQuant R B X U - X) ∂matrixDitherMeasure n m = 0 := by
  rw [show (fun U ↦ ditheredMatrixQuant R B X U - X) = fun U ↦ ∑ p : Fin n × Fin m,
    ((ditheredMatrixQuant R B X U - X) p.1 p.2) • Matrix.single p.1 p.2 (1 : ℝ) by
      ext U i j; rw [Matrix.sum_apply, Finset.sum_eq_single (i, j)]; · simp
      · rintro ⟨a, b⟩ _ hab; simp [show ¬(a = i ∧ b = j) from fun h ↦ hab (Prod.ext h.1 h.2)]
      · intro h; exact absurd (Finset.mem_univ (i, j)) h, integral_finsetSum _ fun p _ ↦
    ((memLp_ditheredMatrixQuant_sub_apply hR hB hX p.1 p.2 1).integrable le_rfl).smul_const _]
  exact Finset.sum_eq_zero fun p _ ↦ by
    rw [integral_smul_const, integral_ditheredMatrixQuant_sub_apply hR hB hX p.1 p.2, zero_smul]

/-- Uncorrelated distinct-entry errors and per-entry variance bound `≤ Δ² / 4` under
`matrixDitherMeasure n m`. -/
theorem integral_ditheredMatrixQuant_sub_mul_apply {R : ℝ} {B n m : ℕ}
    {X : Matrix (Fin n) (Fin m) ℝ} (hR : 0 < R) (hB : 1 ≤ B) (hX : X.entryMaxNorm ≤ R)
    (p q : Fin n × Fin m) : (p ≠ q → ∫ U, (ditheredMatrixQuant R B X U - X) p.1 p.2 *
      (ditheredMatrixQuant R B X U - X) q.1 q.2 ∂matrixDitherMeasure n m = 0) ∧
    (∫ U, (ditheredMatrixQuant R B X U - X) p.1 p.2 ^ 2 ∂matrixDitherMeasure n m ≤
      quantStep R B ^ 2 / 4) := by
  refine ⟨fun hpq ↦ ?_, ?_⟩
  · have hm1 : Measurable fun u ↦ ditheredScalarQuant R B (X p.1 p.2) u - X p.1 p.2 := by fun_prop
    have hm2 : Measurable fun u ↦ ditheredScalarQuant R B (X q.1 q.2) u - X q.1 q.2 := by fun_prop
    have hmul := (((iIndepFun_apply_matrixDitherMeasure n m).indepFun hpq).comp
      hm1 hm2).integral_fun_mul_eq_mul_integral
      (hm1.comp Matrix.measurable_apply).aestronglyMeasurable
      (hm2.comp Matrix.measurable_apply).aestronglyMeasurable
    have h0 := integral_ditheredMatrixQuant_sub_apply hR hB hX p.1 p.2
    simp only [Matrix.sub_apply, ditheredMatrixQuant_apply] at h0 ⊢
    simpa only [Function.comp_def, h0, zero_mul] using hmul
  · have hp : MeasurePreserving (fun U : Matrix (Fin n) (Fin m) ℝ ↦ U p.1 p.2)
        (matrixDitherMeasure n m) unitUniformMeasure :=
      ⟨Matrix.measurable_apply, map_apply_matrixDitherMeasure p.1 p.2⟩
    rw [quantStep_sq_div_four]; simpa only [Matrix.sub_apply, ditheredMatrixQuant_apply] using
      (integral_comp_measurePreserving hp (g := fun u ↦
        (ditheredScalarQuant R B (X p.1 p.2) u - X p.1 p.2) ^ 2) (by fun_prop)).trans_le
        (integral_ditheredScalarQuant_sub_sq_le hR hB
          ((Matrix.abs_entry_le_entryMaxNorm X p.1 p.2).trans hX))
private lemma integral_const_add_sq_of_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] (c : ℝ) {f : α → ℝ} (hf : MemLp f 2 μ) (h0 : ∫ x, f x ∂μ = 0) :
    Integrable (fun x ↦ (c + f x) ^ 2) μ ∧ ∫ x, (c + f x) ^ 2 ∂μ = c ^ 2 + ∫ x, f x ^ 2 ∂μ := by
  have hi1 : Integrable f μ := hf.integrable (by norm_num)
  have heq : (fun x ↦ (c + f x) ^ 2) = fun x ↦ (c ^ 2 + 2 * c * f x) + f x ^ 2 := by ext x; ring
  refine ⟨heq ▸ ((integrable_const _).add (hi1.const_mul _)).add hf.integrable_sq, ?_⟩
  rw [heq, integral_add (f := fun x ↦ c ^ 2 + 2 * c * f x) (g := fun x ↦ f x ^ 2)
    ((integrable_const _).add (hi1.const_mul _)) hf.integrable_sq,
    integral_add (f := fun _ ↦ c ^ 2) (g := fun x ↦ 2 * c * f x)
    (integrable_const _) (hi1.const_mul _), integral_const, probReal_univ, one_smul,
    integral_const_mul, h0, mul_zero, add_zero]

/-- Pythagorean expectation identity for `‖M + N * (Q(X) - X)‖_F²` under independent dithering.
-/
theorem integral_frobenius_add_mul_ditheredMatrixQuant_sub_sq {R : ℝ} {B p n m : ℕ}
    {X : Matrix (Fin n) (Fin m) ℝ} (hR : 0 < R) (hB : 1 ≤ B) (hX : X.entryMaxNorm ≤ R)
    (M : Matrix (Fin p) (Fin m) ℝ) (N : Matrix (Fin p) (Fin n) ℝ) :
    ∫ U, ‖M + N * (ditheredMatrixQuant R B X U - X)‖ ^ 2 ∂matrixDitherMeasure n m =
      ‖M‖ ^ 2 + ∫ U, ‖N * (ditheredMatrixQuant R B X U - X)‖ ^ 2 ∂matrixDitherMeasure n m := by
  have hmem : ∀ i j, MemLp (fun U ↦ (N * (ditheredMatrixQuant R B X U - X)) i j) 2
      (matrixDitherMeasure n m) := fun i j ↦ by
    simp_rw [Matrix.mul_apply]; exact memLp_finsetSum _ fun k _ ↦
      (memLp_ditheredMatrixQuant_sub_apply hR hB hX k j 2).const_mul (N i k)
  have hzero : ∀ i j, ∫ U, (N * (ditheredMatrixQuant R B X U - X)) i j ∂matrixDitherMeasure n m =
      0 := fun i j ↦ by
    simp_rw [Matrix.mul_apply]; rw [integral_finsetSum _ fun k _ ↦
      ((memLp_ditheredMatrixQuant_sub_apply hR hB hX k j 1).integrable le_rfl).const_mul _]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [integral_const_mul, integral_ditheredMatrixQuant_sub_apply hR hB hX k j, mul_zero]
  have hcell := fun i j ↦ integral_const_add_sq_of_zero (M i j) (hmem i j) (hzero i j)
  simp_rw [frobenius_sq_eq_sum_sq, Matrix.add_apply]; rw [integral_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ (hcell i j).1, integral_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ (hmem i j).integrable_sq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [integral_finsetSum _ fun j _ ↦ (hcell i j).1,
    integral_finsetSum _ fun j _ ↦ (hmem i j).integrable_sq, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ (hcell i j).2

/-- Right-multiplication Pythagorean expectation identity for `‖M + (Q(X) - X) * N‖_F²`. -/
theorem integral_frobenius_add_ditheredMatrixQuant_sub_mul_sq {R : ℝ} {B n m p : ℕ}
    {X : Matrix (Fin n) (Fin m) ℝ} (hR : 0 < R) (hB : 1 ≤ B) (hX : X.entryMaxNorm ≤ R)
    (M : Matrix (Fin n) (Fin p) ℝ) (N : Matrix (Fin m) (Fin p) ℝ) :
    ∫ U, ‖M + (ditheredMatrixQuant R B X U - X) * N‖ ^ 2 ∂matrixDitherMeasure n m =
      ‖M‖ ^ 2 + ∫ U, ‖(ditheredMatrixQuant R B X U - X) * N‖ ^ 2 ∂matrixDitherMeasure n m := by
  have hmp := measurePreserving_transpose_matrixDitherMeasure n m
  have h1 := integral_frobenius_add_mul_ditheredMatrixQuant_sub_sq hR hB
    (by simpa only [Matrix.entryMaxNorm_transpose] using hX : Xᵀ.entryMaxNorm ≤ R) Mᵀ Nᵀ
  rw [← hmp.integral_comp' (fun V ↦ ‖Mᵀ + Nᵀ * (ditheredMatrixQuant R B Xᵀ V - Xᵀ)‖ ^ 2),
    ← hmp.integral_comp' (fun V ↦ ‖Nᵀ * (ditheredMatrixQuant R B Xᵀ V - Xᵀ)‖ ^ 2)] at h1
  simpa only [matrixTransposeMeasurableEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
    ditheredMatrixQuant_transpose_sub, ← Matrix.transpose_mul, ← Matrix.transpose_add,
    Matrix.frobenius_norm_transpose] using h1

/-- Diagonality of the Gram covariance `𝔼[(Q(X) - X) * (Q(X) - X)ᵀ]` with diagonal entries at
most `m * Δ² / 4`. -/
theorem integral_ditheredMatrixQuant_sub_mul_transpose_apply {R : ℝ} {B n m : ℕ}
    {X : Matrix (Fin n) (Fin m) ℝ} (hR : 0 < R) (hB : 1 ≤ B) (hX : X.entryMaxNorm ≤ R)
    (i j : Fin n) :
    (i ≠ j → ∫ U, ((ditheredMatrixQuant R B X U - X) *
      (ditheredMatrixQuant R B X U - X)ᵀ) i j ∂matrixDitherMeasure n m = 0) ∧
    (∫ U, ((ditheredMatrixQuant R B X U - X) * (ditheredMatrixQuant R B X U - X)ᵀ) i i
      ∂matrixDitherMeasure n m ≤ (m : ℝ) * (quantStep R B ^ 2 / 4)) := by
  refine ⟨fun hij ↦ ?_, ?_⟩
  · simp_rw [Matrix.mul_apply, Matrix.transpose_apply]; rw [integral_finsetSum _ fun k _ ↦
      integrable_mul_ditheredMatrixQuant_sub hR hB hX (i, k) (j, k)]
    exact Finset.sum_eq_zero fun k _ ↦ (integral_ditheredMatrixQuant_sub_mul_apply hR hB hX
      (i, k) (j, k)).1 (fun h ↦ hij (congrArg Prod.fst h))
  · simp_rw [Matrix.mul_apply, Matrix.transpose_apply, ← sq]; rw [integral_finsetSum _ fun k _ ↦
      (memLp_ditheredMatrixQuant_sub_apply hR hB hX i k 2).integrable_sq]
    exact (Finset.sum_le_sum fun k _ ↦
      (integral_ditheredMatrixQuant_sub_mul_apply hR hB hX (i, k) (i, k)).2).trans_eq (by simp)

/-- Exact weighted-entry expansion of `𝔼[‖M * (Q(X) - X)‖_F²]`. -/
theorem integral_frobenius_mul_ditheredMatrixQuant_sub_sq {R : ℝ} {B p n m : ℕ}
    {X : Matrix (Fin n) (Fin m) ℝ} (hR : 0 < R) (hB : 1 ≤ B) (hX : X.entryMaxNorm ≤ R)
    (M : Matrix (Fin p) (Fin n) ℝ) : ∫ U, ‖M * (ditheredMatrixQuant R B X U - X)‖ ^ 2
      ∂matrixDitherMeasure n m = ∑ i : Fin p, ∑ a : Fin n, M i a ^ 2 *
        ∑ k : Fin m, ∫ U, (ditheredMatrixQuant R B X U - X) a k ^ 2 ∂matrixDitherMeasure n m := by
  have hint_prod := fun (a b : Fin n) (k : Fin m) ↦
    integrable_mul_ditheredMatrixQuant_sub hR hB hX (a, k) (b, k)
  have hexp : ∀ (i : Fin p) (k : Fin m), (fun U ↦ (M * (ditheredMatrixQuant R B X U - X)) i k ^ 2) =
      fun U ↦ ∑ a : Fin n, ∑ b : Fin n, (M i a * M i b) * ((ditheredMatrixQuant R B X U - X) a k *
        (ditheredMatrixQuant R B X U - X) b k) := fun i k ↦ by
    ext U; simp only [Matrix.mul_apply, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcell : ∀ (i : Fin p) (k : Fin m), ∫ U, (M * (ditheredMatrixQuant R B X U - X)) i k ^ 2
      ∂matrixDitherMeasure n m = ∑ a : Fin n, M i a ^ 2 *
        ∫ U, (ditheredMatrixQuant R B X U - X) a k ^ 2 ∂matrixDitherMeasure n m := fun i k ↦ by
    rw [hexp i k, integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
      (hint_prod a b k).const_mul _]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_finsetSum _ fun b _ ↦ (hint_prod a b k).const_mul _, Finset.sum_eq_single a]
    · rw [integral_const_mul, sq (M i a)]
      exact congrArg _ (integral_congr_ae (Eventually.of_forall fun _ ↦ (sq _).symm))
    · intro b _ hba; rw [integral_const_mul, (integral_ditheredMatrixQuant_sub_mul_apply hR hB
        hX (a, k) (b, k)).1 (fun h ↦ hba (congrArg Prod.fst h).symm), mul_zero]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hint_sq := fun (i : Fin p) (k : Fin m) ↦ hexp i k ▸ integrable_finsetSum _ fun a _ ↦
    integrable_finsetSum _ fun b _ ↦ (hint_prod a b k).const_mul _
  simp_rw [frobenius_sq_eq_sum_sq]; rw [integral_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun k _ ↦ hint_sq i k]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun k _ ↦ hint_sq i k]; simp_rw [hcell i, Finset.mul_sum]
  exact Finset.sum_comm

/-- Expected squared Frobenius bound `𝔼[‖M * (Q(X) - X)‖_F²] ≤ m * (Δ² / 4) * ‖M‖_F²`. -/
theorem integral_frobenius_mul_ditheredMatrixQuant_sub_sq_le {R : ℝ} {B p n m : ℕ}
    {X : Matrix (Fin n) (Fin m) ℝ} (hR : 0 < R) (hB : 1 ≤ B) (hX : X.entryMaxNorm ≤ R)
    (M : Matrix (Fin p) (Fin n) ℝ) : ∫ U, ‖M * (ditheredMatrixQuant R B X U - X)‖ ^ 2
      ∂matrixDitherMeasure n m ≤ (m : ℝ) * (quantStep R B ^ 2 / 4) * ‖M‖ ^ 2 := by
  rw [integral_frobenius_mul_ditheredMatrixQuant_sub_sq hR hB hX M, frobenius_sq_eq_sum_sq]
  calc ∑ i : Fin p, ∑ a : Fin n, M i a ^ 2 *
        ∑ k : Fin m, ∫ U, (ditheredMatrixQuant R B X U - X) a k ^ 2 ∂matrixDitherMeasure n m
      ≤ ∑ i : Fin p, ∑ a : Fin n, M i a ^ 2 * ((m : ℝ) * (quantStep R B ^ 2 / 4)) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
          ((Finset.sum_le_sum fun k _ ↦ (integral_ditheredMatrixQuant_sub_mul_apply hR hB hX
            (a, k) (a, k)).2).trans_eq (by simp)) (sq_nonneg _)
    _ = (m : ℝ) * (quantStep R B ^ 2 / 4) * ∑ i : Fin p, ∑ a : Fin n, M i a ^ 2 := by
        simp_rw [← Finset.sum_mul, mul_comm]

/-- Exact midpoint expectation `𝔼[‖M * Q(0)‖_F²] = m * (Δ² / 4) * ‖M‖_F²`. -/
theorem integral_frobenius_mul_ditheredMatrixQuant_zero_sq {R : ℝ} {B p n m : ℕ}
    (hR : 0 < R) (hB : 1 ≤ B) (M : Matrix (Fin p) (Fin n) ℝ) :
    ∫ U, ‖M * ditheredMatrixQuant R B (0 : Matrix (Fin n) (Fin m) ℝ) U‖ ^ 2
      ∂matrixDitherMeasure n m = (m : ℝ) * (quantStep R B ^ 2 / 4) * ‖M‖ ^ 2 := by
  have hsub : (fun U ↦ ‖M * ditheredMatrixQuant R B (0 : Matrix (Fin n) (Fin m) ℝ) U‖ ^ 2) =
      fun U ↦ ‖M * (ditheredMatrixQuant R B (0 : Matrix (Fin n) (Fin m) ℝ) U - 0)‖ ^ 2 := by
    ext U; simp
  rw [hsub, integral_frobenius_mul_ditheredMatrixQuant_sub_sq hR hB (by simp [hR.le]) M,
    frobenius_sq_eq_sum_sq]
  have hdiag : ∀ a k, ∫ U, (ditheredMatrixQuant R B (0 : Matrix (Fin n) (Fin m) ℝ) U - 0) a k ^ 2
      ∂matrixDitherMeasure n m = quantStep R B ^ 2 / 4 := fun a k ↦ by
    simp_rw [show ∀ U, (ditheredMatrixQuant R B (0 : Matrix (Fin n) (Fin m) ℝ) U - 0) a k ^ 2 =
      quantStep R B ^ 2 / 4 from fun U ↦ by simpa using ditheredScalarQuant_zero_sq hR hB (U a k)]
    rw [integral_const, probReal_univ, one_smul]
  simp_rw [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.sum_mul, mul_comm]

/-- Expected squared Frobenius bound `𝔼[‖(Q(X) - X) * N‖_F²] ≤ n * (Δ² / 4) * ‖N‖_F²`. -/
theorem integral_frobenius_ditheredMatrixQuant_sub_mul_sq_le {R : ℝ} {B n m p : ℕ}
    {X : Matrix (Fin n) (Fin m) ℝ} (hR : 0 < R) (hB : 1 ≤ B) (hX : X.entryMaxNorm ≤ R)
    (N : Matrix (Fin m) (Fin p) ℝ) : ∫ U, ‖(ditheredMatrixQuant R B X U - X) * N‖ ^ 2
      ∂matrixDitherMeasure n m ≤ (n : ℝ) * (quantStep R B ^ 2 / 4) * ‖N‖ ^ 2 := by
  have hmp := measurePreserving_transpose_matrixDitherMeasure n m
  have h1 := integral_frobenius_mul_ditheredMatrixQuant_sub_sq_le hR hB
    (by simpa only [Matrix.entryMaxNorm_transpose] using hX : Xᵀ.entryMaxNorm ≤ R) Nᵀ
  rw [← hmp.integral_comp' (fun V ↦ ‖Nᵀ * (ditheredMatrixQuant R B Xᵀ V - Xᵀ)‖ ^ 2)] at h1
  simpa only [matrixTransposeMeasurableEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
    ditheredMatrixQuant_transpose_sub, ← Matrix.transpose_mul,
    Matrix.frobenius_norm_transpose] using h1

/-- Expected squared Frobenius quantization error `𝔼[‖Q(A) - A‖_F²] ≤ R² n d / (2 ^ B - 1)²`.
-/
theorem integral_frobenius_ditheredMatrixQuant_sub_sq_le {R : ℝ} {B n d : ℕ}
    {A : Matrix (Fin n) (Fin d) ℝ} (hR : 0 < R) (hB : 1 ≤ B) (hA : A.entryMaxNorm ≤ R) :
    ∫ U, ‖ditheredMatrixQuant R B A U - A‖ ^ 2 ∂matrixDitherMeasure n d ≤
      R ^ 2 * (n : ℝ) * (d : ℝ) / ((2 : ℝ) ^ B - 1) ^ 2 := by
  have h1 := integral_frobenius_mul_ditheredMatrixQuant_sub_sq_le hR hB hA (1 : Matrix (Fin n) _ ℝ)
  have hf1 : ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2 = (n : ℝ) := by
    rw [frobenius_sq_eq_sum_sq]; simp [Matrix.one_apply]
  rw [hf1, quantStep_sq_div_four] at h1; simpa only [Matrix.one_mul] using h1.trans_eq (by ring)

/-- Bit-budget threshold ensuring naive full-matrix quantization achieves expected squared
Frobenius error at most `ε`. -/
theorem integral_frobenius_ditheredMatrixQuant_sub_sq_le_eps {R ε : ℝ} {B n d : ℕ}
    {A : Matrix (Fin n) (Fin d) ℝ} (hR : 0 < R) (hε : 0 < ε) (hA : A.entryMaxNorm ≤ R)
    (hB_log : Real.logb 2 (R * Real.sqrt ((n : ℝ) * (d : ℝ) / ε) + 1) ≤ (B : ℝ)) :
    ∫ U, ‖ditheredMatrixQuant R B A U - A‖ ^ 2 ∂matrixDitherMeasure n d ≤ ε := by
  by_cases hnd : n = 0 ∨ d = 0
  · rcases hnd with rfl | rfl <;> simp [frobenius_sq_eq_sum_sq, hε.le]
  · push Not at hnd; obtain ⟨hn0, hd0⟩ := hnd
    have hnd_pos : 0 < (n : ℝ) * (d : ℝ) := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0))
      (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0))
    have hs : 0 < R * Real.sqrt ((n : ℝ) * (d : ℝ) / ε) :=
      mul_pos hR (Real.sqrt_pos.mpr (by positivity))
    have hB : 1 ≤ B := Nat.succ_le_of_lt (Nat.cast_pos.mp
      ((Real.logb_pos (by norm_num) (by linarith)).trans_le hB_log))
    have hpow : R * Real.sqrt ((n : ℝ) * (d : ℝ) / ε) + 1 ≤ (2 : ℝ) ^ B := by
      simpa only [Real.rpow_natCast] using
        (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (by linarith)).mp hB_log
    have hsq : R ^ 2 * ((n : ℝ) * (d : ℝ)) / ε ≤ ((2 : ℝ) ^ B - 1) ^ 2 :=
      (show R ^ 2 * ((n : ℝ) * (d : ℝ)) / ε = (R * Real.sqrt ((n : ℝ) * (d : ℝ) / ε)) ^ 2 by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; ring).trans_le
        (pow_le_pow_left₀ hs.le (by linarith) 2)
    refine (integral_frobenius_ditheredMatrixQuant_sub_sq_le hR hB hA).trans ?_
    rw [div_le_iff₀ (pow_pos (two_pow_sub_one_pos hB) 2)]; linarith [(div_le_iff₀ hε).mp hsq]

/-! ### 2. Unclipped uniform vector quantizer MSE -/
/-- Coordinatewise bound `|x i| ≤ R` from Euclidean norm bound `‖x‖ ≤ R`. -/
theorem abs_ofLp_le_of_norm_le {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hx : ‖x‖ ≤ R)
    (i : Fin d) : |x.ofLp i| ≤ R := by
  simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le x i).trans hx

/-- Expected squared Euclidean error `𝔼[‖Q_{R, B}(x) - x‖₂²] ≤ R² d / (2 ^ B - 1)²` for an
unclipped uniformly dithered vector quantizer. -/
theorem integral_ditheredVectorQuant_sub_sq_le {d B : ℕ} {R : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hR : 0 < R) (hB : 1 ≤ B) (hx : ‖x‖ ≤ R) :
    ∫ u, ‖WithLp.toLp 2 (ditheredVectorQuant R B x.ofLp u) - x‖ ^ 2 ∂vectorDitherMeasure d ≤
      R ^ 2 * (d : ℝ) / ((2 : ℝ) ^ B - 1) ^ 2 := by
  have hp : ∀ i : Fin d, MeasurePreserving (fun u : Fin d → ℝ ↦ u i)
      (vectorDitherMeasure d) unitUniformMeasure := fun i ↦ by
    rw [vectorDitherMeasure_def]; exact MeasureTheory.measurePreserving_eval _ i
  have hint : ∀ i : Fin d, Integrable (fun u : Fin d → ℝ ↦
      (ditheredScalarQuant R B (x.ofLp i) (u i) - x.ofLp i) ^ 2) (vectorDitherMeasure d) := fun i ↦
    (hp i).integrable_comp_of_integrable
      (g := fun w : ℝ ↦ (ditheredScalarQuant R B (x.ofLp i) w - x.ofLp i) ^ 2)
      (Integrable.of_bound (((measurable_ditheredScalarQuant_right R B _).sub_const _).pow_const
        2).aestronglyMeasurable (quantStep R B ^ 2) (Eventually.of_forall fun w ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _)
            (ditheredScalarQuant_mem_Icc_and_abs_sub_le hR hB (abs_ofLp_le_of_norm_le hx i)).2 2))
  simp_rw [show ∀ u : Fin d → ℝ, ‖WithLp.toLp 2 (ditheredVectorQuant R B x.ofLp u) - x‖ ^ 2 =
    ∑ i : Fin d, (ditheredScalarQuant R B (x.ofLp i) (u i) - x.ofLp i) ^ 2 from fun u ↦ by
      simp [EuclideanSpace.norm_sq_eq, sq_abs]]
  rw [integral_finsetSum _ fun i _ ↦ hint i]
  refine (Finset.sum_le_sum (g := fun _ : Fin d ↦ R ^ 2 / ((2 : ℝ) ^ B - 1) ^ 2) fun i _ ↦
    (integral_comp_measurePreserving (hp i)
      (g := fun w ↦ (ditheredScalarQuant R B (x.ofLp i) w - x.ofLp i) ^ 2) (by fun_prop)).trans_le
      (integral_ditheredScalarQuant_sub_sq_le hR hB (abs_ofLp_le_of_norm_le hx i))).trans_eq
      (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)

/-! ### 3. Clipped scalar and vector Gaussian quantization error bounds -/
/-- Range bound `|clippedDitheredScalarQuant t B y u| ≤ t` for `0 < t` and `1 ≤ B`. -/
theorem abs_clippedDitheredScalarQuant_le {t : ℝ} {B : ℕ} (ht : 0 < t) (hB : 1 ≤ B) (y u : ℝ) :
    |clippedDitheredScalarQuant t B y u| ≤ t := by
  rw [clippedDitheredScalarQuant_def]; split_ifs with hy hty
  · exact abs_le.mpr (ditheredScalarQuant_mem_Icc_and_abs_sub_le ht hB hy).1
  · exact (abs_of_pos ht).le
  · rw [abs_neg, abs_of_pos ht]

/-- Pointwise conditional expected squared error of `clippedDitheredScalarQuant t B y` over
`unitUniformMeasure`, decomposing into quantization variance plus squared clipping tail excess. -/
theorem integral_clippedDitheredScalarQuant_sub_sq_le_pointwise {t : ℝ} {B : ℕ} (ht : 0 < t)
    (hB : 1 ≤ B) (y : ℝ) : ∫ u, (clippedDitheredScalarQuant t B y u - y) ^ 2 ∂unitUniformMeasure ≤
      t ^ 2 / ((2 : ℝ) ^ B - 1) ^ 2 + (max (y - t) 0 ^ 2 + max (-y - t) 0 ^ 2) := by
  have hnonneg : 0 ≤ t ^ 2 / ((2 : ℝ) ^ B - 1) ^ 2 := by positivity
  by_cases hy : |y| ≤ t
  · obtain ⟨hy1, hy2⟩ := abs_le.mp hy
    rw [show (fun u ↦ (clippedDitheredScalarQuant t B y u - y) ^ 2) =
      fun u ↦ (ditheredScalarQuant t B y u - y) ^ 2 by ext u; simp [clippedDitheredScalarQuant_def,
        hy], max_eq_right (by linarith : y - t ≤ 0), max_eq_right (by linarith : -y - t ≤ 0)]
    simpa using integral_ditheredScalarQuant_sub_sq_le ht hB hy
  · by_cases hty : t < y
    · rw [show (fun u ↦ (clippedDitheredScalarQuant t B y u - y) ^ 2) = fun _ ↦ (t - y) ^ 2 by
        ext u; simp [clippedDitheredScalarQuant_def, hy, hty], integral_const, probReal_univ,
        one_smul, max_eq_left (by linarith : 0 ≤ y - t), max_eq_right (by linarith : -y - t ≤ 0)]
      linarith
    · have hy_lt : y < -t := by
        rcases le_or_gt 0 y with h0 | h0
        · exfalso; exact hy (by rw [abs_of_nonneg h0]; linarith)
        · rw [abs_of_neg h0] at hy; linarith
      rw [show (fun u ↦ (clippedDitheredScalarQuant t B y u - y) ^ 2) = fun _ ↦ (-t - y) ^ 2 by
        ext u; simp [clippedDitheredScalarQuant_def, hy, hty], integral_const, probReal_univ,
        one_smul, max_eq_right (by linarith : y - t ≤ 0), max_eq_left (by linarith : 0 ≤ -y - t)]
      linarith
private lemma integrable_max_linear_sq_gaussianReal (a b : ℝ) (v : ℝ≥0) :
    Integrable (fun z : ℝ ↦ max (a * z + b) 0 ^ 2) (gaussianReal 0 v) := by
  have hm : Measurable fun z : ℝ ↦ max (a * z + b) 0 ^ 2 := by fun_prop
  have hid : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 v) :=
    (ProbabilityTheory.memLp_id_gaussianReal 2).integrable_sq
  refine ((hid.const_mul (2 * a ^ 2)).add (integrable_const (2 * b ^ 2))).mono'
    hm.aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]; simp only [Pi.add_apply]
  rcases le_or_gt (a * z + b) 0 with h | h
  · rw [max_eq_right h]; nlinarith [sq_nonneg (a * z), sq_nonneg b]
  · rw [max_eq_left h.le]; nlinarith [sq_nonneg (a * z - b)]
private lemma integrable_clippedDitheredScalarQuant_sub_sq_gaussian {t : ℝ} {B : ℕ} (ht : 0 < t)
    (hB : 1 ≤ B) (v : ℝ≥0) : Integrable (fun q : ℝ × ℝ ↦
      (clippedDitheredScalarQuant t B q.1 q.2 - q.1) ^ 2) ((gaussianReal 0 v).prod
        unitUniformMeasure) := by
  have hm_f : Measurable fun q : ℝ × ℝ ↦ (clippedDitheredScalarQuant t B q.1 q.2 - q.1) ^ 2 :=
    ((measurable_clippedDitheredScalarQuant t B).sub measurable_fst).pow_const 2
  refine (((integrable_const (2 * t ^ 2)).add
    ((ProbabilityTheory.memLp_id_gaussianReal 2).integrable_sq.const_mul 2)).comp_fst
    unitUniformMeasure).mono' hm_f.aestronglyMeasurable (Eventually.of_forall fun q ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  change (clippedDitheredScalarQuant t B q.1 q.2 - q.1) ^ 2 ≤ 2 * t ^ 2 + 2 * q.1 ^ 2
  obtain ⟨hq1, hq2⟩ := abs_le.mp (abs_clippedDitheredScalarQuant_le ht hB q.1 q.2)
  nlinarith [sq_nonneg (clippedDitheredScalarQuant t B q.1 q.2 + q.1),
    sq_nonneg (clippedDitheredScalarQuant t B q.1 q.2)]
private lemma integral_stdGaussian_clip_eq_closed_form {t σ : ℝ} (hσ : 0 < σ) :
    2 * ∫ z, max (σ * z - t) 0 ^ 2 ∂gaussianReal 0 1 = 2 * σ ^ 2 *
      ((1 + (t / σ) ^ 2) * ProbabilityTheory.gaussianQ (t / σ) -
        (t / σ) * ProbabilityTheory.gaussianPDFReal 0 1 (t / σ)) := by
  set a := t / σ; have ht_eq : t = σ * a := (mul_div_cancel₀ t hσ.ne').symm
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hind : (fun z : ℝ ↦ gaussianPDFReal 0 1 z • max (σ * z - t) 0 ^ 2) =
      (Ioi a).indicator (fun z ↦ σ ^ 2 * ((z - a) ^ 2 * gaussianPDFReal 0 1 z)) := by
    ext z; simp only [smul_eq_mul, ht_eq]; by_cases hz : a < z
    · rw [indicator_of_mem hz, max_eq_left (by nlinarith : 0 ≤ σ * z - σ * a)]; ring
    · rw [indicator_of_notMem hz, max_eq_right (by nlinarith [le_of_not_gt hz] :
        σ * z - σ * a ≤ 0)]; ring
  rw [hind, integral_indicator measurableSet_Ioi, integral_const_mul]
  let g : ℝ → ℝ := fun z ↦ -(1 + a ^ 2) * gaussianQ z - (z - 2 * a) * gaussianPDFReal 0 1 z
  have hderiv : ∀ z ∈ Ici a, HasDerivAt g ((z - a) ^ 2 * gaussianPDFReal 0 1 z) z := fun z _ ↦ by
    have hφ := TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 z
    simp only [sub_zero, NNReal.coe_one, div_one] at hφ
    rw [show (z - a) ^ 2 * gaussianPDFReal 0 1 z = -(1 + a ^ 2) * -gaussianPDFReal 0 1 z -
      (1 * gaussianPDFReal 0 1 z + (z - 2 * a) * (-z * gaussianPDFReal 0 1 z)) by ring]
    exact ((ProbabilityTheory.hasDerivAt_gaussianQ z).const_mul (-(1 + a ^ 2))).sub
      (((hasDerivAt_id' z).sub_const (2 * a)).mul hφ)
  have htend_zφ := TauCeti.Probability.tendsto_mul_gaussianPDFReal_zero_one_cocompact.mono_left
    atTop_le_cocompact
  have htend_φ : Tendsto (gaussianPDFReal 0 1) atTop (𝓝 0) := squeeze_zero'
    (Eventually.of_forall fun z ↦ gaussianPDFReal_nonneg 0 1 z)
    ((eventually_ge_atTop (1 : ℝ)).mono fun z _ ↦ by nlinarith [gaussianPDFReal_nonneg 0 1 z])
    htend_zφ
  have htend : Tendsto g atTop (𝓝 0) := by
    have h3 := (ProbabilityTheory.tendsto_gaussianQ_atTop.const_mul (-(1 + a ^ 2))).sub
      (htend_zφ.sub (htend_φ.const_mul (2 * a)))
    rw [mul_zero, mul_zero, sub_zero, sub_zero] at h3; exact h3.congr fun z ↦ by dsimp [g]; ring
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
    (fun z _ ↦ mul_nonneg (sq_nonneg _) (gaussianPDFReal_nonneg 0 1 z)) htend]; simp only [g]; ring
/-- Closed-form `erfc` bound on the centered Gaussian clipping integral for `v ≤ R ^ 2 / m`. -/
theorem integral_gaussianReal_clip_excess_le_erfc {R t : ℝ} {m : ℕ} {v : ℝ≥0} (hR : 0 < R)
    (ht : 0 < t) (hm : 1 ≤ m) (hv : (v : ℝ) ≤ R ^ 2 / (m : ℝ)) :
    ∫ y, (max (y - t) 0 ^ 2 + max (-y - t) 0 ^ 2) ∂gaussianReal 0 v ≤
      (R ^ 2 / (m : ℝ) + t ^ 2) * TauCeti.Real.erfc (t * Real.sqrt m / (R * Real.sqrt 2)) -
        R * t * Real.sqrt 2 / Real.sqrt (Real.pi * m) *
          Real.exp (-(m : ℝ) * t ^ 2 / (2 * R ^ 2)) := by
  set σ₀ := Real.sqrt (v : ℝ); set σ := R / Real.sqrt (m : ℝ)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hsqrtm : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hσ : 0 < σ := div_pos hR hsqrtm
  have hσ2 : σ ^ 2 = R ^ 2 / (m : ℝ) := by rw [div_pow, Real.sq_sqrt hm_pos.le]
  have hσ_le : σ₀ ≤ σ := (Real.sqrt_le_sqrt hv).trans_eq
    (by rw [Real.sqrt_div (sq_nonneg R), Real.sqrt_sq hR.le])
  have hp_v : MeasurePreserving (fun z : ℝ ↦ σ₀ * z) (gaussianReal 0 1) (gaussianReal 0 v) := by
    refine ⟨by fun_prop, ?_⟩; rw [ProbabilityTheory.gaussianReal_map_const_mul]
    simp only [mul_zero, mul_one]; congr 1; ext; exact Real.sq_sqrt (NNReal.coe_nonneg v)
  have hp_neg : MeasurePreserving (fun z : ℝ ↦ -z) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨by fun_prop, by simpa using ProbabilityTheory.gaussianReal_map_neg (μ := 0) (v := 1)⟩
  have hi (c : ℝ) : Integrable (fun z : ℝ ↦ max (c * z - t) 0 ^ 2) (gaussianReal 0 1) := by
    simpa [sub_eq_add_neg] using integrable_max_linear_sq_gaussianReal c (-t) 1
  have h1 : ∫ y, (max (y - t) 0 ^ 2 + max (-y - t) 0 ^ 2) ∂gaussianReal 0 v =
      2 * ∫ z, max (σ₀ * z - t) 0 ^ 2 ∂gaussianReal 0 1 := by
    rw [← integral_comp_measurePreserving hp_v (g := fun y ↦ max (y - t) 0 ^ 2 +
      max (-y - t) 0 ^ 2) (by fun_prop), integral_add (hi σ₀) (by simpa [neg_mul] using hi (-σ₀)),
      ← integral_comp_measurePreserving hp_neg (g := fun z ↦ max (-(σ₀ * z) - t) 0 ^ 2)
      (by fun_prop)]; simp only [mul_neg, neg_neg, ← two_mul]
  have hmono : 2 * ∫ z, max (σ₀ * z - t) 0 ^ 2 ∂gaussianReal 0 1 ≤
      2 * ∫ z, max (σ * z - t) 0 ^ 2 ∂gaussianReal 0 1 := by
    refine mul_le_mul_of_nonneg_left (integral_mono (hi σ₀) (hi σ) fun z ↦ ?_) zero_le_two
    rcases le_or_gt z 0 with hz | hz
    · rw [max_eq_right (by nlinarith [Real.sqrt_nonneg (v : ℝ)] : σ₀ * z - t ≤ 0)]; simp
    · exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right 0 (by nlinarith)) 2
  rw [h1]; refine hmono.trans_eq ?_; rw [integral_stdGaussian_clip_eq_closed_form hσ,
    ProbabilityTheory.gaussianQ_eq_erfc_div_two, TauCeti.Probability.gaussianPDFReal_zero_one,
    show t / σ / Real.sqrt 2 = t * Real.sqrt m / (R * Real.sqrt 2) by
      rw [show σ = R / Real.sqrt m from rfl]; field_simp [hR.ne', hsqrtm.ne'],
    show -((t / σ) ^ 2 / 2) = -(m : ℝ) * t ^ 2 / (2 * R ^ 2) by
      rw [div_pow, hσ2]; field_simp [hR.ne', hm_pos.ne'],
    Real.sqrt_mul zero_le_two Real.pi, Real.sqrt_mul Real.pi_pos.le m,
    show σ = R / Real.sqrt m from rfl]
  field_simp [hR.ne', hm_pos.ne', hsqrtm.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne',
    (Real.sqrt_pos.mpr two_pos).ne']; ring_nf; rw [Real.sq_sqrt zero_le_two, Real.sq_sqrt hm_pos.le]
  ring
/-- Mills-ratio exponential upper bound on the centered Gaussian clipping integral. -/
theorem integral_gaussianReal_clip_excess_le_exp {R t : ℝ} {m : ℕ} {v : ℝ≥0} (hR : 0 < R)
    (ht : 0 < t) (hm : 1 ≤ m) (hv : (v : ℝ) ≤ R ^ 2 / (m : ℝ)) :
    ∫ y, (max (y - t) 0 ^ 2 + max (-y - t) 0 ^ 2) ∂gaussianReal 0 v ≤
      R ^ 3 * Real.sqrt 2 / ((m : ℝ) ^ (3 / 2 : ℝ) * t * Real.sqrt Real.pi) *
        Real.exp (-(m : ℝ) * t ^ 2 / (2 * R ^ 2)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hsqrtm : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  set a := t * Real.sqrt m / R; have ha : 0 < a := by positivity
  have hmills : TauCeti.Real.erfc (t * Real.sqrt m / (R * Real.sqrt 2)) ≤
      2 * ProbabilityTheory.gaussianPDFReal 0 1 a / a := by
    have hq := (ProbabilityTheory.mul_gaussianQ_lt_gaussianPDFReal a).le
    rw [ProbabilityTheory.gaussianQ_eq_erfc_div_two, show a / Real.sqrt 2 =
      t * Real.sqrt m / (R * Real.sqrt 2) by
        rw [show a = t * Real.sqrt m / R from rfl, div_div]] at hq
    rw [le_div_iff₀' ha]; linarith
  refine (integral_gaussianReal_clip_excess_le_erfc hR ht hm hv).trans
    ((sub_le_sub_right (mul_le_mul_of_nonneg_left hmills (by positivity)) _).trans_eq ?_)
  rw [TauCeti.Probability.gaussianPDFReal_zero_one, Real.sqrt_mul zero_le_two Real.pi,
    Real.sqrt_mul Real.pi_pos.le m, show -(a ^ 2 / 2) = -(m : ℝ) * t ^ 2 / (2 * R ^ 2) by
      rw [show a = t * Real.sqrt m / R from rfl, div_pow, mul_pow, Real.sq_sqrt hm_pos.le]
      field_simp [hR.ne'],
    show (m : ℝ) ^ (3 / 2 : ℝ) = (m : ℝ) * Real.sqrt (m : ℝ) by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hm_pos.le (by norm_num)]; norm_num,
    show a = t * Real.sqrt m / R from rfl]
  field_simp [hR.ne', ht.ne', hm_pos.ne', hsqrtm.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne',
    (Real.sqrt_pos.mpr two_pos).ne']; ring_nf; rw [Real.sq_sqrt zero_le_two]; ring
/-- Clipped uniformly dithered scalar quantizer MSE bound on `gaussianReal 0 v`. -/
theorem integral_clippedDitheredScalarQuant_gaussian_le {R t : ℝ} {B m : ℕ} {v : ℝ≥0}
    (hR : 0 < R) (ht : 0 < t) (hB : 1 ≤ B) (hm : 1 ≤ m) (hv : (v : ℝ) ≤ R ^ 2 / (m : ℝ)) :
    ∫ p, (clippedDitheredScalarQuant t B p.1 p.2 - p.1) ^ 2
      ∂((gaussianReal 0 v).prod unitUniformMeasure) ≤ t ^ 2 / ((2 : ℝ) ^ B - 1) ^ 2 +
        R ^ 3 * Real.sqrt 2 / ((m : ℝ) ^ (3 / 2 : ℝ) * t * Real.sqrt Real.pi) *
          Real.exp (-(m : ℝ) * t ^ 2 / (2 * R ^ 2)) := by
  have hprod_int := integrable_clippedDitheredScalarQuant_sub_sq_gaussian ht hB v
  have hint1 : Integrable (fun y : ℝ ↦ max (y - t) 0 ^ 2) (gaussianReal 0 v) := by
    simpa [sub_eq_add_neg] using integrable_max_linear_sq_gaussianReal 1 (-t) v
  have hint2 : Integrable (fun y : ℝ ↦ max (-y - t) 0 ^ 2) (gaussianReal 0 v) := by
    simpa [sub_eq_add_neg, neg_mul] using integrable_max_linear_sq_gaussianReal (-1) (-t) v
  have hint_max := hint1.add hint2; rw [MeasureTheory.integral_prod _ hprod_int]
  refine (integral_mono hprod_int.integral_prod_left
    (f := fun y ↦ ∫ u, (clippedDitheredScalarQuant t B y u - y) ^ 2 ∂unitUniformMeasure)
    (g := fun y ↦ t ^ 2 / ((2 : ℝ) ^ B - 1) ^ 2 + (max (y - t) 0 ^ 2 + max (-y - t) 0 ^ 2))
    ((integrable_const _).add hint_max)
    (integral_clippedDitheredScalarQuant_sub_sq_le_pointwise ht hB)).trans ?_
  rw [integral_add (f := fun _ ↦ t ^ 2 / ((2 : ℝ) ^ B - 1) ^ 2)
    (g := fun y ↦ max (y - t) 0 ^ 2 + max (-y - t) 0 ^ 2) (integrable_const _) hint_max,
    integral_const, probReal_univ, one_smul]
  linarith [integral_gaussianReal_clip_excess_le_exp hR ht hm hv]
/-- Marginal law `N(0, ‖x‖² / m)` of `(S *ᵥ x) i` under `leftSketchMeasure m d`. -/
theorem map_mulVec_apply_leftSketchMeasure {m d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    (leftSketchMeasure m d).map (fun S ↦ (S *ᵥ x.ofLp) i) = ProbabilityTheory.gaussianReal 0
      ⟨‖x‖ ^ 2 / (m : ℝ), div_nonneg (sq_nonneg ‖x‖) (Nat.cast_nonneg m)⟩ := by
  let B : Matrix (Fin d) (Fin 1) ℝ := Matrix.of fun j _ ↦ x.ofLp j
  let V : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ ‖x‖ ^ 2
  have hU : (((m : ℝ)⁻¹) • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (inv_nonneg.mpr (Nat.cast_nonneg m))
  have hmV : Bᵀ * B = V := by ext a b; simp only [B, V, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply, ← sq, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  have hV : V.PosSemidef := hmV ▸ by
    simpa only [Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosSemidef.one.conjTranspose_mul_mul_same B
  have hcomp : (fun S : Matrix (Fin m) (Fin d) ℝ ↦ (S *ᵥ x.ofLp) i) =
      (fun Y : Matrix (Fin m) (Fin 1) ℝ ↦ Y i 0) ∘
        fun S : Matrix (Fin m) (Fin d) ℝ ↦ (1 : Matrix (Fin m) (Fin m) ℝ) * S * B + 0 := by
    ext S; simp [B, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hm_aff : Measurable fun S : Matrix (Fin m) (Fin d) ℝ ↦
      (1 : Matrix (Fin m) (Fin m) ℝ) * S * B + 0 := by
    rw [Matrix.measurable_iff]; intro a b; simp only [Matrix.add_apply, Matrix.zero_apply, add_zero,
      Matrix.one_mul, Matrix.mul_apply]; fun_prop
  have hmap1 : (leftSketchMeasure m d).map
      (fun S : Matrix (Fin m) (Fin d) ℝ ↦ (1 : Matrix (Fin m) (Fin m) ℝ) * S * B + 0) =
      TauCeti.Probability.matrixNormalMeasure 0 (((m : ℝ)⁻¹) • 1) V := by
    rw [leftSketchMeasure_eq_matrixNormalMeasure,
      TauCeti.Probability.map_mul_mul_add_matrixNormalMeasure 0 hU Matrix.PosSemidef.one 1 B 0]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.one_mul, Matrix.transpose_one,
      Matrix.mul_one, hmV]
  have hmap2 : (TauCeti.Probability.matrixNormalMeasure 0 (((m : ℝ)⁻¹) • 1) V).map
      (fun Y : Matrix (Fin m) (Fin 1) ℝ ↦ Y i 0) = ProbabilityTheory.gaussianReal 0
        ⟨‖x‖ ^ 2 / (m : ℝ), div_nonneg (sq_nonneg ‖x‖) (Nat.cast_nonneg m)⟩ := by
    rw [TauCeti.Probability.map_apply_matrixNormalMeasure 0 hU hV i 0, Matrix.zero_apply]
    congr 1; ext; simp only [V, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte,
      smul_eq_mul, mul_one, Matrix.of_apply]; rw [Real.coe_toNNReal _ (by positivity)]
    exact (div_eq_inv_mul _ _).symm
  exact (congrArg (fun f ↦ (leftSketchMeasure m d).map f) hcomp).trans ((Measure.map_map
    (g := fun Y : Matrix (Fin m) (Fin 1) ℝ ↦ Y i 0) Matrix.measurable_apply hm_aff).symm.trans
    ((congrArg (Measure.map fun Y : Matrix (Fin m) (Fin 1) ℝ ↦ Y i 0) hmap1).trans hmap2))
/-- Vector Gaussian sketch quantization MSE bound for arbitrary clipping threshold `0 < t`. -/
theorem integral_clippedDitheredVectorQuant_leftSketch_le {m d B : ℕ} {R t : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hR : 0 < R) (ht : 0 < t) (hB : 1 ≤ B) (hm : 1 ≤ m)
    (hx : ‖x‖ ≤ R) :
    ∫ p, ‖WithLp.toLp 2 (clippedDitheredVectorQuant t B (p.1 *ᵥ x.ofLp) p.2) -
      WithLp.toLp 2 (p.1 *ᵥ x.ofLp)‖ ^ 2 ∂((leftSketchMeasure m d).prod (vectorDitherMeasure m)) ≤
      (m : ℝ) * t ^ 2 / ((2 : ℝ) ^ B - 1) ^ 2 +
        R ^ 3 * Real.sqrt 2 / (t * Real.sqrt (Real.pi * m)) *
          Real.exp (-(m : ℝ) * t ^ 2 / (2 * R ^ 2)) := by
  set v : ℝ≥0 := ⟨‖x‖ ^ 2 / (m : ℝ), div_nonneg (sq_nonneg ‖x‖) (Nat.cast_nonneg m)⟩
  have hv : (v : ℝ) ≤ R ^ 2 / (m : ℝ) :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg x) hx 2) (Nat.cast_nonneg m)
  have hp : ∀ i : Fin m, MeasurePreserving
      (Prod.map (fun S : Matrix (Fin m) (Fin d) ℝ ↦ (S *ᵥ x.ofLp) i) (fun u : Fin m → ℝ ↦ u i))
      ((leftSketchMeasure m d).prod (vectorDitherMeasure m))
      ((gaussianReal 0 v).prod unitUniformMeasure) := fun i ↦ MeasurePreserving.prod
    ⟨by simp only [Matrix.mulVec, dotProduct]; fun_prop, map_mulVec_apply_leftSketchMeasure x i⟩
    (by rw [vectorDitherMeasure_def]; exact MeasureTheory.measurePreserving_eval _ i)
  have hf_int := integrable_clippedDitheredScalarQuant_sub_sq_gaussian ht hB v
  have hint : ∀ i : Fin m, Integrable (fun p : Matrix (Fin m) (Fin d) ℝ × (Fin m → ℝ) ↦
      (clippedDitheredScalarQuant t B ((p.1 *ᵥ x.ofLp) i) (p.2 i) - (p.1 *ᵥ x.ofLp) i) ^ 2)
      ((leftSketchMeasure m d).prod (vectorDitherMeasure m)) := fun i ↦
    (hp i).integrable_comp_of_integrable hf_int
  simp_rw [show ∀ p : Matrix (Fin m) (Fin d) ℝ × (Fin m → ℝ),
    ‖WithLp.toLp 2 (clippedDitheredVectorQuant t B (p.1 *ᵥ x.ofLp) p.2) -
      WithLp.toLp 2 (p.1 *ᵥ x.ofLp)‖ ^ 2 = ∑ i : Fin m,
      (clippedDitheredScalarQuant t B ((p.1 *ᵥ x.ofLp) i) (p.2 i) - (p.1 *ᵥ x.ofLp) i) ^ 2
    from fun p ↦ by simp [EuclideanSpace.norm_sq_eq, sq_abs]]
  rw [integral_finsetSum _ fun i _ ↦ hint i]
  refine (Finset.sum_le_sum fun i _ ↦ (integral_comp_measurePreserving (hp i)
    (g := fun q : ℝ × ℝ ↦ (clippedDitheredScalarQuant t B q.1 q.2 - q.1) ^ 2)
    (((measurable_clippedDitheredScalarQuant t B).sub measurable_fst).pow_const 2)).trans_le
    (integral_clippedDitheredScalarQuant_gaussian_le hR ht hB hm hv)).trans_eq ?_
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    show (m : ℝ) ^ (3 / 2 : ℝ) = (m : ℝ) * Real.sqrt (m : ℝ) by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hm_pos.le (by norm_num)]; norm_num,
    Real.sqrt_mul Real.pi_pos.le m]
  field_simp [ht.ne', hm_pos.ne', (Real.sqrt_pos.mpr hm_pos).ne',
    (Real.sqrt_pos.mpr Real.pi_pos).ne', (two_pow_sub_one_pos hB).ne']

/-! ### 4. Gaussian equalization theorem, reconstruction inequality, and non-vacuity witness -/
/-- Dimension-independent expected squared quantization error after Gaussian sketching at
`t = R / √m` on `(leftSketchMeasure m d).prod (vectorDitherMeasure m)`. -/
theorem integral_clippedDitheredVectorQuant_leftSketch_sub_sq_le {m d B : ℕ} {R : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hR : 0 < R) (hm : 1 ≤ m) (hB : 1 ≤ B) (hx : ‖x‖ ≤ R) :
    ∫ p, ‖WithLp.toLp 2 (clippedDitheredVectorQuant (R / Real.sqrt m) B (p.1 *ᵥ x.ofLp) p.2) -
      WithLp.toLp 2 (p.1 *ᵥ x.ofLp)‖ ^ 2 ∂((leftSketchMeasure m d).prod (vectorDitherMeasure m)) ≤
      R ^ 2 / ((2 : ℝ) ^ B - 1) ^ 2 + R ^ 2 * Real.sqrt 2 / Real.sqrt (Real.pi * Real.exp 1) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hsqrtm : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hmt2 : (m : ℝ) * (R / Real.sqrt (m : ℝ)) ^ 2 = R ^ 2 := by
    rw [div_pow, Real.sq_sqrt hm_pos.le, mul_div_cancel₀ _ hm_pos.ne']
  have hexp : Real.exp (-(m : ℝ) * (R / Real.sqrt (m : ℝ)) ^ 2 / (2 * R ^ 2)) =
      (Real.sqrt (Real.exp 1))⁻¹ := by
    rw [show -(m : ℝ) * (R / Real.sqrt (m : ℝ)) ^ 2 / (2 * R ^ 2) = -((m : ℝ) *
      (R / Real.sqrt (m : ℝ)) ^ 2) / (2 * R ^ 2) by ring, hmt2, show -R ^ 2 / (2 * R ^ 2) =
      -(1 / 2 : ℝ) by field_simp [hR.ne'], Real.sqrt_eq_rpow, ← Real.exp_mul, one_mul, Real.exp_neg]
  refine (integral_clippedDitheredVectorQuant_leftSketch_le hR (div_pos hR hsqrtm) hB hm hx
    ).trans_eq ?_
  rw [hmt2, hexp, Real.sqrt_mul Real.pi_pos.le m, Real.sqrt_mul Real.pi_pos.le (Real.exp 1)]
  field_simp [hR.ne', hsqrtm.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne',
    (Real.sqrt_pos.mpr (Real.exp_pos 1)).ne', (two_pow_sub_one_pos hB).ne']
/-- Transpose-transported Gaussian equalization bound on `scaledSketchMeasure d m`. -/
theorem integral_clippedDitheredVectorQuant_scaledSketch_transpose_sub_sq_le {d m B : ℕ} {R : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hR : 0 < R) (hm : 1 ≤ m) (hB : 1 ≤ B) (hx : ‖x‖ ≤ R) :
    ∫ p, ‖WithLp.toLp 2 (clippedDitheredVectorQuant (R / Real.sqrt m) B (p.1ᵀ *ᵥ x.ofLp) p.2) -
      WithLp.toLp 2 (p.1ᵀ *ᵥ x.ofLp)‖ ^ 2 ∂((scaledSketchMeasure d m).prod (vectorDitherMeasure m))
      ≤ R ^ 2 / ((2 : ℝ) ^ B - 1) ^ 2 + R ^ 2 * Real.sqrt 2 / Real.sqrt (Real.pi * Real.exp 1) := by
  let e := (matrixTransposeMeasurableEquiv d m).prodCongr (MeasurableEquiv.refl (Fin m → ℝ))
  have hmp : MeasurePreserving e ((scaledSketchMeasure d m).prod (vectorDitherMeasure m))
      ((leftSketchMeasure m d).prod (vectorDitherMeasure m)) := MeasurePreserving.prod
    ⟨(matrixTransposeMeasurableEquiv d m).measurable, map_transpose_scaledSketchMeasure d m⟩
    (MeasurePreserving.id _)
  exact (hmp.integral_comp' (fun q : Matrix (Fin m) (Fin d) ℝ × (Fin m → ℝ) ↦
    ‖WithLp.toLp 2 (clippedDitheredVectorQuant (R / Real.sqrt m) B (q.1 *ᵥ x.ofLp) q.2) -
      WithLp.toLp 2 (q.1 *ᵥ x.ofLp)‖ ^ 2)).trans_le
    (integral_clippedDitheredVectorQuant_leftSketch_sub_sq_le hR hm hB hx)
private lemma dotProduct_transpose_mulVec {m d : ℕ} (S : Matrix (Fin m) (Fin d) ℝ)
    (u : Fin m → ℝ) (v : Fin d → ℝ) : (Sᵀ *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (S *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Exact algebraic decomposition of the sketch-transpose reconstruction residual `‖Sᵀ q - x‖₂²`. -/
theorem norm_transpose_mulVec_sub_sq {m d : ℕ} (S : Matrix (Fin m) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (q : EuclideanSpace ℝ (Fin m)) :
    ‖(WithLp.toLp 2 (Sᵀ *ᵥ q.ofLp) : EuclideanSpace ℝ (Fin d)) - x‖ ^ 2 =
      ‖q - WithLp.toLp 2 (S *ᵥ x.ofLp)‖ ^ 2 + ‖(WithLp.toLp 2 (Sᵀ *ᵥ q.ofLp) :
        EuclideanSpace ℝ (Fin d))‖ ^ 2 - ‖q‖ ^ 2 + ‖x‖ ^ 2 -
        ‖(WithLp.toLp 2 (S *ᵥ x.ofLp) : EuclideanSpace ℝ (Fin m))‖ ^ 2 := by
  have hdot : ∑ j : Fin d, (Sᵀ *ᵥ q.ofLp) j * x.ofLp j = ∑ i : Fin m, q.ofLp i * (S *ᵥ x.ofLp) i :=
    dotProduct_transpose_mulVec S q.ofLp x.ofLp
  have hexp_sq {ι : Type} [Fintype ι] (u v : ι → ℝ) :
      ∑ k : ι, (u k - v k) ^ 2 = ∑ k, u k ^ 2 - 2 * ∑ k, u k * v k + ∑ k, v k ^ 2 := by
    simp_rw [show ∀ k, (u k - v k) ^ 2 = u k ^ 2 - 2 * (u k * v k) + v k ^ 2 from fun _ ↦ by ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [EuclideanSpace.norm_sq_eq, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  linarith [hexp_sq (Sᵀ *ᵥ q.ofLp) (fun j ↦ x.ofLp j), hexp_sq (fun i ↦ q.ofLp i) (S *ᵥ x.ofLp)]
/-- Deterministic sketch-transpose reconstruction error bound for `q = Q(S x)` at `t = R / √m`. -/
theorem reconstruction_clippedDitheredVectorQuant_sub_sq_le {m d B : ℕ} {R : ℝ}
    (S : Matrix (Fin m) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) (u : Fin m → ℝ)
    (hR : 0 < R) (hm : 1 ≤ m) (hB : 1 ≤ B) (hx : ‖x‖ ≤ R) :
    let q : EuclideanSpace ℝ (Fin m) :=
      WithLp.toLp 2 (clippedDitheredVectorQuant (R / Real.sqrt m) B (S *ᵥ x.ofLp) u)
    ‖(WithLp.toLp 2 (Sᵀ *ᵥ q.ofLp) : EuclideanSpace ℝ (Fin d)) - x‖ ^ 2 ≤
      ‖q - WithLp.toLp 2 (S *ᵥ x.ofLp)‖ ^ 2 +
        R ^ 2 * (‖S.toEuclideanLin.toContinuousLinearMap‖ ^ 2 + 1) := by
  intro q; have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have ht : 0 < R / Real.sqrt (m : ℝ) := div_pos hR (Real.sqrt_pos.mpr hm_pos)
  have hq_sq : ‖q‖ ^ 2 ≤ R ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; refine (Finset.sum_le_sum (g := fun _ : Fin m ↦ R ^ 2 / (m : ℝ))
      fun i _ ↦ ?_).trans_eq (by simp [mul_div_cancel₀ _ hm_pos.ne'])
    rw [Real.norm_eq_abs]; simp only [q, clippedDitheredVectorQuant_apply]
    exact (pow_le_pow_left₀ (abs_nonneg _) (abs_clippedDitheredScalarQuant_le ht hB _ _)
      2).trans_eq (by rw [div_pow, Real.sq_sqrt hm_pos.le])
  set w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Sᵀ *ᵥ q.ofLp)
  have hw_le : ‖w‖ ≤ ‖S.toEuclideanLin.toContinuousLinearMap‖ * ‖q‖ := by
    by_cases hw0 : ‖w‖ = 0; · rw [hw0]; positivity
    · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
      have hSw : (S.toEuclideanLin.toContinuousLinearMap w).ofLp = S *ᵥ w.ofLp :=
        Matrix.ofLp_toLpLin 2 2 S w
      have hid : ‖w‖ ^ 2 = ⟪q, S.toEuclideanLin.toContinuousLinearMap w⟫ := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
          EuclideanSpace.inner_eq_star_dotProduct, star_trivial, star_trivial, hSw]
        exact (dotProduct_transpose_mulVec S q.ofLp w.ofLp).trans (dotProduct_comm _ _)
      have hpair : ‖w‖ ^ 2 ≤ ‖q‖ * (‖S.toEuclideanLin.toContinuousLinearMap‖ * ‖w‖) :=
        hid ▸ (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
          (S.toEuclideanLin.toContinuousLinearMap.le_opNorm w) (norm_nonneg q))
      exact le_of_mul_le_mul_right (by linarith [sq ‖w‖]) hw_pos
  have hw_sq : ‖w‖ ^ 2 ≤ ‖S.toEuclideanLin.toContinuousLinearMap‖ ^ 2 * R ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg w) hw_le 2).trans
      (by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hq_sq (sq_nonneg _))
  rw [norm_transpose_mulVec_sub_sq S x q]; nlinarith [pow_le_pow_left₀ (norm_nonneg x) hx 2,
    sq_nonneg ‖q‖, sq_nonneg ‖(WithLp.toLp 2 (S *ᵥ x.ofLp) : EuclideanSpace ℝ (Fin m))‖]
/-- Concrete non-vacuity witness at `d = 2`, `m = 2`, `R = 1`, `B = 4` on `![3 / 5, 4 / 5]`. -/
theorem exists_fin_two_gaussianEqualization_witness : ∃ x : EuclideanSpace ℝ (Fin 2),
    x ≠ 0 ∧ ‖x‖ = 1 ∧ ∫ p, ‖WithLp.toLp 2 (clippedDitheredVectorQuant (1 / Real.sqrt 2) 4
      (p.1 *ᵥ x.ofLp) p.2) - WithLp.toLp 2 (p.1 *ᵥ x.ofLp)‖ ^ 2 ∂((leftSketchMeasure 2 2).prod
        (vectorDitherMeasure 2)) ≤ 1 / 225 + Real.sqrt 2 / Real.sqrt (Real.pi * Real.exp 1) := by
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 5, 4 / 5]
  have hx_ne : x ≠ 0 := by intro h; have h0 : x.ofLp 0 = 0 := by simp [h]
                           norm_num [x] at h0
  have hx_norm : ‖x‖ = 1 := by
    have hsq : ‖x‖ ^ 2 = 1 := by simp [x, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
    nlinarith [norm_nonneg x]
  refine ⟨x, hx_ne, hx_norm, ?_⟩; simpa [show ((2 : ℝ) ^ (4 : ℕ) - 1) ^ 2 = 225 by norm_num] using
    integral_clippedDitheredVectorQuant_leftSketch_sub_sq_le (m := 2) (B := 4) (R := 1)
      one_pos (by decide) (by decide) hx_norm.le
end Papers.arxiv_2310_11028

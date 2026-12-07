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

public import Papers.arxiv_2310_11028.Defs
public import Papers.arxiv_2310_11028.GaussianEqualization
public import Papers.arxiv_2310_11028.Preliminaries
public import Papers.arxiv_2310_11028.DynamicRange
public import Papers.arxiv_2310_11028.SketchedLeastSquares

import PaperLib.NumericalAnalysis.LinearAlgebra.LowRankPreconditioning
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Abel
import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Randomized LPLR Approximation Error Analysis (`arXiv:2310.11028v1`)

Expected squared Frobenius approximation-error bounds for randomized low-precision low-rank
(`LPLR`) matrix factorization over Gaussian right-sketching and independent uniform matrix
dithering, proved under standard Lean axioms.

## Main declarations
- `lplrPaperBitBudgetB1`, `lplrPaperBitBudgetB'`, `lplrRepairedBitBudgetB1`,
  `lplrRepairedBitBudgetB'`, `lplrMeasure`, `lplrUnsaturatedEvent`,
  `measurableSet_lplrUnsaturatedEvent`: bit-budget thresholds, joint law, and unsaturation event.
- `integrable_indicator_lplrUnsaturatedEvent_sub_sq`, `lplr_unsaturated_four_term_le`,
  `lplr_first_quant_error_term_le`, `lplr_second_quant_error_term_le`,
  `lplr_cross_quant_error_term_le`, `lplr_unsaturated_error_of_first_bit_budget`,
  `lplr_unsaturated_error_repaired`: four-term decomposition and `3 * ε / 4` unsaturated bound.
- `integrable_lplrFactorization_sub_sq`, `lplr_approximation_error_formal_repaired`,
  `exists_const_lplr_approximation_error_formal_repaired`,
  `lplr_approximation_error_square_fullRank`, `lplr_approximation_error_repaired_budgets`,
  `lplr_approximation_error_informal_corollary`, `HasBoundedRowNorms.of_entryMaxNorm_le`,
  `lplr_approximation_error_bounded_entries`, `exists_lplr_repaired_intended_domain_witness`,
  `exists_lplr_bounded_entries_witness`, `exists_lplr_repaired_budgets_witness`:
  unconditional `(1 + δ) ‖A_k - A‖_F² + ε` bounds, bounded-entry specialization, and concrete
  `64 × 64` and `256 × 256` full-rank non-vacuity witnesses.

## Source correspondence
- `\label{sec:approximation-error-analysis}`,
  `\label{subapp:derivation-informal-version-lplr-approx-result}` (`arXiv:2310.11028v1`):
  `lplr_approximation_error_repaired_budgets`, `lplr_approximation_error_informal_corollary`,
  `HasBoundedRowNorms.of_entryMaxNorm_le`, `lplr_approximation_error_bounded_entries`,
  `exists_lplr_bounded_entries_witness`, `exists_lplr_repaired_budgets_witness`.
- `\label{app:lplr-approximation-error-analysis}`,
  `\label{eq:upper-bound-term-T6}` (`arXiv:2310.11028v1`): Section 1–3 declarations.
- `\label{subapp:lplr-approximation-result}`,
  `\label{eq:lplr-approximation-error-step-1}` (`arXiv:2310.11028v1`): Section 4 declarations.

## Formalization Notes
- `\label{lem:lplr-approximation-result-quantizers-unsaturated}` and
  `\label{thm:lplr-approximation-error-formal}` (`arXiv:2310.11028v1`, lines 2004–2328) inherit
  the statement discrepancies of `\label{lem:max-norm-second-quantizer-input}` (`m ≤ A.rank`,
  aspect ratio `A.rank / m`, and `n × m` error operator norm) and
  `\label{lem:least-squares-error-sketched-quantized}` (variance scaling as `m k / (m - k - 1)`).
  Replacing `B₁`, `B₂`, `R_{Q'}`, `B'` by their repaired forms with `ε ≤ 4 n k R² / (m - k - 1)`
  yields `lplr_unsaturated_error_repaired` and `lplr_approximation_error_formal_repaired`.
-/
public section
namespace Papers.arxiv_2310_11028
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Matrix Matrix.Norms.Frobenius

private lemma frobenius_sq_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (sq _).symm

/-! ### 1. Bit-budget parameters, joint law, and unsaturation event -/

/-- Unrepaired first-quantizer bit-budget expression `B₁` from the paper statement. -/
noncomputable def lplrPaperBitBudgetB1 {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (k m : ℕ)
    (R ε : ℝ) : ℝ :=
  Real.logb 2 (2 * R * truncCondNumber A k * Real.sqrt (2 * (n : ℝ)) /
    Real.sqrt (ε * (sketchAspectRatio d m - 1 - 1 / (m : ℝ))) *
    Real.sqrt (Real.log (16 * R ^ 2 * (n : ℝ) ^ 2 * (m : ℝ) / ε)) + 1)
theorem lplrPaperBitBudgetB1_def {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (k m : ℕ) (R ε : ℝ) :
    lplrPaperBitBudgetB1 A k m R ε = Real.logb 2 (2 * R * truncCondNumber A k *
      Real.sqrt (2 * (n : ℝ)) / Real.sqrt (ε * (sketchAspectRatio d m - 1 - 1 / (m : ℝ))) *
      Real.sqrt (Real.log (16 * R ^ 2 * (n : ℝ) ^ 2 * (m : ℝ) / ε)) + 1) := by rfl
/-- Unrepaired second-quantizer bit-budget expression `B'` from the paper statement. -/
noncomputable def lplrPaperBitBudgetB' {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (k m : ℕ)
    (R ε : ℝ) : ℝ :=
  Real.logb 2 (4 * R * lplrPaperKappa A k m R ε /
    (Real.sqrt (sketchAspectRatio d m) - 1 - lplrTailParam n m R ε) *
    Real.sqrt ((n : ℝ) * (d : ℝ) / ε) + 1)
theorem lplrPaperBitBudgetB'_def {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (k m : ℕ) (R ε : ℝ) :
    lplrPaperBitBudgetB' A k m R ε = Real.logb 2 (4 * R * lplrPaperKappa A k m R ε /
      (Real.sqrt (sketchAspectRatio d m) - 1 - lplrTailParam n m R ε) *
      Real.sqrt ((n : ℝ) * (d : ℝ) / ε) + 1) := by rfl
/-- Repaired first-quantizer bit-budget threshold `B₁` bounding the sketched least-squares
quantization variance term by `ε / 4`. -/
noncomputable def lplrRepairedBitBudgetB1 (R : ℝ) (n k m : ℕ) (ε : ℝ) : ℝ :=
  Real.logb 2 (2 * R * Real.sqrt (2 * (n : ℝ) * (k : ℝ) / (ε * ((m : ℝ) - (k : ℝ) - 1)) *
    Real.log (16 * R ^ 2 * (n : ℝ) ^ 2 * (m : ℝ) / ε)) + 1)
theorem lplrRepairedBitBudgetB1_def (R : ℝ) (n k m : ℕ) (ε : ℝ) :
    lplrRepairedBitBudgetB1 R n k m ε =
      Real.logb 2 (2 * R * Real.sqrt (2 * (n : ℝ) * (k : ℝ) / (ε * ((m : ℝ) - (k : ℝ) - 1)) *
        Real.log (16 * R ^ 2 * (n : ℝ) ^ 2 * (m : ℝ) / ε)) + 1) := by rfl
/-- Repaired second-quantizer bit-budget threshold `B'` bounding the second-factor quantization
variance term by `ε / 4`. -/
noncomputable def lplrRepairedBitBudgetB' {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (m : ℕ)
    (R ε : ℝ) : ℝ :=
  Real.logb 2 (4 * R * A.rankCondNumber /
    (Real.sqrt ((A.rank : ℝ) / (m : ℝ)) - 1 - lplrTailParam n m R ε) *
    Real.sqrt ((n : ℝ) * (d : ℝ) / ε) + 1)
theorem lplrRepairedBitBudgetB'_def {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (m : ℕ) (R ε : ℝ) :
    lplrRepairedBitBudgetB' A m R ε = Real.logb 2 (4 * R * A.rankCondNumber /
      (Real.sqrt ((A.rank : ℝ) / (m : ℝ)) - 1 - lplrTailParam n m R ε) *
      Real.sqrt ((n : ℝ) * (d : ℝ) / ε) + 1) := by rfl
/-- Joint probability law on `(S, (U₁, U₂))` for randomized `LPLR` factorization. -/
noncomputable def lplrMeasure (n d m : ℕ) :
    Measure (Matrix (Fin d) (Fin m) ℝ × Matrix (Fin n) (Fin m) ℝ × Matrix (Fin m) (Fin d) ℝ) :=
  (scaledSketchMeasure d m).prod ((matrixDitherMeasure n m).prod (matrixDitherMeasure m d))
theorem lplrMeasure_def (n d m : ℕ) : lplrMeasure n d m = (scaledSketchMeasure d m).prod
    ((matrixDitherMeasure n m).prod (matrixDitherMeasure m d)) := by rfl
/-- `lplrMeasure n d m` is a probability measure. -/
instance instIsProbabilityMeasureLplrMeasure (n d m : ℕ) :
    IsProbabilityMeasure (lplrMeasure n d m) := by rw [lplrMeasure_def]; infer_instance
/-- Joint unsaturation event on `(S, U₁)` requiring both `(A * S).entryMaxNorm ≤ R₁` and
`((Q_{R₁, B₁}(A * S; U₁))† * A).entryMaxNorm ≤ R₂`. -/
def lplrUnsaturatedEvent {n d m : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (R₁ : ℝ) (B₁ : ℕ) (R₂ : ℝ) :
    Set (Matrix (Fin d) (Fin m) ℝ × Matrix (Fin n) (Fin m) ℝ) :=
  {z | (A * z.1).entryMaxNorm ≤ R₁ ∧
    ((ditheredMatrixQuant R₁ B₁ (A * z.1) z.2).pinv * A).entryMaxNorm ≤ R₂}
theorem lplrUnsaturatedEvent_def {n d m : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (R₁ : ℝ) (B₁ : ℕ)
    (R₂ : ℝ) : lplrUnsaturatedEvent (m := m) A R₁ B₁ R₂ = {z | (A * z.1).entryMaxNorm ≤ R₁ ∧
      ((ditheredMatrixQuant R₁ B₁ (A * z.1) z.2).pinv * A).entryMaxNorm ≤ R₂} := by rfl
/-- Membership characterization for `lplrUnsaturatedEvent`. -/
@[simp] theorem mem_lplrUnsaturatedEvent {n d m : ℕ} {A : Matrix (Fin n) (Fin d) ℝ} {R₁ : ℝ}
    {B₁ : ℕ} {R₂ : ℝ} {z : Matrix (Fin d) (Fin m) ℝ × Matrix (Fin n) (Fin m) ℝ} :
    z ∈ lplrUnsaturatedEvent A R₁ B₁ R₂ ↔ (A * z.1).entryMaxNorm ≤ R₁ ∧
      ((ditheredMatrixQuant R₁ B₁ (A * z.1) z.2).pinv * A).entryMaxNorm ≤ R₂ := Iff.rfl

private lemma measurable_matMul {a b c : ℕ} {α : Type*} [MeasurableSpace α]
    {f : α → Matrix (Fin a) (Fin b) ℝ} {g : α → Matrix (Fin b) (Fin c) ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun x ↦ f x * g x := by
  rw [Matrix.measurable_iff]; intro i j; simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun k _ ↦
    (Matrix.measurable_apply.comp hf).mul (Matrix.measurable_apply.comp hg)
private lemma measurable_matSub {a b : ℕ} {α : Type*} [MeasurableSpace α]
    {f g : α → Matrix (Fin a) (Fin b) ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x ↦ f x - g x := by
  rw [Matrix.measurable_iff]; intro i j; simp only [Matrix.sub_apply]
  exact (Matrix.measurable_apply.comp hf).sub (Matrix.measurable_apply.comp hg)
private lemma measurable_frobenius_sq {a b : ℕ} {α : Type*} [MeasurableSpace α]
    {f : α → Matrix (Fin a) (Fin b) ℝ} (hf : Measurable f) : Measurable fun x ↦ ‖f x‖ ^ 2 := by
  simp_rw [frobenius_sq_eq_sum_sq]; exact Finset.measurable_sum _ fun i _ ↦
    Finset.measurable_sum _ fun j _ ↦ (Matrix.measurable_apply.comp hf).pow_const 2
/-- The joint unsaturation event `lplrUnsaturatedEvent A R₁ B₁ R₂` is Borel measurable. -/
theorem measurableSet_lplrUnsaturatedEvent {n d m : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (R₁ : ℝ) (B₁ : ℕ) (R₂ : ℝ) : MeasurableSet (lplrUnsaturatedEvent (m := m) A R₁ B₁ R₂) := by
  have hm_AS : Measurable fun z : Matrix (Fin d) (Fin m) ℝ × Matrix (Fin n) (Fin m) ℝ ↦ A * z.1 :=
    measurable_matMul measurable_const measurable_fst
  have hm_L := (measurable_ditheredMatrixQuant R₁ B₁).comp (hm_AS.prodMk measurable_snd)
  have hm_W := measurable_matMul (Matrix.measurable_pinv.comp hm_L) (measurable_const (a := A))
  exact (measurableSet_le (Matrix.continuous_entryMaxNorm.measurable.comp hm_AS)
    measurable_const).inter
    (measurableSet_le (Matrix.continuous_entryMaxNorm.measurable.comp hm_W) measurable_const)

/-! ### 2. Boundedness, integrability, and four-term unsaturated error decomposition -/

private lemma frobenius_ditheredMatrixQuant_sq_le {a b B : ℕ} {R : ℝ} (hR : 0 < R) (hB : 1 ≤ B)
    {X : Matrix (Fin a) (Fin b) ℝ} (hX : X.entryMaxNorm ≤ R) (U : Matrix (Fin a) (Fin b) ℝ) :
    ‖ditheredMatrixQuant R B X U‖ ^ 2 ≤ (a : ℝ) * (b : ℝ) * R ^ 2 := by
  rw [frobenius_sq_eq_sum_sq]
  refine (Finset.sum_le_sum (g := fun _ : Fin a ↦ (b : ℝ) * R ^ 2) fun i _ ↦ ?_).trans_eq
    (by simp [mul_assoc])
  refine (Finset.sum_le_sum (g := fun _ : Fin b ↦ R ^ 2) fun j _ ↦ ?_).trans_eq (by simp)
  rw [ditheredMatrixQuant_apply, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr
    (ditheredScalarQuant_mem_Icc_and_abs_sub_le (u := U i j) hR hB
      ((Matrix.abs_entry_le_entryMaxNorm X i j).trans hX)).1) 2
private lemma frobenius_unsaturated_error_sq_le {n d m B₁ B₂ : ℕ} {R₁ R₂ : ℝ}
    {A : Matrix (Fin n) (Fin d) ℝ} (hR₁ : 0 < R₁) (hB₁ : 1 ≤ B₁) (hR₂ : 0 < R₂) (hB₂ : 1 ≤ B₂)
    {S : Matrix (Fin d) (Fin m) ℝ} {U₁ : Matrix (Fin n) (Fin m) ℝ} (h₁ : (A * S).entryMaxNorm ≤ R₁)
    (h₂ : ((ditheredMatrixQuant R₁ B₁ (A * S) U₁).pinv * A).entryMaxNorm ≤ R₂)
    (U₂ : Matrix (Fin m) (Fin d) ℝ) :
    ‖ditheredMatrixQuant R₁ B₁ (A * S) U₁ *
        ditheredMatrixQuant R₂ B₂ ((ditheredMatrixQuant R₁ B₁ (A * S) U₁).pinv * A) U₂ - A‖ ^ 2 ≤
      2 * ((n : ℝ) * (m : ℝ) * R₁ ^ 2) * ((m : ℝ) * (d : ℝ) * R₂ ^ 2) + 2 * ‖A‖ ^ 2 := by
  set L := ditheredMatrixQuant R₁ B₁ (A * S) U₁
  set R_mat := ditheredMatrixQuant R₂ B₂ (L.pinv * A) U₂
  have hmul : ‖L * R_mat‖ ^ 2 ≤ ‖L‖ ^ 2 * ‖R_mat‖ ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (Matrix.frobenius_norm_mul L R_mat) 2
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (L * R_mat) A) 2
  have hprod := mul_le_mul (frobenius_ditheredMatrixQuant_sq_le hR₁ hB₁ h₁ U₁)
    (frobenius_ditheredMatrixQuant_sq_le hR₂ hB₂ h₂ U₂) (sq_nonneg _) (by positivity)
  nlinarith [sq_nonneg (‖L * R_mat‖ - ‖A‖)]
private lemma measurable_indicator_lplrUnsaturatedEvent {n d m B₁ B₂ : ℕ}
    (A : Matrix (Fin n) (Fin d) ℝ) (R₁ R₂ : ℝ) :
    Measurable fun w : Matrix (Fin d) (Fin m) ℝ × Matrix (Fin n) (Fin m) ℝ ×
        Matrix (Fin m) (Fin d) ℝ ↦ (lplrUnsaturatedEvent A R₁ B₁ R₂).indicator
        (fun z ↦ ‖ditheredMatrixQuant R₁ B₁ (A * z.1) z.2 *
          ditheredMatrixQuant R₂ B₂ ((ditheredMatrixQuant R₁ B₁ (A * z.1) z.2).pinv * A) w.2.2 -
            A‖ ^ 2) (w.1, w.2.1) := by
  have hm_AS : Measurable fun w : Matrix (Fin d) (Fin m) ℝ × Matrix (Fin n) (Fin m) ℝ ×
      Matrix (Fin m) (Fin d) ℝ ↦ A * w.1 := measurable_matMul measurable_const measurable_fst
  have hm_L := (measurable_ditheredMatrixQuant R₁ B₁).comp
    (hm_AS.prodMk (measurable_fst.comp measurable_snd))
  have hm_R := (measurable_ditheredMatrixQuant R₂ B₂).comp ((measurable_matMul
    (Matrix.measurable_pinv.comp hm_L) (measurable_const (a := A))).prodMk
    (measurable_snd.comp measurable_snd))
  have hm_raw := measurable_frobenius_sq
    (measurable_matSub (measurable_matMul hm_L hm_R) (measurable_const (a := A)))
  convert hm_raw.indicator ((measurableSet_lplrUnsaturatedEvent (m := m) A R₁ B₁ R₂).preimage
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd))) using 1
  ext w; by_cases hw : (w.1, w.2.1) ∈ lplrUnsaturatedEvent A R₁ B₁ R₂ <;> simp [hw]
/-- Integrability of the indicator-restricted squared Frobenius error of unsaturated `LPLR`
factorization over `lplrMeasure n d m`. -/
theorem integrable_indicator_lplrUnsaturatedEvent_sub_sq {n d m B₁ B₂ : ℕ} {R₁ R₂ : ℝ}
    (A : Matrix (Fin n) (Fin d) ℝ) (hR₁ : 0 < R₁) (hB₁ : 1 ≤ B₁) (hR₂ : 0 < R₂) (hB₂ : 1 ≤ B₂) :
    Integrable (fun w ↦ (lplrUnsaturatedEvent A R₁ B₁ R₂).indicator
        (fun z ↦ ‖ditheredMatrixQuant R₁ B₁ (A * z.1) z.2 *
          ditheredMatrixQuant R₂ B₂ ((ditheredMatrixQuant R₁ B₁ (A * z.1) z.2).pinv * A) w.2.2 -
            A‖ ^ 2) (w.1, w.2.1)) (lplrMeasure n d m) := by
  refine Integrable.of_bound
    (measurable_indicator_lplrUnsaturatedEvent A R₁ R₂).aestronglyMeasurable
    (2 * ((n : ℝ) * (m : ℝ) * R₁ ^ 2) * ((m : ℝ) * (d : ℝ) * R₂ ^ 2) + 2 * ‖A‖ ^ 2)
    (Eventually.of_forall fun w ↦ ?_)
  rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)]
  by_cases hw : (w.1, w.2.1) ∈ lplrUnsaturatedEvent A R₁ B₁ R₂
  · rw [Set.indicator_of_mem hw]
    exact frobenius_unsaturated_error_sq_le hR₁ hB₁ hR₂ hB₂ hw.1 hw.2 _
  · rw [Set.indicator_of_notMem hw]; positivity
private lemma integrable_frobenius_mul_scaledSketchMeasure {n d m : ℕ}
    (A : Matrix (Fin n) (Fin d) ℝ) :
    Integrable (fun S ↦ ‖A * S‖ ^ 2) (scaledSketchMeasure d m) := by
  simp_rw [frobenius_sq_eq_sum_sq]
  refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ ?_
  exact (⟨by simp only [Matrix.mul_apply]; fun_prop, map_mul_apply_scaledSketchMeasure A i j⟩ :
    MeasurePreserving (fun S : Matrix (Fin d) (Fin m) ℝ ↦ (A * S) i j) (scaledSketchMeasure d m)
      (gaussianReal 0 ⟨‖(WithLp.toLp 2 (A.row i) : EuclideanSpace ℝ (Fin d))‖ ^ 2 / (m : ℝ),
        div_nonneg (sq_nonneg _) (Nat.cast_nonneg m)⟩)).integrable_comp_of_integrable
    (ProbabilityTheory.memLp_id_gaussianReal 2).integrable_sq
/-- Four-term upper bound on the expected squared Frobenius error of `LPLR` on the joint
unsaturation event `lplrUnsaturatedEvent A R₁ B₁ R₂`. -/
theorem lplr_unsaturated_four_term_le {n d m k B₁ B₂ : ℕ} {R₁ R₂ : ℝ}
    (A : Matrix (Fin n) (Fin d) ℝ) (hkm : k + 2 ≤ m) (hR₁ : 0 < R₁) (hB₁ : 1 ≤ B₁)
    (hR₂ : 0 < R₂) (hB₂ : 1 ≤ B₂) :
    ∫ w, (lplrUnsaturatedEvent A R₁ B₁ R₂).indicator
        (fun z ↦ ‖ditheredMatrixQuant R₁ B₁ (A * z.1) z.2 *
          ditheredMatrixQuant R₂ B₂ ((ditheredMatrixQuant R₁ B₁ (A * z.1) z.2).pinv * A) w.2.2 -
            A‖ ^ 2) (w.1, w.2.1) ∂lplrMeasure n d m ≤
      (1 + oversamplingRatio k m) * ‖A.truncatedSVD k - A‖ ^ 2 +
        (n : ℝ) * (quantStep R₁ B₁ ^ 2 / 4) * ((m : ℝ) * (k : ℝ) / ((m : ℝ) - (k : ℝ) - 1)) +
        (d : ℝ) * (quantStep R₂ B₂ ^ 2 / 4) * ‖A‖ ^ 2 +
        (n : ℝ) * (m : ℝ) * (d : ℝ) * (quantStep R₁ B₁ ^ 2 / 4) * (quantStep R₂ B₂ ^ 2 / 4) := by
  have hm : 1 ≤ m := by omega
  set Q₁ : Set (Matrix (Fin d) (Fin m) ℝ) := {S | (A * S).entryMaxNorm ≤ R₁}
  have hQ₁_meas : MeasurableSet Q₁ := measurableSet_le
    (Matrix.continuous_entryMaxNorm.measurable.comp
      (measurable_matMul measurable_const measurable_id))
    measurable_const
  set μ₁₂ := (scaledSketchMeasure d m).prod (matrixDitherMeasure n m)
  let g₁ : Matrix (Fin d) (Fin m) ℝ × Matrix (Fin n) (Fin m) ℝ → ℝ := fun z ↦
    Q₁.indicator (fun S ↦ ‖ditheredMatrixQuant R₁ B₁ (A * S) z.2 *
      (ditheredMatrixQuant R₁ B₁ (A * S) z.2).pinv * A - A‖ ^ 2) z.1
  let c₂ : ℝ := (d : ℝ) * (quantStep R₂ B₂ ^ 2 / 4); have hc₂ : 0 ≤ c₂ := by positivity
  let g₂ : Matrix (Fin d) (Fin m) ℝ × Matrix (Fin n) (Fin m) ℝ → ℝ := fun z ↦
    Q₁.indicator (fun S ↦ c₂ * ‖ditheredMatrixQuant R₁ B₁ (A * S) z.2‖ ^ 2) z.1
  have hg₁_int : Integrable g₁ μ₁₂ :=
    integrable_indicator_ditheredMatrixQuant_pinv_mul_sub_sq A hkm hR₁ hB₁ hQ₁_meas fun _ h ↦ h
  have hg₂_meas : Measurable g₂ := by
    have hm_raw : Measurable fun z : Matrix (Fin d) (Fin m) ℝ × Matrix (Fin n) (Fin m) ℝ ↦
        c₂ * ‖ditheredMatrixQuant R₁ B₁ (A * z.1) z.2‖ ^ 2 :=
      (measurable_const (a := c₂)).mul (measurable_frobenius_sq
        ((measurable_ditheredMatrixQuant R₁ B₁).comp
          ((measurable_matMul (measurable_const (a := A)) measurable_fst).prodMk measurable_snd)))
    convert hm_raw.indicator (hQ₁_meas.preimage measurable_fst) using 1
    ext z; by_cases hz : z.1 ∈ Q₁ <;> simp [g₂, hz]
  have hg₂_int : Integrable g₂ μ₁₂ := by
    refine Integrable.of_bound hg₂_meas.aestronglyMeasurable (c₂ * ((n : ℝ) * (m : ℝ) * R₁ ^ 2))
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ mul_nonneg hc₂ (sq_nonneg _)) _)]
    by_cases hz : z.1 ∈ Q₁
    · rw [Set.indicator_of_mem hz]
      exact mul_le_mul_of_nonneg_left (frobenius_ditheredMatrixQuant_sq_le hR₁ hB₁ hz z.2) hc₂
    · rw [Set.indicator_of_notMem hz]; positivity
  let f : Matrix (Fin d) (Fin m) ℝ × Matrix (Fin n) (Fin m) ℝ × Matrix (Fin m) (Fin d) ℝ → ℝ :=
    fun w ↦ (lplrUnsaturatedEvent A R₁ B₁ R₂).indicator
      (fun z ↦ ‖ditheredMatrixQuant R₁ B₁ (A * z.1) z.2 *
        ditheredMatrixQuant R₂ B₂ ((ditheredMatrixQuant R₁ B₁ (A * z.1) z.2).pinv * A) w.2.2 -
          A‖ ^ 2) (w.1, w.2.1)
  have hinner : ∀ S U₁, (∫ U₂, f (S, (U₁, U₂)) ∂matrixDitherMeasure m d) ≤
      g₁ (S, U₁) + g₂ (S, U₁) := fun S U₁ ↦ by
    by_cases hE : (S, U₁) ∈ lplrUnsaturatedEvent A R₁ B₁ R₂
    · have hS_Q₁ : S ∈ Q₁ := hE.1
      have hW_max : ((ditheredMatrixQuant R₁ B₁ (A * S) U₁).pinv * A).entryMaxNorm ≤ R₂ := hE.2
      simp only [f, Set.indicator_of_mem hE, g₁, g₂, Set.indicator_of_mem hS_Q₁]
      set L := ditheredMatrixQuant R₁ B₁ (A * S) U₁; set W := L.pinv * A
      simp_rw [show ∀ U₂, ‖L * ditheredMatrixQuant R₂ B₂ W U₂ - A‖ ^ 2 =
          ‖(L * W - A) + L * (ditheredMatrixQuant R₂ B₂ W U₂ - W)‖ ^ 2 from fun U₂ ↦ by
        congr 2; rw [Matrix.mul_sub]; abel]
      rw [integral_frobenius_add_mul_ditheredMatrixQuant_sub_sq hR₂ hB₂ hW_max (L * W - A) L,
        show L * W = L * L.pinv * A by simp [W, Matrix.mul_assoc]]
      have hq2 := integral_frobenius_mul_ditheredMatrixQuant_sub_sq_le hR₂ hB₂ hW_max L
      dsimp only [c₂]; linarith
    · simp only [f, Set.indicator_of_notMem hE, integral_zero]
      exact add_nonneg (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)
        (Set.indicator_nonneg (fun _ _ ↦ mul_nonneg hc₂ (sq_nonneg _)) _)
  have hf_int : Integrable f (lplrMeasure n d m) :=
    integrable_indicator_lplrUnsaturatedEvent_sub_sq (m := m) A hR₁ hB₁ hR₂ hB₂
  have hstep1 : (∫ w, f w ∂lplrMeasure n d m) ≤ ∫ z, g₁ z ∂μ₁₂ + ∫ z, g₂ z ∂μ₁₂ := by
    have hg12 : Integrable (fun z ↦ g₁ z + g₂ z) μ₁₂ := hg₁_int.add hg₂_int
    rw [lplrMeasure_def, MeasureTheory.integral_prod _ hf_int, ← integral_add hg₁_int hg₂_int,
      MeasureTheory.integral_prod _ hg12]
    refine integral_mono_ae hf_int.integral_prod_left hg12.integral_prod_left
      ((hf_int.prod_right_ae.and hg12.prod_right_ae).mono fun S ⟨hslice, hS_int⟩ ↦ ?_)
    dsimp only; rw [MeasureTheory.integral_prod _ hslice]
    exact integral_mono hslice.integral_prod_left hS_int (hinner S)
  have hb₁ :=
    integral_indicator_ditheredMatrixQuant_pinv_mul_sub_sq_le A hkm hR₁ hB₁ hQ₁_meas fun _ h ↦ h
  have hb₂ : ∫ z, g₂ z ∂μ₁₂ ≤ (d : ℝ) * (quantStep R₂ B₂ ^ 2 / 4) * ‖A‖ ^ 2 +
      (n : ℝ) * (m : ℝ) * (d : ℝ) * (quantStep R₁ B₁ ^ 2 / 4) * (quantStep R₂ B₂ ^ 2 / 4) := by
    rw [MeasureTheory.integral_prod _ hg₂_int]
    let domS : Matrix (Fin d) (Fin m) ℝ → ℝ := fun S ↦ c₂ * ‖A * S‖ ^ 2 +
      (n : ℝ) * (m : ℝ) * (d : ℝ) * (quantStep R₁ B₁ ^ 2 / 4) * (quantStep R₂ B₂ ^ 2 / 4)
    have hdom_int : Integrable domS (scaledSketchMeasure d m) :=
      ((integrable_frobenius_mul_scaledSketchMeasure A).const_mul c₂).add (integrable_const _)
    have hptS : ∀ S, (∫ U₁, g₂ (S, U₁) ∂matrixDitherMeasure n m) ≤ domS S := fun S ↦ by
      by_cases hS : S ∈ Q₁
      · simp only [g₂, Set.indicator_of_mem hS, integral_const_mul, domS]
        simp_rw [show ∀ U₁, ‖ditheredMatrixQuant R₁ B₁ (A * S) U₁‖ ^ 2 =
            ‖A * S + (1 : Matrix (Fin n) (Fin n) ℝ) *
              (ditheredMatrixQuant R₁ B₁ (A * S) U₁ - A * S)‖ ^ 2 from fun U₁ ↦ by simp]
        rw [integral_frobenius_add_mul_ditheredMatrixQuant_sub_sq hR₁ hB₁ hS (A * S) 1]
        simp_rw [Matrix.one_mul]
        have hq := (integral_frobenius_ditheredMatrixQuant_sub_sq_le hR₁ hB₁ hS).trans_eq
          (by rw [quantStep_sq_div_four]; ring : R₁ ^ 2 * (n : ℝ) * (m : ℝ) /
            ((2 : ℝ) ^ B₁ - 1) ^ 2 = (n : ℝ) * (m : ℝ) * (quantStep R₁ B₁ ^ 2 / 4))
        exact (mul_le_mul_of_nonneg_left (add_le_add_right hq (‖A * S‖ ^ 2)) hc₂).trans_eq
          (by dsimp only [c₂]; ring)
      · simp only [g₂, Set.indicator_of_notMem hS, integral_zero, domS]; positivity
    refine (integral_mono hg₂_int.integral_prod_left hdom_int hptS).trans_eq ?_; simp only [domS]
    rw [integral_add ((integrable_frobenius_mul_scaledSketchMeasure A).const_mul c₂)
      (integrable_const _), integral_const_mul, integral_frobenius_mul_scaledSketchMeasure hm A,
      integral_const, probReal_univ, one_smul]
  dsimp only [f] at hstep1; linarith

/-! ### 3. Repaired quantization-term bounds and unsaturated error theorem -/

private lemma eps_lt_first_log_arg {R ε : ℝ} {n k m : ℕ} (hR : 0 < R) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hkm : k + 2 ≤ m) (hε_ub : ε ≤ 4 * (n : ℝ) * (k : ℝ) * R ^ 2 / ((m : ℝ) - (k : ℝ) - 1)) :
    ε < 16 * R ^ 2 * (n : ℝ) ^ 2 * (m : ℝ) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hkmR : (k : ℝ) + 2 ≤ m := by exact_mod_cast hkm
  have h1 : ε ≤ 4 * (n : ℝ) * (k : ℝ) * R ^ 2 :=
    hε_ub.trans (div_le_self (by positivity) (by linarith : (1 : ℝ) ≤ (m : ℝ) - (k : ℝ) - 1))
  have hnk : (n : ℝ) * (k : ℝ) ≤ (n : ℝ) ^ 2 * (m : ℝ) :=
    mul_le_mul (by nlinarith) (by linarith) (Nat.cast_nonneg k) (sq_nonneg _)
  have hpos : 0 < R ^ 2 * (n : ℝ) ^ 2 * (m : ℝ) := by
    have : 0 < (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have : 0 < (n : ℝ) := by linarith
    positivity
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith
/-- First-quantizer bit-budget threshold `lplrRepairedBitBudgetB1 R n k m ε ≤ B` implies `1 ≤ B`
and bounds the sketched least-squares quantization variance term by `ε / 4`. -/
theorem lplr_first_quant_error_term_le {R ε : ℝ} {n k m B : ℕ} (hR : 0 < R) (hn : 1 ≤ n)
    (hk : 1 ≤ k) (hkm : k + 2 ≤ m) (hε : 0 < ε) (hε_L1 : ε < 16 * R ^ 2 * (n : ℝ) ^ 2 * (m : ℝ))
    (hB : lplrRepairedBitBudgetB1 R n k m ε ≤ (B : ℝ)) :
    1 ≤ B ∧ (n : ℝ) * (quantStep (lplrFirstDynamicRange R n m ε) B ^ 2 / 4) *
      ((m : ℝ) * (k : ℝ) / ((m : ℝ) - (k : ℝ) - 1)) ≤ ε / 4 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hmk_pos : 0 < (m : ℝ) - (k : ℝ) - 1 := by
    linarith [show (k : ℝ) + 2 ≤ m by exact_mod_cast hkm]
  set L₁ := 16 * R ^ 2 * (n : ℝ) ^ 2 * (m : ℝ) / ε
  have hlogL₁ : 0 < Real.log L₁ := Real.log_pos ((one_lt_div hε).mpr hε_L1)
  set S₁ := 2 * (n : ℝ) * (k : ℝ) / (ε * ((m : ℝ) - (k : ℝ) - 1)) * Real.log L₁
  have hS₁ : 0 < S₁ := by positivity
  set P₁ := 2 * R * Real.sqrt S₁; have hP₁ : 0 < P₁ := by positivity
  rw [lplrRepairedBitBudgetB1_def] at hB
  have hB1 : 1 ≤ B := Nat.succ_le_of_lt (Nat.cast_pos.mp
    ((Real.logb_pos (by norm_num) (by linarith : 1 < P₁ + 1)).trans_le hB))
  have hpow : P₁ ≤ (2 : ℝ) ^ B - 1 := by
    have h2 := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (by linarith)).mp hB
    rw [Real.rpow_natCast] at h2; linarith
  have hsq : P₁ ^ 2 ≤ ((2 : ℝ) ^ B - 1) ^ 2 := pow_le_pow_left₀ hP₁.le hpow 2
  have h2B_pos : 0 < ((2 : ℝ) ^ B - 1) ^ 2 := pow_pos (two_pow_sub_one_pos hB1) 2
  refine ⟨hB1, ?_⟩
  have hRQ_sq : lplrFirstDynamicRange R n m ε ^ 2 = R ^ 2 * (2 * Real.log L₁ / (m : ℝ)) := by
    rw [lplrFirstDynamicRange_def, mul_pow, Real.sq_sqrt (div_nonneg (by positivity) hm_pos.le)]
  have hP₁_sq : P₁ ^ 2 =
      8 * R ^ 2 * (n : ℝ) * (k : ℝ) * Real.log L₁ / (ε * ((m : ℝ) - (k : ℝ) - 1)) := by
    dsimp only [P₁, S₁]; rw [mul_pow, Real.sq_sqrt hS₁.le]; ring
  have hlhs : (n : ℝ) * (quantStep (lplrFirstDynamicRange R n m ε) B ^ 2 / 4) *
      ((m : ℝ) * (k : ℝ) / ((m : ℝ) - (k : ℝ) - 1)) = (ε / 4) * P₁ ^ 2 / ((2 : ℝ) ^ B - 1) ^ 2 := by
    rw [quantStep_sq_div_four, hRQ_sq, hP₁_sq]
    field_simp [hm_pos.ne', hmk_pos.ne', hε.ne', h2B_pos.ne']; ring
  rw [hlhs, div_le_iff₀ h2B_pos]; exact mul_le_mul_of_nonneg_left hsq (by positivity)
/-- Second-quantizer bit-budget threshold `lplrRepairedBitBudgetB' A m R ε ≤ B'` implies `1 ≤ B'`,
bounds `quantStep R₂ B' ^ 2 / 4 ≤ ε / (4 n d R²)`, and bounds the second-factor quantization
error term `(d : ℝ) * (quantStep R₂ B' ^ 2 / 4) * ‖A‖ ^ 2 ≤ ε / 4`. -/
theorem lplr_second_quant_error_term_le {n d m B' : ℕ} {A : Matrix (Fin n) (Fin d) ℝ} {R ε : ℝ}
    (hA : HasBoundedRowNorms A R) (hn : 1 ≤ n) (hd : 1 ≤ d) (hm : 1 ≤ m) (hmr : m ≤ A.rank)
    (hgap : 0 < Real.sqrt ((A.rank : ℝ) / (m : ℝ)) - 1 - lplrTailParam n m R ε)
    (hε : 0 < ε) (hB' : lplrRepairedBitBudgetB' A m R ε ≤ (B' : ℝ)) :
    1 ≤ B' ∧ quantStep (lplrRepairedSecondDynamicRange A m R ε) B' ^ 2 / 4 ≤
        ε / (4 * (n : ℝ) * (d : ℝ) * R ^ 2) ∧
      (d : ℝ) * (quantStep (lplrRepairedSecondDynamicRange A m R ε) B' ^ 2 / 4) * ‖A‖ ^ 2 ≤
        ε / 4 := by
  have hR := hA.pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  set R₂ := lplrRepairedSecondDynamicRange A m R ε
  have hR₂ : 0 < R₂ := lplrRepairedSecondDynamicRange_pos hm hmr hgap
  set P₂ := 2 * R * R₂ * Real.sqrt ((n : ℝ) * (d : ℝ) / ε); have hP₂ : 0 < P₂ := by positivity
  have harg : 4 * R * A.rankCondNumber /
      (Real.sqrt ((A.rank : ℝ) / (m : ℝ)) - 1 - lplrTailParam n m R ε) *
      Real.sqrt ((n : ℝ) * (d : ℝ) / ε) = P₂ := by
    dsimp only [P₂, R₂]; rw [lplrRepairedSecondDynamicRange_def]; ring
  rw [lplrRepairedBitBudgetB'_def, harg] at hB'
  have hB'1 : 1 ≤ B' := Nat.succ_le_of_lt (Nat.cast_pos.mp
    ((Real.logb_pos (by norm_num) (by linarith : 1 < P₂ + 1)).trans_le hB'))
  have hpow : P₂ ≤ (2 : ℝ) ^ B' - 1 := by
    have h2 := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (by linarith)).mp hB'
    rw [Real.rpow_natCast] at h2; linarith
  have hsq : P₂ ^ 2 ≤ ((2 : ℝ) ^ B' - 1) ^ 2 := pow_le_pow_left₀ hP₂.le hpow 2
  have hP₂_sq : P₂ ^ 2 = 4 * R ^ 2 * R₂ ^ 2 * ((n : ℝ) * (d : ℝ) / ε) := by
    dsimp only [P₂]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have h2B'_pos : 0 < ((2 : ℝ) ^ B' - 1) ^ 2 := pow_pos (two_pow_sub_one_pos hB'1) 2
  have hstep : quantStep R₂ B' ^ 2 / 4 ≤ ε / (4 * (n : ℝ) * (d : ℝ) * R ^ 2) := by
    rw [quantStep_sq_div_four, div_le_div_iff₀ h2B'_pos (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hsq hε.le
    rw [hP₂_sq, show ε * (4 * R ^ 2 * R₂ ^ 2 * ((n : ℝ) * (d : ℝ) / ε)) =
      R₂ ^ 2 * (4 * (n : ℝ) * (d : ℝ) * R ^ 2) by field_simp [hε.ne']] at hmul
    exact hmul
  refine ⟨hB'1, hstep, (mul_le_mul (mul_le_mul_of_nonneg_left hstep hd_pos.le) hA.frobenius_sq_le
    (sq_nonneg _) (by positivity)).trans_eq (by field_simp [hn_pos.ne', hd_pos.ne', hR.ne'])⟩
/-- Cross quantization variance bound `(n : ℝ) * (m : ℝ) * (d : ℝ) * (Δ² / 4) * (Δ'² / 4) ≤ ε / 4`
under the repaired bit-budget bounds and `ε ≤ 4 n k R² / (m - k - 1)`. -/
theorem lplr_cross_quant_error_term_le {R R₁ R₂ ε : ℝ} {n d k m B B' : ℕ}
    (hR : 0 < R) (hn : 1 ≤ n) (hd : 1 ≤ d) (hk : 1 ≤ k) (hkm : k + 2 ≤ m) (hε : 0 < ε)
    (hε_ub : ε ≤ 4 * (n : ℝ) * (k : ℝ) * R ^ 2 / ((m : ℝ) - (k : ℝ) - 1))
    (hT₄ : (n : ℝ) * (quantStep R₁ B ^ 2 / 4) *
      ((m : ℝ) * (k : ℝ) / ((m : ℝ) - (k : ℝ) - 1)) ≤ ε / 4)
    (hstep₂ : quantStep R₂ B' ^ 2 / 4 ≤ ε / (4 * (n : ℝ) * (d : ℝ) * R ^ 2)) :
    (n : ℝ) * (m : ℝ) * (d : ℝ) * (quantStep R₁ B ^ 2 / 4) * (quantStep R₂ B' ^ 2 / 4) ≤
      ε / 4 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hmk_pos : 0 < (m : ℝ) - (k : ℝ) - 1 := by
    linarith [show (k : ℝ) + 2 ≤ m by exact_mod_cast hkm]
  have h1 : (n : ℝ) * (m : ℝ) * (quantStep R₁ B ^ 2 / 4) ≤
      (ε / 4) * (((m : ℝ) - (k : ℝ) - 1) / (k : ℝ)) := by
    simpa [show (n : ℝ) * (quantStep R₁ B ^ 2 / 4) *
        ((m : ℝ) * (k : ℝ) / ((m : ℝ) - (k : ℝ) - 1)) * (((m : ℝ) - (k : ℝ) - 1) / (k : ℝ)) =
        (n : ℝ) * (m : ℝ) * (quantStep R₁ B ^ 2 / 4) by field_simp [hmk_pos.ne', hk_pos.ne']] using
      mul_le_mul_of_nonneg_right hT₄ (div_nonneg hmk_pos.le hk_pos.le)
  have h2 : (d : ℝ) * (quantStep R₂ B' ^ 2 / 4) ≤ ε / (4 * (n : ℝ) * R ^ 2) :=
    (mul_le_mul_of_nonneg_left hstep₂ hd_pos.le).trans_eq
      (by field_simp [hn_pos.ne', hd_pos.ne', hR.ne'])
  have hprod : (n : ℝ) * (m : ℝ) * (d : ℝ) * (quantStep R₁ B ^ 2 / 4) * (quantStep R₂ B' ^ 2 / 4) ≤
      (ε / 4) * (ε * ((m : ℝ) - (k : ℝ) - 1) / (4 * (n : ℝ) * (k : ℝ) * R ^ 2)) :=
    (by ring_nf; exact le_rfl : _ ≤ ((n : ℝ) * (m : ℝ) * (quantStep R₁ B ^ 2 / 4)) *
      ((d : ℝ) * (quantStep R₂ B' ^ 2 / 4))).trans
      ((mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq
        (by field_simp [hn_pos.ne', hk_pos.ne', hR.ne']))
  have hrat : ε * ((m : ℝ) - (k : ℝ) - 1) / (4 * (n : ℝ) * (k : ℝ) * R ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact (le_div_iff₀ hmk_pos).mp hε_ub
  exact hprod.trans ((mul_le_mul_of_nonneg_left hrat (by positivity)).trans_eq (mul_one _))
/-- Unsaturated `LPLR` expected squared Frobenius error bound requiring only the first-quantizer
variance budget `lplrRepairedBitBudgetB1 R n k m ε ≤ B` and second-quantizer budget
`lplrRepairedBitBudgetB' A m R ε ≤ B'`. -/
theorem lplr_unsaturated_error_of_first_bit_budget {n d k m B B' : ℕ}
    {A : Matrix (Fin n) (Fin d) ℝ} {R ε : ℝ} (hA : HasBoundedRowNorms A R)
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hk : 1 ≤ k) (hkm : k + 2 ≤ m) (hmr : m ≤ A.rank)
    (hgap : 0 < Real.sqrt ((A.rank : ℝ) / (m : ℝ)) - 1 - lplrTailParam n m R ε)
    (hε : 0 < ε) (hε_ub : ε ≤ 4 * (n : ℝ) * (k : ℝ) * R ^ 2 / ((m : ℝ) - (k : ℝ) - 1))
    (hB : lplrRepairedBitBudgetB1 R n k m ε ≤ (B : ℝ))
    (hB' : lplrRepairedBitBudgetB' A m R ε ≤ (B' : ℝ)) :
    ∫ w, (lplrUnsaturatedEvent A (lplrFirstDynamicRange R n m ε) B
          (lplrRepairedSecondDynamicRange A m R ε)).indicator
        (fun z ↦ ‖ditheredMatrixQuant (lplrFirstDynamicRange R n m ε) B (A * z.1) z.2 *
          ditheredMatrixQuant (lplrRepairedSecondDynamicRange A m R ε) B'
            ((ditheredMatrixQuant (lplrFirstDynamicRange R n m ε) B (A * z.1) z.2).pinv * A)
            w.2.2 - A‖ ^ 2) (w.1, w.2.1) ∂lplrMeasure n d m ≤
      (1 + oversamplingRatio k m) * ‖A.truncatedSVD k - A‖ ^ 2 + 3 * ε / 4 := by
  have hm : 1 ≤ m := by omega
  have hε_L1 := eps_lt_first_log_arg hA.pos hn hk hkm hε_ub
  obtain ⟨hB1, hT₄⟩ := lplr_first_quant_error_term_le hA.pos hn hk hkm hε hε_L1 hB
  obtain ⟨hB'1, hstep₂, hT₅⟩ := lplr_second_quant_error_term_le hA hn hd hm hmr hgap hε hB'
  have hT₆ := lplr_cross_quant_error_term_le hA.pos hn hd hk hkm hε hε_ub hT₄ hstep₂
  have hfour := lplr_unsaturated_four_term_le A hkm
    (lplrFirstDynamicRange_pos hA.pos hm hε hε_L1) hB1
    (lplrRepairedSecondDynamicRange_pos hm hmr hgap) hB'1
  linarith
/-- Repaired unsaturated `LPLR` expected squared Frobenius error bound under the combined
first-quantizer bit-budget `max (lplrRepairedBitBudgetB1 ...) (lplrRepairedBitBudgetB2 ...) ≤ B`
and second-quantizer bit-budget `lplrRepairedBitBudgetB' A m R ε ≤ B'`. -/
theorem lplr_unsaturated_error_repaired {n d k m B B' : ℕ} {A : Matrix (Fin n) (Fin d) ℝ}
    {R ε : ℝ} (hA : HasBoundedRowNorms A R) (hn : 1 ≤ n) (hd : 1 ≤ d) (hk : 1 ≤ k)
    (hkm : k + 2 ≤ m) (hmr : m ≤ A.rank)
    (hgap : 0 < Real.sqrt ((A.rank : ℝ) / (m : ℝ)) - 1 - lplrTailParam n m R ε)
    (hε : 0 < ε) (hε_ub : ε ≤ 4 * (n : ℝ) * (k : ℝ) * R ^ 2 / ((m : ℝ) - (k : ℝ) - 1))
    (hB : max (lplrRepairedBitBudgetB1 R n k m ε)
      (lplrRepairedBitBudgetB2 (8 * Real.sqrt 8) A m R ε) ≤ (B : ℝ))
    (hB' : lplrRepairedBitBudgetB' A m R ε ≤ (B' : ℝ)) :
    ∫ w, (lplrUnsaturatedEvent A (lplrFirstDynamicRange R n m ε) B
          (lplrRepairedSecondDynamicRange A m R ε)).indicator
        (fun z ↦ ‖ditheredMatrixQuant (lplrFirstDynamicRange R n m ε) B (A * z.1) z.2 *
          ditheredMatrixQuant (lplrRepairedSecondDynamicRange A m R ε) B'
            ((ditheredMatrixQuant (lplrFirstDynamicRange R n m ε) B (A * z.1) z.2).pinv * A)
            w.2.2 - A‖ ^ 2) (w.1, w.2.1) ∂lplrMeasure n d m ≤
      (1 + oversamplingRatio k m) * ‖A.truncatedSVD k - A‖ ^ 2 + 3 * ε / 4 :=
  lplr_unsaturated_error_of_first_bit_budget hA hn hd hk hkm hmr hgap hε hε_ub
    ((le_max_left _ _).trans hB) hB'

/-! ### 4. Full repaired LPLR approximation error bounds and non-vacuity witness -/

private lemma measurePreserving_fst_snd_fst_lplrMeasure (n d m : ℕ) :
    MeasurePreserving (fun w : Matrix (Fin d) (Fin m) ℝ × Matrix (Fin n) (Fin m) ℝ ×
        Matrix (Fin m) (Fin d) ℝ ↦ (w.1, w.2.1))
      (lplrMeasure n d m) ((scaledSketchMeasure d m).prod (matrixDitherMeasure n m)) := by
  rw [lplrMeasure_def]
  exact (⟨measurable_id, Measure.map_id⟩ :
    MeasurePreserving id (scaledSketchMeasure d m) (scaledSketchMeasure d m)).prod
      MeasureTheory.measurePreserving_fst
private lemma lplrFactorization_error_eq_add_indicator {n d m B₁ B₂ : ℕ}
    (A : Matrix (Fin n) (Fin d) ℝ) (R₁ R₂ : ℝ)
    (w : Matrix (Fin d) (Fin m) ℝ × Matrix (Fin n) (Fin m) ℝ × Matrix (Fin m) (Fin d) ℝ) :
    ‖(lplrFactorization A R₁ B₁ R₂ B₂ w.1 w.2.1 w.2.2).1 *
        (lplrFactorization A R₁ B₁ R₂ B₂ w.1 w.2.1 w.2.2).2 - A‖ ^ 2 =
      (lplrUnsaturatedEvent A R₁ B₁ R₂).indicator
        (fun z ↦ ‖ditheredMatrixQuant R₁ B₁ (A * z.1) z.2 *
          ditheredMatrixQuant R₂ B₂ ((ditheredMatrixQuant R₁ B₁ (A * z.1) z.2).pinv * A) w.2.2 -
            A‖ ^ 2) (w.1, w.2.1) +
      (lplrUnsaturatedEvent A R₁ B₁ R₂)ᶜ.indicator (fun _ ↦ ‖A‖ ^ 2) (w.1, w.2.1) := by
  by_cases hw : (w.1, w.2.1) ∈ lplrUnsaturatedEvent A R₁ B₁ R₂
  · rw [Set.indicator_of_mem hw, Set.indicator_of_notMem (not_not.mpr hw), add_zero,
      lplrFactorization_of_unsaturated A R₁ B₁ R₂ B₂ w.1 w.2.1 w.2.2 hw.1 hw.2]
  · rw [Set.indicator_of_notMem hw, Set.indicator_of_mem hw, zero_add,
      lplrFactorization_of_saturated A R₁ B₁ R₂ B₂ w.1 w.2.1 w.2.2
        (by simpa [mem_lplrUnsaturatedEvent] using hw)]; simp
/-- Integrability of the squared Frobenius error of `lplrFactorization` over `lplrMeasure n d m`. -/
theorem integrable_lplrFactorization_sub_sq {n d m B₁ B₂ : ℕ} {R₁ R₂ : ℝ}
    (A : Matrix (Fin n) (Fin d) ℝ) (hR₁ : 0 < R₁) (hB₁ : 1 ≤ B₁) (hR₂ : 0 < R₂) (hB₂ : 1 ≤ B₂) :
    Integrable (fun w ↦ ‖(lplrFactorization A R₁ B₁ R₂ B₂ w.1 w.2.1 w.2.2).1 *
        (lplrFactorization A R₁ B₁ R₂ B₂ w.1 w.2.1 w.2.2).2 - A‖ ^ 2) (lplrMeasure n d m) := by
  simp_rw [lplrFactorization_error_eq_add_indicator]
  have hp := measurePreserving_fst_snd_fst_lplrMeasure n d m
  exact (integrable_indicator_lplrUnsaturatedEvent_sub_sq (m := m) A hR₁ hB₁ hR₂ hB₂).add
    (hp.integrable_comp_of_integrable ((integrable_const (‖A‖ ^ 2)).indicator
      (measurableSet_lplrUnsaturatedEvent (m := m) A R₁ B₁ R₂).compl))
/-- Repaired formal expected squared Frobenius approximation-error bound for randomized `LPLR`
factorization (returning `(0, 0)` on saturation), combining the `3 * ε / 4` unsaturated error
bound with the `ε / 4` saturation tail contribution. -/
theorem lplr_approximation_error_formal_repaired {n d k m B B' : ℕ}
    {A : Matrix (Fin n) (Fin d) ℝ} {R ε : ℝ} (hA : HasBoundedRowNorms A R)
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hk : 1 ≤ k) (hkm : k + 2 ≤ m) (hmr : m ≤ A.rank)
    (hgap : 0 < Real.sqrt ((A.rank : ℝ) / (m : ℝ)) - 1 - lplrTailParam n m R ε)
    (hε : 0 < ε) (hε_ub : ε ≤ 4 * (n : ℝ) * (k : ℝ) * R ^ 2 / ((m : ℝ) - (k : ℝ) - 1))
    (hB : max (lplrRepairedBitBudgetB1 R n k m ε)
      (lplrRepairedBitBudgetB2 (8 * Real.sqrt 8) A m R ε) ≤ (B : ℝ))
    (hB' : lplrRepairedBitBudgetB' A m R ε ≤ (B' : ℝ)) :
    ∫ w, ‖(lplrFactorization A (lplrFirstDynamicRange R n m ε) B
            (lplrRepairedSecondDynamicRange A m R ε) B' w.1 w.2.1 w.2.2).1 *
          (lplrFactorization A (lplrFirstDynamicRange R n m ε) B
            (lplrRepairedSecondDynamicRange A m R ε) B' w.1 w.2.1 w.2.2).2 - A‖ ^ 2
        ∂lplrMeasure n d m ≤ (1 + oversamplingRatio k m) * ‖A.truncatedSVD k - A‖ ^ 2 + ε := by
  have hm : 1 ≤ m := by omega
  have hR := hA.pos; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  set R₁ := lplrFirstDynamicRange R n m ε; set R₂ := lplrRepairedSecondDynamicRange A m R ε
  set E : Set (Matrix (Fin d) (Fin m) ℝ × Matrix (Fin n) (Fin m) ℝ) :=
    lplrUnsaturatedEvent A R₁ B R₂
  have hε_L1 := eps_lt_first_log_arg hR hn hk hkm hε_ub
  obtain ⟨hB1, _⟩ := lplr_first_quant_error_term_le hR hn hk hkm hε hε_L1
    ((le_max_left _ _).trans hB)
  obtain ⟨hB'1, _, _⟩ := lplr_second_quant_error_term_le hA hn hd hm hmr hgap hε hB'
  have hE_meas : MeasurableSet E := measurableSet_lplrUnsaturatedEvent (m := m) A R₁ B R₂
  have hp := measurePreserving_fst_snd_fst_lplrMeasure n d m
  have hint_unsat := integrable_indicator_lplrUnsaturatedEvent_sub_sq (m := m)
    A (lplrFirstDynamicRange_pos hR hm hε hε_L1) hB1
    (lplrRepairedSecondDynamicRange_pos hm hmr hgap) hB'1
  have hint_sat : Integrable (fun w : Matrix (Fin d) (Fin m) ℝ × Matrix (Fin n) (Fin m) ℝ ×
      Matrix (Fin m) (Fin d) ℝ ↦ Eᶜ.indicator (fun _ ↦ ‖A‖ ^ 2) (w.1, w.2.1))
      (lplrMeasure n d m) :=
    hp.integrable_comp_of_integrable ((integrable_const (‖A‖ ^ 2)).indicator hE_meas.compl)
  simp_rw [lplrFactorization_error_eq_add_indicator]; rw [integral_add hint_unsat hint_sat]
  have hunsat_le := lplr_unsaturated_error_repaired hA hn hd hk hkm hmr hgap hε hε_ub hB hB'
  have hsat_eq : (∫ w, Eᶜ.indicator (fun _ ↦ ‖A‖ ^ 2) (w.1, w.2.1) ∂lplrMeasure n d m) =
      ((scaledSketchMeasure d m).prod (matrixDitherMeasure n m)).real Eᶜ * ‖A‖ ^ 2 := by
    have hm_ind : Measurable (Eᶜ.indicator fun _ : Matrix (Fin d) (Fin m) ℝ ×
        Matrix (Fin n) (Fin m) ℝ ↦ ‖A‖ ^ 2) := measurable_const.indicator hE_meas.compl
    calc (∫ w, Eᶜ.indicator (fun _ ↦ ‖A‖ ^ 2) (w.1, w.2.1) ∂lplrMeasure n d m)
        = ∫ z, Eᶜ.indicator (fun _ ↦ ‖A‖ ^ 2) z
            ∂Measure.map (fun w ↦ (w.1, w.2.1)) (lplrMeasure n d m) :=
          (integral_map hp.measurable.aemeasurable hm_ind.aestronglyMeasurable).symm
      _ = ∫ z, Eᶜ.indicator (fun _ ↦ ‖A‖ ^ 2) z
            ∂((scaledSketchMeasure d m).prod (matrixDitherMeasure n m)) := by rw [hp.map_eq]
      _ = ((scaledSketchMeasure d m).prod (matrixDitherMeasure n m)).real Eᶜ * ‖A‖ ^ 2 := by
          rw [integral_indicator_const _ hE_meas.compl, smul_eq_mul]
  have hB2 : lplrRepairedBitBudgetB2 (8 * Real.sqrt 8) A m R ε ≤ (B : ℝ) :=
    (le_max_right _ _).trans hB
  have hprob : ((scaledSketchMeasure d m).prod (matrixDitherMeasure n m)).real Eᶜ ≤
      ε / (4 * (n : ℝ) * R ^ 2) := by
    simpa only [E, lplrUnsaturatedEvent_def, Set.compl_ofPred] using
      measureReal_not_unsaturated_lplr_le hA hn hm hmr hε hgap hB2
  have hsat_le : ((scaledSketchMeasure d m).prod (matrixDitherMeasure n m)).real Eᶜ * ‖A‖ ^ 2 ≤
      ε / 4 := (mul_le_mul hprob hA.frobenius_sq_le (sq_nonneg _) (by positivity)).trans_eq
        (by field_simp [hn_pos.ne', hR.ne'])
  linarith
/-- Existential absolute-constant form of `lplr_approximation_error_formal_repaired`. -/
theorem exists_const_lplr_approximation_error_formal_repaired :
    ∃ C : ℝ, 0 < C ∧ ∀ {n d k m B B' : ℕ} {A : Matrix (Fin n) (Fin d) ℝ} {R ε : ℝ},
      HasBoundedRowNorms A R → 1 ≤ n → 1 ≤ d → 1 ≤ k → k + 2 ≤ m → m ≤ A.rank →
      0 < Real.sqrt ((A.rank : ℝ) / (m : ℝ)) - 1 - lplrTailParam n m R ε →
      0 < ε → ε ≤ 4 * (n : ℝ) * (k : ℝ) * R ^ 2 / ((m : ℝ) - (k : ℝ) - 1) →
      max (lplrRepairedBitBudgetB1 R n k m ε) (lplrRepairedBitBudgetB2 C A m R ε) ≤ (B : ℝ) →
      lplrRepairedBitBudgetB' A m R ε ≤ (B' : ℝ) →
      ∫ w, ‖(lplrFactorization A (lplrFirstDynamicRange R n m ε) B
              (lplrRepairedSecondDynamicRange A m R ε) B' w.1 w.2.1 w.2.2).1 *
            (lplrFactorization A (lplrFirstDynamicRange R n m ε) B
              (lplrRepairedSecondDynamicRange A m R ε) B' w.1 w.2.1 w.2.2).2 - A‖ ^ 2
          ∂lplrMeasure n d m ≤ (1 + oversamplingRatio k m) * ‖A.truncatedSVD k - A‖ ^ 2 + ε :=
  ⟨8 * Real.sqrt 8, by positivity,
    fun hA hn hd hk hkm hmr hgap hε hε_ub hB hB' ↦
      lplr_approximation_error_formal_repaired hA hn hd hk hkm hmr hgap hε hε_ub hB hB'⟩
/-- Square full-rank specialization (`A : Matrix (Fin n) (Fin n) ℝ` with `A.rank = n`), where
`A.rank / m` coincides with `sketchAspectRatio n m`. -/
theorem lplr_approximation_error_square_fullRank {n k m B B' : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {R ε : ℝ} (hA : HasBoundedRowNorms A R) (hn : 1 ≤ n) (hk : 1 ≤ k) (hkm : k + 2 ≤ m)
    (hmn : m ≤ n) (hrank : A.rank = n)
    (hgap : 0 < Real.sqrt (sketchAspectRatio n m) - 1 - lplrTailParam n m R ε)
    (hε : 0 < ε) (hε_ub : ε ≤ 4 * (n : ℝ) * (k : ℝ) * R ^ 2 / ((m : ℝ) - (k : ℝ) - 1))
    (hB : max (lplrRepairedBitBudgetB1 R n k m ε)
      (lplrRepairedBitBudgetB2 (8 * Real.sqrt 8) A m R ε) ≤ (B : ℝ))
    (hB' : lplrRepairedBitBudgetB' A m R ε ≤ (B' : ℝ)) :
    ∫ w, ‖(lplrFactorization A (lplrFirstDynamicRange R n m ε) B
            (2 * A.rankCondNumber / (Real.sqrt (sketchAspectRatio n m) - 1 -
              lplrTailParam n m R ε)) B' w.1 w.2.1 w.2.2).1 *
          (lplrFactorization A (lplrFirstDynamicRange R n m ε) B
            (2 * A.rankCondNumber / (Real.sqrt (sketchAspectRatio n m) - 1 -
              lplrTailParam n m R ε)) B' w.1 w.2.1 w.2.2).2 - A‖ ^ 2 ∂lplrMeasure n n m ≤
      (1 + oversamplingRatio k m) * ‖A.truncatedSVD k - A‖ ^ 2 + ε := by
  rw [← lplrRepairedSecondDynamicRange_of_rank_eq hrank R ε]
  exact lplr_approximation_error_formal_repaired hA hn hn hk hkm (by omega)
    (by rwa [hrank, ← sketchAspectRatio_def]) hε hε_ub hB hB'
/-- Concrete dynamic-range and per-entry bit-budget specialization of
`lplr_approximation_error_formal_repaired` under the spectral margin
`1 + lplrTailParam n m R ε ≤ √(A.rank / m) / 2`. -/
theorem lplr_approximation_error_repaired_budgets {n d k m : ℕ}
    {A : Matrix (Fin n) (Fin d) ℝ} {R ε : ℝ} (hA : HasBoundedRowNorms A R)
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hk : 1 ≤ k) (hkm : k + 2 ≤ m) (hmr : m ≤ A.rank)
    (hmargin : 1 + lplrTailParam n m R ε ≤ Real.sqrt ((A.rank : ℝ) / (m : ℝ)) / 2)
    (hε : 0 < ε) (hε_ub : ε ≤ 4 * (n : ℝ) * (k : ℝ) * R ^ 2 / ((m : ℝ) - (k : ℝ) - 1)) :
    let R_Q := lplrFirstDynamicRange R n m ε
    let R_Q' := lplrRepairedSecondDynamicRange A m R ε
    ∃ (B B' : ℕ), 1 ≤ B ∧ 1 ≤ B' ∧
      0 < R_Q ∧ 0 < R_Q' ∧
      R_Q = R * Real.sqrt (2 * Real.log (16 * R ^ 2 * (n : ℝ) ^ 2 * (m : ℝ) / ε) / (m : ℝ)) ∧
      R_Q' ≤ 4 * A.rankCondNumber * Real.sqrt ((m : ℝ) / (A.rank : ℝ)) ∧
      (B : ℝ) ≤ max (lplrRepairedBitBudgetB1 R n k m ε)
        (lplrRepairedBitBudgetB2 (8 * Real.sqrt 8) A m R ε) + 1 ∧
      (B' : ℝ) ≤ Real.logb 2 (8 * R * A.rankCondNumber *
        Real.sqrt ((n : ℝ) * (d : ℝ) * (m : ℝ) / ((A.rank : ℝ) * ε)) + 1) + 1 ∧
      ((B : ℝ) * ((n : ℝ) * (m : ℝ)) + (B' : ℝ) * ((m : ℝ) * (d : ℝ))) /
        ((m : ℝ) * ((n : ℝ) + (d : ℝ))) ≤
        ((n : ℝ) / ((n : ℝ) + (d : ℝ))) * max (lplrRepairedBitBudgetB1 R n k m ε)
          (lplrRepairedBitBudgetB2 (8 * Real.sqrt 8) A m R ε) +
        ((d : ℝ) / ((n : ℝ) + (d : ℝ))) * Real.logb 2 (8 * R * A.rankCondNumber *
          Real.sqrt ((n : ℝ) * (d : ℝ) * (m : ℝ) / ((A.rank : ℝ) * ε)) + 1) + 1 ∧
      ∫ w, ‖(lplrFactorization A R_Q B R_Q' B' w.1 w.2.1 w.2.2).1 *
            (lplrFactorization A R_Q B R_Q' B' w.1 w.2.1 w.2.2).2 - A‖ ^ 2 ∂lplrMeasure n d m ≤
        (1 + oversamplingRatio k m) * ‖A.truncatedSVD k - A‖ ^ 2 + ε := by
  have hm : 1 ≤ m := by omega
  have hr_pos : 0 < (A.rank : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hR : 0 < R := hA.pos
  have hA_ne : A ≠ 0 := by intro h0; subst h0; simp only [Matrix.rank_zero] at hmr; omega
  have hκ_pos : 0 < A.rankCondNumber :=
    zero_lt_one.trans_le (Matrix.one_le_rankCondNumber_of_ne_zero hA_ne)
  have hrm_pos : 0 < Real.sqrt ((A.rank : ℝ) / (m : ℝ)) :=
    Real.sqrt_pos.mpr (div_pos hr_pos hm_pos)
  have hgap_ge : Real.sqrt ((A.rank : ℝ) / (m : ℝ)) / 2 ≤
      Real.sqrt ((A.rank : ℝ) / (m : ℝ)) - 1 - lplrTailParam n m R ε := by linarith
  have hgap : 0 < Real.sqrt ((A.rank : ℝ) / (m : ℝ)) - 1 - lplrTailParam n m R ε := by linarith
  have hε_L1 := eps_lt_first_log_arg hR hn hk hkm hε_ub
  have hRQ_pos : 0 < lplrFirstDynamicRange R n m ε :=
    lplrFirstDynamicRange_pos hR hm hε hε_L1
  have hRQ'_pos : 0 < lplrRepairedSecondDynamicRange A m R ε :=
    lplrRepairedSecondDynamicRange_pos hm hmr hgap
  have hRQ'_le : lplrRepairedSecondDynamicRange A m R ε ≤
      4 * A.rankCondNumber * Real.sqrt ((m : ℝ) / (A.rank : ℝ)) := by
    rw [lplrRepairedSecondDynamicRange_def]
    calc 2 * A.rankCondNumber /
          (Real.sqrt ((A.rank : ℝ) / (m : ℝ)) - 1 - lplrTailParam n m R ε)
        ≤ 2 * A.rankCondNumber / (Real.sqrt ((A.rank : ℝ) / (m : ℝ)) / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hgap_ge
      _ = 4 * A.rankCondNumber / Real.sqrt ((A.rank : ℝ) / (m : ℝ)) := by ring
      _ = 4 * A.rankCondNumber * Real.sqrt ((m : ℝ) / (A.rank : ℝ)) := by
          rw [Real.sqrt_div hr_pos.le, Real.sqrt_div hm_pos.le]
          field_simp [(Real.sqrt_pos.mpr hr_pos).ne', (Real.sqrt_pos.mpr hm_pos).ne']
  have hlogL₁ : 0 < Real.log (16 * R ^ 2 * (n : ℝ) ^ 2 * (m : ℝ) / ε) :=
    Real.log_pos ((one_lt_div hε).mpr hε_L1)
  have hmk_pos : 0 < (m : ℝ) - (k : ℝ) - 1 := by
    linarith [show (k : ℝ) + 2 ≤ m by exact_mod_cast hkm]
  have hb1_pos : 0 < lplrRepairedBitBudgetB1 R n k m ε := by
    rw [lplrRepairedBitBudgetB1_def]
    exact Real.logb_pos (by norm_num) (by
      have hp : 0 < 2 * R * Real.sqrt (2 * (n : ℝ) * (k : ℝ) / (ε * ((m : ℝ) - (k : ℝ) - 1)) *
          Real.log (16 * R ^ 2 * (n : ℝ) ^ 2 * (m : ℝ) / ε)) := by positivity
      linarith)
  have hmax_pos : 0 < max (lplrRepairedBitBudgetB1 R n k m ε)
      (lplrRepairedBitBudgetB2 (8 * Real.sqrt 8) A m R ε) :=
    lt_of_lt_of_le hb1_pos (le_max_left _ _)
  let B : ℕ := ⌈max (lplrRepairedBitBudgetB1 R n k m ε)
    (lplrRepairedBitBudgetB2 (8 * Real.sqrt 8) A m R ε)⌉₊
  have hB1 : 1 ≤ B := Nat.succ_le_of_lt (Nat.cast_pos.mp (hmax_pos.trans_le (Nat.le_ceil _)))
  have hB_le : max (lplrRepairedBitBudgetB1 R n k m ε)
      (lplrRepairedBitBudgetB2 (8 * Real.sqrt 8) A m R ε) ≤ (B : ℝ) := Nat.le_ceil _
  have hB_ub : (B : ℝ) ≤ max (lplrRepairedBitBudgetB1 R n k m ε)
      (lplrRepairedBitBudgetB2 (8 * Real.sqrt 8) A m R ε) + 1 :=
    (Nat.ceil_lt_add_one hmax_pos.le).le
  have hb'_pos : 0 < lplrRepairedBitBudgetB' A m R ε := by
    rw [lplrRepairedBitBudgetB'_def]
    exact Real.logb_pos (by norm_num) (by
      have hp : 0 < 4 * R * A.rankCondNumber /
          (Real.sqrt ((A.rank : ℝ) / (m : ℝ)) - 1 - lplrTailParam n m R ε) *
          Real.sqrt ((n : ℝ) * (d : ℝ) / ε) := by positivity
      linarith)
  let B' : ℕ := ⌈lplrRepairedBitBudgetB' A m R ε⌉₊
  have hB'1 : 1 ≤ B' := Nat.succ_le_of_lt (Nat.cast_pos.mp (hb'_pos.trans_le (Nat.le_ceil _)))
  have hB'_le : lplrRepairedBitBudgetB' A m R ε ≤ (B' : ℝ) := Nat.le_ceil _
  have hb'_alg : 4 * R * A.rankCondNumber /
      (Real.sqrt ((A.rank : ℝ) / (m : ℝ)) - 1 - lplrTailParam n m R ε) *
      Real.sqrt ((n : ℝ) * (d : ℝ) / ε) ≤ 8 * R * A.rankCondNumber *
      Real.sqrt ((n : ℝ) * (d : ℝ) * (m : ℝ) / ((A.rank : ℝ) * ε)) := by
    calc 4 * R * A.rankCondNumber /
          (Real.sqrt ((A.rank : ℝ) / (m : ℝ)) - 1 - lplrTailParam n m R ε) *
          Real.sqrt ((n : ℝ) * (d : ℝ) / ε)
        = (2 * R * lplrRepairedSecondDynamicRange A m R ε) * Real.sqrt ((n : ℝ) * (d : ℝ) / ε) :=
          by rw [lplrRepairedSecondDynamicRange_def]; ring
      _ ≤ (2 * R * (4 * A.rankCondNumber * Real.sqrt ((m : ℝ) / (A.rank : ℝ)))) *
            Real.sqrt ((n : ℝ) * (d : ℝ) / ε) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRQ'_le (by positivity))
            (Real.sqrt_nonneg _)
      _ = 8 * R * A.rankCondNumber *
            (Real.sqrt ((m : ℝ) / (A.rank : ℝ)) * Real.sqrt ((n : ℝ) * (d : ℝ) / ε)) := by ring
      _ = 8 * R * A.rankCondNumber *
            Real.sqrt ((n : ℝ) * (d : ℝ) * (m : ℝ) / ((A.rank : ℝ) * ε)) := by
          rw [← Real.sqrt_mul (by positivity)]
          congr 2; ring
  have hb'_log_le : lplrRepairedBitBudgetB' A m R ε ≤ Real.logb 2 (8 * R * A.rankCondNumber *
      Real.sqrt ((n : ℝ) * (d : ℝ) * (m : ℝ) / ((A.rank : ℝ) * ε)) + 1) := by
    rw [lplrRepairedBitBudgetB'_def]
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
  have hB'_ub : (B' : ℝ) ≤ Real.logb 2 (8 * R * A.rankCondNumber *
      Real.sqrt ((n : ℝ) * (d : ℝ) * (m : ℝ) / ((A.rank : ℝ) * ε)) + 1) + 1 :=
    (Nat.ceil_lt_add_one hb'_pos.le).le.trans (by linarith)
  have havg : ((B : ℝ) * ((n : ℝ) * (m : ℝ)) + (B' : ℝ) * ((m : ℝ) * (d : ℝ))) /
      ((m : ℝ) * ((n : ℝ) + (d : ℝ))) ≤
      ((n : ℝ) / ((n : ℝ) + (d : ℝ))) * max (lplrRepairedBitBudgetB1 R n k m ε)
        (lplrRepairedBitBudgetB2 (8 * Real.sqrt 8) A m R ε) +
      ((d : ℝ) / ((n : ℝ) + (d : ℝ))) * Real.logb 2 (8 * R * A.rankCondNumber *
        Real.sqrt ((n : ℝ) * (d : ℝ) * (m : ℝ) / ((A.rank : ℝ) * ε)) + 1) + 1 := by
    have hnd_pos : 0 < (n : ℝ) + (d : ℝ) := by positivity
    rw [div_le_iff₀ (mul_pos hm_pos hnd_pos)]
    have h1 := mul_le_mul_of_nonneg_right hB_ub (mul_nonneg hn_pos.le hm_pos.le)
    have h2 := mul_le_mul_of_nonneg_right hB'_ub (mul_nonneg hm_pos.le hd_pos.le)
    calc (B : ℝ) * ((n : ℝ) * (m : ℝ)) + (B' : ℝ) * ((m : ℝ) * (d : ℝ))
        ≤ (max (lplrRepairedBitBudgetB1 R n k m ε)
              (lplrRepairedBitBudgetB2 (8 * Real.sqrt 8) A m R ε) + 1) * ((n : ℝ) * (m : ℝ)) +
            (Real.logb 2 (8 * R * A.rankCondNumber *
              Real.sqrt ((n : ℝ) * (d : ℝ) * (m : ℝ) / ((A.rank : ℝ) * ε)) + 1) + 1) *
              ((m : ℝ) * (d : ℝ)) := by linarith
      _ = (((n : ℝ) / ((n : ℝ) + (d : ℝ))) * max (lplrRepairedBitBudgetB1 R n k m ε)
              (lplrRepairedBitBudgetB2 (8 * Real.sqrt 8) A m R ε) +
            ((d : ℝ) / ((n : ℝ) + (d : ℝ))) * Real.logb 2 (8 * R * A.rankCondNumber *
              Real.sqrt ((n : ℝ) * (d : ℝ) * (m : ℝ) / ((A.rank : ℝ) * ε)) + 1) + 1) *
            ((m : ℝ) * ((n : ℝ) + (d : ℝ))) := by
          field_simp [hm_pos.ne', hnd_pos.ne']; ring
  exact ⟨B, B', hB1, hB'1, hRQ_pos, hRQ'_pos, lplrFirstDynamicRange_def R n m ε, hRQ'_le, hB_ub,
    hB'_ub, havg,
    lplr_approximation_error_formal_repaired hA hn hd hk hkm hmr hgap hε hε_ub hB_le hB'_le⟩
/-- Square full-rank specialization for `A : Matrix (Fin n) (Fin n) ℝ` (`A.rank = n`) with
explicit dynamic ranges `R_Q`, `R_Q' ≤ 4 κ(A) √(m / n)`, explicit bit-budget bounds, and average
per-entry bit-budget `(B + B') / 2`. -/
theorem lplr_approximation_error_informal_corollary {n k m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {R ε : ℝ} (hA : HasBoundedRowNorms A R)
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hkm : k + 2 ≤ m) (hmn : m ≤ n) (hrank : A.rank = n)
    (hmargin : 1 + lplrTailParam n m R ε ≤ Real.sqrt (sketchAspectRatio n m) / 2)
    (hε : 0 < ε) (hε_ub : ε ≤ 4 * (n : ℝ) * (k : ℝ) * R ^ 2 / ((m : ℝ) - (k : ℝ) - 1)) :
    let R_Q := lplrFirstDynamicRange R n m ε
    let R_Q' := lplrRepairedSecondDynamicRange A m R ε
    ∃ (B B' : ℕ), 1 ≤ B ∧ 1 ≤ B' ∧
      0 < R_Q ∧ 0 < R_Q' ∧
      R_Q = R * Real.sqrt (2 * Real.log (16 * R ^ 2 * (n : ℝ) ^ 2 * (m : ℝ) / ε) / (m : ℝ)) ∧
      R_Q' ≤ 4 * A.rankCondNumber * Real.sqrt ((m : ℝ) / (n : ℝ)) ∧
      (B : ℝ) ≤ max (lplrRepairedBitBudgetB1 R n k m ε)
        (lplrRepairedBitBudgetB2 (8 * Real.sqrt 8) A m R ε) + 1 ∧
      (B' : ℝ) ≤ Real.logb 2 (8 * R * A.rankCondNumber *
        Real.sqrt ((n : ℝ) * (m : ℝ) / ε) + 1) + 1 ∧
      ((B : ℝ) + (B' : ℝ)) / 2 ≤
        (max (lplrRepairedBitBudgetB1 R n k m ε)
            (lplrRepairedBitBudgetB2 (8 * Real.sqrt 8) A m R ε) +
          Real.logb 2 (8 * R * A.rankCondNumber * Real.sqrt ((n : ℝ) * (m : ℝ) / ε) + 1)) / 2 +
          1 ∧
      ∫ w, ‖(lplrFactorization A R_Q B R_Q' B' w.1 w.2.1 w.2.2).1 *
            (lplrFactorization A R_Q B R_Q' B' w.1 w.2.1 w.2.2).2 - A‖ ^ 2 ∂lplrMeasure n n m ≤
        (1 + oversamplingRatio k m) * ‖A.truncatedSVD k - A‖ ^ 2 + ε := by
  have hm : 1 ≤ m := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hmargin' : 1 + lplrTailParam n m R ε ≤ Real.sqrt ((A.rank : ℝ) / (m : ℝ)) / 2 := by
    rwa [hrank, ← sketchAspectRatio_def]
  obtain ⟨B, B', hB1, hB'1, hRQ, hRQ', hRQ_eq, hRQ'_le, hB_ub, hB'_ub, havg, herr⟩ :=
    lplr_approximation_error_repaired_budgets hA hn hn hk hkm (by omega) hmargin' hε hε_ub
  have hrad_eq : (n : ℝ) * (n : ℝ) * (m : ℝ) / ((A.rank : ℝ) * ε) = (n : ℝ) * (m : ℝ) / ε := by
    rw [hrank]; field_simp [hn_pos.ne']
  rw [hrank] at hRQ'_le; rw [hrad_eq] at hB'_ub havg
  have havg_eq : ((B : ℝ) * ((n : ℝ) * (m : ℝ)) + (B' : ℝ) * ((m : ℝ) * (n : ℝ))) /
      ((m : ℝ) * ((n : ℝ) + (n : ℝ))) = ((B : ℝ) + (B' : ℝ)) / 2 := by
    field_simp [hn_pos.ne', hm_pos.ne']; ring
  have hrhs_eq : ((n : ℝ) / ((n : ℝ) + (n : ℝ))) * max (lplrRepairedBitBudgetB1 R n k m ε)
        (lplrRepairedBitBudgetB2 (8 * Real.sqrt 8) A m R ε) +
      ((n : ℝ) / ((n : ℝ) + (n : ℝ))) * Real.logb 2 (8 * R * A.rankCondNumber *
        Real.sqrt ((n : ℝ) * (m : ℝ) / ε) + 1) + 1 =
      (max (lplrRepairedBitBudgetB1 R n k m ε)
          (lplrRepairedBitBudgetB2 (8 * Real.sqrt 8) A m R ε) +
        Real.logb 2 (8 * R * A.rankCondNumber * Real.sqrt ((n : ℝ) * (m : ℝ) / ε) + 1)) / 2 + 1 :=
    by field_simp [hn_pos.ne']; ring
  rw [havg_eq, hrhs_eq] at havg
  exact ⟨B, B', hB1, hB'1, hRQ, hRQ', hRQ_eq, hRQ'_le, hB_ub, hB'_ub, havg, herr⟩

/-- Bounded-entry row-norm reduction: `A.entryMaxNorm ≤ C` (`C > 0`, `1 ≤ d`) implies
`HasBoundedRowNorms A (C * √d)`. -/
theorem HasBoundedRowNorms.of_entryMaxNorm_le {n d : ℕ} {A : Matrix (Fin n) (Fin d) ℝ} {C : ℝ}
    (hC : 0 < C) (hd : 1 ≤ d) (hA : A.entryMaxNorm ≤ C) :
    HasBoundedRowNorms A (C * Real.sqrt (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  refine hasBoundedRowNorms_iff.mpr ⟨mul_pos hC (Real.sqrt_pos.mpr hd_pos), fun i ↦ ?_⟩
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt hd_pos.le]
  refine (Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin d)) _ (C ^ 2) fun j _ ↦ ?_).trans_eq
    (by simp [nsmul_eq_mul, mul_comm])
  rw [WithLp.ofLp_toLp, Matrix.row_apply, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((Matrix.abs_entry_le_entryMaxNorm A i j).trans hA) 2

/-- Bounded-entry `LPLR` approximation error specialization (`A.entryMaxNorm ≤ C` implies
`R = C * √d`, replacing `16 * R² * n² * m / ε` by `16 * C² * n² * d * m / ε`). -/
theorem lplr_approximation_error_bounded_entries {n d k m B B' : ℕ}
    {A : Matrix (Fin n) (Fin d) ℝ} {C ε : ℝ} (hC : 0 < C) (hA : A.entryMaxNorm ≤ C)
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hk : 1 ≤ k) (hkm : k + 2 ≤ m) (hmr : m ≤ A.rank)
    (hgap : 0 < Real.sqrt ((A.rank : ℝ) / (m : ℝ)) - 1 -
      lplrTailParam n m (C * Real.sqrt (d : ℝ)) ε)
    (hε : 0 < ε)
    (hε_ub : ε ≤ 4 * (n : ℝ) * (k : ℝ) * (C ^ 2 * (d : ℝ)) / ((m : ℝ) - (k : ℝ) - 1))
    (hB : max (lplrRepairedBitBudgetB1 (C * Real.sqrt (d : ℝ)) n k m ε)
      (lplrRepairedBitBudgetB2 (8 * Real.sqrt 8) A m (C * Real.sqrt (d : ℝ)) ε) ≤ (B : ℝ))
    (hB' : lplrRepairedBitBudgetB' A m (C * Real.sqrt (d : ℝ)) ε ≤ (B' : ℝ)) :
    lplrFirstDynamicRange (C * Real.sqrt (d : ℝ)) n m ε = C * Real.sqrt (2 * (d : ℝ) *
        Real.log (16 * C ^ 2 * (n : ℝ) ^ 2 * (d : ℝ) * (m : ℝ) / ε) / (m : ℝ)) ∧
      ∫ w, ‖(lplrFactorization A (lplrFirstDynamicRange (C * Real.sqrt (d : ℝ)) n m ε) B
              (lplrRepairedSecondDynamicRange A m (C * Real.sqrt (d : ℝ)) ε) B'
              w.1 w.2.1 w.2.2).1 *
            (lplrFactorization A (lplrFirstDynamicRange (C * Real.sqrt (d : ℝ)) n m ε) B
              (lplrRepairedSecondDynamicRange A m (C * Real.sqrt (d : ℝ)) ε) B'
              w.1 w.2.1 w.2.2).2 - A‖ ^ 2 ∂lplrMeasure n d m ≤
        (1 + oversamplingRatio k m) * ‖A.truncatedSVD k - A‖ ^ 2 + ε := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hR_rows := HasBoundedRowNorms.of_entryMaxNorm_le hC hd hA
  have hR_sq : (C * Real.sqrt (d : ℝ)) ^ 2 = C ^ 2 * (d : ℝ) := by
    rw [mul_pow, Real.sq_sqrt hd_pos.le]
  have hε_ub' : ε ≤ 4 * (n : ℝ) * (k : ℝ) * (C * Real.sqrt (d : ℝ)) ^ 2 /
      ((m : ℝ) - (k : ℝ) - 1) := by rwa [hR_sq]
  refine ⟨?_, lplr_approximation_error_formal_repaired hR_rows hn hd hk hkm hmr hgap hε hε_ub'
    hB hB'⟩
  rw [lplrFirstDynamicRange_def, hR_sq]
  have hlog_nn : 0 ≤ 2 * Real.log (16 * (C ^ 2 * (d : ℝ)) * (n : ℝ) ^ 2 * (m : ℝ) / ε) / (m : ℝ) :=
    div_nonneg (mul_nonneg zero_le_two (Real.log_pos ((one_lt_div hε).mpr
      (hR_sq ▸ eps_lt_first_log_arg hR_rows.pos hn hk hkm hε_ub'))).le) hm_pos.le
  rw [mul_assoc, ← Real.sqrt_mul hd_pos.le]
  congr 2
  have heq_log : 16 * (C ^ 2 * (d : ℝ)) * (n : ℝ) ^ 2 * (m : ℝ) / ε =
      16 * C ^ 2 * (n : ℝ) ^ 2 * (d : ℝ) * (m : ℝ) / ε := by ring
  rw [heq_log]; ring

private lemma hasBoundedRowNorms_one (n : ℕ) :
    HasBoundedRowNorms (1 : Matrix (Fin n) (Fin n) ℝ) 1 := by
  rw [hasBoundedRowNorms_iff]; refine ⟨one_pos, fun i ↦ ?_⟩
  have hsq : ‖(WithLp.toLp 2 ((1 : Matrix (Fin n) (Fin n) ℝ).row i) :
      EuclideanSpace ℝ (Fin n))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  exact (sq_le_one_iff₀ (norm_nonneg _)).mp hsq.le
private lemma frobenius_sub_truncatedSVD_one_sq {n k : ℕ} (hkn : k ≤ n) :
    ‖(1 : Matrix (Fin n) (Fin n) ℝ).truncatedSVD k - 1‖ ^ 2 = (n : ℝ) - (k : ℝ) := by
  let D₁ : Matrix.CompactSVD n n n := ⟨1, fun _ ↦ 1, 1⟩
  have hcomp : D₁.IsCompactSVD (1 : Matrix (Fin n) (Fin n) ℝ) :=
    ⟨Matrix.isOrthonormalCols_iff.mpr (by simp [D₁]),
      Matrix.isOrthonormalCols_iff.mpr (by simp [D₁]), fun _ ↦ zero_le_one, by
        ext i j; simp [D₁, Matrix.CompactSVD.eval_apply, Matrix.one_apply]⟩
  have hmin : n = min n n := (min_self n).symm
  have ht : (D₁.castRank hmin).IsOrderedThinSVD (1 : Matrix (Fin n) (Fin n) ℝ) :=
    ⟨hcomp.castRank hmin, antitone_const⟩
  have hsv : ∀ j : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin.singularValues j = 1 :=
    fun j ↦ by simpa [D₁] using (ht.singularValues_eq (Fin.cast hmin j)).symm
  have hcard : ((Finset.univ : Finset (Fin n)).filter (fun j : Fin n ↦ k ≤ (j : ℕ))).card =
      n - k := by
    have heq : Finset.map ⟨Fin.val, Fin.val_injective⟩
        ((Finset.univ : Finset (Fin n)).filter fun j : Fin n ↦ k ≤ (j : ℕ)) = Finset.Ico k n := by
      ext m; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, Finset.mem_Ico]
      exact ⟨fun ⟨j, hj, hjm⟩ ↦ ⟨hjm ▸ hj, hjm ▸ j.isLt⟩, fun ⟨hkm, hmn⟩ ↦ ⟨⟨m, hmn⟩, hkm, rfl⟩⟩
    simpa [Nat.card_Ico] using congrArg Finset.card heq
  let eqv := finCongr (by rw [Fintype.card_fin, min_self] :
    min (Fintype.card (Fin n)) (Fintype.card (Fin n)) = n)
  have hterm : ∀ j : Fin (min (Fintype.card (Fin n)) (Fintype.card (Fin n))),
      (if k ≤ (j : ℕ) then (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin.singularValues j ^ 2
        else 0) = if k ≤ (eqv j : ℕ) then (1 : ℝ) else 0 := fun j ↦ by
    have hj := hsv (eqv j); simp only [eqv, finCongr_apply, Fin.val_cast] at hj ⊢; rw [hj, one_pow]
  rw [norm_sub_rev, Matrix.frobenius_norm_sub_truncatedSVD_sq, Finset.sum_filter,
    Fintype.sum_equiv eqv _ (fun j : Fin n ↦ if k ≤ (j : ℕ) then (1 : ℝ) else 0) hterm,
    ← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul, mul_one, Nat.cast_sub hkn]
/-- Concrete intended-domain non-vacuity witness: `A = (1 : Matrix (Fin 64) (Fin 64) ℝ)` with
`R = 1`, `k = 1`, `m = 3`, `ε = 1` has `‖A_1 - A‖_F² = 63` and simultaneously inhabits every
hypothesis and conclusion of `lplr_unsaturated_error_repaired` and
`lplr_approximation_error_formal_repaired`. -/
theorem exists_lplr_repaired_intended_domain_witness :
    ∃ (A : Matrix (Fin 64) (Fin 64) ℝ) (B B' : ℕ),
      A ≠ 0 ∧ A.rank = 64 ∧ ‖A.truncatedSVD 1 - A‖ ^ 2 = 63 ∧
      HasBoundedRowNorms A 1 ∧ 1 ≤ (64 : ℕ) ∧ 1 ≤ (1 : ℕ) ∧ 1 + 2 ≤ 3 ∧ 3 ≤ A.rank ∧
      0 < Real.sqrt ((A.rank : ℝ) / ((3 : ℕ) : ℝ)) - 1 - lplrTailParam 64 3 1 1 ∧ (0 : ℝ) < 1 ∧
      (1 : ℝ) ≤ 4 * ((64 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) * (1 : ℝ) ^ 2 /
        (((3 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) - 1) ∧
      max (lplrRepairedBitBudgetB1 1 64 1 3 1)
        (lplrRepairedBitBudgetB2 (8 * Real.sqrt 8) A 3 1 1) ≤ (B : ℝ) ∧
      lplrRepairedBitBudgetB' A 3 1 1 ≤ (B' : ℝ) ∧
      ∫ w, (lplrUnsaturatedEvent A (lplrFirstDynamicRange 1 64 3 1) B
            (lplrRepairedSecondDynamicRange A 3 1 1)).indicator
          (fun z ↦ ‖ditheredMatrixQuant (lplrFirstDynamicRange 1 64 3 1) B (A * z.1) z.2 *
            ditheredMatrixQuant (lplrRepairedSecondDynamicRange A 3 1 1) B'
              ((ditheredMatrixQuant (lplrFirstDynamicRange 1 64 3 1) B (A * z.1) z.2).pinv * A)
              w.2.2 - A‖ ^ 2) (w.1, w.2.1) ∂lplrMeasure 64 64 3 ≤
        (1 + oversamplingRatio 1 3) * ‖A.truncatedSVD 1 - A‖ ^ 2 + 3 * (1 : ℝ) / 4 ∧
      ∫ w, ‖(lplrFactorization A (lplrFirstDynamicRange 1 64 3 1) B
              (lplrRepairedSecondDynamicRange A 3 1 1) B' w.1 w.2.1 w.2.2).1 *
            (lplrFactorization A (lplrFirstDynamicRange 1 64 3 1) B
              (lplrRepairedSecondDynamicRange A 3 1 1) B' w.1 w.2.1 w.2.2).2 - A‖ ^ 2
          ∂lplrMeasure 64 64 3 ≤
        (1 + oversamplingRatio 1 3) * ‖A.truncatedSVD 1 - A‖ ^ 2 + 1 := by
  let A : Matrix (Fin 64) (Fin 64) ℝ := 1
  let B : ℕ := ⌈max (lplrRepairedBitBudgetB1 1 64 1 3 1)
    (lplrRepairedBitBudgetB2 (8 * Real.sqrt 8) A 3 1 1)⌉₊
  let B' : ℕ := ⌈lplrRepairedBitBudgetB' A 3 1 1⌉₊
  have hA_ne : A ≠ 0 := fun h ↦ by simpa [A] using congrFun (congrFun h 0) 0
  have hrank : A.rank = 64 := by simp [A]
  have hres : ‖A.truncatedSVD 1 - A‖ ^ 2 = 63 := by
    simpa [A] using (frobenius_sub_truncatedSVD_one_sq (n := 64) (k := 1) (by decide)).trans
      (by norm_num)
  have hA_rows : HasBoundedRowNorms A 1 := hasBoundedRowNorms_one 64
  have hsqrt_lb : (23 / 5 : ℝ) < Real.sqrt ((64 : ℝ) / 3) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 23 / 5)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have ht_ub : lplrTailParam 64 3 1 1 < 23 / 10 := by
    rw [lplrTailParam_def]; push_cast
    rw [show 32 * (64 : ℝ) * (1 : ℝ) ^ 2 / 1 = (2 : ℝ) ^ 11 by norm_num, Real.log_pow,
      ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 23 / 10)]
    refine Real.sqrt_lt_sqrt (div_nonneg (mul_nonneg zero_le_two
      (mul_nonneg (by norm_num) (Real.log_nonneg one_le_two))) (by norm_num)) ?_
    linarith [Real.log_two_lt_d9]
  have hgap : 0 < Real.sqrt ((A.rank : ℝ) / ((3 : ℕ) : ℝ)) - 1 - lplrTailParam 64 3 1 1 := by
    rw [hrank]; push_cast; linarith
  have hε_ub : (1 : ℝ) ≤ 4 * ((64 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) * (1 : ℝ) ^ 2 /
      (((3 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) - 1) := by norm_num
  have hB : max (lplrRepairedBitBudgetB1 1 64 1 3 1)
      (lplrRepairedBitBudgetB2 (8 * Real.sqrt 8) A 3 1 1) ≤ (B : ℝ) := Nat.le_ceil _
  have hB' : lplrRepairedBitBudgetB' A 3 1 1 ≤ (B' : ℝ) := Nat.le_ceil _
  refine ⟨A, B, B', hA_ne, hrank, hres, hA_rows, by decide, le_rfl, le_rfl, by omega, hgap,
    one_pos, hε_ub, hB, hB', ?_, ?_⟩
  · exact lplr_unsaturated_error_repaired hA_rows (by decide) (by decide) le_rfl le_rfl (by omega)
      hgap one_pos hε_ub hB hB'
  · exact lplr_approximation_error_formal_repaired hA_rows (by decide) (by decide) le_rfl le_rfl
      (by omega) hgap one_pos hε_ub hB hB'
/-- Bounded-entry non-vacuity witness on `A = (1 : Matrix (Fin 64) (Fin 64) ℝ)` with
`C = 1` (`R = 8`), `k = 1`, `m = 3`, `ε = 1`. -/
theorem exists_lplr_bounded_entries_witness :
    ∃ (A : Matrix (Fin 64) (Fin 64) ℝ) (B B' : ℕ),
      A ≠ 0 ∧ A.rank = 64 ∧ A.entryMaxNorm ≤ 1 ∧ ‖A.truncatedSVD 1 - A‖ ^ 2 = 63 ∧
      0 < Real.sqrt ((A.rank : ℝ) / ((3 : ℕ) : ℝ)) - 1 -
        lplrTailParam 64 3 (1 * Real.sqrt ((64 : ℕ) : ℝ)) 1 ∧
      max (lplrRepairedBitBudgetB1 (1 * Real.sqrt ((64 : ℕ) : ℝ)) 64 1 3 1)
        (lplrRepairedBitBudgetB2 (8 * Real.sqrt 8) A 3 (1 * Real.sqrt ((64 : ℕ) : ℝ)) 1) ≤
        (B : ℝ) ∧
      lplrRepairedBitBudgetB' A 3 (1 * Real.sqrt ((64 : ℕ) : ℝ)) 1 ≤ (B' : ℝ) ∧
      ∫ w, ‖(lplrFactorization A
              (lplrFirstDynamicRange (1 * Real.sqrt ((64 : ℕ) : ℝ)) 64 3 1) B
              (lplrRepairedSecondDynamicRange A 3 (1 * Real.sqrt ((64 : ℕ) : ℝ)) 1) B'
              w.1 w.2.1 w.2.2).1 *
            (lplrFactorization A
              (lplrFirstDynamicRange (1 * Real.sqrt ((64 : ℕ) : ℝ)) 64 3 1) B
              (lplrRepairedSecondDynamicRange A 3 (1 * Real.sqrt ((64 : ℕ) : ℝ)) 1) B'
              w.1 w.2.1 w.2.2).2 - A‖ ^ 2 ∂lplrMeasure 64 64 3 ≤
        (1 + oversamplingRatio 1 3) * ‖A.truncatedSVD 1 - A‖ ^ 2 + 1 := by
  let A : Matrix (Fin 64) (Fin 64) ℝ := 1
  let R : ℝ := 1 * Real.sqrt ((64 : ℕ) : ℝ)
  let B : ℕ := ⌈max (lplrRepairedBitBudgetB1 R 64 1 3 1)
    (lplrRepairedBitBudgetB2 (8 * Real.sqrt 8) A 3 R 1)⌉₊
  let B' : ℕ := ⌈lplrRepairedBitBudgetB' A 3 R 1⌉₊
  have hA_ne : A ≠ 0 := fun h ↦ by simpa [A] using congrFun (congrFun h 0) 0
  have hrank : A.rank = 64 := by simp [A]
  have hmax : A.entryMaxNorm ≤ 1 := (Matrix.entryMaxNorm_le_iff _).mpr ⟨zero_le_one, fun i j ↦ by
    by_cases h : i = j <;> simp [A, h]⟩
  have hres : ‖A.truncatedSVD 1 - A‖ ^ 2 = 63 := by
    simpa [A] using (frobenius_sub_truncatedSVD_one_sq (n := 64) (k := 1) (by decide)).trans
      (by norm_num)
  have hR_eq : R = 8 := by
    dsimp [R]; rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have hsqrt_lb : (23 / 5 : ℝ) < Real.sqrt ((64 : ℝ) / 3) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 23 / 5)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have ht_ub : lplrTailParam 64 3 R 1 < 3 := by
    rw [lplrTailParam_def, hR_eq]; push_cast
    rw [show 32 * (64 : ℝ) * (8 : ℝ) ^ 2 / 1 = (2 : ℝ) ^ 17 by norm_num, Real.log_pow]
    refine (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 3)).mpr ?_
    push_cast
    linarith [Real.log_two_lt_d9]
  have hgap : 0 < Real.sqrt ((A.rank : ℝ) / ((3 : ℕ) : ℝ)) - 1 - lplrTailParam 64 3 R 1 := by
    rw [hrank]; push_cast; linarith
  have hε_ub : (1 : ℝ) ≤ 4 * ((64 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) *
      ((1 : ℝ) ^ 2 * ((64 : ℕ) : ℝ)) / (((3 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) - 1) := by norm_num
  have hB : max (lplrRepairedBitBudgetB1 R 64 1 3 1)
      (lplrRepairedBitBudgetB2 (8 * Real.sqrt 8) A 3 R 1) ≤ (B : ℝ) := Nat.le_ceil _
  have hB' : lplrRepairedBitBudgetB' A 3 R 1 ≤ (B' : ℝ) := Nat.le_ceil _
  exact ⟨A, B, B', hA_ne, hrank, hmax, hres, hgap, hB, hB',
    (lplr_approximation_error_bounded_entries one_pos hmax (by decide) (by decide) le_rfl le_rfl
      (by omega) hgap one_pos hε_ub hB hB').2⟩
/-- Concrete `256 × 256` spectral-margin witness satisfying all conclusions of
`lplr_approximation_error_informal_corollary` and `lplr_approximation_error_repaired_budgets`. -/
theorem exists_lplr_repaired_budgets_witness :
    ∃ (A : Matrix (Fin 256) (Fin 256) ℝ),
      A ≠ 0 ∧ A.rank = 256 ∧ ‖A.truncatedSVD 1 - A‖ ^ 2 = 255 ∧
      HasBoundedRowNorms A 1 ∧ 1 ≤ (256 : ℕ) ∧ 1 ≤ (1 : ℕ) ∧ 1 + 2 ≤ 3 ∧ 3 ≤ 256 ∧
      1 + lplrTailParam 256 3 1 1 ≤ Real.sqrt (sketchAspectRatio 256 3) / 2 ∧
      (0 : ℝ) < 1 ∧
      (1 : ℝ) ≤ 4 * ((256 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) * (1 : ℝ) ^ 2 /
        (((3 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) - 1) ∧
      let R_Q := lplrFirstDynamicRange 1 256 3 1
      let R_Q' := lplrRepairedSecondDynamicRange A 3 1 1
      ∃ (B B' : ℕ), 1 ≤ B ∧ 1 ≤ B' ∧
        R_Q' ≤ 4 * A.rankCondNumber * Real.sqrt ((3 : ℝ) / (256 : ℝ)) ∧
        ∫ w, ‖(lplrFactorization A R_Q B R_Q' B' w.1 w.2.1 w.2.2).1 *
              (lplrFactorization A R_Q B R_Q' B' w.1 w.2.1 w.2.2).2 - A‖ ^ 2
            ∂lplrMeasure 256 256 3 ≤
          (1 + oversamplingRatio 1 3) * ‖A.truncatedSVD 1 - A‖ ^ 2 + 1 := by
  let A : Matrix (Fin 256) (Fin 256) ℝ := 1
  have hA_ne : A ≠ 0 := fun h ↦ by simpa [A] using congrFun (congrFun h 0) 0
  have hrank : A.rank = 256 := by simp [A]
  have hres : ‖A.truncatedSVD 1 - A‖ ^ 2 = 255 := by
    simpa [A] using (frobenius_sub_truncatedSVD_one_sq (n := 256) (k := 1) (by decide)).trans
      (by norm_num)
  have hA_rows : HasBoundedRowNorms A 1 := hasBoundedRowNorms_one 256
  have hsqrt_lb : (92 : ℝ) / 10 < Real.sqrt (sketchAspectRatio 256 3) := by
    rw [sketchAspectRatio_def, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 92 / 10)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have ht_ub : lplrTailParam 256 3 1 1 < 5 / 2 := by
    rw [lplrTailParam_def]; push_cast
    rw [show 32 * (256 : ℝ) * (1 : ℝ) ^ 2 / 1 = (2 : ℝ) ^ 13 by norm_num, Real.log_pow,
      ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 2)]
    refine Real.sqrt_lt_sqrt (div_nonneg (mul_nonneg zero_le_two
      (mul_nonneg (by norm_num) (Real.log_nonneg one_le_two))) (by norm_num)) ?_
    linarith [Real.log_two_lt_d9]
  have hmargin : 1 + lplrTailParam 256 3 1 1 ≤ Real.sqrt (sketchAspectRatio 256 3) / 2 := by
    linarith
  have hε_ub : (1 : ℝ) ≤ 4 * ((256 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) * (1 : ℝ) ^ 2 /
      (((3 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) - 1) := by norm_num
  obtain ⟨B, B', hB1, hB'1, _, _, _, hRQ'_le, _, _, _, herr⟩ :=
    lplr_approximation_error_informal_corollary hA_rows (by decide) le_rfl le_rfl (by decide)
      hrank hmargin one_pos hε_ub
  exact ⟨A, hA_ne, hrank, hres, hA_rows, by decide, le_rfl, le_rfl, by decide, hmargin, one_pos,
    hε_ub, B, B', hB1, hB'1, by simpa using hRQ'_le, herr⟩

end Papers.arxiv_2310_11028

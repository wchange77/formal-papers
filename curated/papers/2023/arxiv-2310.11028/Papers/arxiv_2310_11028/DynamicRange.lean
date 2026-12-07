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

import PaperLib.Probability.RandomMatrix.GaussianSpectrumConcentration
import PaperLib.Probability.RandomMatrix.SubgaussianOperatorNorm
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Dynamic Range of Uniformly Dithered Quantizers (`arXiv:2310.11028v1`)

High-probability entrywise maximum-norm bounds ensuring unsaturation of the first and second
uniformly dithered matrix quantizers in randomized low-precision low-rank (`LPLR`) factorization,
proved under standard Lean axioms.

## Source correspondence

- `\label{app:dynamic-range-of-quantizers}`,
  `\label{lemma:max-norm-first-quantizer-input}` (`arXiv:2310.11028v1`): `lplrFirstDynamicRange`,
  `map_mul_apply_scaledSketchMeasure`, `measureReal_maxNorm_mul_scaledSketch_gt_lt`,
  `measureReal_maxNorm_mul_scaledSketch_gt_le`, `measureReal_lplrFirstDynamicRange_lt_maxNorm_lt`,
  `measureReal_lplrFirstDynamicRange_lt_maxNorm_le`,
  `lt_measureReal_maxNorm_le_lplrFirstDynamicRange`,
  `le_measureReal_maxNorm_le_lplrFirstDynamicRange`.
- `\label{subapp:quantization-second-low-rank-factor}`,
  `\label{eq:lower-bound_bit-budget-Q_1}` (`arXiv:2310.11028v1`): `lplrTailParam`,
  `lplrPaperKappa`, `lplrPaperBitBudgetB2`, `lplrRepairedSecondDynamicRange`,
  `lplrRepairedBitBudgetB2`, `rank_le_min`, `minSingularValue_mul_ge_minPosSingularValue_mul`,
  `map_topRightSingularRows_mul_scaledSketchMeasure`,
  `measureReal_opNorm_ditheredMatrixQuant_sub_gt_le`,
  `measureReal_not_unsaturated_lplr_lt`, `measureReal_not_unsaturated_lplr_le`,
  `lt_measureReal_maxNorm_second_quantizer_repaired`,
  `le_measureReal_maxNorm_second_quantizer_repaired`,
  `exists_const_measureReal_maxNorm_second_quantizer_repaired`,
  `lt_measureReal_maxNorm_second_quantizer_square_fullRank`.

## Formalization Notes

- In `\label{lem:max-norm-second-quantizer-input}` (`arXiv:2310.11028v1`, `main.tex` lines
  1624–1815), equation `\label{eq:lower-bound-sigma_min(AS)-step-2}` treats `V_kᵀ S ∈ ℝ^{k × m}`
  as having the same minimum singular value as `S ∈ ℝ^{d × m}` even when `k < m` (`σ_min = 0`),
  equation `\label{eq:lower-bound-sigma_min(AS)-step-3}` uses `d / m` rather than `rank(A) / m`,
  and equation `\label{eq:upper-bound-specnorm-E}` uses `√d` rather than `√n` for `E ∈ ℝ^{n × m}`.
  Retaining the `σ_r`-branch on `V_rᵀ S` (`m ≤ A.rank`) and the `n × m` operator-norm dimension
  gives `measureReal_not_unsaturated_lplr_lt` and `lt_measureReal_maxNorm_second_quantizer_repaired`
  (while the companion counterexample module refutes the unrepaired bound for every `C > 0`).
-/

public section

namespace Papers.arxiv_2310_11028

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Matrix Matrix.Norms.Frobenius

/-! ### 1. Dynamic-range and bit-budget parameters -/

/-- Dynamic range `R * √(2 log(16 R² n² m / ε) / m)` of the first matrix quantizer on `A * S`. -/
noncomputable def lplrFirstDynamicRange (R : ℝ) (n m : ℕ) (ε : ℝ) : ℝ :=
  R * Real.sqrt (2 * Real.log (16 * R ^ 2 * (n : ℝ) ^ 2 * (m : ℝ) / ε) / (m : ℝ))
theorem lplrFirstDynamicRange_def (R : ℝ) (n m : ℕ) (ε : ℝ) : lplrFirstDynamicRange R n m ε =
    R * Real.sqrt (2 * Real.log (16 * R ^ 2 * (n : ℝ) ^ 2 * (m : ℝ) / ε) / (m : ℝ)) := by rfl
/-- Spectral tail deviation parameter `t = √(2 log(32 n R² / ε) / m)` for the second quantizer. -/
noncomputable def lplrTailParam (n m : ℕ) (R ε : ℝ) : ℝ :=
  Real.sqrt (2 * Real.log (32 * (n : ℝ) * R ^ 2 / ε) / (m : ℝ))
theorem lplrTailParam_def (n m : ℕ) (R ε : ℝ) :
    lplrTailParam n m R ε = Real.sqrt (2 * Real.log (32 * (n : ℝ) * R ^ 2 / ε) / (m : ℝ)) := by rfl
/-- Unrepaired effective condition-number parameter `κ` combining `κ(A)` and the `κ(A_k)` branch. -/
noncomputable def lplrPaperKappa {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (k m : ℕ) (R ε : ℝ) : ℝ :=
  let γ := sketchAspectRatio d m; let t := lplrTailParam n m R ε
  let σ_k := A.toEuclideanLin.singularValues (k - 1); let σ_k1 := A.toEuclideanLin.singularValues k
  min A.rankCondNumber
    (truncCondNumber A k / (1 - (σ_k1 / σ_k) * ((Real.sqrt γ + 1 + t) / (Real.sqrt γ - 1 - t))))
theorem lplrPaperKappa_def {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (k m : ℕ) (R ε : ℝ) :
    lplrPaperKappa A k m R ε =
      let γ := sketchAspectRatio d m; let t := lplrTailParam n m R ε
      let σ_k := A.toEuclideanLin.singularValues (k - 1)
      let σ_k1 := A.toEuclideanLin.singularValues k
      min A.rankCondNumber (truncCondNumber A k /
        (1 - (σ_k1 / σ_k) * ((Real.sqrt γ + 1 + t) / (Real.sqrt γ - 1 - t)))) := by rfl
/-- Unrepaired first-quantizer bit-budget threshold parameterized by sub-Gaussian constant `C`. -/
noncomputable def lplrPaperBitBudgetB2 (C : ℝ) {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (k m : ℕ) (R ε : ℝ) : ℝ :=
  let γ := sketchAspectRatio d m; let t := lplrTailParam n m R ε
  let σ_k := A.toEuclideanLin.singularValues (k - 1); let σ_k1 := A.toEuclideanLin.singularValues k
  let μ := max A.minPosSingularValue (σ_k - σ_k1 * ((Real.sqrt γ + 1 + t) / (Real.sqrt γ - 1 - t)))
  Real.logb 2 (4 * C * R / (μ * Real.log 2) *
    ((Real.sqrt γ + 1 + t / Real.sqrt 2) / (Real.sqrt γ - 1 - t)) *
    Real.sqrt (2 * Real.log (16 * R ^ 2 * (n : ℝ) ^ 2 * (m : ℝ) / ε)) + 1)
theorem lplrPaperBitBudgetB2_def (C : ℝ) {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (k m : ℕ)
    (R ε : ℝ) : lplrPaperBitBudgetB2 C A k m R ε =
      let γ := sketchAspectRatio d m; let t := lplrTailParam n m R ε
      let σ_k := A.toEuclideanLin.singularValues (k - 1)
      let σ_k1 := A.toEuclideanLin.singularValues k
      let μ := max A.minPosSingularValue
        (σ_k - σ_k1 * ((Real.sqrt γ + 1 + t) / (Real.sqrt γ - 1 - t)))
      Real.logb 2 (4 * C * R / (μ * Real.log 2) *
        ((Real.sqrt γ + 1 + t / Real.sqrt 2) / (Real.sqrt γ - 1 - t)) *
        Real.sqrt (2 * Real.log (16 * R ^ 2 * (n : ℝ) ^ 2 * (m : ℝ) / ε)) + 1) := by rfl
/-- Repaired dynamic range `2 κ(A) / (√(rank(A) / m) - 1 - t)` of the second matrix quantizer. -/
noncomputable def lplrRepairedSecondDynamicRange {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (m : ℕ) (R ε : ℝ) : ℝ :=
  2 * A.rankCondNumber / (Real.sqrt ((A.rank : ℝ) / (m : ℝ)) - 1 - lplrTailParam n m R ε)
theorem lplrRepairedSecondDynamicRange_def {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (m : ℕ)
    (R ε : ℝ) : lplrRepairedSecondDynamicRange A m R ε = 2 * A.rankCondNumber /
      (Real.sqrt ((A.rank : ℝ) / (m : ℝ)) - 1 - lplrTailParam n m R ε) := by rfl
/-- Repaired first-quantizer bit-budget threshold ensuring `‖Q(A * S) - A * S‖₂ ≤ σ_r (√γ_r - 1 - t)
/ 2` with conditional failure probability at most `ε / (16 n R²)`. -/
noncomputable def lplrRepairedBitBudgetB2 (C : ℝ) {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (m : ℕ) (R ε : ℝ) : ℝ :=
  let t := lplrTailParam n m R ε; let γ_r := (A.rank : ℝ) / (m : ℝ); let γ_row := (n : ℝ) / (m : ℝ)
  Real.logb 2 (4 * C * R / (A.minPosSingularValue * Real.log 2) *
    ((Real.sqrt γ_row + 1 + t / Real.sqrt 2) / (Real.sqrt γ_r - 1 - t)) *
    Real.sqrt (2 * Real.log (16 * R ^ 2 * (n : ℝ) ^ 2 * (m : ℝ) / ε)) + 1)
theorem lplrRepairedBitBudgetB2_def (C : ℝ) {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (m : ℕ)
    (R ε : ℝ) : lplrRepairedBitBudgetB2 C A m R ε =
      let t := lplrTailParam n m R ε
      let γ_r := (A.rank : ℝ) / (m : ℝ); let γ_row := (n : ℝ) / (m : ℝ)
      Real.logb 2 (4 * C * R / (A.minPosSingularValue * Real.log 2) *
        ((Real.sqrt γ_row + 1 + t / Real.sqrt 2) / (Real.sqrt γ_r - 1 - t)) *
        Real.sqrt (2 * Real.log (16 * R ^ 2 * (n : ℝ) ^ 2 * (m : ℝ) / ε)) + 1) := by rfl
/-- Positivity of `lplrFirstDynamicRange R n m ε` when `0 < R`, `1 ≤ m`, and
`0 < ε < 16 R² n² m`. -/
theorem lplrFirstDynamicRange_pos {R ε : ℝ} {n m : ℕ} (hR : 0 < R) (hm : 1 ≤ m) (hε : 0 < ε)
    (hε_ub : ε < 16 * R ^ 2 * (n : ℝ) ^ 2 * (m : ℝ)) : 0 < lplrFirstDynamicRange R n m ε :=
  mul_pos hR (Real.sqrt_pos.mpr (div_pos
    (mul_pos two_pos (Real.log_pos ((one_lt_div hε).mpr hε_ub))) (Nat.cast_pos.mpr (by omega))))
/-- Nonnegativity of `lplrTailParam n m R ε`. -/
theorem lplrTailParam_nonneg (n m : ℕ) (R ε : ℝ) : 0 ≤ lplrTailParam n m R ε := Real.sqrt_nonneg _
/-- Positivity of `lplrTailParam n m R ε` when `1 ≤ m` and `0 < ε < 32 n R²`. -/
theorem lplrTailParam_pos {R ε : ℝ} {n m : ℕ} (hm : 1 ≤ m) (hε : 0 < ε)
    (hε_ub : ε < 32 * (n : ℝ) * R ^ 2) : 0 < lplrTailParam n m R ε :=
  Real.sqrt_pos.mpr (div_pos (mul_pos two_pos (Real.log_pos ((one_lt_div hε).mpr hε_ub)))
    (Nat.cast_pos.mpr (by omega)))
/-- Positivity of `lplrRepairedSecondDynamicRange A m R ε` under `m ≤ A.rank` and positive
spectral margin. -/
theorem lplrRepairedSecondDynamicRange_pos {n d m : ℕ} {A : Matrix (Fin n) (Fin d) ℝ} {R ε : ℝ}
    (hm : 1 ≤ m) (hmr : m ≤ A.rank)
    (hgap : 0 < Real.sqrt ((A.rank : ℝ) / (m : ℝ)) - 1 - lplrTailParam n m R ε) :
    0 < lplrRepairedSecondDynamicRange A m R ε := by
  have hA_ne : A ≠ 0 := by intro h0; subst h0; simp only [Matrix.rank_zero] at hmr; omega
  have hκ_pos : 0 < A.rankCondNumber :=
    zero_lt_one.trans_le (Matrix.one_le_rankCondNumber_of_ne_zero hA_ne)
  rw [lplrRepairedSecondDynamicRange_def]; positivity
/-- Specialization of `lplrRepairedSecondDynamicRange` when `A.rank = d`. -/
theorem lplrRepairedSecondDynamicRange_of_rank_eq {n d m : ℕ} {A : Matrix (Fin n) (Fin d) ℝ}
    (hr : A.rank = d) (R ε : ℝ) : lplrRepairedSecondDynamicRange A m R ε =
      2 * A.rankCondNumber / (Real.sqrt (sketchAspectRatio d m) - 1 - lplrTailParam n m R ε) := by
  rw [lplrRepairedSecondDynamicRange_def, hr, sketchAspectRatio_def]

/-! ### 2. First quantizer dynamic range (max norm of `A * S`) -/

/-- Marginal Gaussian law `N(0, ‖A.row i‖₂² / m)` of each sketched entry `(A * S) i j`. -/
theorem map_mul_apply_scaledSketchMeasure {n d m : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (i : Fin n) (j : Fin m) :
    (scaledSketchMeasure d m).map (fun S ↦ (A * S) i j) = ProbabilityTheory.gaussianReal 0
      ⟨‖(WithLp.toLp 2 (A.row i) : EuclideanSpace ℝ (Fin d))‖ ^ 2 / (m : ℝ),
        div_nonneg (sq_nonneg _) (Nat.cast_nonneg m)⟩ := by
  let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (A.row i)
  have htr : Measurable (Matrix.transpose : Matrix (Fin d) (Fin m) ℝ → _) := by
    rw [Matrix.measurable_iff]; intro _ _; exact Matrix.measurable_apply
  have hm_eval : Measurable fun T : Matrix (Fin m) (Fin d) ℝ ↦ (T *ᵥ x.ofLp) j := by
    simp only [Matrix.mulVec, dotProduct]; fun_prop
  rw [show (fun S : Matrix (Fin d) (Fin m) ℝ ↦ (A * S) i j) =
      (fun T : Matrix (Fin m) (Fin d) ℝ ↦ (T *ᵥ x.ofLp) j) ∘ Matrix.transpose by
    ext S; simp [x, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm],
    ← Measure.map_map hm_eval htr, map_transpose_scaledSketchMeasure]
  exact map_mulVec_apply_leftSketchMeasure x j
private lemma measureReal_gaussianReal_abs_gt_lt {R t : ℝ} {m : ℕ} {v : ℝ≥0} (hR : 0 < R)
    (hm : 1 ≤ m) (ht : 0 < t) (hv : (v : ℝ) ≤ R ^ 2 / (m : ℝ)) :
    (gaussianReal 0 v).real {y | t < |y|} < 2 * Real.exp (-(m : ℝ) * t ^ 2 / (2 * R ^ 2)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  rcases eq_or_ne v 0 with rfl | hv0
  · rw [ProbabilityTheory.gaussianReal_zero_var, Measure.real, Measure.dirac_apply' _
      (measurableSet_lt measurable_const continuous_abs.measurable),
      Set.indicator_of_notMem (by simp [ht.not_gt]), ENNReal.toReal_zero]; positivity
  · set σ₀ := Real.sqrt (v : ℝ)
    have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv0)
    have hσ₀ : 0 < σ₀ := Real.sqrt_pos.mpr hv_pos
    have hp_v : MeasurePreserving (fun z : ℝ ↦ σ₀ * z) (gaussianReal 0 1) (gaussianReal 0 v) := by
      refine ⟨by fun_prop, ?_⟩; rw [ProbabilityTheory.gaussianReal_map_const_mul]
      simp only [mul_zero, mul_one]; congr 1; ext; exact Real.sq_sqrt (NNReal.coe_nonneg v)
    have hp_neg : MeasurePreserving (fun z : ℝ ↦ -z) (gaussianReal 0 1) (gaussianReal 0 1) :=
      ⟨by fun_prop, by simpa using ProbabilityTheory.gaussianReal_map_neg (μ := 0) (v := 1)⟩
    set a := t / σ₀; have ha : 0 < a := div_pos ht hσ₀
    rw [← hp_v.measureReal_preimage (measurableSet_lt measurable_const
      continuous_abs.measurable).nullMeasurableSet, show (fun z : ℝ ↦ σ₀ * z) ⁻¹' {y : ℝ | t < |y|}
        = Set.Ioi a ∪ (fun z ↦ -z) ⁻¹' Set.Ioi a by
      ext z; simp only [mem_preimage, mem_ofPred_eq, mem_union, mem_Ioi, a, div_lt_iff₀' hσ₀,
        lt_abs, mul_neg]]
    have hunion := (measureReal_union_le (μ := gaussianReal 0 1) (Set.Ioi a)
      ((fun z ↦ -z) ⁻¹' Set.Ioi a)).trans_eq (by
        rw [hp_neg.measureReal_preimage measurableSet_Ioi.nullMeasurableSet,
          ← gaussianQ_eq_measureReal_Ioi, ← two_mul])
    have ha_sq : (m : ℝ) * t ^ 2 / (2 * R ^ 2) ≤ a ^ 2 / 2 := by
      rw [show a ^ 2 / 2 = t ^ 2 / (2 * (v : ℝ)) by rw [div_pow, Real.sq_sqrt hv_pos.le]; ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have := (le_div_iff₀ hm_pos).mp hv; nlinarith [sq_nonneg t]
    have hexp : Real.exp (-a ^ 2 / 2) ≤ Real.exp (-(m : ℝ) * t ^ 2 / (2 * R ^ 2)) :=
      Real.exp_le_exp.mpr (by rw [neg_mul, neg_div, neg_div]; linarith)
    linarith [ProbabilityTheory.gaussianQ_lt_half_mul_exp_neg_sq_div_two ha,
      Real.exp_pos (-(m : ℝ) * t ^ 2 / (2 * R ^ 2))]
/-- Union-bound tail inequality `< 2 n m exp(-m t² / (2 R²))` for `(A * S).entryMaxNorm` at
`0 < t`. -/
theorem measureReal_maxNorm_mul_scaledSketch_gt_lt {n d m : ℕ} {A : Matrix (Fin n) (Fin d) ℝ}
    {R t : ℝ} (hA : HasBoundedRowNorms A R) (hn : 1 ≤ n) (hm : 1 ≤ m) (ht : 0 < t) :
    (scaledSketchMeasure d m).real {S | t < (A * S).entryMaxNorm} <
      2 * (n : ℝ) * (m : ℝ) * Real.exp (-(m : ℝ) * t ^ 2 / (2 * R ^ 2)) := by
  have hA_rows := (hasBoundedRowNorms_iff.mp hA).2
  rw [show {S : Matrix (Fin d) (Fin m) ℝ | t < (A * S).entryMaxNorm} =
      ⋃ p : Fin n × Fin m, {S | t < |(A * S) p.1 p.2|} by
    ext S; simp only [mem_ofPred_eq, mem_iUnion, Prod.exists, ← not_le,
      Matrix.entryMaxNorm_le_iff _ |>.trans (and_iff_right ht.le), not_forall]]
  have hle := measureReal_iUnion_fintype_le (μ := scaledSketchMeasure d m)
    (fun p : Fin n × Fin m ↦ {S | t < |(A * S) p.1 p.2|})
  have hne : (Finset.univ : Finset (Fin n × Fin m)).Nonempty :=
    ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
  have hterm : ∀ p ∈ (Finset.univ : Finset (Fin n × Fin m)),
      (scaledSketchMeasure d m).real {S | t < |(A * S) p.1 p.2|} <
        2 * Real.exp (-(m : ℝ) * t ^ 2 / (2 * R ^ 2)) := by
    rintro ⟨i, j⟩ _; dsimp only
    have hp : MeasurePreserving (fun S : Matrix (Fin d) (Fin m) ℝ ↦ (A * S) i j)
        (scaledSketchMeasure d m) (gaussianReal 0
          ⟨‖(WithLp.toLp 2 (A.row i) : EuclideanSpace ℝ (Fin d))‖ ^ 2 / (m : ℝ),
            div_nonneg (sq_nonneg _) (Nat.cast_nonneg m)⟩) :=
      ⟨by simp only [Matrix.mul_apply]; fun_prop, map_mul_apply_scaledSketchMeasure A i j⟩
    change (scaledSketchMeasure d m).real ((fun S ↦ (A * S) i j) ⁻¹' {y | t < |y|}) < _
    rw [hp.measureReal_preimage (measurableSet_lt measurable_const
      continuous_abs.measurable).nullMeasurableSet]
    exact measureReal_gaussianReal_abs_gt_lt hA.pos hm ht (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hA_rows i) 2) (Nat.cast_nonneg m))
  refine hle.trans_lt ((Finset.sum_lt_sum_of_nonempty hne hterm).trans_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul]; ring
/-- Non-strict union-bound tail inequality `≤ 2 n m exp(-m t² / (2 R²))` at `0 ≤ t`. -/
theorem measureReal_maxNorm_mul_scaledSketch_gt_le {n d m : ℕ} {A : Matrix (Fin n) (Fin d) ℝ}
    {R t : ℝ} (hA : HasBoundedRowNorms A R) (hn : 1 ≤ n) (hm : 1 ≤ m) (ht : 0 ≤ t) :
    (scaledSketchMeasure d m).real {S | t < (A * S).entryMaxNorm} ≤
      2 * (n : ℝ) * (m : ℝ) * Real.exp (-(m : ℝ) * t ^ 2 / (2 * R ^ 2)) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · have h1 : (scaledSketchMeasure d m).real {S | 0 < (A * S).entryMaxNorm} ≤ 1 :=
      (measureReal_mono (subset_univ _)).trans_eq probReal_univ
    have hnm : (1 : ℝ) ≤ (n : ℝ) * (m : ℝ) :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast hn) (by exact_mod_cast hm)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
      Real.exp_zero, mul_one]; linarith
  · exact (measureReal_maxNorm_mul_scaledSketch_gt_lt hA hn hm ht_pos).le
/-- Strict failure probability bound `< ε / (8 n R²)` for the first quantizer. -/
theorem measureReal_lplrFirstDynamicRange_lt_maxNorm_lt {n d m : ℕ} {A : Matrix (Fin n) (Fin d) ℝ}
    {R ε : ℝ} (hA : HasBoundedRowNorms A R) (hn : 1 ≤ n) (hm : 1 ≤ m) (hε : 0 < ε) :
    (scaledSketchMeasure d m).real {S | lplrFirstDynamicRange R n m ε < (A * S).entryMaxNorm} <
      ε / (8 * (n : ℝ) * R ^ 2) := by
  have hR := hA.pos; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  by_cases hε_ub : ε < 16 * R ^ 2 * (n : ℝ) ^ 2 * (m : ℝ)
  · set t := lplrFirstDynamicRange R n m ε
    refine (measureReal_maxNorm_mul_scaledSketch_gt_lt hA hn hm
      (lplrFirstDynamicRange_pos hR hm hε hε_ub)).trans_eq ?_
    set L := 16 * R ^ 2 * (n : ℝ) ^ 2 * (m : ℝ) / ε; have hL_pos : 0 < L := by positivity
    have hlog_nn : 0 ≤ 2 * Real.log L / (m : ℝ) :=
      div_nonneg (mul_nonneg zero_le_two (Real.log_pos ((one_lt_div hε).mpr hε_ub)).le) hm_pos.le
    rw [show -(m : ℝ) * t ^ 2 / (2 * R ^ 2) = -Real.log L by
      rw [show t = R * Real.sqrt (2 * Real.log L / (m : ℝ)) from rfl, mul_pow,
        Real.sq_sqrt hlog_nn]; field_simp [hR.ne', hm_pos.ne'],
      Real.exp_neg, Real.exp_log hL_pos]; dsimp only [L]
    field_simp [hR.ne', hn_pos.ne', hm_pos.ne', hε.ne']; ring
  · push Not at hε_ub
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    refine ((measureReal_mono (subset_univ _)).trans_eq probReal_univ).trans_lt ?_
    rw [one_lt_div (by positivity)]; have : (n : ℝ) ≤ (n : ℝ) ^ 2 * (m : ℝ) := by nlinarith
    nlinarith
/-- Non-strict failure probability bound `≤ ε / (8 n R²)` for the first quantizer. -/
theorem measureReal_lplrFirstDynamicRange_lt_maxNorm_le {n d m : ℕ} {A : Matrix (Fin n) (Fin d) ℝ}
    {R ε : ℝ} (hA : HasBoundedRowNorms A R) (hn : 1 ≤ n) (hm : 1 ≤ m) (hε : 0 < ε) :
    (scaledSketchMeasure d m).real {S | lplrFirstDynamicRange R n m ε < (A * S).entryMaxNorm} ≤
      ε / (8 * (n : ℝ) * R ^ 2) :=
  (measureReal_lplrFirstDynamicRange_lt_maxNorm_lt hA hn hm hε).le
/-- With probability strictly exceeding `1 - ε / (8 n R²)`, `(A * S).entryMaxNorm ≤ R_Q`. -/
theorem lt_measureReal_maxNorm_le_lplrFirstDynamicRange {n d m : ℕ}
    {A : Matrix (Fin n) (Fin d) ℝ} {R ε : ℝ} (hA : HasBoundedRowNorms A R) (hn : 1 ≤ n)
    (hm : 1 ≤ m) (hε : 0 < ε) :
    1 - ε / (8 * (n : ℝ) * R ^ 2) < (scaledSketchMeasure d m).real
      {S | (A * S).entryMaxNorm ≤ lplrFirstDynamicRange R n m ε} := by
  have hm_mul : Measurable fun S : Matrix (Fin d) (Fin m) ℝ ↦ A * S := by
    rw [Matrix.measurable_iff]; intro i j; simp only [Matrix.mul_apply]; fun_prop
  have hsum := probReal_add_probReal_compl (μ := scaledSketchMeasure d m)
    (s := {S | (A * S).entryMaxNorm ≤ lplrFirstDynamicRange R n m ε})
    (measurableSet_le (Matrix.continuous_entryMaxNorm.measurable.comp hm_mul) measurable_const)
  rw [show {S : Matrix (Fin d) (Fin m) ℝ |
      (A * S).entryMaxNorm ≤ lplrFirstDynamicRange R n m ε}ᶜ =
      {S | lplrFirstDynamicRange R n m ε < (A * S).entryMaxNorm} by
    ext S; simp only [mem_compl_iff, mem_ofPred_eq, not_le]] at hsum
  linarith [measureReal_lplrFirstDynamicRange_lt_maxNorm_lt hA hn hm hε]
/-- Non-strict unsaturation probability bound
`1 - ε / (8 n R²) ≤ P((A * S).entryMaxNorm ≤ R_Q)`. -/
theorem le_measureReal_maxNorm_le_lplrFirstDynamicRange {n d m : ℕ} {A : Matrix (Fin n) (Fin d) ℝ}
    {R ε : ℝ} (hA : HasBoundedRowNorms A R) (hn : 1 ≤ n) (hm : 1 ≤ m) (hε : 0 < ε) :
    1 - ε / (8 * (n : ℝ) * R ^ 2) ≤
      (scaledSketchMeasure d m).real {S | (A * S).entryMaxNorm ≤ lplrFirstDynamicRange R n m ε} :=
  (lt_measureReal_maxNorm_le_lplrFirstDynamicRange hA hn hm hε).le

/-! ### 3. Repaired second quantizer dynamic range (max norm of `Q(A * S)† * A`) -/

private lemma continuous_opNorm_matrix {n m : ℕ} :
    Continuous (fun G : Matrix (Fin n) (Fin m) ℝ ↦ ‖G.toEuclideanLin.toContinuousLinearMap‖) := by
  let φ : Matrix (Fin n) (Fin m) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap
  exact continuous_norm.comp (LinearMap.continuous_of_finiteDimensional φ)
private lemma continuous_minSingularValue_matrix {d m : ℕ} :
    Continuous (fun G : Matrix (Fin d) (Fin m) ℝ ↦ G.minSingularValue) := by
  rw [show (fun G : Matrix (Fin d) (Fin m) ℝ ↦ G.minSingularValue) =
      (fun x : EuclideanSpace ℝ (Fin d × Fin m) ↦
        (Matrix.of fun i j ↦ x.ofLp (i, j)).minSingularValue) ∘
        fun G : Matrix (Fin d) (Fin m) ℝ ↦ WithLp.toLp 2 (fun p : Fin d × Fin m ↦ G p.1 p.2) from
      funext fun G ↦ by congr 1]
  exact (ProbabilityTheory.lipschitzWith_minSingularValue d m).continuous.comp
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦
      (continuous_apply _).comp (continuous_apply _)))
/-- Matrix rank upper bound `A.rank ≤ min n d`. -/
theorem rank_le_min {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) : A.rank ≤ min n d :=
  le_min (by simpa using A.rank_le_card_height) (by simpa using A.rank_le_card_width)
/-- Compact-SVD singular-value lower bound `(A * S).minSingularValue ≥ σ_min⁺(A) *
(V_rᵀ * S).minSingularValue` along the top `r = A.rank` right singular rows `V_rᵀ`. -/
theorem minSingularValue_mul_ge_minPosSingularValue_mul {n d m : ℕ} {D : Matrix.FullSVD n d}
    {A : Matrix (Fin n) (Fin d) ℝ} (hD : D.IsFullSVD A) (hm : 1 ≤ m)
    (S : Matrix (Fin d) (Fin m) ℝ) :
    A.minPosSingularValue *
        (topRightSingularRows D A.rank (rank_le_min A) * S).minSingularValue ≤
      (A * S).minSingularValue := by
  have hr : A.rank ≤ min n d := rank_le_min A
  set Utilde := scaledLeftSingularCols D A.rank hr; set VrT := topRightSingularRows D A.rank hr
  have htrunc : ‖Utilde * VrT - A‖ ^ 2 = 0 := by
    rw [frobenius_scaledLeftSingularCols_mul_sub_sq hD hr,
      norm_sub_rev (A.truncatedSVD A.rank) A, Matrix.frobenius_norm_sub_truncatedSVD_sq]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have h0 : A.toEuclideanLin.singularValues j = 0 := by
      rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
        ← Matrix.rank_eq_finrank_range_toEuclideanLin]; exact (Finset.mem_filter.mp hj).2
    rw [h0, sq, mul_zero]
  have hA_eq : A = Utilde * VrT :=
    (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp htrunc))).symm
  have hU_coerc : ∀ y : EuclideanSpace ℝ (Fin A.rank),
      A.minPosSingularValue * ‖y‖ ≤ ‖Utilde.toEuclideanLin y‖ := fun y ↦ by
    refine (sq_le_sq₀ (mul_nonneg A.minPosSingularValue_nonneg (norm_nonneg y))
      (norm_nonneg _)).mp ?_
    have hgram : ‖Utilde.toEuclideanLin y‖ ^ 2 =
        ∑ j : Fin A.rank, D.s (Fin.castLE hr j) ^ 2 * (y.ofLp j) ^ 2 := by
      let I_n : Matrix (Fin n) (Fin n) ℝ := 1
      have hq := Matrix.inner_toEuclideanLin_toEuclideanLin Utilde I_n y
      have hUU : Utildeᴴ * I_n * Utilde =
          Matrix.diagonal (fun j : Fin A.rank ↦ D.s (Fin.castLE hr j) ^ 2) := by
        dsimp only [I_n]; rw [Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial]
        exact transpose_mul_scaledLeftSingularCols hD hr
      have h1 : ‖Utilde.toEuclideanLin y‖ ^ 2 =
          inner ℝ (Utilde.toEuclideanLin y) (I_n.toEuclideanLin (Utilde.toEuclideanLin y)) := by
        dsimp only [I_n]; simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
      rw [h1, hq, hUU, PiLp.inner_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Matrix.toLpLin_apply, Matrix.mulVec_diagonal, RCLike.inner_apply, sq]; ring
    rw [hgram, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hsj : A.minPosSingularValue ≤ D.s (Fin.castLE hr j) := by
      rw [hD.singularValues_eq, Matrix.minPosSingularValue_def]
      exact A.toEuclideanLin.singularValues_antitone (by simp; omega)
    rw [Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ A.minPosSingularValue_nonneg hsj 2)
      (sq_nonneg _)
  let k₀ : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) :=
    ⟨m - 1, by rw [finrank_euclideanSpace, Fintype.card_fin]; omega⟩
  let v₀ : EuclideanSpace ℝ (Fin m) := (A * S).toEuclideanLin.rightSingularBasis k₀
  have hv₀ : ‖v₀‖ = 1 := (A * S).toEuclideanLin.rightSingularBasis.norm_eq_one k₀
  have hAS : (A * S).minSingularValue = ‖Utilde.toEuclideanLin ((VrT * S).toEuclideanLin v₀)‖ := by
    rw [Matrix.minSingularValue_def, Fintype.card_fin]
    change (A * S).toEuclideanLin.singularValues k₀ = _
    rw [← (A * S).toEuclideanLin.norm_apply_rightSingularBasis k₀,
      show (A * S).toEuclideanLin v₀ = Utilde.toEuclideanLin ((VrT * S).toEuclideanLin v₀) from
        WithLp.ofLp_injective 2 (by simp [hA_eq, Matrix.toLpLin_apply, Matrix.mulVec_mulVec])]
  rw [hAS]
  exact (mul_le_mul_of_nonneg_left (by simpa [hv₀] using (VrT * S).minSingularValue_mul_norm_le v₀)
    A.minPosSingularValue_nonneg).trans (hU_coerc _)
/-- Orthonormal-row pushforward invariance of `scaledSketchMeasure` under `S ↦ Vᵀ * S`. -/
theorem map_topRightSingularRows_mul_scaledSketchMeasure {n d k m : ℕ} {D : Matrix.FullSVD n d}
    {A : Matrix (Fin n) (Fin d) ℝ} (hD : D.IsFullSVD A) (hk : k ≤ min n d) :
    (scaledSketchMeasure d m).map (fun S ↦ topRightSingularRows D k hk * S) =
      scaledSketchMeasure k m := by
  let VkT := topRightSingularRows D k hk
  have hVV : VkT * VkTᵀ = 1 := topRightSingularRows_mul_transpose hD hk
  have hU : (((m : ℝ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (inv_nonneg.mpr (Nat.cast_nonneg m))
  rw [show (fun S : Matrix (Fin d) (Fin m) ℝ ↦ VkT * S) =
      fun S ↦ VkT * S * (1 : Matrix (Fin m) (Fin m) ℝ) + 0 by ext S i j; simp,
    scaledSketchMeasure_eq_matrixNormalMeasure, scaledSketchMeasure_eq_matrixNormalMeasure,
    TauCeti.Probability.map_mul_mul_add_matrixNormalMeasure 0 hU Matrix.PosSemidef.one VkT 1 0]
  simp only [Matrix.mul_zero, add_zero, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hVV,
    Matrix.transpose_one]
/-- Conditional sub-Gaussian operator-norm tail bound for `ditheredMatrixQuant R_Q B X U₁ - X`. -/
theorem measureReal_opNorm_ditheredMatrixQuant_sub_gt_le {n m B : ℕ} {R_Q : ℝ}
    {X : Matrix (Fin n) (Fin m) ℝ} (hRQ : 0 < R_Q) (hB : 1 ≤ B) (hX : X.entryMaxNorm ≤ R_Q)
    {s : ℝ} (hs : 0 ≤ s) :
    (matrixDitherMeasure n m).real {U₁ | 8 * Real.sqrt 8 * (quantStep R_Q B / Real.log 2) *
      (Real.sqrt (n : ℝ) + Real.sqrt (m : ℝ) + s) <
      ‖(ditheredMatrixQuant R_Q B X U₁ - X).toEuclideanLin.toContinuousLinearMap‖} ≤
      2 * Real.exp (-(s ^ 2)) := by
  let E : Matrix (Fin n) (Fin m) ℝ → Matrix (Fin n) (Fin m) ℝ :=
    fun U₁ ↦ ditheredMatrixQuant R_Q B X U₁ - X
  have hindep : iIndepFun (fun p : Fin n × Fin m ↦ fun U₁ ↦ E U₁ p.1 p.2)
      (matrixDitherMeasure n m) := by
    rw [show (fun p : Fin n × Fin m ↦ fun U₁ : Matrix (Fin n) (Fin m) ℝ ↦ E U₁ p.1 p.2) =
        fun p ↦ (fun u : ℝ ↦ ditheredScalarQuant R_Q B (X p.1 p.2) u - X p.1 p.2) ∘
          (fun U₁ : Matrix (Fin n) (Fin m) ℝ ↦ U₁ p.1 p.2) by ext p U₁; simp [E]]
    exact (iIndepFun_apply_matrixDitherMeasure n m).comp
      (fun p u ↦ ditheredScalarQuant R_Q B (X p.1 p.2) u - X p.1 p.2)
      (fun _ ↦ (measurable_ditheredScalarQuant_right R_Q B _).sub_const _)
  have hmeas : ∀ i j, AEStronglyMeasurable (fun U₁ ↦ E U₁ i j) (matrixDitherMeasure n m) :=
    fun i j ↦ (by simp only [E, Matrix.sub_apply, ditheredMatrixQuant_apply]; fun_prop :
      Measurable fun U₁ : Matrix (Fin n) (Fin m) ℝ ↦ E U₁ i j).aestronglyMeasurable
  have hΔ : 0 ≤ quantStep R_Q B := (quantStep_pos hRQ hB).le
  have hbound : ∀ i j, ∀ᵐ U₁ ∂matrixDitherMeasure n m, |E U₁ i j| ≤ quantStep R_Q B :=
    fun i j ↦ Eventually.of_forall fun U₁ ↦ abs_ditheredMatrixQuant_sub_apply_le hRQ hB hX U₁ i j
  have hmem : ∀ i j, MemOrliczPsi 2 (fun U₁ ↦ E U₁ i j) (matrixDitherMeasure n m) :=
    fun i j ↦ ProbabilityTheory.memOrliczPsi_two_of_ae_abs_le (hmeas i j) hΔ (hbound i j)
  have hmean : ∀ i j, ∫ U₁, E U₁ i j ∂matrixDitherMeasure n m = 0 :=
    fun i j ↦ integral_ditheredMatrixQuant_sub_apply hRQ hB hX i j
  have hK : 0 ≤ quantStep R_Q B / Real.log 2 := div_nonneg hΔ (Real.log_pos one_lt_two).le
  have hnorm : ∀ i j, psiOrliczNorm 2 (fun U₁ ↦ E U₁ i j) (matrixDitherMeasure n m) ≤
      quantStep R_Q B / Real.log 2 :=
    fun i j ↦ ProbabilityTheory.psiOrliczNorm_two_le_div_log_two_of_ae_abs_le (hmeas i j) hΔ
      (hbound i j)
  simpa only [Fintype.card_fin, E] using
    hindep.measureReal_opNorm_toEuclideanCLM_gt_le_of_memOrliczPsi_two hmeas hmem hmean hK hnorm hs
private lemma repaired_bit_budget_step_bound {n d m B : ℕ} {A : Matrix (Fin n) (Fin d) ℝ}
    {R ε : ℝ} (hR : 0 < R) (hm : 1 ≤ m) (hmr : m ≤ A.rank) (hε : 0 < ε)
    (hε_L1 : ε < 16 * R ^ 2 * (n : ℝ) ^ 2 * (m : ℝ))
    (hgap : 0 < Real.sqrt ((A.rank : ℝ) / (m : ℝ)) - 1 - lplrTailParam n m R ε)
    (hB_log : lplrRepairedBitBudgetB2 (8 * Real.sqrt 8) A m R ε ≤ (B : ℝ)) :
    1 ≤ B ∧ 8 * Real.sqrt 8 * (quantStep (lplrFirstDynamicRange R n m ε) B / Real.log 2) *
      (Real.sqrt (n : ℝ) + Real.sqrt (m : ℝ) +
        Real.sqrt (m : ℝ) * (lplrTailParam n m R ε / Real.sqrt 2)) ≤
      A.minPosSingularValue *
        (Real.sqrt ((A.rank : ℝ) / (m : ℝ)) - 1 - lplrTailParam n m R ε) / 2 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hsqrtm : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hA_ne : A ≠ 0 := by intro h0; subst h0; simp only [Matrix.rank_zero] at hmr; omega
  have hσ_pos : 0 < A.minPosSingularValue := A.minPosSingularValue_pos_iff.mpr hA_ne
  set t := lplrTailParam n m R ε; set γ_r := (A.rank : ℝ) / (m : ℝ)
  set γ_row := (n : ℝ) / (m : ℝ); set L₁ := 16 * R ^ 2 * (n : ℝ) ^ 2 * (m : ℝ) / ε
  have hlogL₁ : 0 < 2 * Real.log L₁ := mul_pos two_pos (Real.log_pos ((one_lt_div hε).mpr hε_L1))
  have hnum_pos : 0 < Real.sqrt γ_row + 1 + t / Real.sqrt 2 :=
    add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) one_pos)
      (div_nonneg (lplrTailParam_nonneg n m R ε) (Real.sqrt_nonneg 2))
  set P := 4 * (8 * Real.sqrt 8) * R / (A.minPosSingularValue * Real.log 2) *
    ((Real.sqrt γ_row + 1 + t / Real.sqrt 2) / (Real.sqrt γ_r - 1 - t)) *
    Real.sqrt (2 * Real.log L₁); have hP_pos : 0 < P := by positivity
  rw [lplrRepairedBitBudgetB2_def] at hB_log
  have hB1 : 1 ≤ B := Nat.succ_le_of_lt (Nat.cast_pos.mp
    ((Real.logb_pos (by norm_num) (by linarith : 1 < P + 1)).trans_le hB_log))
  have hpow : P ≤ (2 : ℝ) ^ B - 1 := by
    have h2 := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (by linarith)).mp hB_log
    rw [Real.rpow_natCast] at h2; linarith
  have h2B_pos : 0 < (2 : ℝ) ^ B - 1 := two_pow_sub_one_pos hB1
  refine ⟨hB1, ?_⟩
  have hrad_m : Real.sqrt (n : ℝ) + Real.sqrt (m : ℝ) + Real.sqrt (m : ℝ) * (t / Real.sqrt 2) =
      Real.sqrt (m : ℝ) * (Real.sqrt γ_row + 1 + t / Real.sqrt 2) := by
    dsimp only [γ_row]; rw [Real.sqrt_div (Nat.cast_nonneg n)]; field_simp [hsqrtm.ne']
  have hRQ_m : lplrFirstDynamicRange R n m ε * Real.sqrt (m : ℝ) =
      R * Real.sqrt (2 * Real.log L₁) := by
    rw [lplrFirstDynamicRange_def, Real.sqrt_div hlogL₁.le]; field_simp [hsqrtm.ne']
  have h1 : 8 * Real.sqrt 8 *
      (2 * lplrFirstDynamicRange R n m ε / ((2 : ℝ) ^ B - 1) / Real.log 2) *
      (Real.sqrt (m : ℝ) * (Real.sqrt γ_row + 1 + t / Real.sqrt 2)) =
      16 * Real.sqrt 8 * (lplrFirstDynamicRange R n m ε * Real.sqrt (m : ℝ)) *
      (Real.sqrt γ_row + 1 + t / Real.sqrt 2) / ((2 : ℝ) ^ B - 1) / Real.log 2 := by ring
  rw [show 8 * Real.sqrt 8 * (quantStep (lplrFirstDynamicRange R n m ε) B / Real.log 2) *
      (Real.sqrt (n : ℝ) + Real.sqrt (m : ℝ) + Real.sqrt (m : ℝ) * (t / Real.sqrt 2)) =
      P * (A.minPosSingularValue * (Real.sqrt γ_r - 1 - t) / 2) / ((2 : ℝ) ^ B - 1) by
    rw [hrad_m, quantStep_def, h1, hRQ_m]; dsimp only [P]
    field_simp [h2B_pos.ne', hlog2.ne', hσ_pos.ne', hgap.ne']; ring,
    div_le_iff₀ h2B_pos, mul_comm]
  exact mul_le_mul_of_nonneg_left hpow (by positivity)
private lemma measureReal_bad_all_lt {n d m B : ℕ} {A : Matrix (Fin n) (Fin d) ℝ}
    {R ε : ℝ} (hA : HasBoundedRowNorms A R) (hn : 1 ≤ n) (hm : 1 ≤ m) (hmr : m ≤ A.rank)
    (hε : 0 < ε) (hε_le : ε ≤ 4 * (n : ℝ) * R ^ 2)
    (hgap : 0 < Real.sqrt ((A.rank : ℝ) / (m : ℝ)) - 1 - lplrTailParam n m R ε)
    (hB_log : lplrRepairedBitBudgetB2 (8 * Real.sqrt 8) A m R ε ≤ (B : ℝ)) :
    ∃ Bad : Set (Matrix (Fin d) (Fin m) ℝ × Matrix (Fin n) (Fin m) ℝ), MeasurableSet Bad ∧
      ((scaledSketchMeasure d m).prod (matrixDitherMeasure n m)).real Bad <
        ε / (4 * (n : ℝ) * R ^ 2) ∧
      ∀ z ∉ Bad, (A * z.1).entryMaxNorm ≤ lplrFirstDynamicRange R n m ε ∧
        ((ditheredMatrixQuant (lplrFirstDynamicRange R n m ε) B (A * z.1) z.2).pinv *
          A).entryMaxNorm ≤ lplrRepairedSecondDynamicRange A m R ε := by
  have hR := hA.pos; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hε_32 : ε < 32 * (n : ℝ) * R ^ 2 := by nlinarith
  have hε_L1 : ε < 16 * R ^ 2 * (n : ℝ) ^ 2 * (m : ℝ) := by
    have : (n : ℝ) ≤ (n : ℝ) ^ 2 * (m : ℝ) := by nlinarith
    nlinarith
  obtain ⟨hB1, hstep⟩ := repaired_bit_budget_step_bound hR hm hmr hε hε_L1 hgap hB_log
  set R_Q := lplrFirstDynamicRange R n m ε
  have hRQ : 0 < R_Q := lplrFirstDynamicRange_pos hR hm hε hε_L1
  set t := lplrTailParam n m R ε; have ht_pos : 0 < t := lplrTailParam_pos hm hε hε_32
  set γ_r := (A.rank : ℝ) / (m : ℝ)
  have hA_ne : A ≠ 0 := by intro h0; subst h0; simp only [Matrix.rank_zero] at hmr; omega
  have hσ_pos : 0 < A.minPosSingularValue := A.minPosSingularValue_pos_iff.mpr hA_ne
  set μ_half := A.minPosSingularValue * (Real.sqrt γ_r - 1 - t) / 2; have hμ_pos : 0 < μ_half := by
    positivity
  let D := Matrix.canonicalFullSVD A; have hD : D.IsFullSVD A := Matrix.isFullSVD_canonicalFullSVD A
  let VrT := topRightSingularRows D A.rank (rank_le_min A)
  set μ₁ := scaledSketchMeasure d m; set μ₂ := matrixDitherMeasure n m
  let Bad₁ : Set (Matrix (Fin d) (Fin m) ℝ × Matrix (Fin n) (Fin m) ℝ) :=
    Prod.fst ⁻¹' {S | R_Q < (A * S).entryMaxNorm}
  let Bad₂ : Set (Matrix (Fin d) (Fin m) ℝ × Matrix (Fin n) (Fin m) ℝ) :=
    Prod.fst ⁻¹' {S | (VrT * S).minSingularValue < Real.sqrt γ_r - 1 - t}
  let Bad₃ : Set (Matrix (Fin d) (Fin m) ℝ × Matrix (Fin n) (Fin m) ℝ) :=
    {z | (A * z.1).entryMaxNorm ≤ R_Q ∧ μ_half <
      ‖(ditheredMatrixQuant R_Q B (A * z.1) z.2 - A * z.1).toEuclideanLin.toContinuousLinearMap‖}
  have hm_AS : Measurable fun S : Matrix (Fin d) (Fin m) ℝ ↦ A * S := by
    rw [Matrix.measurable_iff]; intro i j; simp only [Matrix.mul_apply]; fun_prop
  have hm_VrS : Measurable fun S : Matrix (Fin d) (Fin m) ℝ ↦ VrT * S := by
    rw [Matrix.measurable_iff]; intro i j; simp only [Matrix.mul_apply]; fun_prop
  have hm_err : Measurable fun z : Matrix (Fin d) (Fin m) ℝ × Matrix (Fin n) (Fin m) ℝ ↦
      ditheredMatrixQuant R_Q B (A * z.1) z.2 - A * z.1 := by
    rw [Matrix.measurable_iff]; intro i j
    exact (Matrix.measurable_apply (i := i) (j := j) |>.comp
      ((measurable_ditheredMatrixQuant R_Q B).comp
        ((hm_AS.comp measurable_fst).prodMk measurable_snd))).sub
      (Matrix.measurable_apply (i := i) (j := j) |>.comp (hm_AS.comp measurable_fst))
  have hBad₁_meas : MeasurableSet Bad₁ :=
    (measurableSet_lt measurable_const
      (Matrix.continuous_entryMaxNorm.measurable.comp hm_AS)).preimage measurable_fst
  have hBad₂_meas : MeasurableSet Bad₂ := (measurableSet_lt
    (continuous_minSingularValue_matrix.measurable.comp hm_VrS) measurable_const).preimage
      measurable_fst
  have hBad₃_meas : MeasurableSet Bad₃ :=
    ((measurableSet_le (Matrix.continuous_entryMaxNorm.measurable.comp hm_AS)
      measurable_const).preimage measurable_fst).inter
        (measurableSet_lt measurable_const (continuous_opNorm_matrix.measurable.comp hm_err))
  have h1_lt : (μ₁.prod μ₂).real Bad₁ < ε / (8 * (n : ℝ) * R ^ 2) := by
    rw [(MeasureTheory.measurePreserving_fst (μ := μ₁) (ν := μ₂)).measureReal_preimage
      (s := {S | R_Q < (A * S).entryMaxNorm})
      (measurableSet_lt measurable_const
        (Matrix.continuous_entryMaxNorm.measurable.comp hm_AS)).nullMeasurableSet]
    exact measureReal_lplrFirstDynamicRange_lt_maxNorm_lt hA hn hm hε
  have hexp_t : Real.exp (-(m : ℝ) * t ^ 2 / 2) = ε / (32 * (n : ℝ) * R ^ 2) := by
    set L₂ := 32 * (n : ℝ) * R ^ 2 / ε; have hL₂_pos : 0 < L₂ := by positivity
    have hlog_nn : 0 ≤ 2 * Real.log L₂ / (m : ℝ) :=
      div_nonneg (mul_nonneg zero_le_two (Real.log_pos ((one_lt_div hε).mpr hε_32)).le) hm_pos.le
    rw [show -(m : ℝ) * t ^ 2 / 2 = -Real.log L₂ by
      rw [show t = Real.sqrt (2 * Real.log L₂ / (m : ℝ)) from rfl, Real.sq_sqrt hlog_nn]
      field_simp [hm_pos.ne'], Real.exp_neg, Real.exp_log hL₂_pos]
    dsimp only [L₂]; field_simp [hR.ne', hn_pos.ne', hε.ne']
  have h2_lt : (μ₁.prod μ₂).real Bad₂ < ε / (16 * (n : ℝ) * R ^ 2) := by
    dsimp only [Bad₂]
    rw [(MeasureTheory.measurePreserving_fst (μ := μ₁) (ν := μ₂)).measureReal_preimage
      (s := {S | (VrT * S).minSingularValue < Real.sqrt γ_r - 1 - t})
      (measurableSet_lt (continuous_minSingularValue_matrix.measurable.comp hm_VrS)
        measurable_const).nullMeasurableSet]
    have hp_Vr : MeasurePreserving (fun S : Matrix (Fin d) (Fin m) ℝ ↦ VrT * S) μ₁
        (scaledSketchMeasure A.rank m) :=
      ⟨hm_VrS, map_topRightSingularRows_mul_scaledSketchMeasure hD (rank_le_min A)⟩
    change μ₁.real ((fun S ↦ VrT * S) ⁻¹' {G | G.minSingularValue < Real.sqrt γ_r - 1 - t}) < _
    rw [hp_Vr.measureReal_preimage (measurableSet_lt continuous_minSingularValue_matrix.measurable
      measurable_const).nullMeasurableSet, scaledSketchMeasure_def,
      ← TauCeti.Probability.scaledGaussianMatrix_def]
    have hconc := ProbabilityTheory.measureReal_minSingularValue_scaledGaussianMatrix_lt_le
      (d := A.rank) hm ht_pos.le
    rw [show (Real.sqrt ((A.rank : ℝ) / m) - (1 + t)) = Real.sqrt γ_r - 1 - t by
      dsimp only [γ_r]; ring, hexp_t] at hconc
    exact hconc.trans_lt (div_lt_div_of_pos_left hε (by positivity) (by nlinarith))
  have h3_le : (μ₁.prod μ₂).real Bad₃ ≤ ε / (16 * (n : ℝ) * R ^ 2) := by
    set b₃ := ε / (16 * (n : ℝ) * R ^ 2); have hb₃_pos : 0 < b₃ := by positivity
    have hslice : ∀ S : Matrix (Fin d) (Fin m) ℝ, μ₂ (Prod.mk S ⁻¹' Bad₃) ≤ ENNReal.ofReal b₃ := by
      intro S; by_cases hS : (A * S).entryMaxNorm ≤ R_Q
      · set s := Real.sqrt (m : ℝ) * (t / Real.sqrt 2); have hs_nn : 0 ≤ s := by positivity
        have hs_sq : -(s ^ 2) = -(m : ℝ) * t ^ 2 / 2 := by
          dsimp only [s]; rw [mul_pow, div_pow, Real.sq_sqrt hm_pos.le, Real.sq_sqrt zero_le_two]
          ring
        have hsub_slice : Prod.mk S ⁻¹' Bad₃ ⊆ {U₁ | 8 * Real.sqrt 8 *
            (quantStep R_Q B / Real.log 2) * (Real.sqrt (n : ℝ) + Real.sqrt (m : ℝ) + s) <
            ‖(ditheredMatrixQuant R_Q B (A * S) U₁ - A * S).toEuclideanLin.toContinuousLinearMap‖}
            := fun U₁ hU₁ ↦ hstep.trans_lt hU₁.2
        have hreal : μ₂.real (Prod.mk S ⁻¹' Bad₃) ≤ b₃ := (measureReal_mono hsub_slice).trans
          ((measureReal_opNorm_ditheredMatrixQuant_sub_gt_le hRQ hB1 hS hs_nn).trans_eq
            (by rw [hs_sq, hexp_t]; dsimp only [b₃]; ring))
        rw [← ofReal_measureReal (μ := μ₂)]; exact ENNReal.ofReal_le_ofReal hreal
      · rw [show Prod.mk S ⁻¹' Bad₃ = ∅ by ext U₁; simp [Bad₃, hS], measure_empty]; exact zero_le
    have hprod_le : (μ₁.prod μ₂) Bad₃ ≤ ENNReal.ofReal b₃ := by
      rw [Measure.prod_apply hBad₃_meas]; exact (lintegral_mono hslice).trans_eq (by simp)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hprod_le).trans_eq
      (ENNReal.toReal_ofReal hb₃_pos.le)
  refine ⟨Bad₁ ∪ (Bad₂ ∪ Bad₃), hBad₁_meas.union (hBad₂_meas.union hBad₃_meas), ?_, ?_⟩
  · have hu1 := measureReal_union_le (μ := μ₁.prod μ₂) Bad₁ (Bad₂ ∪ Bad₃)
    have hu2 := measureReal_union_le (μ := μ₁.prod μ₂) Bad₂ Bad₃
    have hqsum : ε / (8 * (n : ℝ) * R ^ 2) + ε / (16 * (n : ℝ) * R ^ 2) +
        ε / (16 * (n : ℝ) * R ^ 2) = ε / (4 * (n : ℝ) * R ^ 2) := by ring
    linarith
  · intro z hz; simp only [mem_union, not_or] at hz; obtain ⟨hz1, hz2, hz3⟩ := hz
    have hunsat1 : (A * z.1).entryMaxNorm ≤ R_Q := not_lt.mp hz1
    have hVr_ge : Real.sqrt γ_r - 1 - t ≤ (VrT * z.1).minSingularValue := not_lt.mp hz2
    have hE_le : ‖(ditheredMatrixQuant R_Q B (A * z.1) z.2 -
        A * z.1).toEuclideanLin.toContinuousLinearMap‖ ≤ μ_half := by
      by_contra hgt; exact hz3 ⟨hunsat1, lt_of_not_ge hgt⟩
    refine ⟨hunsat1, ?_⟩
    set L := ditheredMatrixQuant R_Q B (A * z.1) z.2; set E := L - A * z.1
    have hAS_ge : 2 * μ_half ≤ (A * z.1).minSingularValue :=
      (by dsimp only [μ_half]; ring :
        2 * μ_half = A.minPosSingularValue * (Real.sqrt γ_r - 1 - t)).trans_le
          ((mul_le_mul_of_nonneg_left hVr_ge hσ_pos.le).trans
            (minSingularValue_mul_ge_minPosSingularValue_mul hD hm z.1))
    have hL_min : μ_half ≤ L.minSingularValue := by
      have hsub := minSingularValue_add_ge_sub_opNorm (A * z.1) E
      rw [show A * z.1 + E = L by simp [E]] at hsub; linarith
    have hL_pos : 0 < L.minSingularValue := hμ_pos.trans_le hL_min
    calc (L.pinv * A).entryMaxNorm ≤ ‖(L.pinv * A).toEuclideanLin.toContinuousLinearMap‖ :=
          entryMaxNorm_le_opNorm _
      _ ≤ ‖L.pinv.toEuclideanLin.toContinuousLinearMap‖ *
            ‖A.toEuclideanLin.toContinuousLinearMap‖ := opNorm_mul_le _ _
      _ ≤ (L.minSingularValue)⁻¹ * ‖A.toEuclideanLin.toContinuousLinearMap‖ :=
          mul_le_mul_of_nonneg_right (opNorm_pinv_eq_inv_minSingularValue hL_pos).le (norm_nonneg _)
      _ ≤ μ_half⁻¹ * ‖A.toEuclideanLin.toContinuousLinearMap‖ :=
          mul_le_mul_of_nonneg_right ((inv_le_inv₀ hL_pos hμ_pos).mpr hL_min) (norm_nonneg _)
      _ = lplrRepairedSecondDynamicRange A m R ε := by
          dsimp only [μ_half, γ_r, t]
          rw [lplrRepairedSecondDynamicRange_def, Matrix.rankCondNumber_def]
          open scoped Matrix.Norms.L2Operator in rw [Matrix.l2_opNorm_def]
          change _ = 2 * (‖A.toEuclideanLin.toContinuousLinearMap‖ / A.minPosSingularValue) /
            (Real.sqrt ((A.rank : ℝ) / ↑m) - 1 - lplrTailParam n m R ε)
          field_simp [hσ_pos.ne', hgap.ne']
/-- Joint unsaturation failure probability `< ε / (4 n R²)` for both `LPLR` quantizers under the
repaired dynamic range and bit-budget threshold. -/
theorem measureReal_not_unsaturated_lplr_lt {n d m B : ℕ} {A : Matrix (Fin n) (Fin d) ℝ}
    {R ε : ℝ} (hA : HasBoundedRowNorms A R) (hn : 1 ≤ n) (hm : 1 ≤ m) (hmr : m ≤ A.rank)
    (hε : 0 < ε) (hgap : 0 < Real.sqrt ((A.rank : ℝ) / (m : ℝ)) - 1 - lplrTailParam n m R ε)
    (hB : lplrRepairedBitBudgetB2 (8 * Real.sqrt 8) A m R ε ≤ (B : ℝ)) :
    ((scaledSketchMeasure d m).prod (matrixDitherMeasure n m)).real
      {z | ¬((A * z.1).entryMaxNorm ≤ lplrFirstDynamicRange R n m ε ∧
        ((ditheredMatrixQuant (lplrFirstDynamicRange R n m ε) B (A * z.1) z.2).pinv *
          A).entryMaxNorm ≤ lplrRepairedSecondDynamicRange A m R ε)} <
      ε / (4 * (n : ℝ) * R ^ 2) := by
  rcases le_or_gt ε (4 * (n : ℝ) * R ^ 2) with hε_le | hε_gt
  · obtain ⟨Bad, _, hBad_lt, hgood⟩ := measureReal_bad_all_lt hA hn hm hmr hε hε_le hgap hB
    refine (measureReal_mono ?_).trans_lt hBad_lt
    intro z hz; by_contra hzB; exact hz (hgood z hzB)
  · have hR := hA.pos; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    exact ((measureReal_mono (subset_univ _)).trans_eq probReal_univ).trans_lt
      ((one_lt_div (by positivity)).mpr hε_gt)
/-- Non-strict joint unsaturation failure probability bound `≤ ε / (4 n R²)`. -/
theorem measureReal_not_unsaturated_lplr_le {n d m B : ℕ} {A : Matrix (Fin n) (Fin d) ℝ}
    {R ε : ℝ} (hA : HasBoundedRowNorms A R) (hn : 1 ≤ n) (hm : 1 ≤ m) (hmr : m ≤ A.rank)
    (hε : 0 < ε) (hgap : 0 < Real.sqrt ((A.rank : ℝ) / (m : ℝ)) - 1 - lplrTailParam n m R ε)
    (hB : lplrRepairedBitBudgetB2 (8 * Real.sqrt 8) A m R ε ≤ (B : ℝ)) :
    ((scaledSketchMeasure d m).prod (matrixDitherMeasure n m)).real
      {z | ¬((A * z.1).entryMaxNorm ≤ lplrFirstDynamicRange R n m ε ∧
        ((ditheredMatrixQuant (lplrFirstDynamicRange R n m ε) B (A * z.1) z.2).pinv *
          A).entryMaxNorm ≤ lplrRepairedSecondDynamicRange A m R ε)} ≤
      ε / (4 * (n : ℝ) * R ^ 2) :=
  (measureReal_not_unsaturated_lplr_lt hA hn hm hmr hε hgap hB).le
/-- Repaired second-quantizer dynamic-range guarantee: with probability strictly exceeding
`1 - ε / (4 n R²)`, `(Q(A * S)† * A).entryMaxNorm ≤ lplrRepairedSecondDynamicRange A m R ε`. -/
theorem lt_measureReal_maxNorm_second_quantizer_repaired {n d m B : ℕ}
    {A : Matrix (Fin n) (Fin d) ℝ} {R ε : ℝ} (hA : HasBoundedRowNorms A R) (hn : 1 ≤ n)
    (hm : 1 ≤ m) (hmr : m ≤ A.rank) (hε : 0 < ε)
    (hgap : 0 < Real.sqrt ((A.rank : ℝ) / (m : ℝ)) - 1 - lplrTailParam n m R ε)
    (hB : lplrRepairedBitBudgetB2 (8 * Real.sqrt 8) A m R ε ≤ (B : ℝ)) :
    1 - ε / (4 * (n : ℝ) * R ^ 2) < ((scaledSketchMeasure d m).prod (matrixDitherMeasure n m)).real
      {z | ((ditheredMatrixQuant (lplrFirstDynamicRange R n m ε) B (A * z.1) z.2).pinv *
        A).entryMaxNorm ≤ lplrRepairedSecondDynamicRange A m R ε} := by
  rcases le_or_gt ε (4 * (n : ℝ) * R ^ 2) with hε_le | hε_gt
  · obtain ⟨Bad, hBad_meas, hBad_lt, hgood⟩ := measureReal_bad_all_lt hA hn hm hmr hε hε_le hgap hB
    have hsum := probReal_add_probReal_compl
      (μ := (scaledSketchMeasure d m).prod (matrixDitherMeasure n m)) hBad_meas
    have hmono : ((scaledSketchMeasure d m).prod (matrixDitherMeasure n m)).real Badᶜ ≤
        ((scaledSketchMeasure d m).prod (matrixDitherMeasure n m)).real
          {z | ((ditheredMatrixQuant (lplrFirstDynamicRange R n m ε) B (A * z.1) z.2).pinv *
            A).entryMaxNorm ≤ lplrRepairedSecondDynamicRange A m R ε} :=
      measureReal_mono fun z hz ↦ (hgood z hz).2
    linarith
  · have hR := hA.pos; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    exact (sub_neg.mpr ((one_lt_div (by positivity)).mpr hε_gt)).trans_le measureReal_nonneg
/-- Non-strict repaired second-quantizer dynamic-range guarantee. -/
theorem le_measureReal_maxNorm_second_quantizer_repaired {n d m B : ℕ}
    {A : Matrix (Fin n) (Fin d) ℝ} {R ε : ℝ} (hA : HasBoundedRowNorms A R) (hn : 1 ≤ n)
    (hm : 1 ≤ m) (hmr : m ≤ A.rank) (hε : 0 < ε)
    (hgap : 0 < Real.sqrt ((A.rank : ℝ) / (m : ℝ)) - 1 - lplrTailParam n m R ε)
    (hB : lplrRepairedBitBudgetB2 (8 * Real.sqrt 8) A m R ε ≤ (B : ℝ)) :
    1 - ε / (4 * (n : ℝ) * R ^ 2) ≤ ((scaledSketchMeasure d m).prod (matrixDitherMeasure n m)).real
      {z | ((ditheredMatrixQuant (lplrFirstDynamicRange R n m ε) B (A * z.1) z.2).pinv *
        A).entryMaxNorm ≤ lplrRepairedSecondDynamicRange A m R ε} :=
  (lt_measureReal_maxNorm_second_quantizer_repaired hA hn hm hmr hε hgap hB).le
/-- Existential absolute-constant form of the repaired second-quantizer dynamic-range guarantee. -/
theorem exists_const_measureReal_maxNorm_second_quantizer_repaired :
    ∃ C : ℝ, 0 < C ∧ ∀ {n d m B : ℕ} {A : Matrix (Fin n) (Fin d) ℝ} {R ε : ℝ},
      HasBoundedRowNorms A R → 1 ≤ n → 1 ≤ m → m ≤ A.rank → 0 < ε →
      0 < Real.sqrt ((A.rank : ℝ) / (m : ℝ)) - 1 - lplrTailParam n m R ε →
      lplrRepairedBitBudgetB2 C A m R ε ≤ (B : ℝ) →
      1 - ε / (4 * (n : ℝ) * R ^ 2) <
        ((scaledSketchMeasure d m).prod (matrixDitherMeasure n m)).real
          {z | ((ditheredMatrixQuant (lplrFirstDynamicRange R n m ε) B (A * z.1) z.2).pinv *
            A).entryMaxNorm ≤ lplrRepairedSecondDynamicRange A m R ε} :=
  ⟨8 * Real.sqrt 8, by positivity, fun hA hn hm hmr hε hgap hB ↦
    lt_measureReal_maxNorm_second_quantizer_repaired hA hn hm hmr hε hgap hB⟩
/-- Square full-rank specialization (`A : Matrix (Fin n) (Fin n) ℝ` with `A.rank = n`), where both
`n / m` and `A.rank / m` agree with `sketchAspectRatio n m`. -/
theorem lt_measureReal_maxNorm_second_quantizer_square_fullRank {n m B : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {R ε : ℝ} (hA : HasBoundedRowNorms A R) (hn : 1 ≤ n)
    (hm : 1 ≤ m) (hmn : m ≤ n) (hrank : A.rank = n) (hε : 0 < ε)
    (hgap : 0 < Real.sqrt (sketchAspectRatio n m) - 1 - lplrTailParam n m R ε)
    (hB : lplrRepairedBitBudgetB2 (8 * Real.sqrt 8) A m R ε ≤ (B : ℝ)) :
    1 - ε / (4 * (n : ℝ) * R ^ 2) < ((scaledSketchMeasure n m).prod (matrixDitherMeasure n m)).real
      {z | ((ditheredMatrixQuant (lplrFirstDynamicRange R n m ε) B (A * z.1) z.2).pinv *
        A).entryMaxNorm ≤ 2 * A.rankCondNumber /
          (Real.sqrt (sketchAspectRatio n m) - 1 - lplrTailParam n m R ε)} := by
  rw [← lplrRepairedSecondDynamicRange_of_rank_eq hrank R ε]
  exact lt_measureReal_maxNorm_second_quantizer_repaired hA hn hm (by omega) hε
    (by rwa [hrank, ← sketchAspectRatio_def]) hB

end Papers.arxiv_2310_11028

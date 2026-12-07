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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2310_11028.Defs
public import Papers.arxiv_2310_11028.DynamicRangeCounterexample
public import Papers.arxiv_2310_11028.GaussianEqualization
public import Papers.arxiv_2310_11028.Preliminaries

import PaperLib.NumericalAnalysis.LinearAlgebra.LowRankPreconditioning
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Counterexample to Unrepaired Formal LPLR Error Theorem (`arXiv:2310.11028v1`)

Universal-constant counterexample refuting the unrepaired formal randomized `LPLR` expected-error
theorem across every `C > 0` on genuine full-rank `400 × 400` matrices satisfying all standing and
local assumptions of the paper, proved under standard Lean axioms.

## Main declarations

- `counterexample_lplr_formal_unrepaired`, `not_exists_const_lplr_formal_unrepaired`.

## Source correspondence

- `\label{subapp:lplr-approximation-result}`, `\label{thm:lplr-approximation-error-formal}`
  (`arXiv:2310.11028v1`, `main.tex` lines 2246–2286): `counterexample_lplr_formal_unrepaired`,
  `not_exists_const_lplr_formal_unrepaired`.

## Formalization Notes

- In `\label{thm:lplr-approximation-error-formal}` (`arXiv:2310.11028v1`, `main.tex` lines
  2246–2286), the second-quantizer dynamic range `2 κ / (√γ - 1 - t)` inherits the `κ(A_k)`
  branch from `\label{lem:max-norm-second-quantizer-input}`. For every `C > 0`, on
  `A = diag(1, 10⁻⁴, …, 10⁻⁴) ∈ ℝ^{400 × 400}` with `k = 1`, `m = 3`, `R = 1`, and `ε = 10⁻³`,
  the second quantizer saturates with probability at least `1 / 200`, returning `(0, 0)` and
  yielding expected squared Frobenius error at least `1 / 200 > 2 · 10⁻⁵ + 10⁻³`.
-/

public section

namespace Papers.arxiv_2310_11028

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Matrix Matrix.Norms.Frobenius

/-! ### 1. Measurability, uniform boundedness, and triple-product integration helpers -/

private lemma frobenius_sq_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (sq _).symm

private lemma measurable_lplr_factors {n d m B₁ B₂ : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (R₁ R₂ : ℝ) (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) :
    let Ω := Matrix (Fin d) (Fin m) ℝ × Matrix (Fin n) (Fin m) ℝ × Matrix (Fin m) (Fin d) ℝ
    let Lf : Ω → Matrix (Fin n) (Fin m) ℝ :=
      fun ω ↦ ditheredMatrixQuant R₁ B₁ (A * ω.1) ω.2.1
    let Wf : Ω → Matrix (Fin m) (Fin d) ℝ := fun ω ↦ (Lf ω).pinv * A
    let Rf : Ω → Matrix (Fin m) (Fin d) ℝ :=
      fun ω ↦ ditheredMatrixQuant R₂ B₂ (Wf ω) ω.2.2
    Measurable Lf ∧ Measurable Wf ∧ Measurable Rf ∧
      MeasurableSet {ω : Ω | (A * ω.1).entryMaxNorm ≤ R₁ ∧ (Wf ω).entryMaxNorm ≤ R₂} := by
  intro Ω Lf Wf Rf
  have hm_AS : Measurable fun ω : Ω ↦ A * ω.1 := by
    rw [Matrix.measurable_iff]; intro i j; simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun k _ ↦
      measurable_const.mul ((Matrix.measurable_apply (i := k) (j := j)).comp measurable_fst)
  have hm_L : Measurable Lf :=
    (measurable_ditheredMatrixQuant R₁ B₁).comp
      (hm_AS.prodMk (measurable_fst.comp measurable_snd))
  have hm_W : Measurable Wf :=
    TauCeti.measurable_matrix_mul.comp
      ((Matrix.measurable_pinv.comp hm_L).prodMk measurable_const)
  have hm_R : Measurable Rf :=
    (measurable_ditheredMatrixQuant R₂ B₂).comp
      (hm_W.prodMk (measurable_snd.comp measurable_snd))
  have hm_set₁ : MeasurableSet {ω : Ω | (A * ω.1).entryMaxNorm ≤ R₁} := by
    rw [show {ω : Ω | (A * ω.1).entryMaxNorm ≤ R₁} =
        ⋂ (i : Fin n) (j : Fin m), {ω | |(A * ω.1) i j| ≤ R₁} by
      ext ω; simp [Matrix.entryMaxNorm_le_iff, hR₁]]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      measurableSet_le
        (continuous_abs.measurable.comp ((Matrix.measurable_apply (i := i) (j := j)).comp hm_AS))
        measurable_const
  have hm_set₂ : MeasurableSet {ω : Ω | (Wf ω).entryMaxNorm ≤ R₂} := by
    rw [show {ω : Ω | (Wf ω).entryMaxNorm ≤ R₂} =
        ⋂ (i : Fin m) (j : Fin d), {ω | |Wf ω i j| ≤ R₂} by
      ext ω; simp [Matrix.entryMaxNorm_le_iff, hR₂]]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      measurableSet_le
        (continuous_abs.measurable.comp ((Matrix.measurable_apply (i := i) (j := j)).comp hm_W))
        measurable_const
  exact ⟨hm_L, hm_W, hm_R, hm_set₁.inter hm_set₂⟩

private lemma frobenius_unsat_product_sub_sq_le {n d m B₁ B₂ : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hB₁ : 1 ≤ B₁) (hR₂ : 0 < R₂) (hB₂ : 1 ≤ B₂)
    {S : Matrix (Fin d) (Fin m) ℝ} {U₁ : Matrix (Fin n) (Fin m) ℝ}
    (U₂ : Matrix (Fin m) (Fin d) ℝ) (h₁ : (A * S).entryMaxNorm ≤ R₁)
    (h₂ : ((ditheredMatrixQuant R₁ B₁ (A * S) U₁).pinv * A).entryMaxNorm ≤ R₂) :
    let L := ditheredMatrixQuant R₁ B₁ (A * S) U₁
    ‖L * ditheredMatrixQuant R₂ B₂ (L.pinv * A) U₂ - A‖ ^ 2 ≤
      (n : ℝ) * (d : ℝ) * ((m : ℝ) * R₁ * R₂ + A.entryMaxNorm) ^ 2 := by
  intro L
  set W := L.pinv * A
  set R_mat := ditheredMatrixQuant R₂ B₂ W U₂
  have hL_entry : ∀ i j, |L i j| ≤ R₁ := fun i j ↦ by
    dsimp only [L]; rw [ditheredMatrixQuant_apply]
    exact abs_le.mpr (ditheredScalarQuant_mem_Icc_and_abs_sub_le (u := U₁ i j) hR₁ hB₁
      ((Matrix.abs_entry_le_entryMaxNorm (A * S) i j).trans h₁)).1
  have hR_entry : ∀ j l, |R_mat j l| ≤ R₂ := fun j l ↦ by
    dsimp only [R_mat]; rw [ditheredMatrixQuant_apply]
    exact abs_le.mpr (ditheredScalarQuant_mem_Icc_and_abs_sub_le (u := U₂ j l) hR₂ hB₂
      ((Matrix.abs_entry_le_entryMaxNorm W j l).trans h₂)).1
  have hentry : ∀ (i : Fin n) (l : Fin d),
      |(L * R_mat - A) i l| ≤ (m : ℝ) * R₁ * R₂ + A.entryMaxNorm := fun i l ↦ by
    rw [Matrix.sub_apply]
    have hmul : |(L * R_mat) i l| ≤ (m : ℝ) * R₁ * R₂ := by
      rw [Matrix.mul_apply]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ j ∈ (Finset.univ : Finset (Fin m)),
          |L i j * R_mat j l| ≤ R₁ * R₂ := fun j _ ↦ by
        rw [abs_mul]
        exact mul_le_mul (hL_entry i j) (hR_entry j l) (abs_nonneg _) hR₁.le
      exact (Finset.sum_le_card_nsmul _ _ (R₁ * R₂) hterm).trans_eq
        (by simp [nsmul_eq_mul, mul_assoc])
    exact (abs_sub _ _).trans (add_le_add hmul (Matrix.abs_entry_le_entryMaxNorm A i l))
  rw [frobenius_sq_eq_sum_sq]
  have hrow : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      ∑ l : Fin d, (L * R_mat - A) i l ^ 2 ≤
        (d : ℝ) * ((m : ℝ) * R₁ * R₂ + A.entryMaxNorm) ^ 2 := fun i _ ↦ by
    refine (Finset.sum_le_card_nsmul _ _ (((m : ℝ) * R₁ * R₂ + A.entryMaxNorm) ^ 2)
      fun l _ ↦ ?_).trans_eq (by simp [nsmul_eq_mul])
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hentry i l) 2
  exact (Finset.sum_le_card_nsmul _ _ _ hrow).trans_eq (by simp [nsmul_eq_mul, mul_assoc])

private lemma integrable_lplr_unsaturated_and_formal {n d m B₁ B₂ : ℕ}
    (A : Matrix (Fin n) (Fin d) ℝ) {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hB₁ : 1 ≤ B₁)
    (hR₂ : 0 < R₂) (hB₂ : 1 ≤ B₂) :
    let Ω := Matrix (Fin d) (Fin m) ℝ × Matrix (Fin n) (Fin m) ℝ × Matrix (Fin m) (Fin d) ℝ
    let μ := (scaledSketchMeasure d m).prod
      ((matrixDitherMeasure n m).prod (matrixDitherMeasure m d))
    let Ecal : Set Ω := {ω | (A * ω.1).entryMaxNorm ≤ R₁ ∧
      ((ditheredMatrixQuant R₁ B₁ (A * ω.1) ω.2.1).pinv * A).entryMaxNorm ≤ R₂}
    let g_unsat : Ω → ℝ := fun ω ↦ Ecal.indicator (fun ω ↦
      let L := ditheredMatrixQuant R₁ B₁ (A * ω.1) ω.2.1
      ‖L * ditheredMatrixQuant R₂ B₂ (L.pinv * A) ω.2.2 - A‖ ^ 2) ω
    let g_formal : Ω → ℝ := fun ω ↦
      ‖(lplrFactorization A R₁ B₁ R₂ B₂ ω.1 ω.2.1 ω.2.2).1 *
        (lplrFactorization A R₁ B₁ R₂ B₂ ω.1 ω.2.1 ω.2.2).2 - A‖ ^ 2
    MeasurableSet Ecal ∧ Integrable g_unsat μ ∧ Integrable g_formal μ := by
  intro Ω μ Ecal g_unsat g_formal
  obtain ⟨hm_L, _, hm_R, hEcal_meas⟩ := measurable_lplr_factors A R₁ R₂ hR₁.le hR₂.le
  have hm_LR : Measurable fun ω : Ω ↦
      ditheredMatrixQuant R₁ B₁ (A * ω.1) ω.2.1 *
        ditheredMatrixQuant R₂ B₂ ((ditheredMatrixQuant R₁ B₁ (A * ω.1) ω.2.1).pinv * A) ω.2.2 :=
    TauCeti.measurable_matrix_mul.comp (hm_L.prodMk hm_R)
  have hm_prod : Measurable fun ω : Ω ↦
      let L := ditheredMatrixQuant R₁ B₁ (A * ω.1) ω.2.1
      ‖L * ditheredMatrixQuant R₂ B₂ (L.pinv * A) ω.2.2 - A‖ ^ 2 := by
    simp_rw [frobenius_sq_eq_sum_sq, Matrix.sub_apply]
    exact Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun l _ ↦
      (((Matrix.measurable_apply (i := i) (j := l)).comp hm_LR).sub_const (A i l)).pow_const 2
  have hm_unsat : Measurable g_unsat := hm_prod.indicator hEcal_meas
  set M_bound := (n : ℝ) * (d : ℝ) * ((m : ℝ) * R₁ * R₂ + A.entryMaxNorm) ^ 2
  have hM_nn : 0 ≤ M_bound := by positivity
  have hint_unsat : Integrable g_unsat μ := by
    refine Integrable.of_bound hm_unsat.aestronglyMeasurable M_bound
      (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [g_unsat]
    by_cases hω : ω ∈ Ecal
    · rw [indicator_of_mem hω, Real.norm_of_nonneg (sq_nonneg _)]
      exact frobenius_unsat_product_sub_sq_le A hR₁ hB₁ hR₂ hB₂ ω.2.2 hω.1 hω.2
    · rw [indicator_of_notMem hω, norm_zero]
      exact hM_nn
  have hsplit : ∀ ω : Ω, g_formal ω = g_unsat ω + Ecalᶜ.indicator (fun _ ↦ ‖A‖ ^ 2) ω := by
    intro ω
    dsimp only [g_formal, g_unsat]
    by_cases hω : ω ∈ Ecal
    · rw [lplrFactorization_of_unsaturated A R₁ B₁ R₂ B₂ ω.1 ω.2.1 ω.2.2 hω.1 hω.2,
        indicator_of_mem hω, indicator_of_notMem (not_not.mpr hω), add_zero]
    · rw [lplrFactorization_of_saturated A R₁ B₁ R₂ B₂ ω.1 ω.2.1 ω.2.2 hω,
        indicator_of_notMem hω, indicator_of_mem hω, zero_add]
      simp
  have hint_sat : Integrable (fun ω : Ω ↦ Ecalᶜ.indicator (fun _ ↦ ‖A‖ ^ 2) ω) μ :=
    (integrable_const (‖A‖ ^ 2)).indicator hEcal_meas.compl
  exact ⟨hEcal_meas, hint_unsat, (hint_unsat.add hint_sat).congr
    (Eventually.of_forall fun ω ↦ (hsplit ω).symm)⟩

/-! ### 2. Universal-constant counterexample to unrepaired formal LPLR theorem -/

/-- Universal-constant counterexample to the unrepaired formal randomized `LPLR` expected-error
bound: for every real `C`, on `A = diag(1, 10⁻⁴, …, 10⁻⁴) ∈ ℝ^{400 × 400}` with `k = 1`, `m = 3`,
`R = 1`, and `ε = 10⁻³`, there exist bit budgets `B, B' ≥ 1` above all unrepaired bit-budget
thresholds such that the expected squared Frobenius error of `lplrFactorization` is at least
`1 / 200`, strictly exceeding `(1 + oversamplingRatio k m) * ‖A.truncatedSVD k - A‖ ^ 2 + ε`,
proved under standard Lean axioms. -/
theorem counterexample_lplr_formal_unrepaired (C : ℝ) :
    let A : Matrix (Fin 400) (Fin 400) ℝ :=
      Matrix.diagonal fun i : Fin 400 ↦ if i = 0 then (1 : ℝ) else (10 : ℝ)⁻¹ ^ 4
    let R : ℝ := 1
    let ε : ℝ := (10 : ℝ)⁻¹ ^ 3
    let k : ℕ := 1
    let m : ℕ := 3
    let R_Q : ℝ := lplrFirstDynamicRange R 400 m ε
    let R_Q' : ℝ := 2 * lplrPaperKappa A k m R ε /
      (Real.sqrt (sketchAspectRatio 400 m) - 1 - lplrTailParam 400 m R ε)
    let μ := (scaledSketchMeasure 400 m).prod
      ((matrixDitherMeasure 400 m).prod (matrixDitherMeasure m 400))
    ∃ B B' : ℕ, 1 ≤ B ∧ 1 ≤ B' ∧
      HasBoundedRowNorms A R ∧ A.rank = 400 ∧ 1 ≤ k ∧ k + 2 ≤ m ∧ m < A.rank ∧
      0 < ε ∧ ε ≤ 4 * (400 : ℝ) * R ^ 2 * A.rankCondNumber ^ 2 / sketchAspectRatio 400 m ∧
      0 < Real.sqrt (sketchAspectRatio 400 m) - 1 - lplrTailParam 400 m R ε ∧
      0 < 1 - (A.toEuclideanLin.singularValues k / A.toEuclideanLin.singularValues (k - 1)) *
        ((Real.sqrt (sketchAspectRatio 400 m) + 1 + lplrTailParam 400 m R ε) /
          (Real.sqrt (sketchAspectRatio 400 m) - 1 - lplrTailParam 400 m R ε)) ∧
      max (Real.logb 2 (2 * R * truncCondNumber A k * Real.sqrt (2 * (400 : ℝ)) /
        Real.sqrt (ε * (sketchAspectRatio 400 m - 1 - 1 / (m : ℝ))) *
        Real.sqrt (Real.log (16 * R ^ 2 * (400 : ℝ) ^ 2 * (m : ℝ) / ε)) + 1))
        (lplrPaperBitBudgetB2 C A k m R ε) ≤ (B : ℝ) ∧
      Real.logb 2 (4 * R * lplrPaperKappa A k m R ε /
        (Real.sqrt (sketchAspectRatio 400 m) - 1 - lplrTailParam 400 m R ε) *
        Real.sqrt ((400 : ℝ) * (400 : ℝ) / ε) + 1) ≤ (B' : ℝ) ∧
      Integrable (fun ω ↦ ‖(lplrFactorization A R_Q B R_Q' B' ω.1 ω.2.1 ω.2.2).1 *
        (lplrFactorization A R_Q B R_Q' B' ω.1 ω.2.1 ω.2.2).2 - A‖ ^ 2) μ ∧
      (1 : ℝ) / 200 ≤ ∫ ω, ‖(lplrFactorization A R_Q B R_Q' B' ω.1 ω.2.1 ω.2.2).1 *
        (lplrFactorization A R_Q B R_Q' B' ω.1 ω.2.1 ω.2.2).2 - A‖ ^ 2 ∂μ ∧
      (1 + oversamplingRatio k m) * ‖A.truncatedSVD k - A‖ ^ 2 + ε < 1 / 200 ∧
      ¬(∫ ω, ‖(lplrFactorization A R_Q B R_Q' B' ω.1 ω.2.1 ω.2.2).1 *
          (lplrFactorization A R_Q B R_Q' B' ω.1 ω.2.1 ω.2.2).2 - A‖ ^ 2 ∂μ ≤
        (1 + oversamplingRatio k m) * ‖A.truncatedSVD k - A‖ ^ 2 + ε) := by
  dsimp only
  set A : Matrix (Fin 400) (Fin 400) ℝ :=
    Matrix.diagonal fun i : Fin 400 ↦ if i = 0 then (1 : ℝ) else (10 : ℝ)⁻¹ ^ 4
  set ε : ℝ := (10 : ℝ)⁻¹ ^ 3
  set R_Q : ℝ := lplrFirstDynamicRange 1 400 3 ε
  set R_Q' : ℝ := 2 * lplrPaperKappa A 1 3 1 ε /
    (Real.sqrt (sketchAspectRatio 400 3) - 1 - lplrTailParam 400 3 1 ε)
  set μ := (scaledSketchMeasure 400 3).prod
    ((matrixDitherMeasure 400 3).prod (matrixDitherMeasure 3 400))
  obtain ⟨B, hB1, hrow, hrank, hk, hkm, hmr, hgap, h1sub, hb₂, hb₁, htrunc, hF1,
    E, hE_meas, hE_prob, hE_sat⟩ :=
    exists_measurableSet_counterexample_second_quantizer_unrepaired C
  change HasBoundedRowNorms A 1 at hrow
  change A.rank = 400 at hrank
  change 3 < A.rank at hmr
  change 0 < 1 - (A.toEuclideanLin.singularValues 1 / A.toEuclideanLin.singularValues (1 - 1)) *
    ((Real.sqrt (sketchAspectRatio 400 3) + 1 + lplrTailParam 400 3 1 ε) /
      (Real.sqrt (sketchAspectRatio 400 3) - 1 - lplrTailParam 400 3 1 ε)) at h1sub
  change lplrPaperBitBudgetB2 C A 1 3 1 ε ≤ (B : ℝ) at hb₂
  change ‖A.truncatedSVD 1 - A‖ ^ 2 ≤ (10 : ℝ)⁻¹ ^ 5 at htrunc
  change 1 ≤ ‖A‖ ^ 2 at hF1
  set b' := Real.logb 2 (4 * (1 : ℝ) * lplrPaperKappa A 1 3 1 ε /
    (Real.sqrt (sketchAspectRatio 400 3) - 1 - lplrTailParam 400 3 1 ε) *
    Real.sqrt ((400 : ℝ) * (400 : ℝ) / ε) + 1)
  let B' : ℕ := max 1 ⌈b'⌉₊
  have hB'1 : 1 ≤ B' := le_max_left _ _
  have hb'_le : b' ≤ (B' : ℝ) := (Nat.le_ceil b').trans (Nat.cast_le.mpr (le_max_right _ _))
  have hA_ne : A ≠ 0 := by intro h0; rw [h0, Matrix.rank_zero] at hrank; omega
  have hσ_pos : 0 < A.minPosSingularValue := A.minPosSingularValue_pos_iff.mpr hA_ne
  have hop_ge : A.minPosSingularValue ≤ ‖A.toEuclideanLin.toContinuousLinearMap‖ := by
    open scoped Matrix.Norms.L2Operator in exact A.minPosSingularValue_le_opNorm
  have hcond_ge : 1 ≤ A.rankCondNumber := Matrix.one_le_rankCondNumber_of_ne_zero hA_ne
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hε_ub : ε ≤ 4 * (400 : ℝ) * (1 : ℝ) ^ 2 * A.rankCondNumber ^ 2 /
      sketchAspectRatio 400 3 := by
    have hsq : 1 ≤ A.rankCondNumber ^ 2 := by nlinarith
    rw [sketchAspectRatio_def]; dsimp [ε]
    rw [le_div_iff₀ (by norm_num)]; nlinarith
  have hRQ_pos : 0 < R_Q :=
    lplrFirstDynamicRange_pos one_pos (by decide) hε_pos (by dsimp [ε]; norm_num)
  have htrunc_cond_pos : 0 < truncCondNumber A 1 := by
    have ht := (Matrix.isFullSVD_canonicalFullSVD A).toOrderedThinSVD
    have hs0_eq : A.toEuclideanLin.singularValues 0 = ‖A.toEuclideanLin.toContinuousLinearMap‖ :=
      (ht.singularValues_eq ⟨0, by decide⟩).symm.trans
        (ht.singularValues_zero_eq_l2_opNorm (by decide))
    rw [truncCondNumber_def, show (1 - 1 : ℕ) = 0 from rfl, hs0_eq]
    exact div_pos (hσ_pos.trans_le hop_ge) (hσ_pos.trans_le hop_ge)
  have hκ_pos : 0 < lplrPaperKappa A 1 3 1 ε := by
    rw [lplrPaperKappa_def, lt_min_iff]
    exact ⟨zero_lt_one.trans_le hcond_ge, div_pos htrunc_cond_pos h1sub⟩
  have hRQ'_pos : 0 < R_Q' := div_pos (mul_pos two_pos hκ_pos) hgap
  obtain ⟨_, _, hint_formal⟩ :=
    integrable_lplr_unsaturated_and_formal A hRQ_pos hB1 hRQ'_pos hB'1
  have hb₁' : Real.logb 2 (2 * (1 : ℝ) * truncCondNumber A 1 * Real.sqrt (2 * (400 : ℝ)) /
      Real.sqrt (ε * (sketchAspectRatio 400 3 - 1 - 1 / ((3 : ℕ) : ℝ))) *
      Real.sqrt (Real.log (16 * (1 : ℝ) ^ 2 * (400 : ℝ) ^ 2 * ((3 : ℕ) : ℝ) / ε)) + 1) ≤
      (B : ℝ) := by
    convert hb₁ using 4
  let proj : Matrix (Fin 400) (Fin 3) ℝ × Matrix (Fin 400) (Fin 3) ℝ ×
      Matrix (Fin 3) (Fin 400) ℝ →
      Matrix (Fin 400) (Fin 3) ℝ × Matrix (Fin 400) (Fin 3) ℝ :=
    fun ω ↦ (ω.1, ω.2.1)
  have hp_proj : MeasurePreserving proj μ
      ((scaledSketchMeasure 400 3).prod (matrixDitherMeasure 400 3)) := by
    have hp_ass := (MeasureTheory.measurePreserving_prodAssoc
      (scaledSketchMeasure 400 3) (matrixDitherMeasure 400 3) (matrixDitherMeasure 3 400)).symm
    exact (MeasureTheory.measurePreserving_fst
      (μ := (scaledSketchMeasure 400 3).prod (matrixDitherMeasure 400 3))
      (ν := matrixDitherMeasure 3 400)).comp hp_ass
  let E₃ := proj ⁻¹' E
  have hE₃_meas : MeasurableSet E₃ := hE_meas.preimage hp_proj.measurable
  have hE₃_prob : (1 : ℝ) / 200 ≤ μ.real E₃ := by
    rw [hp_proj.measureReal_preimage hE_meas.nullMeasurableSet]
    exact hE_prob
  have hpt : ∀ ω, E₃.indicator (fun _ ↦ (1 : ℝ)) ω ≤
      ‖(lplrFactorization A R_Q B R_Q' B' ω.1 ω.2.1 ω.2.2).1 *
        (lplrFactorization A R_Q B R_Q' B' ω.1 ω.2.1 ω.2.2).2 - A‖ ^ 2 := by
    intro ω
    by_cases hω : ω ∈ E₃
    · rw [indicator_of_mem hω]
      have hsat : ¬((A * ω.1).entryMaxNorm ≤ R_Q ∧
          ((ditheredMatrixQuant R_Q B (A * ω.1) ω.2.1).pinv * A).entryMaxNorm ≤ R_Q') :=
        fun h ↦ (not_lt_of_ge h.2) (hE_sat (proj ω) hω).2
      rw [lplrFactorization_of_saturated A R_Q B R_Q' B' ω.1 ω.2.1 ω.2.2 hsat,
        Matrix.zero_mul, zero_sub, norm_neg]
      exact hF1
    · rw [indicator_of_notMem hω]
      exact sq_nonneg _
  have hint_ind : Integrable (E₃.indicator fun _ ↦ (1 : ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hE₃_meas
  have hlhs_ge : (1 : ℝ) / 200 ≤ ∫ ω,
      ‖(lplrFactorization A R_Q B R_Q' B' ω.1 ω.2.1 ω.2.2).1 *
        (lplrFactorization A R_Q B R_Q' B' ω.1 ω.2.1 ω.2.2).2 - A‖ ^ 2 ∂μ := by
    have hind_eq : ∫ ω, E₃.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ = μ.real E₃ := by
      rw [integral_indicator_const _ hE₃_meas, smul_eq_mul, mul_one]
    exact (hE₃_prob.trans_eq hind_eq.symm).trans (integral_mono hint_ind hint_formal hpt)
  have hrhs_lt : (1 + oversamplingRatio 1 3) * ‖A.truncatedSVD 1 - A‖ ^ 2 + ε < 1 / 200 := by
    have hov : oversamplingRatio 1 3 = 1 := by rw [oversamplingRatio_def]; norm_num
    have hε_val : ε = (1 : ℝ) / 1000 := by dsimp [ε]; norm_num
    have htr_val : ‖A.truncatedSVD 1 - A‖ ^ 2 ≤ (1 : ℝ) / 100000 :=
      htrunc.trans_eq (by norm_num)
    rw [hov, hε_val]; linarith
  exact ⟨B, B', hB1, hB'1, hrow, hrank, hk, hkm, hmr, hε_pos, hε_ub, hgap, h1sub,
    max_le hb₁' hb₂, hb'_le, hint_formal, hlhs_ge, hrhs_lt,
    not_le_of_gt (hrhs_lt.trans_le hlhs_ge)⟩

/-- Negation of the universal-constant unrepaired formal randomized `LPLR` expected-error claim,
proved under standard Lean axioms. -/
theorem not_exists_const_lplr_formal_unrepaired :
    ¬∃ C : ℝ, 0 < C ∧ ∀ {n d k m B B' : ℕ} {A : Matrix (Fin n) (Fin d) ℝ} {R ε : ℝ},
      HasBoundedRowNorms A R → 1 ≤ n → 1 ≤ k → k + 2 ≤ m → m ≤ A.rank → m + 2 ≤ d →
      0 < ε → ε ≤ 4 * (n : ℝ) * R ^ 2 * A.rankCondNumber ^ 2 / sketchAspectRatio d m →
      0 < Real.sqrt (sketchAspectRatio d m) - 1 - lplrTailParam n m R ε →
      0 < 1 - (A.toEuclideanLin.singularValues k / A.toEuclideanLin.singularValues (k - 1)) *
        ((Real.sqrt (sketchAspectRatio d m) + 1 + lplrTailParam n m R ε) /
          (Real.sqrt (sketchAspectRatio d m) - 1 - lplrTailParam n m R ε)) →
      1 ≤ B → 1 ≤ B' →
      max (Real.logb 2 (2 * R * truncCondNumber A k * Real.sqrt (2 * (n : ℝ)) /
        Real.sqrt (ε * (sketchAspectRatio d m - 1 - 1 / (m : ℝ))) *
        Real.sqrt (Real.log (16 * R ^ 2 * (n : ℝ) ^ 2 * (m : ℝ) / ε)) + 1))
        (lplrPaperBitBudgetB2 C A k m R ε) ≤ (B : ℝ) →
      Real.logb 2 (4 * R * lplrPaperKappa A k m R ε /
        (Real.sqrt (sketchAspectRatio d m) - 1 - lplrTailParam n m R ε) *
        Real.sqrt ((n : ℝ) * (d : ℝ) / ε) + 1) ≤ (B' : ℝ) →
      let R_Q := lplrFirstDynamicRange R n m ε
      let R_Q' := 2 * lplrPaperKappa A k m R ε /
        (Real.sqrt (sketchAspectRatio d m) - 1 - lplrTailParam n m R ε)
      let μ := (scaledSketchMeasure d m).prod
        ((matrixDitherMeasure n m).prod (matrixDitherMeasure m d))
      ∫ ω, ‖(lplrFactorization A R_Q B R_Q' B' ω.1 ω.2.1 ω.2.2).1 *
          (lplrFactorization A R_Q B R_Q' B' ω.1 ω.2.1 ω.2.2).2 - A‖ ^ 2 ∂μ ≤
        (1 + oversamplingRatio k m) * ‖A.truncatedSVD k - A‖ ^ 2 + ε := by
  rintro ⟨C, _, hclaim⟩
  obtain ⟨B, B', hB1, hB'1, hrow, _, hk, hkm, hmr, hε_pos, hε_ub, hgap, h1sub,
    hb, hb', _, _, _, hnot⟩ := counterexample_lplr_formal_unrepaired C
  exact hnot (hclaim hrow (by decide) hk hkm hmr.le (by decide) hε_pos hε_ub hgap h1sub
    hB1 hB'1 hb hb')

end Papers.arxiv_2310_11028

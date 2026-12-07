module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yichen Tao, Hongfei Fu, Jiawei Chen,
   Jean-Baptiste Jeannin, "Probabilistic Floating-Point Round-Off Analysis via Concentration
   Inequalities", arXiv:2605.04232 (v1), https://arxiv.org/abs/2605.04232. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_04232.Algorithms
public import Papers.arxiv_2605_04232.ExamplesSetup
public import Papers.arxiv_2605_04232.TaylorExpansion

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Worked Example 1: Polynomial Round-Off Analysis and Partition Refinements

This module formalizes Example 1 (`f(x) = x₀ * x₁ + x₂`) of Yichen Tao, Hongfei Fu, Jiawei Chen,
and Jean-Baptiste Jeannin, "Probabilistic Floating-Point Round-Off Analysis via Concentration
Inequalities" (`arXiv:2605.04232v1`), end-to-end on `ArithExpr`, `pnDecomp`, `nmThreshold`,
`cmbFlagVal`, `partitionFlag`, and `TauCeti.Probability.uniformMeasure`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_04232.exPolyExpr`, `exPolyExpr_flModel`, `exPolyExpr_partialE`,
  `exPolyExpr_firstOrderTerm`, `exPolyExpr_taylorRem₂`, `exPolyExpr_taylorRem₂_le`:
  floating-point evaluation, first-order sensitivities, and deterministic second-order Taylor
  remainder bound `|R₂| ≤ 3.56e-15` for `x₀ * x₁ + x₂`.
* `Papers.arxiv_2605_04232.exPolyExpr_pnDecomp_eval`, `exPolyExpr_pnDecomp_integral`,
  `exPolyExpr_pnDecomp_sq_integral`, `exPolyExpr_symbolicExpectPoly_sq`, `exPolyExpr_pnDecomp_var`,
  `exPoly_firstOrder_bound`, `exPoly_total_roundoff_bound`, `exPoly_nmThreshold_le`, and
  `exPoly_cmb_lt_markov`: exact PN moments (`E[p] = 1`, `E[p²] = 23/18`, `Var[p] = 5/18`),
  certified `99%` round-off threshold bounds, and strict CMB improvement over Markov.
* `Papers.arxiv_2605_04232.exTwoBinRange`, `exPoly_twoBin_partition_bound`,
  `exPoly_twoBin_unweighted_sum_gt`, `exFourBinRange`, and `exPoly_fourBin_partition_lt_cmb`:
  2-bin and 4-bin uniform range-partition refinements and verification that omitting sub-region
  weights `W_i = 0.125` in Section 4.4's prose formula breaks the `≤ 0.01` bound.

## Source correspondence (`arXiv:2605.04232v1`)

* Section 2.3, Section 3.1, and
  Section 4.4 (`\label{sec:partition}` illustrative example, `tex/algorithm.tex:427-434`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability Set
open scoped BigOperators Function

namespace Papers.arxiv_2605_04232

/-! ### 1. Polynomial Expression `f(x) = x₀ * x₁ + x₂` and Taylor Expansion -/

/-- Worked polynomial expression `f(x) = x₀ * x₁ + x₂` (`ex:poly`). -/
@[expose, reducible] def exPolyExpr : ArithExpr 3 :=
  .add (.mul (.var 0) (.var 1)) (.var 2)

theorem exPolyExpr_def : exPolyExpr = .add (.mul (.var 0) (.var 1)) (.var 2) := by rfl
theorem exPolyExpr_isDivFree : exPolyExpr.IsDivFree := by simp [exPolyExpr_def]
theorem exPolyExpr_opCount : exPolyExpr.opCount = 2 := by rfl

theorem exPolyExpr_eval (x : Fin 3 → ℝ) : exPolyExpr.eval x = x 0 * x 1 + x 2 := by
  simp [exPolyExpr_def]

theorem exPolyExpr_flModel (x : Fin 3 → ℝ) (e d : Fin exPolyExpr.opCount → ℝ) :
    exPolyExpr.flModel x e d = (x 0 * x 1 * (1 + e 0) + d 0 + x 2) * (1 + e 1) + d 1 := by
  simp only [exPolyExpr, ArithExpr.flModel_add, ArithExpr.flModel_mul, ArithExpr.flModel_var,
    leftSlice_apply, lastErr_def]; rfl

theorem exPolyExpr_partialE (x : Fin 3 → ℝ) :
    exPolyExpr.partialE x 0 = x 0 * x 1 ∧ exPolyExpr.partialE x 1 = x 0 * x 1 + x 2 := by
  refine ⟨?_, ?_⟩
  · simpa [exPolyExpr] using
      (ArithExpr.partialE_add_left (.mul (.var 0) (.var 1)) (.var 2) x 0).trans
        (ArithExpr.partialE_mul_last (.var 0) (.var 1) x)
  · change (ArithExpr.add (.mul (.var 0) (.var 1)) (.var 2)).partialE x
        (Fin.last ((ArithExpr.mul (.var 0) (.var 1)).opCount +
          (ArithExpr.var 2).opCount)) = _
    rw [ArithExpr.partialE_add_last]; simp

theorem exPolyExpr_firstOrderTerm (x : Fin 3 → ℝ) (e : Fin exPolyExpr.opCount → ℝ) :
    exPolyExpr.firstOrderTerm x e = |x 0 * x 1 * e 0| + |(x 0 * x 1 + x 2) * e 1| := by
  rw [ArithExpr.firstOrderTerm_def]
  change (∑ i : Fin 2, |exPolyExpr.partialE x i * e i|) = _
  rw [Fin.sum_univ_two, (exPolyExpr_partialE x).1, (exPolyExpr_partialE x).2]

theorem exPolyExpr_taylorRem₂ (x : Fin 3 → ℝ) (e d : Fin exPolyExpr.opCount → ℝ) :
    exPolyExpr.taylorRem₂ x e d = d 0 + d 1 + e 0 * e 1 * x 0 * x 1 + e 1 * d 0 := by
  rw [ArithExpr.taylorRem₂_def, exPolyExpr_flModel, exPolyExpr_eval]
  have hsum : (∑ i : Fin exPolyExpr.opCount, exPolyExpr.partialE x i * e i) =
      exPolyExpr.partialE x 0 * e 0 + exPolyExpr.partialE x 1 * e 1 := by
    change (∑ i : Fin 2, exPolyExpr.partialE x i * e i) = _; exact Fin.sum_univ_two _
  rw [hsum, (exPolyExpr_partialE x).1, (exPolyExpr_partialE x).2]; ring

theorem exPolyExpr_taylorRem₂_le {x : Fin 3 → ℝ} (hx : ∀ j, x j ∈ Set.Icc (-1 : ℝ) 1)
    {e d : Fin exPolyExpr.opCount → ℝ}
    (he : ∀ i, |e i| ≤ singlePrecEps) (hd : ∀ i, |d i| ≤ singlePrecDelta) :
    |exPolyExpr.taylorRem₂ x e d| ≤ (3.56e-15 : ℝ) := by
  rw [exPolyExpr_taylorRem₂]
  have hx0 : |x 0| ≤ 1 := abs_le.mpr (hx 0)
  have hx1 : |x 1| ≤ 1 := abs_le.mpr (hx 1)
  have hd0 : |d 0| ≤ (2 : ℝ) ^ (-60 : ℤ) := (hd 0).trans singlePrecDelta_le_two_pow_neg_60
  have hd1 : |d 1| ≤ (2 : ℝ) ^ (-60 : ℤ) := (hd 1).trans singlePrecDelta_le_two_pow_neg_60
  have he0 : |e 0| ≤ (2 : ℝ) ^ (-24 : ℤ) := (he 0).trans_eq singlePrecEps_def
  have he1 : |e 1| ≤ (2 : ℝ) ^ (-24 : ℤ) := (he 1).trans_eq singlePrecEps_def
  have hmul_x : |x 0 * x 1| ≤ 1 := by rw [abs_mul]; nlinarith [abs_nonneg (x 0), abs_nonneg (x 1)]
  have hterm1 : |e 0 * e 1 * x 0 * x 1| ≤ (2 : ℝ) ^ (-48 : ℤ) := by
    calc |e 0 * e 1 * x 0 * x 1|
        = |e 0| * |e 1| * |x 0 * x 1| := by simp only [abs_mul, mul_assoc]
      _ ≤ (2 : ℝ) ^ (-24 : ℤ) * (2 : ℝ) ^ (-24 : ℤ) * 1 := by gcongr
      _ = (2 : ℝ) ^ (-48 : ℤ) := by norm_num
  have hterm2 : |e 1 * d 0| ≤ (2 : ℝ) ^ (-84 : ℤ) := by
    calc |e 1 * d 0| = |e 1| * |d 0| := abs_mul _ _
      _ ≤ (2 : ℝ) ^ (-24 : ℤ) * (2 : ℝ) ^ (-60 : ℤ) := by gcongr
      _ = (2 : ℝ) ^ (-84 : ℤ) := by norm_num
  calc |d 0 + d 1 + e 0 * e 1 * x 0 * x 1 + e 1 * d 0|
      ≤ |d 0| + |d 1| + |e 0 * e 1 * x 0 * x 1| + |e 1 * d 0| := by
        linarith [abs_add_le (d 0 + d 1 + e 0 * e 1 * x 0 * x 1) (e 1 * d 0),
          abs_add_le (d 0 + d 1) (e 0 * e 1 * x 0 * x 1), abs_add_le (d 0) (d 1)]
    _ ≤ (2 : ℝ) ^ (-60 : ℤ) + (2 : ℝ) ^ (-60 : ℤ) + (2 : ℝ) ^ (-48 : ℤ) +
          (2 : ℝ) ^ (-84 : ℤ) := by gcongr
    _ ≤ (3.56e-15 : ℝ) := by norm_num

/-! ### 2. PN Decomposition, Moments, and Certified 99% Thresholds (Section 3.1) -/

theorem exPolyExpr_pnDecomp_eval (x : Fin 3 → ℝ) :
    pnEval x (pnDecomp exSpanningSign exPolyExpr.partialEPoly) = 2 * |x 0| * |x 1| + |x 2| := by
  have hp0 : exPolyExpr.partialEPoly 0 =
      MvPolynomial.C (1 : ℝ) * MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.C 0 * MvPolynomial.X 2 +
        MvPolynomial.C 0 * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 := by
    refine MvPolynomial.funext fun y ↦ ?_
    rw [ArithExpr.eval_partialEPoly exPolyExpr_isDivFree, (exPolyExpr_partialE y).1]; simp
  have hp1 : exPolyExpr.partialEPoly 1 =
      MvPolynomial.C (1 : ℝ) * MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.C 1 * MvPolynomial.X 2 +
        MvPolynomial.C 0 * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 := by
    refine MvPolynomial.funext fun y ↦ ?_
    rw [ArithExpr.eval_partialEPoly exPolyExpr_isDivFree, (exPolyExpr_partialE y).2]; simp
  rw [pnDecomp_def, pnEval_sum]
  change ∑ i : Fin 2, pnEval x (absBoundPoly exSpanningSign (exPolyExpr.partialEPoly i)) = _
  rw [Fin.sum_univ_two, hp0, hp1, absBoundPoly_spanning_X0_X1_terms,
    absBoundPoly_spanning_X0_X1_terms]
  norm_num; ring

theorem exPolyExpr_pnDecomp_eval_raw (x : Fin 3 → ℝ) :
    pnEval x (pnDecomp exSpanningSign exPolyExpr.partialEPoly) =
      2 * (posPart (x 0) * posPart (x 1) + negPart (x 0) * negPart (x 1) +
           posPart (x 0) * negPart (x 1) + negPart (x 0) * posPart (x 1)) +
        posPart (x 2) + negPart (x 2) := by
  rw [exPolyExpr_pnDecomp_eval, ← posPart_add_negPart (x 0), ← posPart_add_negPart (x 1),
    ← posPart_add_negPart (x 2)]
  ring

theorem exPolyExpr_firstOrderTerm_le_pnDecomp (x : Fin 3 → ℝ)
    {e : Fin exPolyExpr.opCount → ℝ} (he : ∀ i, |e i| ≤ singlePrecEps) :
    exPolyExpr.firstOrderTerm x e ≤
      pnEval x (pnDecomp exSpanningSign exPolyExpr.partialEPoly) * singlePrecEps :=
  firstOrderTerm_le_pnDecomp exPolyExpr_isDivFree exSpanningSign
    ((signValid_iff _ _).mpr fun j ↦ by simp [exSpanningSign_def]) he

private lemma exPoly_moments_prod {D : Fin 3 → Measure ℝ}
    (_hProb : ∀ j, IsProbabilityMeasure (D j)) (hD : ∀ j, HasAllMoments (D j)) :
    (∫ x, pnEval x (pnDecomp exSpanningSign exPolyExpr.partialEPoly) ∂Measure.pi D =
      2 * (∫ t, |t| ∂D 0) * (∫ t, |t| ∂D 1) + ∫ t, |t| ∂D 2) ∧
    (∫ x, pnEval x (pnDecomp exSpanningSign exPolyExpr.partialEPoly) ^ 2 ∂Measure.pi D =
      4 * (∫ t, |t| ^ 2 ∂D 0) * (∫ t, |t| ^ 2 ∂D 1) +
      4 * (∫ t, |t| ∂D 0) * (∫ t, |t| ∂D 1) * (∫ t, |t| ∂D 2) + ∫ t, |t| ^ 2 ∂D 2) := by
  constructor
  · have hcongr : (fun x : Fin 3 → ℝ ↦
        pnEval x (pnDecomp exSpanningSign exPolyExpr.partialEPoly)) =
        fun x ↦ ∑ i : Fin 2, ![2, 1] i * |x 0| ^ ![1, 0] i * |x 1| ^ ![1, 0] i *
          |x 2| ^ ![0, 1] i := by
      ext x; rw [exPolyExpr_pnDecomp_eval, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, pow_zero, pow_one]; ring
    rw [hcongr, integral_pi_fin_sum_all_abs hD, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, pow_zero, pow_one,
      integral_const, probReal_univ, smul_eq_mul, one_mul]; ring
  · have hcongr : (fun x : Fin 3 → ℝ ↦
        pnEval x (pnDecomp exSpanningSign exPolyExpr.partialEPoly) ^ 2) =
        fun x ↦ ∑ i : Fin 3, ![4, 4, 1] i * |x 0| ^ ![2, 1, 0] i * |x 1| ^ ![2, 1, 0] i *
          |x 2| ^ ![0, 1, 2] i := by
      ext x; rw [exPolyExpr_pnDecomp_eval, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, pow_zero, pow_one]
      ring
    rw [hcongr, integral_pi_fin_sum_all_abs hD, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, pow_zero, pow_one,
      integral_const, probReal_univ, smul_eq_mul, one_mul]; ring

theorem exPolyExpr_pnDecomp_integral :
    ∫ x, pnEval x (pnDecomp exSpanningSign exPolyExpr.partialEPoly)
      ∂Measure.pi exUniformDist = 1 := by
  rw [(exPoly_moments_prod inferInstance exUniformDist_hasAllMoments).1]
  simp only [exUniformDist_def, integral_uniform_negOne_one_abs]; norm_num

theorem exPolyExpr_pnDecomp_sq_integral :
    ∫ x, pnEval x (pnDecomp exSpanningSign exPolyExpr.partialEPoly) ^ 2
        ∂Measure.pi exUniformDist = 23 / 18 := by
  rw [(exPoly_moments_prod inferInstance exUniformDist_hasAllMoments).2]
  simp only [exUniformDist_def, integral_uniform_negOne_one_abs,
    integral_uniform_negOne_one_abs_pow 2 (by omega)]
  norm_num

theorem exPolyExpr_symbolicExpectPoly_sq :
    symbolicExpectPoly exUniformDist (pnDecomp exSpanningSign exPolyExpr.partialEPoly ^ 2) =
      23 / 18 := by
  rw [symbolicExpectPoly_pow_eq_integral exUniformDist_hasAllMoments,
    exPolyExpr_pnDecomp_sq_integral]

theorem exPolyExpr_pnDecomp_var :
    ∫ x, (pnEval x (pnDecomp exSpanningSign exPolyExpr.partialEPoly) - 1) ^ 2
        ∂Measure.pi exUniformDist = 5 / 18 := by
  rw [integral_sub_const_sq (integrable_pnEval exUniformDist_hasAllMoments _)
      (integrable_pnEval_pow exUniformDist_hasAllMoments _ 2) 1,
    exPolyExpr_pnDecomp_sq_integral, exPolyExpr_pnDecomp_integral]
  norm_num

theorem exPoly_firstOrder_bound
    (relErr : (Fin 3 → ℝ) → Fin exPolyExpr.opCount → ℝ)
    (hrel : ∀ᵐ x ∂Measure.pi exUniformDist, ∀ i, |relErr x i| ≤ singlePrecEps) :
    (Measure.pi exUniformDist).real
        {x | (6.74e-7 : ℝ) ≤ exPolyExpr.firstOrderTerm x (relErr x)} ≤ 1 / 100 := by
  set p : (Fin 3 → ℝ) → ℝ := fun x ↦ pnEval x (pnDecomp exSpanningSign exPolyExpr.partialEPoly)
  have hle : {x | (6.74e-7 : ℝ) ≤ exPolyExpr.firstOrderTerm x (relErr x)}
      ≤ᵐ[Measure.pi exUniformDist] {x | (6.74e-7 : ℝ) ^ 2 ≤ (p x * singlePrecEps) ^ 2} := by
    filter_upwards [hrel] with x hx hge
    nlinarith [exPolyExpr_firstOrderTerm_le_pnDecomp x hx]
  have heq : (fun x ↦ (p x * singlePrecEps) ^ 2) = fun x ↦ p x ^ 2 * singlePrecEps ^ 2 :=
    funext fun _ ↦ by ring
  have hint_sq : Integrable (fun x ↦ (p x * singlePrecEps) ^ 2) (Measure.pi exUniformDist) := by
    rw [heq]; exact (integrable_pnEval_pow exUniformDist_hasAllMoments _ 2).mul_const _
  have hmarkov := markov_ineq (ae_of_all _ fun x ↦ sq_nonneg (p x * singlePrecEps))
    hint_sq (by norm_num : (0 : ℝ) < (6.74e-7 : ℝ) ^ 2)
  have hcalc : (∫ x, (p x * singlePrecEps) ^ 2 ∂Measure.pi exUniformDist) /
      (6.74e-7 : ℝ) ^ 2 ≤ 1 / 100 := by
    rw [heq, integral_mul_const, exPolyExpr_pnDecomp_sq_integral, singlePrecEps_eq_inv]; norm_num
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hle)).trans (hmarkov.trans hcalc)

theorem exPoly_total_roundoff_bound
    (relErr absErr : (Fin 3 → ℝ) → Fin exPolyExpr.opCount → ℝ)
    (hrel : ∀ᵐ x ∂Measure.pi exUniformDist, ∀ i, |relErr x i| ≤ singlePrecEps)
    (habs : ∀ᵐ x ∂Measure.pi exUniformDist, ∀ i, |absErr x i| ≤ singlePrecDelta) :
    (Measure.pi exUniformDist).real
        {x | (6.74e-7 + 3.56e-15 : ℝ) ≤ exPolyExpr.absRoundoffErr relErr absErr x} ≤ 1 / 100 := by
  have hsub : {x | (6.74e-7 + 3.56e-15 : ℝ) ≤ exPolyExpr.absRoundoffErr relErr absErr x}
      ≤ᵐ[Measure.pi exUniformDist]
      {x | (6.74e-7 : ℝ) ≤ exPolyExpr.firstOrderTerm x (relErr x)} := by
    filter_upwards [ae_mem_Icc_exUniformDist, hrel, habs] with x hx he hd hround
    linarith [exPolyExpr_taylorRem₂_le hx he hd, exPolyExpr.absRoundoffErr_le relErr absErr x]
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans
    (exPoly_firstOrder_bound relErr hrel)

/-- End-to-end Algorithm 2 (`nmThreshold`) certification for Example 1 (`c = 99/100`, `n = 2`):
`nmFirstOrderThreshold ≤ 6.74e-7`, `nmThreshold ≤ 6.74e-7 + 3.56e-15`, and at least `99%`
probability mass strictly below `nmThreshold`. -/
theorem exPoly_nmThreshold_le
    (relErr absErr : (Fin 3 → ℝ) → Fin exPolyExpr.opCount → ℝ)
    (hrel : ∀ᵐ x ∂Measure.pi exUniformDist, ∀ i, |relErr x i| ≤ singlePrecEps)
    (habs : ∀ᵐ x ∂Measure.pi exUniformDist, ∀ i, |absErr x i| ≤ singlePrecDelta) :
    nmFirstOrderThreshold exUniformDist exSpanningSign exPolyExpr singlePrecEps
        (99 / 100 : ℝ) 2 ≤ 6.74e-7 ∧
      nmThreshold exUniformDist exSpanningSign exPolyExpr singlePrecEps
          (99 / 100 : ℝ) 2 3.56e-15 ≤ 6.74e-7 + 3.56e-15 ∧
      (99 / 100 : ℝ) ≤ (Measure.pi exUniformDist).real
        {x | exPolyExpr.absRoundoffErr relErr absErr x <
          nmThreshold exUniformDist exSpanningSign exPolyExpr singlePrecEps
            (99 / 100 : ℝ) 2 3.56e-15} := by
  have hu1_le : nmFirstOrderThreshold exUniformDist exSpanningSign exPolyExpr singlePrecEps
      (99 / 100 : ℝ) 2 ≤ 6.74e-7 := by
    rw [nmFirstOrderThreshold_def, exPolyExpr_symbolicExpectPoly_sq, Nat.cast_ofNat,
      ← Real.sqrt_eq_rpow, ← le_div_iff₀' singlePrecEps_pos, Real.sqrt_le_iff]
    refine ⟨div_nonneg (by norm_num) singlePrecEps_pos.le, ?_⟩
    rw [singlePrecEps_eq_inv]; norm_num
  have hR2 : ∀ᵐ x ∂Measure.pi exUniformDist,
      |exPolyExpr.taylorRem₂ x (relErr x) (absErr x)| ≤ (3.56e-15 : ℝ) := by
    filter_upwards [ae_mem_Icc_exUniformDist, hrel, habs] with x hx he hd
    exact exPolyExpr_taylorRem₂_le hx he hd
  have hnm := nm_correct exUniformDist_hasAllMoments exSpanningSign
    (ae_of_all _ fun _ ↦ (signValid_iff _ _).mpr fun j ↦ by simp [exSpanningSign_def])
    exPolyExpr_isDivFree.isConstDivFree singlePrecEps_pos hrel hR2
    (by norm_num : (99 / 100 : ℝ) ∈ Set.Ioo 0 1) (n := 2) (by decide)
    (by rw [exPolyExpr_symbolicExpectPoly_sq]; norm_num)
  exact ⟨hu1_le, by rw [nmThreshold_def]; linarith, hnm.2⟩

theorem exPoly_cmb_lt_markov :
    cmbFlagVal (Measure.pi exUniformDist)
        (fun x ↦ pnEval x (pnDecomp exSpanningSign exPolyExpr.partialEPoly) * singlePrecEps -
          6.74e-7) 2 <
      (∫ x, (pnEval x (pnDecomp exSpanningSign exPolyExpr.partialEPoly) * singlePrecEps) ^ 2
        ∂Measure.pi exUniformDist) / (6.74e-7 : ℝ) ^ 2 := by
  set p : (Fin 3 → ℝ) → ℝ := fun x ↦ pnEval x (pnDecomp exSpanningSign exPolyExpr.partialEPoly)
  have hint_Y : Integrable (fun x ↦ p x * singlePrecEps) (Measure.pi exUniformDist) :=
    (integrable_pnEval exUniformDist_hasAllMoments _).mul_const _
  rw [cmbFlagVal_sub_const_eq hint_Y (6.74e-7 : ℝ) 2]
  have hmean : ∫ x, p x * singlePrecEps ∂Measure.pi exUniformDist = singlePrecEps := by
    rw [integral_mul_const, exPolyExpr_pnDecomp_integral, one_mul]
  have hvar : ∫ x, (p x * singlePrecEps - singlePrecEps) ^ 2 ∂Measure.pi exUniformDist =
      (5 / 18 : ℝ) * singlePrecEps ^ 2 := by
    rw [show (fun x ↦ (p x * singlePrecEps - singlePrecEps) ^ 2) =
      fun x ↦ (p x - 1) ^ 2 * singlePrecEps ^ 2 from funext fun _ ↦ by ring,
      integral_mul_const, exPolyExpr_pnDecomp_var]
  have hnum : ∫ x, (p x * singlePrecEps) ^ 2 ∂Measure.pi exUniformDist =
      (23 / 18 : ℝ) * singlePrecEps ^ 2 := by
    rw [show (fun x ↦ (p x * singlePrecEps) ^ 2) = fun x ↦ p x ^ 2 * singlePrecEps ^ 2 from
      funext fun _ ↦ by ring, integral_mul_const, exPolyExpr_pnDecomp_sq_integral]
  rw [hmean, hvar, hnum, singlePrecEps_eq_inv]; norm_num

/-! ### 3. Section 4.4 Range-Partition Refinements for Example 1 -/

/-- Two-bin uniform partition of `[-1, 1]` at `0` (`I₀ = [-1, 0]`, `I₁ = (0, 1]`). -/
def exTwoBinRange : Fin 3 → Fin 2 → Set ℝ :=
  fun _ k ↦ if k = 0 then Set.Icc (-1) 0 else Set.Ioc 0 1

theorem exTwoBinRange_def (j : Fin 3) (k : Fin 2) :
    exTwoBinRange j k = if k = 0 then Set.Icc (-1) 0 else Set.Ioc 0 1 := by rfl

theorem exTwoBinRange_measurable (j : Fin 3) (k : Fin 2) :
    MeasurableSet (exTwoBinRange j k) := by
  rw [exTwoBinRange_def]; split_ifs <;> [exact measurableSet_Icc; exact measurableSet_Ioc]

theorem exTwoBinRange_disjoint (j : Fin 3) : Pairwise (Disjoint on exTwoBinRange j) := by
  intro k₁ k₂ hne; fin_cases k₁ <;> fin_cases k₂ <;> first | exact absurd rfl hne |
    (change Disjoint _ _; rw [Set.disjoint_left]; intro t h1 h2; simp only [exTwoBinRange] at h1 h2
     linarith [h1.1, h1.2, h2.1, h2.2])

theorem exTwoBinRange_cover (j : Fin 3) :
    exUniformDist j (⋃ k : Fin 2, exTwoBinRange j k) = 1 := by
  have hU : (⋃ k : Fin 2, exTwoBinRange j k) = Set.Icc (-1 : ℝ) 1 := by
    ext t; simp only [Set.mem_iUnion, Fin.exists_fin_two, exTwoBinRange_def]
    refine ⟨by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩, fun ht ↦ ?_⟩
    rcases le_or_gt t 0 with h | h <;> [exact Or.inl ⟨ht.1, h⟩; exact Or.inr ⟨h, ht.2⟩]
  rw [hU, exUniformDist_def]; exact uniform_Icc_eq_one (by norm_num)

theorem exTwoBinRange_real_weight (j : Fin 3) (k : Fin 2) :
    (exUniformDist j).real (exTwoBinRange j k) = 1 / 2 := by
  rw [exUniformDist_def, exTwoBinRange_def]
  fin_cases k
  · have hI : Set.Icc (-1 : ℝ) 0 ∩ Set.Ioc (-1 : ℝ) 1 = Set.Ioc (-1 : ℝ) 0 := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioc]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2.1, h1.2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1.le, h2⟩, ⟨h1, by linarith⟩⟩⟩
    change (uniformMeasure (-1) 1).real (Set.Icc (-1) 0) = 1 / 2
    rw [measureReal_def, uniformMeasure_apply, hI, Real.volume_Ioc]; norm_num
  · change (uniformMeasure (-1) 1).real (Set.Ioc 0 1) = 1 / 2
    rw [uniform_real_Ioc_sub (by norm_num) (by norm_num) le_rfl]; norm_num

private lemma integral_abs_pow_uniform_half (s : Bool) (k : ℕ) :
    ∫ t : ℝ, |t| ^ k ∂(if s then uniformMeasure 0 1 else uniformMeasure (-1) 0) =
      1 / (k + 1 : ℝ) := by
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have heq : ∫ t : ℝ, |t| ^ k ∂uniformMeasure (-1) 0 =
        ∫ t : ℝ, (-t) ^ k ∂uniformMeasure (-1) 0 :=
      integral_congr_ae (ae_mem_Ioc_uniformMeasure.mono fun t ht ↦ by
        dsimp only; rw [abs_of_nonpos ht.2])
    rw [heq, integral_neg_pow_uniformMeasure (by norm_num : (-1 : ℝ) < 0), neg_neg, neg_zero,
      one_pow, zero_pow (by omega), sub_zero, sub_neg_eq_add, zero_add, mul_one]
  · simp only [↓reduceIte]
    have heq : ∫ t : ℝ, |t| ^ k ∂uniformMeasure 0 1 = ∫ t : ℝ, t ^ k ∂uniformMeasure 0 1 :=
      integral_congr_ae (ae_mem_Ioc_uniformMeasure.mono fun t ht ↦ by
        dsimp only; rw [abs_of_nonneg ht.1.le])
    rw [heq, integral_pow_uniformMeasure (by norm_num : (0 : ℝ) < 1), one_pow, zero_pow (by omega)]
    ring

private lemma exPoly_localFlag_prod {D' : Fin 3 → Measure ℝ}
    (hD'_prob : ∀ j, IsProbabilityMeasure (D' j)) (hD'_mom : ∀ j, HasAllMoments (D' j)) :
    let m1 : Fin 3 → ℝ := fun j ↦ ∫ t, |t| ∂D' j
    let m2 : Fin 3 → ℝ := fun j ↦ ∫ t, |t| ^ 2 ∂D' j
    let K : (Fin 3 → ℝ) → ℝ := fun x ↦
      pnEval x (pnDecomp exSpanningSign exPolyExpr.partialEPoly) * singlePrecEps - 6.74e-7
    (∫ x, K x ∂Measure.pi D' = (2 * m1 0 * m1 1 + m1 2) * singlePrecEps - 6.74e-7) ∧
    (∫ x, (K x - ∫ y, K y ∂Measure.pi D') ^ 2 ∂Measure.pi D' =
      ((4 * m2 0 * m2 1 + 4 * m1 0 * m1 1 * m1 2 + m2 2) -
        (2 * m1 0 * m1 1 + m1 2) ^ 2) * singlePrecEps ^ 2) := by
  intro m1 m2 K
  set p : (Fin 3 → ℝ) → ℝ := fun x ↦ pnEval x (pnDecomp exSpanningSign exPolyExpr.partialEPoly)
  have hm := exPoly_moments_prod hD'_prob hD'_mom
  have hp1 : Integrable p (Measure.pi D') := integrable_pnEval hD'_mom _
  have hp2 : Integrable (fun x ↦ p x ^ 2) (Measure.pi D') := integrable_pnEval_pow hD'_mom _ 2
  have _ : IsProbabilityMeasure (Measure.pi D') := inferInstance
  have hmean : ∫ x, K x ∂Measure.pi D' = (2 * m1 0 * m1 1 + m1 2) * singlePrecEps - 6.74e-7 := by
    change ∫ x, (p x * singlePrecEps - 6.74e-7) ∂Measure.pi D' = _
    rw [integral_sub (hp1.mul_const _) (integrable_const _), integral_mul_const, hm.1,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
  refine ⟨hmean, ?_⟩
  rw [hmean]
  let C : ℝ := 2 * m1 0 * m1 1 + m1 2
  rw [show (fun x ↦ (K x - (C * singlePrecEps - 6.74e-7)) ^ 2) =
      fun x ↦ (p x - C) ^ 2 * singlePrecEps ^ 2 from funext fun _ ↦ by dsimp [K, p, C]; ring,
    integral_mul_const, integral_sub_const_sq hp1 hp2 C, hm.2, hm.1]
  dsimp only [m1, m2, C]; ring

private lemma exPoly_twoBin_localFlag_eq (idx : Fin 3 → Fin 2) :
    localFlag (ProbabilityTheory.cond (Measure.pi exUniformDist) (subRegion exTwoBinRange idx))
      (fun x ↦ pnEval x (pnDecomp exSpanningSign exPolyExpr.partialEPoly) * singlePrecEps -
        6.74e-7) 2 =
      ((5 / 18 : ℝ) * singlePrecEps ^ 2) / (singlePrecEps - 6.74e-7) ^ 2 := by
  set K : (Fin 3 → ℝ) → ℝ := fun x ↦
    pnEval x (pnDecomp exSpanningSign exPolyExpr.partialEPoly) * singlePrecEps - 6.74e-7
  let D' : Fin 3 → Measure ℝ := fun j ↦
    if idx j = 0 then uniformMeasure (-1) 0 else uniformMeasure 0 1
  have hQ : ProbabilityTheory.cond (Measure.pi exUniformDist) (subRegion exTwoBinRange idx) =
      Measure.pi D' := by
    rw [cond_pi_subRegion]
    refine congrArg Measure.pi (funext fun j ↦ ?_)
    rw [exUniformDist_def, exTwoBinRange_def]; dsimp only [D']
    split_ifs with hj
    · exact cond_uniform_subset_Icc (by norm_num) (by norm_num) le_rfl (by norm_num)
    · exact cond_uniform_subset_Ioc (by norm_num) (by norm_num) (by norm_num) le_rfl
  have hD'_prob : ∀ j, IsProbabilityMeasure (D' j) := fun j ↦ by
    dsimp [D']; split_ifs <;> exact isProbabilityMeasure_uniformMeasure (by norm_num)
  have hD'_mom : ∀ j, HasAllMoments (D' j) := fun j ↦ by
    dsimp [D']; split_ifs <;> exact hasAllMoments_uniformMeasure (by norm_num)
  have hD'_val : ∀ (j : Fin 3) (k : ℕ), ∫ t : ℝ, |t| ^ k ∂D' j = 1 / (k + 1 : ℝ) := fun j k ↦ by
    dsimp [D']; split_ifs
    · exact integral_abs_pow_uniform_half false k
    · exact integral_abs_pow_uniform_half true k
  obtain ⟨hmK, hvK⟩ := exPoly_localFlag_prod hD'_prob hD'_mom
  have hm1 : ∀ j, ∫ t, |t| ∂D' j = 1 / 2 := fun j ↦ by
    simpa using (hD'_val j 1).trans (by norm_num)
  have hm2 : ∀ j, ∫ t, |t| ^ 2 ∂D' j = 1 / 3 := fun j ↦ by
    simpa using (hD'_val j 2).trans (by norm_num)
  rw [hQ]; simp only [hm1, hm2] at hmK hvK
  have hmean_eq : ∫ x, K x ∂Measure.pi D' = singlePrecEps - 6.74e-7 := by rw [hmK]; ring
  have hvar_eq : ∫ x, (K x - ∫ y, K y ∂Measure.pi D') ^ 2 ∂Measure.pi D' =
      (5 / 18 : ℝ) * singlePrecEps ^ 2 := by rw [hvK]; ring
  have hμ_neg : ∫ x, K x ∂Measure.pi D' < 0 := by
    rw [hmean_eq, singlePrecEps_eq_inv]; norm_num
  rw [localFlag_def]; dsimp only
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hμ_neg h), hvar_eq, hmean_eq]
  refine min_eq_right ?_; rw [singlePrecEps_eq_inv]; norm_num

theorem exPoly_twoBin_partition_bound
    (relErr : (Fin 3 → ℝ) → Fin exPolyExpr.opCount → ℝ)
    (hrel : ∀ᵐ x ∂Measure.pi exUniformDist, ∀ i, |relErr x i| ≤ singlePrecEps) :
    (Measure.pi exUniformDist).real
        {x | (6.74e-7 : ℝ) ≤ exPolyExpr.firstOrderTerm x (relErr x)} ≤
      partitionFlag exUniformDist exTwoBinRange
        (fun x ↦ pnEval x (pnDecomp exSpanningSign exPolyExpr.partialEPoly) * singlePrecEps -
          6.74e-7) 2 ∧
      partitionFlag exUniformDist exTwoBinRange
        (fun x ↦ pnEval x (pnDecomp exSpanningSign exPolyExpr.partialEPoly) * singlePrecEps -
          6.74e-7) 2 < 1 / 100 := by
  set p : (Fin 3 → ℝ) → ℝ := fun x ↦ pnEval x (pnDecomp exSpanningSign exPolyExpr.partialEPoly)
  set K : (Fin 3 → ℝ) → ℝ := fun x ↦ p x * singlePrecEps - 6.74e-7
  have hle : {x | (6.74e-7 : ℝ) ≤ exPolyExpr.firstOrderTerm x (relErr x)}
      ≤ᵐ[Measure.pi exUniformDist] {x | 0 ≤ K x} := by
    filter_upwards [hrel] with x hx hge
    change 0 ≤ p x * singlePrecEps - 6.74e-7
    linarith [exPolyExpr_firstOrderTerm_le_pnDecomp x hx]
  have hK_int : Integrable (fun x ↦ |K x| ^ 2) (Measure.pi exUniformDist) := by
    rw [show (fun x ↦ |K x| ^ 2) = fun x ↦ pnEval x (pnDecomp exSpanningSign
        exPolyExpr.partialEPoly * MvPolynomial.C singlePrecEps - MvPolynomial.C 6.74e-7) ^ 2
      from funext fun x ↦ by simp [K, p, sq_abs]]
    exact integrable_pnEval_pow exUniformDist_hasAllMoments _ 2
  have hpart := partitionFlag_prob_le exUniformDist exTwoBinRange exTwoBinRange_measurable
    exTwoBinRange_disjoint exTwoBinRange_cover K
    (((measurable_pnEval _).mul_const _).sub measurable_const) (by decide : Even 2) hK_int
  have hpart_val : partitionFlag exUniformDist exTwoBinRange K 2 =
      ((5 / 18 : ℝ) * singlePrecEps ^ 2) / (singlePrecEps - 6.74e-7) ^ 2 := by
    rw [partitionFlag_def]; dsimp only [K, p]
    simp_rw [exTwoBinRange_real_weight, exPoly_twoBin_localFlag_eq]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.sum_const,
      Fintype.card_fun, nsmul_eq_mul]
    ring
  refine ⟨(ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hle)).trans hpart, ?_⟩
  rw [hpart_val, singlePrecEps_eq_inv]; norm_num

/-- Witness for Section 4.4 (`tex/algorithm.tex:433`): omitting the sub-region weights `W_i = 0.125`
in the 8-box 2-bin partition on Example 1 yields an unweighted sum strictly exceeding `1 / 100`
(and strictly exceeding the weighted `partitionFlag` from Algorithm 5 / Theorem 8). -/
theorem exPoly_twoBin_unweighted_sum_gt :
    let K : (Fin 3 → ℝ) → ℝ := fun x ↦
      pnEval x (pnDecomp exSpanningSign exPolyExpr.partialEPoly) * singlePrecEps - 6.74e-7
    (1 / 100 : ℝ) < ∑ idx : Fin 3 → Fin 2,
      localFlag (ProbabilityTheory.cond (Measure.pi exUniformDist)
        (subRegion exTwoBinRange idx)) K 2 ∧
      partitionFlag exUniformDist exTwoBinRange K 2 <
        ∑ idx : Fin 3 → Fin 2,
          localFlag (ProbabilityTheory.cond (Measure.pi exUniformDist)
            (subRegion exTwoBinRange idx)) K 2 := by
  dsimp only
  set K : (Fin 3 → ℝ) → ℝ := fun x ↦
    pnEval x (pnDecomp exSpanningSign exPolyExpr.partialEPoly) * singlePrecEps - 6.74e-7
  have hsum : ∑ idx : Fin 3 → Fin 2,
      localFlag (ProbabilityTheory.cond (Measure.pi exUniformDist)
        (subRegion exTwoBinRange idx)) K 2 =
      8 * (((5 / 18 : ℝ) * singlePrecEps ^ 2) / (singlePrecEps - 6.74e-7) ^ 2) := by
    dsimp only [K]; simp_rw [exPoly_twoBin_localFlag_eq]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul]; norm_num
  have hpart : partitionFlag exUniformDist exTwoBinRange K 2 =
      ((5 / 18 : ℝ) * singlePrecEps ^ 2) / (singlePrecEps - 6.74e-7) ^ 2 := by
    rw [partitionFlag_def]; dsimp only [K]
    simp_rw [exTwoBinRange_real_weight, exPoly_twoBin_localFlag_eq]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.sum_const,
      Fintype.card_fun, nsmul_eq_mul]
    ring
  rw [hsum, hpart, singlePrecEps_eq_inv]; constructor <;> norm_num

/-- Four-bin uniform partition of `[-1, 1]` at `-1/2, 0, 1/2`. -/
def exFourBinRange : Fin 3 → Fin 4 → Set ℝ := fun _ k ↦ match k with
  | 0 => Set.Icc (-1) (-1 / 2)
  | 1 => Set.Ioc (-1 / 2) 0
  | 2 => Set.Ioc 0 (1 / 2)
  | 3 => Set.Ioc (1 / 2) 1

theorem exFourBinRange_measurable (j : Fin 3) (k : Fin 4) :
    MeasurableSet (exFourBinRange j k) := by
  fin_cases k <;> simp only [exFourBinRange] <;>
    first | exact measurableSet_Icc | exact measurableSet_Ioc

theorem exFourBinRange_disjoint (j : Fin 3) : Pairwise (Disjoint on exFourBinRange j) := by
  intro k₁ k₂ hne; fin_cases k₁ <;> fin_cases k₂ <;> first | exact absurd rfl hne |
    (change Disjoint _ _; rw [Set.disjoint_left]; intro t h1 h2; simp only [exFourBinRange,
      Set.mem_Icc, Set.mem_Ioc] at h1 h2; linarith)

theorem exFourBinRange_cover (j : Fin 3) :
    exUniformDist j (⋃ k : Fin 4, exFourBinRange j k) = 1 := by
  have hU : (⋃ k : Fin 4, exFourBinRange j k) = Set.Icc (-1 : ℝ) 1 := by
    ext t; simp only [Set.mem_iUnion, Fin.exists_iff]; constructor
    · rintro ⟨i, hi, ht⟩
      interval_cases i <;> simp only [exFourBinRange, Set.mem_Icc, Set.mem_Ioc] at ht <;>
        exact ⟨by linarith, by linarith⟩
    · intro ⟨h1, h2⟩
      rcases le_or_gt t (-1 / 2) with ha | ha
      · exact ⟨0, by omega, by simp [exFourBinRange, h1, ha]⟩
      · rcases le_or_gt t 0 with hb | hb
        · exact ⟨1, by omega, by simp [exFourBinRange, ha, hb]⟩
        · rcases le_or_gt t (1 / 2) with hc | hc
          · exact ⟨2, by omega, by simp [exFourBinRange, hb]; linarith⟩
          · exact ⟨3, by omega, by simp [exFourBinRange, h2]; linarith⟩
  rw [hU, exUniformDist_def]; exact uniform_Icc_eq_one (by norm_num)

theorem exFourBinRange_real_weight (j : Fin 3) (k : Fin 4) :
    (exUniformDist j).real (exFourBinRange j k) = 1 / 4 := by
  rw [exUniformDist_def]
  fin_cases k <;> simp only [exFourBinRange]
  · have hI : Set.Icc (-1 : ℝ) (-1 / 2) ∩ Set.Ioc (-1 : ℝ) 1 = Set.Ioc (-1 : ℝ) (-1 / 2) := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioc]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2.1, h1.2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1.le, h2⟩, ⟨h1, by linarith⟩⟩⟩
    rw [measureReal_def, uniformMeasure_apply, hI, Real.volume_Ioc]; norm_num
  · rw [uniform_real_Ioc_sub (by norm_num) (by norm_num) (by norm_num)]; norm_num
  · rw [uniform_real_Ioc_sub (by norm_num) (by norm_num) (by norm_num)]; norm_num
  · rw [uniform_real_Ioc_sub (by norm_num) (by norm_num) le_rfl]; norm_num

private lemma fourBin_cond_abs_moments (k : Fin 4) :
    let μ := ProbabilityTheory.cond (uniformMeasure (-1) 1) (exFourBinRange 0 k)
    (∫ t : ℝ, |t| ∂μ = if k = 1 ∨ k = 2 then 1 / 4 else 3 / 4) ∧
    (∫ t : ℝ, |t| ^ 2 ∂μ = if k = 1 ∨ k = 2 then 1 / 12 else 7 / 12) := by
  have hi_abs : ∀ a b : ℝ, a < b → (0 ≤ a ∨ b ≤ 0) →
      (∫ t : ℝ, |t| ∂uniformMeasure a b = if 0 ≤ a then (b + a) / 2 else (-a - b) / 2) ∧
      (∫ t : ℝ, |t| ^ 2 ∂uniformMeasure a b = (b ^ 2 + a * b + a ^ 2) / 3) := by
    intro a b hab hsign
    have hsq : ∫ t : ℝ, |t| ^ 2 ∂uniformMeasure a b = ∫ t : ℝ, t ^ 2 ∂uniformMeasure a b :=
      integral_congr_ae (ae_of_all _ fun t ↦ sq_abs t)
    have hsq_val : ∫ t : ℝ, t ^ 2 ∂uniformMeasure a b = (b ^ 2 + a * b + a ^ 2) / 3 := by
      rw [integral_pow_uniformMeasure hab 2]; have : b - a ≠ 0 := (sub_pos.mpr hab).ne'
      field_simp; ring
    refine ⟨?_, hsq.trans hsq_val⟩
    rcases hsign with ha | hb
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ha h,
        integral_congr_ae (ae_mem_Ioc_uniformMeasure.mono fun _ ht ↦
          abs_of_nonneg (ha.trans ht.1.le))]
      simpa using (integral_pow_uniformMeasure hab 1).trans (by
        have : b - a ≠ 0 := (sub_pos.mpr hab).ne'; field_simp; ring)
    · have hna : ¬ 0 ≤ a := by linarith
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hna,
        integral_congr_ae (ae_mem_Ioc_uniformMeasure.mono fun _ ht ↦
          abs_of_nonpos (ht.2.trans hb))]
      simpa using (integral_neg_pow_uniformMeasure hab 1).trans (by
        have : b - a ≠ 0 := (sub_pos.mpr hab).ne'; field_simp; ring)
  fin_cases k <;> simp only [exFourBinRange]
  · rw [cond_uniform_subset_Icc (by norm_num) (by norm_num) le_rfl (by norm_num)]
    obtain ⟨h1, h2⟩ := hi_abs (-1) (-1 / 2) (by norm_num) (Or.inr (by norm_num))
    rw [h1, h2]; norm_num
  · rw [cond_uniform_subset_Ioc (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    obtain ⟨h1, h2⟩ := hi_abs (-1 / 2) 0 (by norm_num) (Or.inr le_rfl)
    rw [h1, h2]; norm_num
  · rw [cond_uniform_subset_Ioc (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    obtain ⟨h1, h2⟩ := hi_abs 0 (1 / 2) (by norm_num) (Or.inl le_rfl)
    rw [h1, h2]; norm_num
  · rw [cond_uniform_subset_Ioc (by norm_num) (by norm_num) (by norm_num) le_rfl]
    obtain ⟨h1, h2⟩ := hi_abs (1 / 2) 1 (by norm_num) (Or.inl (by norm_num))
    rw [h1, h2]; norm_num

theorem exPoly_fourBin_partition_lt_cmb
    (relErr : (Fin 3 → ℝ) → Fin exPolyExpr.opCount → ℝ)
    (hrel : ∀ᵐ x ∂Measure.pi exUniformDist, ∀ i, |relErr x i| ≤ singlePrecEps) :
    (Measure.pi exUniformDist).real
        {x | (6.74e-7 : ℝ) ≤ exPolyExpr.firstOrderTerm x (relErr x)} ≤
      partitionFlag exUniformDist exFourBinRange
        (fun x ↦ pnEval x (pnDecomp exSpanningSign exPolyExpr.partialEPoly) * singlePrecEps -
          6.74e-7) 2 ∧
      partitionFlag exUniformDist exFourBinRange
        (fun x ↦ pnEval x (pnDecomp exSpanningSign exPolyExpr.partialEPoly) * singlePrecEps -
          6.74e-7) 2 <
        cmbFlagVal (Measure.pi exUniformDist)
          (fun x ↦ pnEval x (pnDecomp exSpanningSign exPolyExpr.partialEPoly) * singlePrecEps -
            6.74e-7) 2 := by
  set p : (Fin 3 → ℝ) → ℝ := fun x ↦ pnEval x (pnDecomp exSpanningSign exPolyExpr.partialEPoly)
  set K : (Fin 3 → ℝ) → ℝ := fun x ↦ p x * singlePrecEps - 6.74e-7
  have hle : {x | (6.74e-7 : ℝ) ≤ exPolyExpr.firstOrderTerm x (relErr x)}
      ≤ᵐ[Measure.pi exUniformDist] {x | 0 ≤ K x} := by
    filter_upwards [hrel] with x hx hge
    change 0 ≤ p x * singlePrecEps - 6.74e-7
    linarith [exPolyExpr_firstOrderTerm_le_pnDecomp x hx]
  have hK_int : Integrable (fun x ↦ |K x| ^ 2) (Measure.pi exUniformDist) := by
    rw [show (fun x ↦ |K x| ^ 2) = fun x ↦ pnEval x (pnDecomp exSpanningSign
        exPolyExpr.partialEPoly * MvPolynomial.C singlePrecEps - MvPolynomial.C 6.74e-7) ^ 2
      from funext fun x ↦ by simp [K, p, sq_abs]]
    exact integrable_pnEval_pow exUniformDist_hasAllMoments _ 2
  have hpart := partitionFlag_prob_le exUniformDist exFourBinRange exFourBinRange_measurable
    exFourBinRange_disjoint exFourBinRange_cover K
    (((measurable_pnEval _).mul_const _).sub measurable_const) (by decide : Even 2) hK_int
  have hcmb_val : cmbFlagVal (Measure.pi exUniformDist) K 2 =
      ((5 / 18 : ℝ) * singlePrecEps ^ 2) / (singlePrecEps - 6.74e-7) ^ 2 := by
    have hi : Integrable (fun x ↦ p x * singlePrecEps) (Measure.pi exUniformDist) :=
      (integrable_pnEval exUniformDist_hasAllMoments _).mul_const _
    rw [cmbFlagVal_sub_const_eq hi (6.74e-7 : ℝ) 2]
    have hm : ∫ x, p x * singlePrecEps ∂Measure.pi exUniformDist = singlePrecEps := by
      rw [integral_mul_const, exPolyExpr_pnDecomp_integral, one_mul]
    have hv : ∫ x, (p x * singlePrecEps - singlePrecEps) ^ 2 ∂Measure.pi exUniformDist =
        (5 / 18 : ℝ) * singlePrecEps ^ 2 := by
      rw [show (fun x ↦ (p x * singlePrecEps - singlePrecEps) ^ 2) =
        fun x ↦ (p x - 1) ^ 2 * singlePrecEps ^ 2 from funext fun _ ↦ by ring,
        integral_mul_const, exPolyExpr_pnDecomp_var]
    rw [hm, hv]
  have hloc_le : ∀ idx : Fin 3 → Fin 4,
      localFlag (ProbabilityTheory.cond (Measure.pi exUniformDist) (subRegion exFourBinRange idx))
        K 2 ≤ 0.0014 := by
    intro idx
    let D' : Fin 3 → Measure ℝ := fun j ↦
      ProbabilityTheory.cond (uniformMeasure (-1) 1) (exFourBinRange 0 (idx j))
    have hQ : ProbabilityTheory.cond (Measure.pi exUniformDist) (subRegion exFourBinRange idx) =
        Measure.pi D' := by
      rw [cond_pi_subRegion]
      refine congrArg Measure.pi (funext fun j ↦ ?_)
      simp only [D', exUniformDist_def, exFourBinRange]
    have hD'_prob : ∀ j, IsProbabilityMeasure (D' j) := fun j ↦
      ProbabilityTheory.cond_isProbabilityMeasure fun hz ↦ by
        have hr : (exUniformDist 0).real (exFourBinRange 0 (idx j)) = 0 := by
          simp [exUniformDist_def, measureReal_def, hz]
        linarith [exFourBinRange_real_weight 0 (idx j)]
    have hD'_mom : ∀ j, HasAllMoments (D' j) := fun j ↦
      (hasAllMoments_uniformMeasure (by norm_num : (-1 : ℝ) < 1)).cond _
    obtain ⟨hmK, hvK⟩ := exPoly_localFlag_prod hD'_prob hD'_mom
    rw [hQ]
    obtain ⟨hm10, hm20⟩ := fourBin_cond_abs_moments (idx 0)
    obtain ⟨hm11, hm21⟩ := fourBin_cond_abs_moments (idx 1)
    obtain ⟨hm12, hm22⟩ := fourBin_cond_abs_moments (idx 2)
    have hcases : ∫ x, K x ∂Measure.pi D' < 0 ∧
        (∫ x, (K x - ((2 * (∫ t, |t| ∂D' 0) * (∫ t, |t| ∂D' 1) + ∫ t, |t| ∂D' 2) *
          singlePrecEps - 6.74e-7)) ^ 2 ∂Measure.pi D') /
          (∫ x, K x ∂Measure.pi D') ^ 2 ≤ 0.0014 := by
      dsimp only [D'] at hmK hvK ⊢
      rw [← hmK, hvK, hmK, hm10, hm20, hm11, hm21, hm12, hm22, singlePrecEps_eq_inv]
      by_cases c0 : idx 0 = 1 ∨ idx 0 = 2 <;> by_cases c1 : idx 1 = 1 ∨ idx 1 = 2 <;>
        by_cases c2 : idx 2 = 1 ∨ idx 2 = 2 <;> simp only [c0, c1, c2, ↓reduceIte] <;>
        constructor <;> norm_num
    rw [localFlag_def]; dsimp only
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcases.1 h), hmK]
    exact (min_le_right _ _).trans (by rw [hmK] at hcases; exact hcases.2)
  have hpart_le : partitionFlag exUniformDist exFourBinRange K 2 ≤ 0.0014 := by
    rw [partitionFlag_def]
    calc ∑ idx : Fin 3 → Fin 4,
          (∏ j : Fin 3, (exUniformDist j).real (exFourBinRange j (idx j))) *
            localFlag (ProbabilityTheory.cond (Measure.pi exUniformDist)
              (subRegion exFourBinRange idx)) K 2
        ≤ ∑ idx : Fin 3 → Fin 4,
            (∏ j : Fin 3, (exUniformDist j).real (exFourBinRange j (idx j))) * (0.0014 : ℝ) :=
          Finset.sum_le_sum fun idx _ ↦ mul_le_mul_of_nonneg_left (hloc_le idx)
            (Finset.prod_nonneg fun _ _ ↦ measureReal_nonneg)
      _ = 0.0014 := by simp_rw [exFourBinRange_real_weight]; norm_num
  have hcmb_gt : (0.0014 : ℝ) < cmbFlagVal (Measure.pi exUniformDist) K 2 := by
    rw [hcmb_val, singlePrecEps_eq_inv]; norm_num
  exact ⟨(ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hle)).trans hpart,
    hpart_le.trans_lt hcmb_gt⟩

end Papers.arxiv_2605_04232

end

end

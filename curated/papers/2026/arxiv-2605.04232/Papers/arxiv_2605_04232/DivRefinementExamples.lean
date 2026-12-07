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

public import Papers.arxiv_2605_04232.DivExamples
public import Papers.arxiv_2605_04232.ExamplesSetup
public import Papers.arxiv_2605_04232.FractionalClearance
public import Papers.arxiv_2605_04232.TaylorExpansion

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Worked Example 2: Algorithm 4, Partition Refinement, and Total Round-Off Bounds

This module completes the formalization of Example 2 (`g(x) = (x₀ * x₁) / (x₂ + 5)`) from
Yichen Tao, Hongfei Fu, Jiawei Chen, and Jean-Baptiste Jeannin,
"Probabilistic Floating-Point Round-Off Analysis via Concentration Inequalities"
(`arXiv:2605.04232v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_04232.exDivExpr_fracCleared_pnDecomp_eval`, `exDiv_alg4_mean`, and
  `exDiv_alg4_order_four_le_point01`:
  explicit denominator-cleared PN polynomial `3 |x₀| |x₁| (|x₂| + 5)`, exact mean, exact
  fourth central moment, and certified `99%` (`≤ 0.01`) threshold `u = 1.2e-7` for Algorithm 4.
* `Papers.arxiv_2605_04232.exDivX2Partition`, `exDivX2Partition_measurable`,
  `exDivX2Partition_disjoint`, `exDivX2Partition_cover`, and
  `exDiv_sec32_partition_order_two_le_point01`:
  2-bin partition along `x₂` certifying `≤ 0.01` exceedance at order `n = 2` (`u = 1.2e-7`).
* `Papers.arxiv_2605_04232.exDiv_total_roundoff_bound`:
  end-to-end `99%` total floating-point round-off error certificates combining first-order
  bounds with `|R₂| ≤ 1.47e-14` for both Section 3.2 (`u = 7.68e-8 + 1.47e-14`) and
  Algorithm 4 (`u = 1.2e-7 + 1.47e-14`).

## Source correspondence (`arXiv:2605.04232v1`)

* Section 3.2, Section 4.3 (Algorithm 4 `\label{alg:div}`), and Section 4.4.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability Set
open scoped BigOperators Function

namespace Papers.arxiv_2605_04232

/-! ### 1. Algorithm 4 Cleared-Denominator Analysis (Section 4.3) -/

theorem exDivExpr_fracCleared_pnDecomp_eval (x : Fin 3 → ℝ) :
    pnEval x (pnDecomp exSpanningSign (fracClearedPoly exDivNum exDivDen)) =
      3 * |x 0| * |x 1| * (|x 2| + 5) := by
  have hp0 : exDivNum.partialEPoly 0 = MvPolynomial.X 0 * MvPolynomial.X 1 := by
    refine MvPolynomial.funext fun y ↦ ?_
    rw [ArithExpr.eval_partialEPoly exDivNum_isDivFree]
    simpa [exDivNum_def] using ArithExpr.partialE_mul_last (.var (0 : Fin 3)) (.var 1) y
  have hq0 : exDivDen.partialEPoly 0 = MvPolynomial.X 2 + MvPolynomial.C 5 := by
    refine MvPolynomial.funext fun y ↦ ?_
    rw [ArithExpr.eval_partialEPoly exDivDen_isDivFree]
    simpa [exDivDen_def] using ArithExpr.partialE_add_last (.var (2 : Fin 3)) (.const 5) y
  have hn : exDivNum.toMvPoly = MvPolynomial.X 0 * MvPolynomial.X 1 := by simp [exDivNum_def]
  have hd : exDivDen.toMvPoly = MvPolynomial.X 2 + MvPolynomial.C 5 := by simp [exDivDen_def]
  let qpos : MvPolynomial (Fin 3) ℝ :=
    MvPolynomial.C 5 * MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.C 0 * MvPolynomial.X 2 +
      MvPolynomial.C 1 * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2
  have hf0 : fracClearedPoly exDivNum exDivDen 0 = qpos := by
    have h := fracClearedPoly_left exDivNum exDivDen (0 : Fin exDivNum.opCount)
    change fracClearedPoly exDivNum exDivDen 0 = _ at h; rw [h, hp0, hd]; dsimp [qpos]; simp; ring
  have hf1 : fracClearedPoly exDivNum exDivDen 1 = -qpos := by
    have h := fracClearedPoly_right exDivNum exDivDen (0 : Fin exDivDen.opCount)
    change fracClearedPoly exDivNum exDivDen 1 = _ at h; rw [h, hn, hq0]; dsimp [qpos]; simp; ring
  have hf2 : fracClearedPoly exDivNum exDivDen 2 = qpos := by
    have h := fracClearedPoly_last exDivNum exDivDen
    change fracClearedPoly exDivNum exDivDen 2 = _ at h; rw [h, hn, hd]; dsimp [qpos]; simp; ring
  have hneg_abs : ∀ q : MvPolynomial (Fin 3) ℝ,
      pnEval x (absBoundPoly exSpanningSign (-q)) = pnEval x (absBoundPoly exSpanningSign q) := by
    intro q
    have htr : pnTransformPoly exSpanningSign (-q) = -pnTransformPoly exSpanningSign q := by
      simp [pnTransformPoly_def, Finset.sum_neg_distrib]
    have hc : ∀ s, (-pnTransformPoly exSpanningSign q).coeff s =
        -(pnTransformPoly exSpanningSign q).coeff s := fun s ↦ by
      rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply]
    simp only [absBoundPoly_def, posTermsPoly_def, negTermsPoly_def, htr, MvPolynomial.support_neg,
      pnEval_add, pnEval_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hnz : (pnTransformPoly exSpanningSign q).coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
    rw [hc s]
    by_cases hpos : 0 < (pnTransformPoly exSpanningSign q).coeff s
    · have hn : ¬ 0 < -(pnTransformPoly exSpanningSign q).coeff s := by linarith
      simp [hpos, hn, pnEval_monomial]
    · have hlt : (pnTransformPoly exSpanningSign q).coeff s < 0 :=
        lt_of_le_of_ne (not_lt.mp hpos) hnz
      have hpos' : 0 < -(pnTransformPoly exSpanningSign q).coeff s := by linarith
      simp [hpos, hpos', pnEval_monomial]
  rw [pnDecomp_def, pnEval_sum]
  change ∑ i : Fin 3,
    pnEval x (absBoundPoly exSpanningSign (fracClearedPoly exDivNum exDivDen i)) = _
  rw [Fin.sum_univ_three, hf0, hf1, hf2, hneg_abs]
  dsimp only [qpos]; rw [absBoundPoly_spanning_X0_X1_terms]; norm_num; ring

theorem exDiv_alg4_mean (u : ℝ) :
    ∫ x, (pnEval x (pnDecomp exSpanningSign (fracClearedPoly exDivNum exDivDen)) * singlePrecEps -
        (exDivDen.eval x) ^ 2 * u) ∂Measure.pi exUniformDist =
      (33 / 8 : ℝ) * singlePrecEps - (76 / 3 : ℝ) * u := by
  let f1 : (Fin 3 → ℝ) → ℝ := fun x ↦
    ∑ i : Fin 2, ![3 * singlePrecEps, 15 * singlePrecEps] i * |x 0| ^ ![1, 1] i *
      |x 1| ^ ![1, 1] i * |x 2| ^ ![1, 0] i
  let f2 : (Fin 3 → ℝ) → ℝ := fun x ↦
    ∑ i : Fin 3, ![u, 10 * u, 25 * u] i * |x 0| ^ ![0, 0, 0] i *
      |x 1| ^ ![0, 0, 0] i * (x 2) ^ ![2, 1, 0] i
  have hf : (fun x : Fin 3 → ℝ ↦
      pnEval x (pnDecomp exSpanningSign (fracClearedPoly exDivNum exDivDen)) * singlePrecEps -
        (exDivDen.eval x) ^ 2 * u) = fun x ↦ f1 x - f2 x := by
    ext x; rw [exDivExpr_fracCleared_pnDecomp_eval]
    simp only [f1, f2, exDivDen_def, ArithExpr.eval_add, ArithExpr.eval_var,
      ArithExpr.eval_const, Fin.sum_univ_two, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, pow_zero, pow_one]
    ring
  have hi1 : Integrable f1 (Measure.pi exUniformDist) := by
    refine integrable_finsetSum _ fun i _ ↦ ?_
    simpa only [mul_assoc] using integrable_pi_three exUniformDist_hasAllMoments
      (fun t ↦ ![3 * singlePrecEps, 15 * singlePrecEps] i * |t| ^ ![1, 1] i)
      (fun t ↦ |t| ^ ![1, 1] i) (fun t ↦ |t| ^ ![1, 0] i)
      ((integrable_abs_pow_hasAllMoments (exUniformDist_hasAllMoments 0) _).const_mul _)
      (integrable_abs_pow_hasAllMoments (exUniformDist_hasAllMoments 1) _)
      (integrable_abs_pow_hasAllMoments (exUniformDist_hasAllMoments 2) _)
  have hi2 : Integrable f2 (Measure.pi exUniformDist) := by
    refine integrable_finsetSum _ fun i _ ↦ ?_
    simpa only [mul_assoc] using integrable_pi_three exUniformDist_hasAllMoments
      (fun t ↦ ![u, 10 * u, 25 * u] i * |t| ^ ![0, 0, 0] i)
      (fun t ↦ |t| ^ ![0, 0, 0] i) (fun t ↦ t ^ ![2, 1, 0] i)
      ((integrable_abs_pow_hasAllMoments (exUniformDist_hasAllMoments 0) _).const_mul _)
      (integrable_abs_pow_hasAllMoments (exUniformDist_hasAllMoments 1) _)
      ((exUniformDist_hasAllMoments 2).integrable_pow _)
  rw [hf, integral_sub hi1 hi2]
  dsimp only [f1, f2]
  rw [integral_pi_fin_sum_all_abs exUniformDist_hasAllMoments,
    integral_pi_fin_sum_abs_x2 exUniformDist_hasAllMoments, Fin.sum_univ_two, Fin.sum_univ_three]
  simp only [exUniformDist_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    pow_zero, pow_one, integral_uniform_negOne_one_one, integral_uniform_negOne_one_abs,
    integral_uniform_negOne_one_id, integral_uniform_negOne_one_sq]
  norm_num; ring

theorem exDiv_alg4_order_four_le_point01
    (relErr : (Fin 3 → ℝ) → Fin exDivExpr.opCount → ℝ)
    (hrel : ∀ᵐ x ∂Measure.pi exUniformDist, ∀ i, |relErr x i| ≤ singlePrecEps) :
    divFlagVal (Measure.pi exUniformDist)
        (fun x ↦ pnEval x (pnDecomp exSpanningSign (fracClearedPoly exDivNum exDivDen)))
        exDivDen.eval singlePrecEps (1.2e-7 : ℝ) 4 ≤ 1 / 100 ∧
      (Measure.pi exUniformDist).real
        {x | (1.2e-7 : ℝ) ≤ exDivExpr.firstOrderTerm x (relErr x)} ≤ 1 / 100 := by
  set u : ℝ := 1.2e-7; set e : ℝ := singlePrecEps
  set μ : ℝ := (33 / 8 : ℝ) * e - (76 / 3 : ℝ) * u
  let A : ℝ → ℝ := fun t ↦ 3 * (|t| + 5) * e
  let B : ℝ → ℝ := fun t ↦ (t + 5) ^ 2 * u + μ
  let P : ℝ → ℝ := fun t ↦ ((A t ^ 4 / 25 - (A t ^ 3 * B t) / 4 + 2 * (A t ^ 2 * B t ^ 2) / 3 -
    (A t * B t ^ 3) + B t ^ 4) +
    (A t ^ 4 / 25 - (A t ^ 3 * B (-t)) / 4 + 2 * (A t ^ 2 * B (-t) ^ 2) / 3 -
    (A t * B (-t) ^ 3) + B (-t) ^ 4)) / 2
  have hA : Continuous A := ((continuous_abs.add continuous_const).const_mul 3).mul continuous_const
  have hB : Continuous B :=
    (((continuous_id.add continuous_const).pow 2).mul continuous_const).add continuous_const
  have hP_cont : Continuous P := by dsimp only [P, A, B]; fun_prop
  have hP_even : ∀ t, P (-t) = P t := fun t ↦ by simp only [P, A, abs_neg, neg_neg]; ring
  let c : Fin 9 → ℝ := ![
    1366281 / 4096 * e ^ 4 + 3891 / 128 * e ^ 3 * u + 709 / 96 * e ^ 2 * u ^ 2 -
      e * u ^ 3 / 18 + u ^ 4 / 81,
    175149 / 512 * e ^ 4 + 3507 / 64 * e ^ 3 * u + 61 / 24 * e ^ 2 * u ^ 2 + e * u ^ 3 / 9,
    2727 / 16 * e ^ 4 - 9465 / 128 * e ^ 3 * u + 316955 / 48 * e ^ 2 * u ^ 2 -
      299 / 2 * e * u ^ 3 + 1796 / 27 * u ^ 4,
    5913 / 160 * e ^ 4 - 10377 / 64 * e ^ 3 * u + 9089 / 4 * e ^ 2 * u ^ 2 + 299 * e * u ^ 3,
    81 / 25 * e ^ 4 - 207 / 4 * e ^ 3 * u + 21199 / 32 * e ^ 2 * u ^ 2 + 897 / 2 * e * u ^ 3 +
      28802 / 3 * u ^ 4,
    -27 / 4 * e ^ 3 * u + 183 / 8 * e ^ 2 * u ^ 2 - 897 * e * u ^ 3,
    6 * e ^ 2 * u ^ 2 + 3 / 2 * e * u ^ 3 + 1796 / 3 * u ^ 4, -3 * e * u ^ 3, u ^ 4]
  have hmom4 : ∫ x, (pnEval x (pnDecomp exSpanningSign (fracClearedPoly exDivNum exDivDen)) * e -
      exDivDen.eval x ^ 2 * u - μ) ^ 4 ∂Measure.pi exUniformDist =
      (292509801 / 512000 : ℝ) * e ^ 4 - (24143 / 1280 : ℝ) * e ^ 3 * u +
        (14691391 / 5040 : ℝ) * e ^ 2 * u ^ 2 - (29437 / 840 : ℝ) * e * u ^ 3 +
        (1916416 / 945 : ℝ) * u ^ 4 := by
    rw [integral_x01_factor_fourth_moment A B hA hB (fun t ↦ by simp [A])
      (fun x ↦ pnEval x (pnDecomp exSpanningSign (fracClearedPoly exDivNum exDivDen)) * e -
        exDivDen.eval x ^ 2 * u - μ)
      (fun x ↦ by
        rw [exDivExpr_fracCleared_pnDecomp_eval]
        simp only [exDivDen_def, ArithExpr.eval_add, ArithExpr.eval_var, ArithExpr.eval_const,
          A, B]
        ring)]
    rw [integral_uniform_negOne_one_even_poly P hP_cont hP_even c fun t ht ↦ by
      rw [sum_fin_nine_eval c t]; simp only [P, A, B, c, μ, abs_of_nonneg ht.1]; norm_num; ring]
    rw [sum_fin_nine_div c]; simp only [c]; norm_num; ring
  have hmean := exDiv_alg4_mean u
  have hflag_le : divFlagVal (Measure.pi exUniformDist)
      (fun x ↦ pnEval x (pnDecomp exSpanningSign (fracClearedPoly exDivNum exDivDen)))
      exDivDen.eval singlePrecEps u 4 ≤ 1 / 100 := by
    rw [divFlagVal_def, cmbFlagVal_def, hmean, hmom4]
    dsimp only [e, u, μ]; rw [singlePrecEps_eq_inv]; norm_num
  refine ⟨hflag_le, ?_⟩
  have hq_ne : ∀ᵐ x ∂Measure.pi exUniformDist, exDivDen.eval x ≠ 0 := by
    filter_upwards [ae_mem_Icc_exUniformDist] with x hx
    exact (by linarith [(exDivDen_eval_bounds hx).1] : 0 < exDivDen.eval x).ne'
  have hF : ∀ᵐ x ∂Measure.pi exUniformDist,
      exDivExpr.firstOrderTerm x (relErr x) * (exDivDen.eval x) ^ 2 ≤
        pnEval x (pnDecomp exSpanningSign (fracClearedPoly exDivNum exDivDen)) * singlePrecEps := by
    filter_upwards [ae_mem_Icc_exUniformDist, hrel] with x hx he
    have hq_pos : 0 < exDivDen.eval x := by linarith [(exDivDen_eval_bounds hx).1]
    rw [firstOrderTerm_div_mul_sq exDivNum_isDivFree exDivDen_isDivFree hq_pos.ne']
    exact pnDecomp_correct exSpanningSign (fracClearedPoly exDivNum exDivDen)
      ((signValid_iff _ _).mpr fun j ↦ by simp [exSpanningSign_def]) he
  let Kpoly : MvPolynomial (PNVar 3) ℝ :=
    pnDecomp exSpanningSign (fracClearedPoly exDivNum exDivDen) * MvPolynomial.C singlePrecEps -
      (MvPolynomial.X (PNVar.orig 2) + MvPolynomial.C 5) ^ 2 * MvPolynomial.C u
  have hKp : (fun x ↦ pnEval x (pnDecomp exSpanningSign (fracClearedPoly exDivNum exDivDen)) *
      singlePrecEps - (exDivDen.eval x) ^ 2 * u) = fun x ↦ pnEval x Kpoly := by
    ext x
    simp only [Kpoly, exDivDen_def, ArithExpr.eval_add, ArithExpr.eval_var, ArithExpr.eval_const,
      pnEval_sub, pnEval_mul, pnEval_pow, pnEval_add, pnEval_X_orig, pnEval_C]
  have hKu_int : Integrable (fun x ↦
      pnEval x (pnDecomp exSpanningSign (fracClearedPoly exDivNum exDivDen)) * singlePrecEps -
        (exDivDen.eval x) ^ 2 * u) (Measure.pi exUniformDist) := by
    rw [hKp]; exact integrable_pnEval exUniformDist_hasAllMoments Kpoly
  have hKun_int : Integrable (fun x ↦
      (pnEval x (pnDecomp exSpanningSign (fracClearedPoly exDivNum exDivDen)) * singlePrecEps -
        (exDivDen.eval x) ^ 2 * u -
        ∫ y, (pnEval y (pnDecomp exSpanningSign (fracClearedPoly exDivNum exDivDen)) *
          singlePrecEps - (exDivDen.eval y) ^ 2 * u) ∂Measure.pi exUniformDist) ^ 4)
      (Measure.pi exUniformDist) := by
    rw [show (fun x ↦
        (pnEval x (pnDecomp exSpanningSign (fracClearedPoly exDivNum exDivDen)) * singlePrecEps -
          (exDivDen.eval x) ^ 2 * u -
          ∫ y, (pnEval y (pnDecomp exSpanningSign (fracClearedPoly exDivNum exDivDen)) *
            singlePrecEps - (exDivDen.eval y) ^ 2 * u) ∂Measure.pi exUniformDist) ^ 4) =
        fun x ↦ pnEval x ((Kpoly - MvPolynomial.C (∫ y, (pnEval y (pnDecomp exSpanningSign
          (fracClearedPoly exDivNum exDivDen)) * singlePrecEps -
          (exDivDen.eval y) ^ 2 * u) ∂Measure.pi exUniformDist)) ^ 4)
      from funext fun x ↦ by
        simp only [pnEval_pow, pnEval_sub, pnEval_C, ← congrFun hKp x]]
    exact integrable_pnEval exUniformDist_hasAllMoments _
  have hμ_neg : ∫ x, (pnEval x (pnDecomp exSpanningSign (fracClearedPoly exDivNum exDivDen)) *
      singlePrecEps - (exDivDen.eval x) ^ 2 * u) ∂Measure.pi exUniformDist < 0 := by
    rw [hmean]; dsimp only [u]; rw [singlePrecEps_eq_inv]; norm_num
  exact (divFlag_prob_le (by decide : Even 4) hq_ne hF hKu_int hKun_int hμ_neg).trans hflag_le

/-! ### 2. 2-Bin Partition Repair at Order 2 and Certified Total Round-Off Bounds -/

/-- Partition separating only coordinate `x₂` at `0` (`[-1, 0]` vs `(0, 1]`), leaving `x₀, x₁`
unsplit so `(x₀, x₁)` stays uniform on `[-1, 1]^2`. -/
def exDivX2Partition : Fin 3 → Fin 2 → Set ℝ := fun j k ↦
  if j = 2 then (if k = 0 then Set.Icc (-1) 0 else Set.Ioc 0 1)
  else (if k = 0 then Set.Icc (-1) 1 else ∅)

theorem exDivX2Partition_measurable (j : Fin 3) (k : Fin 2) :
    MeasurableSet (exDivX2Partition j k) := by
  fin_cases j <;> fin_cases k <;> simp only [exDivX2Partition]
  all_goals first | exact measurableSet_Icc | exact measurableSet_Ioc | exact MeasurableSet.empty

theorem exDivX2Partition_disjoint (j : Fin 3) : Pairwise (Disjoint on exDivX2Partition j) := by
  intro k₁ k₂ hne
  fin_cases j <;> fin_cases k₁ <;> fin_cases k₂ <;> first | exact absurd rfl hne |
    (change Disjoint _ _; simp only [exDivX2Partition, Fin.isValue]
     first | exact disjoint_empty _ | exact empty_disjoint _ |
       (rw [Set.disjoint_left]; intro t h1 h2; linarith [h1.1, h1.2, h2.1, h2.2]))

theorem exDivX2Partition_cover (j : Fin 3) :
    exUniformDist j (⋃ k : Fin 2, exDivX2Partition j k) = 1 := by
  fin_cases j
  · have hU : (⋃ k : Fin 2, exDivX2Partition 0 k) = Set.Icc (-1 : ℝ) 1 := by
      ext t; simp [exDivX2Partition]
    change exUniformDist 0 (⋃ k : Fin 2, exDivX2Partition 0 k) = 1
    rw [hU, exUniformDist_def]; exact uniform_Icc_eq_one (by norm_num)
  · have hU : (⋃ k : Fin 2, exDivX2Partition 1 k) = Set.Icc (-1 : ℝ) 1 := by
      ext t; simp [exDivX2Partition]
    change exUniformDist 1 (⋃ k : Fin 2, exDivX2Partition 1 k) = 1
    rw [hU, exUniformDist_def]; exact uniform_Icc_eq_one (by norm_num)
  · have hU : (⋃ k : Fin 2, exDivX2Partition 2 k) = Set.Icc (-1 : ℝ) 1 := by
      ext t; simp only [Set.mem_iUnion, Fin.exists_fin_two, exDivX2Partition]
      refine ⟨by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩, fun ht ↦ ?_⟩
      rcases le_or_gt t 0 with h | h <;> [exact Or.inl ⟨ht.1, h⟩; exact Or.inr ⟨h, ht.2⟩]
    change exUniformDist 2 (⋃ k : Fin 2, exDivX2Partition 2 k) = 1
    rw [hU, exUniformDist_def]; exact uniform_Icc_eq_one (by norm_num)

theorem exDiv_sec32_partition_order_two_le_point01
    (relErr : (Fin 3 → ℝ) → Fin exDivExpr.opCount → ℝ)
    (hrel : ∀ᵐ x ∂Measure.pi exUniformDist, ∀ i, |relErr x i| ≤ singlePrecEps) :
    partitionFlag exUniformDist exDivX2Partition (exDivSec32K (1.2e-7 : ℝ)) 2 ≤ 1 / 100 ∧
      (Measure.pi exUniformDist).real
        {x | (1.2e-7 : ℝ) ≤ exDivExpr.firstOrderTerm x (relErr x)} ≤ 1 / 100 := by
  set u : ℝ := 1.2e-7; set K : (Fin 3 → ℝ) → ℝ := exDivSec32K u
  have hK_meas : Measurable K := by
    have : K = fun x ↦ 3 * |x 0| * |x 1| * singlePrecEps - (x 2 + 5) * u := by
      ext x; exact exDivSec32K_def u x
    rw [this]; fun_prop
  have hK_int : Integrable (fun x ↦ |K x| ^ 2) (Measure.pi exUniformDist) := by
    have heq : (fun x ↦ |K x| ^ 2) = fun x ↦
        pnEval x (MvPolynomial.C (3 * singlePrecEps) *
          (MvPolynomial.X (PNVar.pos 0) + MvPolynomial.X (PNVar.neg 0)) *
          (MvPolynomial.X (PNVar.pos 1) + MvPolynomial.X (PNVar.neg 1)) -
          (MvPolynomial.X (PNVar.orig 2) + MvPolynomial.C 5) * MvPolynomial.C u) ^ 2 := by
      ext x
      simp only [K, exDivSec32K_def, sq_abs, pnEval_sub, pnEval_mul, pnEval_C, pnEval_add,
        pnEval_X_pos, pnEval_X_neg, pnEval_X_orig, posPart_add_negPart]; ring
    rw [heq]; exact integrable_pnEval_pow exUniformDist_hasAllMoments _ 2
  have hpart := partitionFlag_prob_le exUniformDist exDivX2Partition exDivX2Partition_measurable
    exDivX2Partition_disjoint exDivX2Partition_cover K hK_meas (by decide : Even 2) hK_int
  have hw0 : (exUniformDist 0).real (exDivX2Partition 0 0) = 1 := by
    have hIcc := uniform_Icc_eq_one (by norm_num : (-1 : ℝ) < 1)
    rw [exUniformDist_def]; simp [exDivX2Partition, measureReal_def, hIcc]
  have hw1 : (exUniformDist 1).real (exDivX2Partition 1 0) = 1 := by
    rw [exUniformDist_def] at hw0 ⊢; exact hw0
  have hw2 : ∀ k : Fin 2, (exUniformDist 2).real (exDivX2Partition 2 k) = 1 / 2 := fun k ↦ by
    rw [exUniformDist_def]
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · rw [show exDivX2Partition 2 0 = Set.Icc (-1) 0 from by simp [exDivX2Partition]]
      have hI : Set.Icc (-1 : ℝ) 0 ∩ Set.Ioc (-1 : ℝ) 1 = Set.Ioc (-1 : ℝ) 0 := by
        ext t; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioc]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2.1, h1.2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1.le, h2⟩, ⟨h1, by linarith⟩⟩⟩
      rw [measureReal_def, uniformMeasure_apply, hI, Real.volume_Ioc]; norm_num
    · rw [show exDivX2Partition 2 1 = Set.Ioc 0 1 from by simp [exDivX2Partition],
        uniform_real_Ioc_sub (by norm_num) (by norm_num) le_rfl]
      norm_num
  have hloc : ∀ k2 : Fin 2,
      localFlag (ProbabilityTheory.cond (Measure.pi exUniformDist)
        (subRegion exDivX2Partition ![0, 0, k2])) K 2 =
      ((1 / 12 : ℝ) * u ^ 2 + (7 / 16 : ℝ) * singlePrecEps ^ 2) /
        ((3 / 4 : ℝ) * singlePrecEps - (if k2 = 0 then (9 / 2 : ℝ) else 11 / 2) * u) ^ 2 := by
    intro k2
    let idx : Fin 3 → Fin 2 := ![0, 0, k2]
    let D' : Fin 3 → Measure ℝ := fun j ↦ match j with
      | 0 => uniformMeasure (-1) 1 | 1 => uniformMeasure (-1) 1
      | 2 => if k2 = 0 then uniformMeasure (-1) 0 else uniformMeasure 0 1
    have hQ : ProbabilityTheory.cond (Measure.pi exUniformDist) (subRegion exDivX2Partition idx) =
        Measure.pi D' := by
      rw [cond_pi_subRegion]
      refine congrArg Measure.pi (funext fun j ↦ ?_)
      fin_cases j
      · rw [exUniformDist_def]
        exact cond_uniform_subset_Icc (by norm_num) (by norm_num) le_rfl le_rfl
      · rw [exUniformDist_def]
        exact cond_uniform_subset_Icc (by norm_num) (by norm_num) le_rfl le_rfl
      · dsimp only [D', idx, exDivX2Partition]; rw [exUniformDist_def]
        rcases (by omega : k2 = 0 ∨ k2 = 1) with rfl | rfl
        · exact cond_uniform_subset_Icc (by norm_num) (by norm_num) le_rfl (by norm_num)
        · exact cond_uniform_subset_Ioc (by norm_num) (by norm_num) (by norm_num) le_rfl
    have hD'_prob : ∀ j, IsProbabilityMeasure (D' j) := fun j ↦ by
      fin_cases j <;> dsimp [D'] <;>
        first | exact isProbabilityMeasure_uniformMeasure (by norm_num) |
          (split_ifs <;> exact isProbabilityMeasure_uniformMeasure (by norm_num))
    have hD'_mom : ∀ j, HasAllMoments (D' j) := fun j ↦ by
      fin_cases j <;> dsimp [D'] <;>
        first | exact hasAllMoments_uniformMeasure (by norm_num) |
          (split_ifs <;> exact hasAllMoments_uniformMeasure (by norm_num))
    have h01 : ∀ j : Fin 2, D' j.castSucc = uniformMeasure (-1) 1 := fun j ↦ by fin_cases j <;> rfl
    have hm := sec32_moments_prod hD'_mom hD'_prob u h01
    have h2m : ∫ t, t ∂D' 2 = if k2 = 0 then -1 / 2 else 1 / 2 := by
      dsimp [D']; split_ifs
      · simpa using (integral_pow_uniformMeasure (by norm_num : (-1 : ℝ) < 0) 1).trans (by norm_num)
      · simpa using (integral_pow_uniformMeasure (by norm_num : (0 : ℝ) < 1) 1).trans (by norm_num)
    have h2v : ∫ t, (t - ∫ s, s ∂D' 2) ^ 2 ∂D' 2 = 1 / 12 := by
      rw [h2m]; dsimp [D']; split_ifs
      · simpa [show (-1 + 0 : ℝ) / 2 = -1 / 2 by norm_num] using
          (uniform_variance_eq (by norm_num : (-1 : ℝ) < 0)).trans (by norm_num)
      · simpa [show (0 + 1 : ℝ) / 2 = 1 / 2 by norm_num] using
          (uniform_variance_eq (by norm_num : (0 : ℝ) < 1)).trans (by norm_num)
    rw [hQ]
    have hmean_Q : ∫ x, K x ∂Measure.pi D' =
        (3 / 4 : ℝ) * singlePrecEps - (if k2 = 0 then (9 / 2 : ℝ) else 11 / 2) * u := by
      change ∫ x, exDivSec32K u x ∂Measure.pi D' = _
      rw [hm.1, h2m]; split_ifs <;> ring
    have hvar_Q : ∫ x, (K x - ((3 / 4 : ℝ) * singlePrecEps -
        (if k2 = 0 then (9 / 2 : ℝ) else 11 / 2) * u)) ^ 2 ∂Measure.pi D' =
        (1 / 12 : ℝ) * u ^ 2 + (7 / 16 : ℝ) * singlePrecEps ^ 2 := by
      rw [← hmean_Q]
      change ∫ x, (exDivSec32K u x - ∫ y, exDivSec32K u y ∂Measure.pi D') ^ 2 ∂Measure.pi D' = _
      rw [hm.1]; simpa [h2v] using hm.2
    have hμ_neg : ∫ x, K x ∂Measure.pi D' < 0 := by
      rw [hmean_Q]; dsimp only [u]; rw [singlePrecEps_eq_inv]; split_ifs <;> norm_num
    rw [localFlag_def]; dsimp only
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hμ_neg h), hmean_Q, hvar_Q]
    refine min_eq_right ?_; dsimp only [u]; rw [singlePrecEps_eq_inv]; split_ifs <;> norm_num
  have hpart_le : partitionFlag exUniformDist exDivX2Partition K 2 ≤ 1 / 100 := by
    rw [partitionFlag_def]
    have hzero : ∀ idx : Fin 3 → Fin 2, idx ∉ ({![0, 0, 0], ![0, 0, 1]} : Finset (Fin 3 → Fin 2)) →
        (∏ j : Fin 3, (exUniformDist j).real (exDivX2Partition j (idx j))) *
          localFlag (ProbabilityTheory.cond (Measure.pi exUniformDist)
            (subRegion exDivX2Partition idx)) K 2 = 0 := by
      intro idx hnot
      have h01 : idx 0 ≠ 0 ∨ idx 1 ≠ 0 := by
        by_contra hcon; push Not at hcon
        rcases (by omega : idx 2 = 0 ∨ idx 2 = 1) with h2 | h2 <;> apply hnot <;>
          simp only [Finset.mem_insert, Finset.mem_singleton]
        · exact Or.inl (funext fun j ↦ by fin_cases j <;> simp [hcon.1, hcon.2, h2])
        · exact Or.inr (funext fun j ↦ by fin_cases j <;> simp [hcon.1, hcon.2, h2])
      rcases h01 with h0 | h1
      · have : idx 0 = 1 := by omega
        rw [Finset.prod_eq_zero (Finset.mem_univ 0) (by simp [exDivX2Partition, this]), zero_mul]
      · have : idx 1 = 1 := by omega
        rw [Finset.prod_eq_zero (Finset.mem_univ 1) (by simp [exDivX2Partition, this]), zero_mul]
    rw [← Finset.sum_subset (Finset.subset_univ ({![0, 0, 0], ![0, 0, 1]} : Finset (Fin 3 → Fin 2)))
        (fun idx _ ↦ hzero idx), Finset.sum_pair (by decide)]
    have hw : ∀ k2 : Fin 2,
        (∏ j : Fin 3, (exUniformDist j).real (exDivX2Partition j (![0, 0, k2] j))) = 1 / 2 := by
      intro k2; rw [Fin.prod_univ_three]
      change (exUniformDist 0).real (exDivX2Partition 0 0) *
        (exUniformDist 1).real (exDivX2Partition 1 0) *
        (exUniformDist 2).real (exDivX2Partition 2 k2) = 1 / 2
      rw [hw0, hw1, hw2 k2]; ring
    rw [hw 0, hw 1, hloc 0, hloc 1]
    dsimp only [u]; rw [singlePrecEps_eq_inv]; norm_num
  have hset_le : {x | u ≤ exDivExpr.firstOrderTerm x (relErr x)}
      ≤ᵐ[Measure.pi exUniformDist] {x | 0 ≤ K x} := by
    filter_upwards [ae_mem_Icc_exUniformDist, hrel] with x hx he hge
    have hden_pos : 0 < x 2 + 5 := by linarith [(hx 2).1]
    have hle2 := (le_div_iff₀ hden_pos).mp (exDivExpr_firstOrderTerm_le_sec32 hx he)
    dsimp only [K]; rw [exDivSec32K_def]; nlinarith
  exact ⟨hpart_le, (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hset_le)).trans
    (hpart.trans hpart_le)⟩

theorem exDiv_total_roundoff_bound
    (relErr absErr : (Fin 3 → ℝ) → Fin exDivExpr.opCount → ℝ)
    (hrel : ∀ᵐ x ∂Measure.pi exUniformDist, ∀ i, |relErr x i| ≤ singlePrecEps)
    (habs : ∀ᵐ x ∂Measure.pi exUniformDist, ∀ i, |absErr x i| ≤ singlePrecDelta) :
    (Measure.pi exUniformDist).real
        {x | (7.68e-8 + 1.47e-14 : ℝ) ≤ exDivExpr.absRoundoffErr relErr absErr x} ≤ 1 / 100 ∧
      (Measure.pi exUniformDist).real
        {x | (1.2e-7 + 1.47e-14 : ℝ) ≤ exDivExpr.absRoundoffErr relErr absErr x} ≤ 1 / 100 := by
  have hbind : ∀ u : ℝ, (Measure.pi exUniformDist).real
      {x | u + (1.47e-14 : ℝ) ≤ exDivExpr.absRoundoffErr relErr absErr x} ≤
      (Measure.pi exUniformDist).real {x | u ≤ exDivExpr.firstOrderTerm x (relErr x)} := fun u ↦ by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [ae_mem_Icc_exUniformDist, hrel, habs] with x hx he hd hround
    have hrem := exDivExpr_taylorRem₂_le hx he hd
    have hle := exDivExpr.absRoundoffErr_le relErr absErr x
    linarith
  exact ⟨(hbind 7.68e-8).trans (exDiv_sec32_order_four_le_point01 relErr hrel).2,
    (hbind 1.2e-7).trans (exDiv_alg4_order_four_le_point01 relErr hrel).2⟩

end Papers.arxiv_2605_04232

end

end

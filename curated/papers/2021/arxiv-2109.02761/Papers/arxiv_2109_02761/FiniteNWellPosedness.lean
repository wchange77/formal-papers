module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sahani Pathiraja, Wilhelm Stannat,
   "Analysis of the feedback particle filter with diffusion map based approximation of the
   gain", arXiv:2109.02761, https://arxiv.org/abs/2109.02761, DOI:
   https://doi.org/10.3934/fods.2021023. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_02761.Defs
public import Papers.arxiv_2109_02761.AnalyticEstimates
public import PaperLib.Probability.StochasticDifferentialEquation.GlobalLipschitzPicard

import PaperLib.Probability.FunctionalLimit.Donsker
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Well-Posedness of the Finite-Particle Diffusion Map Feedback Particle Filter

This module establishes the finite-`N` linear-growth and uniform bounds for the `L`-iterate
diffusion map gain `empGainVecIter`, the global Lipschitz regularity of the finite-particle drift
and gain coefficients on `EuclideanSpace ℝ (Fin (N * d))`, strong existence and pathwise
uniqueness for the `N`-particle diffusion map feedback particle filter SDE, the coordinatewise
particle integral formulation, and a non-degenerate canonical Wiener-space witness.

All results in this file are proved under standard Lean axioms.
-/

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped BigOperators NNReal ENNReal

namespace Papers.arxiv_2109_02761

public section
noncomputable section

variable {d N : ℕ}

/-! ### Part 1: Uniform Bounds and Linear Growth of the `L`-Iterate Empirical Gain -/

section LinearGrowth

/-- Constant `C_k = N^6 d^(3/2) √ε max(1, ε) (L_h + L M_h)` controlling the `L`-iterate
empirical diffusion map gain vector field. -/
def paperCk (N d L : ℕ) (ε L_h M_h : ℝ) : ℝ :=
  (N : ℝ) ^ 6 * (d : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt ε * max 1 ε * (L_h + (L : ℝ) * M_h)

/-- Definitional unfolding of `paperCk`. -/
theorem paperCk_def (N d L : ℕ) :
    paperCk N d L = fun ε L_h M_h ↦
      (N : ℝ) ^ 6 * (d : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt ε * max 1 ε * (L_h + (L : ℝ) * M_h) := by
  rfl

/-- Pointwise evaluation of `paperCk`. -/
@[simp] theorem paperCk_apply (N d L : ℕ) (ε L_h M_h : ℝ) :
    paperCk N d L ε L_h M_h =
      (N : ℝ) ^ 6 * (d : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt ε * max 1 ε * (L_h + (L : ℝ) * M_h) := by
  rfl

/-- Nonnegativity of `paperCk` whenever `L_h ≥ 0` and `M_h ≥ 0`. -/
theorem paperCk_nonneg (N d L : ℕ) (ε : ℝ) {L_h M_h : ℝ} (hLh : 0 ≤ L_h) (hMh : 0 ≤ M_h) :
    0 ≤ paperCk N d L ε L_h M_h := by
  rw [paperCk_apply]
  have hmax : (0 : ℝ) ≤ max 1 ε := le_trans zero_le_one (le_max_left 1 ε)
  have hrpow : (0 : ℝ) ≤ (d : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (Nat.cast_nonneg d) _
  positivity

private lemma abs_markovMat_pow_mulVec_le (ε : ℝ) (X : Fin N → EuclideanSpace ℝ (Fin d))
    {v : Fin N → ℝ} {M : ℝ} (hv : ∀ j, |v j| ≤ M) (n : ℕ) (i : Fin N) :
    |((markovMat ε X) ^ n).mulVec v i| ≤ M := by
  rw [Matrix.mulVec, dotProduct]
  calc |∑ j : Fin N, ((markovMat ε X) ^ n) i j * v j|
      ≤ ∑ j : Fin N, |((markovMat ε X) ^ n) i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin N, ((markovMat ε X) ^ n) i j * |v j| :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [abs_mul, abs_of_nonneg (markovMat_pow_nonneg ε X n i j)]
    _ ≤ ∑ j : Fin N, ((markovMat ε X) ^ n) i j * M :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hv j) (markovMat_pow_nonneg ε X n i j)
    _ = M := by rw [← Finset.sum_mul, markovMat_pow_row_sum_eq_one, one_mul]

/-- Difference identity for the `L`-iterate potential `rIter`:
`r_j - r_k = 2 ε (h(X_j) - h(X_k)) + ε ∑_{n=1}^L ((T^n h)_j - (T^n h)_k)`. -/
theorem rIter_sub_eq (ε : ℝ) (X : Fin N → EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℕ) (j k : Fin N) :
    rIter ε X h L j - rIter ε X h L k =
      2 * ε * (h (X j) - h (X k)) +
        ε * ∑ n ∈ Finset.Icc 1 L, (((markovMat ε X) ^ n).mulVec (hVec X h) j -
          ((markovMat ε X) ^ n).mulVec (hVec X h) k) := by
  rw [rIter_apply, rIter_apply]
  have hphi := phiIter_sub_eq ε X h L k j
  linarith

/-- Uniform difference bound `|rIter_j - rIter_k| ≤ 2 ε (L + 2) M_h` when `|h| ≤ M_h`. -/
theorem abs_rIter_sub_le_bound {ε M_h : ℝ} (hε : 0 ≤ ε)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_bdd : ∀ x, |h x| ≤ M_h) (L : ℕ) (j k : Fin N) :
    |rIter ε X h L j - rIter ε X h L k| ≤ 2 * ε * ((L : ℝ) + 2) * M_h := by
  rw [rIter_sub_eq]
  have hv : ∀ l : Fin N, |hVec X h l| ≤ M_h := fun l ↦ by rw [hVec_apply]; exact hh_bdd (X l)
  have hterm : ∀ n ∈ Finset.Icc 1 L,
      |((markovMat ε X) ^ n).mulVec (hVec X h) j -
        ((markovMat ε X) ^ n).mulVec (hVec X h) k| ≤ 2 * M_h := fun n _ ↦
    (abs_sub _ _).trans ((add_le_add (abs_markovMat_pow_mulVec_le ε X hv n j)
      (abs_markovMat_pow_mulVec_le ε X hv n k)).trans_eq (by ring))
  have hsum : |∑ n ∈ Finset.Icc 1 L, (((markovMat ε X) ^ n).mulVec (hVec X h) j -
      ((markovMat ε X) ^ n).mulVec (hVec X h) k)| ≤ (L : ℝ) * (2 * M_h) :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum hterm).trans_eq (by simp))
  have hdiff : |h (X j) - h (X k)| ≤ 2 * M_h :=
    (abs_sub _ _).trans (by linarith [hh_bdd (X j), hh_bdd (X k)])
  calc |2 * ε * (h (X j) - h (X k)) +
          ε * ∑ n ∈ Finset.Icc 1 L, (((markovMat ε X) ^ n).mulVec (hVec X h) j -
            ((markovMat ε X) ^ n).mulVec (hVec X h) k)|
      ≤ |2 * ε * (h (X j) - h (X k))| +
          |ε * ∑ n ∈ Finset.Icc 1 L, (((markovMat ε X) ^ n).mulVec (hVec X h) j -
            ((markovMat ε X) ^ n).mulVec (hVec X h) k)| := abs_add_le _ _
    _ = 2 * ε * |h (X j) - h (X k)| +
          ε * |∑ n ∈ Finset.Icc 1 L, (((markovMat ε X) ^ n).mulVec (hVec X h) j -
            ((markovMat ε X) ^ n).mulVec (hVec X h) k)| := by
        simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hε]
    _ ≤ 2 * ε * (2 * M_h) + ε * ((L : ℝ) * (2 * M_h)) :=
        add_le_add (mul_le_mul_of_nonneg_left hdiff (by positivity))
          (mul_le_mul_of_nonneg_left hsum hε)
    _ = 2 * ε * ((L : ℝ) + 2) * M_h := by ring

/-- Lipschitz difference bound `|rIter_j - rIter_k| ≤ 2 ε L_h ‖X_j - X_k‖` for `L = 0`. -/
theorem abs_rIter_zero_sub_le_lip {ε L_h : ℝ} (hε : 0 ≤ ε)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_lip : ∀ x y, |h x - h y| ≤ L_h * ‖x - y‖) (j k : Fin N) :
    |rIter ε X h 0 j - rIter ε X h 0 k| ≤ 2 * ε * L_h * ‖X j - X k‖ := by
  rw [rIter_sub_eq, show Finset.Icc (1 : ℕ) 0 = ∅ by decide, Finset.sum_empty, mul_zero, add_zero,
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * ε), mul_assoc (2 * ε) L_h]
  exact mul_le_mul_of_nonneg_left (hh_lip (X j) (X k)) (by positivity)

/-- Uniform bound `|s_{ij}| ≤ (L + 2) M_h` on the `L`-iterate gain weights. -/
theorem abs_gainWeight_rIter_le {ε M_h : ℝ} (hε : 0 < ε)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_bdd : ∀ x, |h x| ≤ M_h) (L : ℕ) (i j : Fin N) :
    |gainWeight ε X (rIter ε X h L) i j| ≤ ((L : ℝ) + 2) * M_h := by
  have hMh : 0 ≤ M_h := (abs_nonneg (h (X i))).trans (hh_bdd (X i))
  rw [gainWeight_apply, abs_mul, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 1 / (2 * ε)),
    abs_of_nonneg (markovMat_nonneg ε X i j)]
  have hsum : |∑ k : Fin N, markovMat ε X i k * (rIter ε X h L j - rIter ε X h L k)| ≤
      2 * ε * ((L : ℝ) + 2) * M_h := by
    calc |∑ k : Fin N, markovMat ε X i k * (rIter ε X h L j - rIter ε X h L k)|
        ≤ ∑ k : Fin N, markovMat ε X i k * |rIter ε X h L j - rIter ε X h L k| :=
          (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ by
            rw [abs_mul, abs_of_nonneg (markovMat_nonneg ε X i k)])
      _ ≤ ∑ k : Fin N, markovMat ε X i k * (2 * ε * ((L : ℝ) + 2) * M_h) :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
            (abs_rIter_sub_le_bound hε.le X hh_bdd L j k) (markovMat_nonneg ε X i k)
      _ = 2 * ε * ((L : ℝ) + 2) * M_h := by
          rw [← Finset.sum_mul, sum_markovMat_eq_one, one_mul]
  calc 1 / (2 * ε) * markovMat ε X i j *
          |∑ k : Fin N, markovMat ε X i k * (rIter ε X h L j - rIter ε X h L k)|
      ≤ 1 / (2 * ε) * 1 * (2 * ε * ((L : ℝ) + 2) * M_h) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (markovMat_le_one ε X i j) (by positivity))
          hsum (abs_nonneg _) (by positivity)
    _ = ((L : ℝ) + 2) * M_h := by field_simp [hε.ne']

/-- When `N = 1`, the empirical diffusion map gain vanishes identically. -/
theorem empGainIter_eq_zero_of_card_one (ε : ℝ) (X : Fin 1 → EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℕ) (i : Fin 1) :
    empGainIter ε X h L i = 0 := by
  rw [empGainIter_apply, empGainOfR_eq_shifted]
  simp

private lemma sum_markovMat_mul_norm_le {ε : ℝ} (hε : 0 < ε)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    ∑ j : Fin N, markovMat ε X i j * ‖X j - X i‖ ≤
      (N : ℝ) * Real.sqrt (N : ℝ) * Real.sqrt (2 * ε) * Real.exp (-(1 / 2)) := by
  calc ∑ j : Fin N, markovMat ε X i j * ‖X j - X i‖
      ≤ ∑ j : Fin N, (Real.sqrt (N : ℝ) * gaussKernel ε (X i) (X j)) * ‖X j - X i‖ :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
          (markovMat_le_sqrt_mul_gaussKernel hε.le X i j) (norm_nonneg _)
    _ ≤ ∑ _j : Fin N, Real.sqrt (N : ℝ) * (Real.sqrt (2 * ε) * Real.exp (-(1 / 2))) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have h1 := norm_mul_gaussKernel_le hε (X i) (X j)
        rw [norm_sub_rev, mul_comm] at h1
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
    _ = (N : ℝ) * Real.sqrt (N : ℝ) * Real.sqrt (2 * ε) * Real.exp (-(1 / 2)) := by
        simp [mul_assoc]

private lemma sum_markovMat_mul_norm_sq_le {ε : ℝ} (hε : 0 < ε)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    ∑ j : Fin N, markovMat ε X i j * ‖X j - X i‖ ^ 2 ≤
      (N : ℝ) * Real.sqrt (N : ℝ) * (4 * ε * Real.exp (-1)) := by
  calc ∑ j : Fin N, markovMat ε X i j * ‖X j - X i‖ ^ 2
      ≤ ∑ j : Fin N, (Real.sqrt (N : ℝ) * gaussKernel ε (X i) (X j)) * ‖X j - X i‖ ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
          (markovMat_le_sqrt_mul_gaussKernel hε.le X i j) (sq_nonneg _)
    _ ≤ ∑ _j : Fin N, Real.sqrt (N : ℝ) * (4 * ε * Real.exp (-1)) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have h1 := norm_sq_mul_gaussKernel_le hε (X i) (X j)
        rw [norm_sub_rev, mul_comm] at h1
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
    _ = (N : ℝ) * Real.sqrt (N : ℝ) * (4 * ε * Real.exp (-1)) := by simp [mul_assoc]

/-- Uniform bound on `‖empGainIter ε X h 0 i‖` for `L = 0` (independent of particle positions). -/
theorem norm_empGainIter_zero_le {ε L_h : ℝ} (hε : 0 < ε) (hLh : 0 ≤ L_h)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_lip : ∀ x y, |h x - h y| ≤ L_h * ‖x - y‖) (i : Fin N) :
    ‖empGainIter ε X h 0 i‖ ≤ 6 * Real.exp (-1) * (N : ℝ) ^ 3 * ε * L_h := by
  rw [empGainIter_apply, empGainOfR_eq_shifted, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ 1 / (2 * ε))]
  have hinner : ‖∑ j : Fin N, ∑ k : Fin N,
      (markovMat ε X i j * markovMat ε X i k * (rIter ε X h 0 j - rIter ε X h 0 k)) •
        (X j - X i)‖ ≤
      (2 * ε * L_h) * (∑ j : Fin N, markovMat ε X i j * ‖X j - X i‖ ^ 2 +
        (∑ j : Fin N, markovMat ε X i j * ‖X j - X i‖) ^ 2) := by
    calc ‖∑ j : Fin N, ∑ k : Fin N,
            (markovMat ε X i j * markovMat ε X i k * (rIter ε X h 0 j - rIter ε X h 0 k)) •
              (X j - X i)‖
        ≤ ∑ j : Fin N, ∑ k : Fin N, markovMat ε X i j * markovMat ε X i k *
            |rIter ε X h 0 j - rIter ε X h 0 k| * ‖X j - X i‖ :=
          (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ norm_sum_le _ _).trans_eq
            (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
              rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
                abs_of_nonneg (markovMat_nonneg ε X i j),
                abs_of_nonneg (markovMat_nonneg ε X i k)]))
      _ ≤ ∑ j : Fin N, ∑ k : Fin N, markovMat ε X i j * markovMat ε X i k *
            (2 * ε * L_h * (‖X j - X i‖ + ‖X k - X i‖)) * ‖X j - X i‖ := by
          refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
          have htri : ‖X j - X k‖ ≤ ‖X j - X i‖ + ‖X k - X i‖ := by
            simpa only [sub_sub_sub_cancel_right] using norm_sub_le (X j - X i) (X k - X i)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            ((abs_rIter_zero_sub_le_lip hε.le X hh_lip j k).trans
              (mul_le_mul_of_nonneg_left htri (by positivity)))
            (mul_nonneg (markovMat_nonneg ε X i j) (markovMat_nonneg ε X i k))) (norm_nonneg _)
      _ = (2 * ε * L_h) * (∑ j : Fin N, markovMat ε X i j * ‖X j - X i‖ ^ 2 +
            (∑ j : Fin N, markovMat ε X i j * ‖X j - X i‖) ^ 2) := by
          have h1 : ∑ j : Fin N, ∑ k : Fin N, markovMat ε X i j * markovMat ε X i k *
              (2 * ε * L_h * (‖X j - X i‖ + ‖X k - X i‖)) * ‖X j - X i‖ =
              (2 * ε * L_h) * (∑ j : Fin N, ∑ k : Fin N,
                (markovMat ε X i j * ‖X j - X i‖ ^ 2 * markovMat ε X i k +
                  (markovMat ε X i j * ‖X j - X i‖) * (markovMat ε X i k * ‖X k - X i‖))) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
          rw [h1]; congr 1; simp_rw [Finset.sum_add_distrib]; congr 1
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← Finset.mul_sum, sum_markovMat_eq_one, mul_one]
          · rw [sq, Finset.sum_mul_sum]
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Fin.pos i)
  have hsqN : (N : ℝ) * Real.sqrt (N : ℝ) ≤ (N : ℝ) ^ 3 := by
    have hsqrt : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
      nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (N : ℝ)), Real.sqrt_nonneg (N : ℝ)]
    have hN2 : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 3 := by nlinarith
    nlinarith
  have hterm1 : ∑ j : Fin N, markovMat ε X i j * ‖X j - X i‖ ^ 2 ≤
      4 * Real.exp (-1) * (N : ℝ) ^ 3 * ε := (sum_markovMat_mul_norm_sq_le hε X i).trans
    ((mul_le_mul_of_nonneg_right hsqN (by positivity)).trans_eq (by ring))
  have hterm2 : (∑ j : Fin N, markovMat ε X i j * ‖X j - X i‖) ^ 2 ≤
      2 * Real.exp (-1) * (N : ℝ) ^ 3 * ε := by
    have hnn : 0 ≤ ∑ j : Fin N, markovMat ε X i j * ‖X j - X i‖ :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (markovMat_nonneg ε X i j) (norm_nonneg _)
    refine (pow_le_pow_left₀ hnn (sum_markovMat_mul_norm_le hε X i) 2).trans_eq ?_
    have hexp : Real.exp (-(1 / 2 : ℝ)) ^ 2 = Real.exp (-1) := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N),
      Real.sq_sqrt (by positivity), hexp]; ring
  calc 1 / (2 * ε) * ‖∑ j : Fin N, ∑ k : Fin N,
          (markovMat ε X i j * markovMat ε X i k * (rIter ε X h 0 j - rIter ε X h 0 k)) •
            (X j - X i)‖
      ≤ 1 / (2 * ε) * ((2 * ε * L_h) * (4 * Real.exp (-1) * (N : ℝ) ^ 3 * ε +
          2 * Real.exp (-1) * (N : ℝ) ^ 3 * ε)) :=
        mul_le_mul_of_nonneg_left
          (hinner.trans (mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (by positivity)))
          (by positivity)
    _ = 6 * Real.exp (-1) * (N : ℝ) ^ 3 * ε * L_h := by field_simp [hε.ne']; ring

/-- Uniform bound on `‖empGainIter ε X h L i‖` for arbitrary `L : ℕ` using `|h| ≤ M_h`. -/
theorem norm_empGainIter_le_of_bdd {ε M_h : ℝ} (hε : 0 < ε)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_bdd : ∀ x, |h x| ≤ M_h) (L : ℕ) (i : Fin N) :
    ‖empGainIter ε X h L i‖ ≤
      (N : ℝ) * Real.sqrt (N : ℝ) * Real.sqrt (2 * ε) * Real.exp (-(1 / 2)) *
        (((L : ℝ) + 2) * M_h) := by
  have hMh : 0 ≤ M_h := (abs_nonneg (h (X i))).trans (hh_bdd (X i))
  rw [empGainIter_apply, empGainOfR_eq_shifted, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ 1 / (2 * ε))]
  have hinner : ‖∑ j : Fin N, ∑ k : Fin N,
      (markovMat ε X i j * markovMat ε X i k * (rIter ε X h L j - rIter ε X h L k)) •
        (X j - X i)‖ ≤
      2 * ε * ((L : ℝ) + 2) * M_h * ∑ j : Fin N, markovMat ε X i j * ‖X j - X i‖ := by
    calc ‖∑ j : Fin N, ∑ k : Fin N,
            (markovMat ε X i j * markovMat ε X i k * (rIter ε X h L j - rIter ε X h L k)) •
              (X j - X i)‖
        ≤ ∑ j : Fin N, ∑ k : Fin N, markovMat ε X i j * markovMat ε X i k *
            |rIter ε X h L j - rIter ε X h L k| * ‖X j - X i‖ :=
          (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ norm_sum_le _ _).trans_eq
            (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
              rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
                abs_of_nonneg (markovMat_nonneg ε X i j),
                abs_of_nonneg (markovMat_nonneg ε X i k)]))
      _ ≤ ∑ j : Fin N, ∑ k : Fin N, markovMat ε X i j * markovMat ε X i k *
            (2 * ε * ((L : ℝ) + 2) * M_h) * ‖X j - X i‖ :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (abs_rIter_sub_le_bound hε.le X hh_bdd L j k)
              (mul_nonneg (markovMat_nonneg ε X i j) (markovMat_nonneg ε X i k)))
            (norm_nonneg _)
      _ = 2 * ε * ((L : ℝ) + 2) * M_h * ∑ j : Fin N, markovMat ε X i j * ‖X j - X i‖ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hpull : ∑ k : Fin N, markovMat ε X i j * markovMat ε X i k *
              (2 * ε * ((L : ℝ) + 2) * M_h) * ‖X j - X i‖ =
              (2 * ε * ((L : ℝ) + 2) * M_h * (markovMat ε X i j * ‖X j - X i‖)) *
                ∑ k : Fin N, markovMat ε X i k := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
          rw [hpull, sum_markovMat_eq_one, mul_one]
  calc 1 / (2 * ε) * ‖∑ j : Fin N, ∑ k : Fin N,
          (markovMat ε X i j * markovMat ε X i k * (rIter ε X h L j - rIter ε X h L k)) •
            (X j - X i)‖
      ≤ 1 / (2 * ε) * (2 * ε * ((L : ℝ) + 2) * M_h *
          ((N : ℝ) * Real.sqrt (N : ℝ) * Real.sqrt (2 * ε) * Real.exp (-(1 / 2)))) :=
        mul_le_mul_of_nonneg_left
          (hinner.trans (mul_le_mul_of_nonneg_left (sum_markovMat_mul_norm_le hε X i)
            (by positivity)))
          (by positivity)
    _ = (N : ℝ) * Real.sqrt (N : ℝ) * Real.sqrt (2 * ε) * Real.exp (-(1 / 2)) *
          (((L : ℝ) + 2) * M_h) := by field_simp [hε.ne']

private lemma norm_particleEquiv_le_sqrt_mul {C : ℝ} (hC : 0 ≤ C)
    (v : Fin N → EuclideanSpace ℝ (Fin d)) (hv : ∀ i, ‖v i‖ ≤ C) :
    ‖particleEquiv N d v‖ ≤ Real.sqrt (N : ℝ) * C := by
  have hsq : ‖particleEquiv N d v‖ ^ 2 ≤ (Real.sqrt (N : ℝ) * C) ^ 2 := by
    rw [norm_sq_particleEquiv, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
    exact (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hv i) 2).trans_eq
      (by simp)
  nlinarith [norm_nonneg (particleEquiv N d v), mul_nonneg (Real.sqrt_nonneg (N : ℝ)) hC]

private lemma le_sqrt_mul_max_one {ε : ℝ} (hε : 0 < ε) : ε ≤ Real.sqrt ε * max 1 ε := by
  by_cases h1 : ε ≤ 1
  · rw [max_eq_left h1, mul_one]
    nlinarith [Real.sq_sqrt hε.le, Real.sqrt_nonneg ε]
  · push Not at h1
    rw [max_eq_right h1.le]
    have hsqrt : 1 ≤ Real.sqrt ε := by simpa using Real.sqrt_le_sqrt h1.le
    nlinarith

private lemma empGainVecIter_eq_zero_of_const_h [NeZero N] (ε : ℝ) (L : ℕ)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hconst : ∀ x y, h x = h y)
    (X : EuclideanSpace ℝ (Fin (N * d))) : empGainVecIter ε h L X = 0 := by
  rw [empGainVecIter_apply]
  have hz : empGainIter ε ((particleEquiv N d).symm X) h L = 0 := by
    ext i
    rw [empGainIter_apply, empGainOfR_eq_shifted]
    have hr0 : ∀ a b : Fin N,
        rIter ε ((particleEquiv N d).symm X) h L a -
          rIter ε ((particleEquiv N d).symm X) h L b = 0 := fun a b ↦ by
      rw [rIter_sub_eq, hconst _ _, sub_self, mul_zero, zero_add]
      have h0 : Fin N := ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩
      have hv : hVec ((particleEquiv N d).symm X) h =
          fun _ ↦ h ((particleEquiv N d).symm X h0) :=
        funext fun l ↦ by rw [hVec_apply]; exact hconst _ _
      rw [hv]
      simp [markovMat_pow_mulVec_const]
    simp only [hr0, mul_zero, zero_smul, Finset.sum_const_zero, smul_zero, Pi.zero_apply]
  rw [hz, map_zero]

/-- Uniform strict bound `‖empGainVecIter ε h L X‖ < paperCk N d L ε L_h M_h` whenever
`0 < L_h + L * M_h` (and `1 ≤ d`, `0 < ε`, `[NeZero N]`). -/
theorem norm_empGainVecIter_lt_paperCk [NeZero N] {ε L_h M_h : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (hLh : 0 ≤ L_h) (hMh : 0 ≤ M_h) (L : ℕ) (hpos : 0 < L_h + (L : ℝ) * M_h)
    {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_lip : ∀ x y, |h x - h y| ≤ L_h * ‖x - y‖) (hh_bdd : ∀ x, |h x| ≤ M_h)
    (X : EuclideanSpace ℝ (Fin (N * d))) :
    ‖empGainVecIter ε h L X‖ < paperCk N d L ε L_h M_h := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdrpow : (1 : ℝ) ≤ (d : ℝ) ^ ((3 : ℝ) / 2) := Real.one_le_rpow hd1 (by norm_num)
  have hmax1 : (1 : ℝ) ≤ max 1 ε := le_max_left 1 ε
  have hsqrtε_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  by_cases hN1 : N = 1
  · subst hN1
    have hzero : empGainVecIter ε h L X = 0 := by
      rw [empGainVecIter_apply]
      have hz : empGainIter ε ((particleEquiv 1 d).symm X) h L = 0 :=
        funext fun i ↦ empGainIter_eq_zero_of_card_one ε _ h L i
      rw [hz, map_zero]
    rw [hzero, norm_zero, paperCk_apply, Nat.cast_one, one_pow, one_mul]
    have hmax_pos : (0 : ℝ) < max 1 ε := lt_of_lt_of_le zero_lt_one hmax1
    have hdrpow_pos : (0 : ℝ) < (d : ℝ) ^ ((3 : ℝ) / 2) := lt_of_lt_of_le zero_lt_one hdrpow
    exact mul_pos (mul_pos (mul_pos hdrpow_pos hsqrtε_pos) hmax_pos) hpos
  · have hN2 : (2 : ℝ) ≤ (N : ℝ) := by
      have : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
      exact_mod_cast (show 2 ≤ N by omega)
    have hsqrtN_le : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
      nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (N : ℝ)), Real.sqrt_nonneg (N : ℝ)]
    have hexp_neg1 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hprod : 2 * Real.exp (-1) ≤ 1 :=
        (mul_le_mul_of_nonneg_right h2e (Real.exp_pos _).le).trans_eq
          (by rw [← Real.exp_add]; norm_num)
      linarith
    rcases Nat.eq_zero_or_pos L with rfl | hLpos
    · have hLh_pos : 0 < L_h := by simpa using hpos
      have hbound : ‖empGainVecIter ε h 0 X‖ ≤
          Real.sqrt (N : ℝ) * (6 * Real.exp (-1) * (N : ℝ) ^ 3 * ε * L_h) := by
        rw [empGainVecIter_apply]
        exact norm_particleEquiv_le_sqrt_mul (by positivity) _ fun i ↦
          norm_empGainIter_zero_le hε hLh _ hh_lip i
      have hcoeff : Real.sqrt (N : ℝ) * (6 * Real.exp (-1) * (N : ℝ) ^ 3) < (N : ℝ) ^ 6 := by
        have h6e : 6 * Real.exp (-1) ≤ 3 := by linarith
        have h1 : Real.sqrt (N : ℝ) * (6 * Real.exp (-1) * (N : ℝ) ^ 3) ≤ 3 * (N : ℝ) ^ 4 :=
          (mul_le_mul hsqrtN_le (mul_le_mul_of_nonneg_right h6e (by positivity))
            (by positivity) (by positivity)).trans_eq (by ring)
        have hN2sq : (4 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
        have hN4pos : (0 : ℝ) < (N : ℝ) ^ 4 := by positivity
        nlinarith
      have hstep : Real.sqrt (N : ℝ) * (6 * Real.exp (-1) * (N : ℝ) ^ 3 * ε * L_h) <
          (N : ℝ) ^ 6 * (ε * L_h) := by
        rw [show Real.sqrt (N : ℝ) * (6 * Real.exp (-1) * (N : ℝ) ^ 3 * ε * L_h) =
          (Real.sqrt (N : ℝ) * (6 * Real.exp (-1) * (N : ℝ) ^ 3)) * (ε * L_h) by ring]
        exact mul_lt_mul_of_pos_right hcoeff (mul_pos hε hLh_pos)
      have hrest : (N : ℝ) ^ 6 * (ε * L_h) ≤ paperCk N d 0 ε L_h M_h := by
        rw [paperCk_apply, Nat.cast_zero, zero_mul, add_zero]
        have h1 : ε ≤ (d : ℝ) ^ ((3 : ℝ) / 2) * (Real.sqrt ε * max 1 ε) :=
          (le_sqrt_mul_max_one hε).trans
            ((one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right hdrpow (by positivity)))
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hLh)
          (by positivity)).trans_eq (by ring)
      exact hbound.trans_lt (hstep.trans_le hrest)
    · have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hLpos
      have hL2 : (L : ℝ) + 2 ≤ 3 * (L : ℝ) := by linarith
      have hbound : ‖empGainVecIter ε h L X‖ ≤
          (N : ℝ) ^ 2 * (Real.sqrt 2 * Real.exp (-(1 / 2))) * Real.sqrt ε *
            (((L : ℝ) + 2) * M_h) := by
        rw [empGainVecIter_apply]
        refine (norm_particleEquiv_le_sqrt_mul (by positivity) _ fun i ↦
          norm_empGainIter_le_of_bdd hε _ hh_bdd L i).trans_eq ?_
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have hsqN : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
          Real.mul_self_sqrt (Nat.cast_nonneg N)
        calc Real.sqrt (N : ℝ) * ((N : ℝ) * Real.sqrt (N : ℝ) * (Real.sqrt 2 * Real.sqrt ε) *
                Real.exp (-(1 / 2)) * (((L : ℝ) + 2) * M_h))
            = (N : ℝ) * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) *
                (Real.sqrt 2 * Real.exp (-(1 / 2))) * Real.sqrt ε * (((L : ℝ) + 2) * M_h) := by
              ring
          _ = _ := by rw [hsqN]; ring
      have hs2e : Real.sqrt 2 * Real.exp (-(1 / 2 : ℝ)) ≤ 1 := by
        have hsq : (Real.sqrt 2 * Real.exp (-(1 / 2 : ℝ))) ^ 2 ≤ 1 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num), ← Real.exp_nat_mul]
          have h2 : (2 : ℕ) * -(1 / 2 : ℝ) = -1 := by norm_num
          rw [h2]; linarith
        nlinarith [mul_nonneg (Real.sqrt_nonneg 2) (Real.exp_pos (-(1 / 2 : ℝ))).le]
      have hstep1 : (N : ℝ) ^ 2 * (Real.sqrt 2 * Real.exp (-(1 / 2))) * Real.sqrt ε *
          (((L : ℝ) + 2) * M_h) ≤ 3 * (N : ℝ) ^ 2 * Real.sqrt ε * ((L : ℝ) * M_h) := by
        have h1 : (Real.sqrt 2 * Real.exp (-(1 / 2))) * (((L : ℝ) + 2) * M_h) ≤
            3 * ((L : ℝ) * M_h) :=
          (mul_le_mul hs2e (mul_le_mul_of_nonneg_right hL2 hMh)
            (by positivity) zero_le_one).trans_eq (by ring)
        exact ((mul_le_mul_of_nonneg_left h1 (by positivity :
          0 ≤ (N : ℝ) ^ 2 * Real.sqrt ε)).trans_eq' (by ring)).trans_eq (by ring)
      have hN6 : 3 * (N : ℝ) ^ 2 < (N : ℝ) ^ 6 := by
        have h4 : (4 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
        have hN4 : (16 : ℝ) ≤ (N : ℝ) ^ 4 := by nlinarith
        have hN2pos : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
        nlinarith
      have hstrict : 3 * (N : ℝ) ^ 2 * Real.sqrt ε * ((L : ℝ) * M_h) <
          (N : ℝ) ^ 6 * Real.sqrt ε * (L_h + (L : ℝ) * M_h) := by
        have hLM : (L : ℝ) * M_h ≤ L_h + (L : ℝ) * M_h := by linarith
        exact ((mul_le_mul_of_nonneg_left hLM (by positivity)).trans_eq (by ring)).trans_lt
          ((mul_lt_mul_of_pos_right hN6 (mul_pos hsqrtε_pos hpos)).trans_eq (by ring))
      have hrest : (N : ℝ) ^ 6 * Real.sqrt ε * (L_h + (L : ℝ) * M_h) ≤
          paperCk N d L ε L_h M_h := by
        rw [paperCk_apply]
        have hfac : (1 : ℝ) ≤ (d : ℝ) ^ ((3 : ℝ) / 2) * max 1 ε :=
          (one_mul 1).symm.trans_le (mul_le_mul hdrpow hmax1 zero_le_one (by positivity))
        exact ((one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right hfac
          (by positivity))).trans_eq (by ring)
      exact (hbound.trans hstep1).trans_lt (hstrict.trans_le hrest)

/-- Uniform bound `‖empGainVecIter ε h L X‖ ≤ paperCk N d L ε L_h M_h` for all particle states. -/
theorem norm_empGainVecIter_le_paperCk [NeZero N] {ε L_h M_h : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (hLh : 0 ≤ L_h) (hMh : 0 ≤ M_h) (L : ℕ) {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_lip : ∀ x y, |h x - h y| ≤ L_h * ‖x - y‖) (hh_bdd : ∀ x, |h x| ≤ M_h)
    (X : EuclideanSpace ℝ (Fin (N * d))) :
    ‖empGainVecIter ε h L X‖ ≤ paperCk N d L ε L_h M_h := by
  by_cases hpos : 0 < L_h + (L : ℝ) * M_h
  · exact (norm_empGainVecIter_lt_paperCk hd hε hLh hMh L hpos hh_lip hh_bdd X).le
  · have hzero_sum : L_h + (L : ℝ) * M_h = 0 := le_antisymm (not_lt.mp hpos) (by positivity)
    have hLh0 : L_h = 0 := by nlinarith [mul_nonneg (Nat.cast_nonneg L) hMh]
    have hconst : ∀ x y, h x = h y := fun x y ↦ by
      have h1 := hh_lip x y; rw [hLh0, zero_mul] at h1
      exact sub_eq_zero.mp (abs_nonpos_iff.mp h1)
    rw [empGainVecIter_eq_zero_of_const_h ε L hconst X, norm_zero]
    exact paperCk_nonneg N d L ε hLh hMh

/-- Linear growth bound `‖empGainVecIter ε h L X‖ ≤ paperCk N d L ε L_h M_h * (1 + ‖X‖)`. -/
theorem lemma_K_linear_growth [NeZero N] {ε L_h M_h : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (hLh : 0 ≤ L_h) (hMh : 0 ≤ M_h) (L : ℕ) {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_lip : ∀ x y, |h x - h y| ≤ L_h * ‖x - y‖) (hh_bdd : ∀ x, |h x| ≤ M_h)
    (X : EuclideanSpace ℝ (Fin (N * d))) :
    ‖empGainVecIter ε h L X‖ ≤ paperCk N d L ε L_h M_h * (1 + ‖X‖) := by
  have hle := norm_empGainVecIter_le_paperCk (N := N) hd hε hLh hMh L hh_lip hh_bdd X
  have hCk := paperCk_nonneg N d L ε hLh hMh
  exact (hle.trans_eq (mul_one _).symm).trans
    (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg X]) hCk)

/-- Strict linear growth bound `‖empGainVecIter ε h L X‖ < paperCk N d L ε L_h M_h * (1 + ‖X‖)`
whenever `0 < L_h + L * M_h`. -/
theorem lemma_K_linear_growth_strict [NeZero N] {ε L_h M_h : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (hLh : 0 ≤ L_h) (hMh : 0 ≤ M_h) (L : ℕ) (hpos : 0 < L_h + (L : ℝ) * M_h)
    {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_lip : ∀ x y, |h x - h y| ≤ L_h * ‖x - y‖) (hh_bdd : ∀ x, |h x| ≤ M_h)
    (X : EuclideanSpace ℝ (Fin (N * d))) :
    ‖empGainVecIter ε h L X‖ < paperCk N d L ε L_h M_h * (1 + ‖X‖) := by
  have hlt := norm_empGainVecIter_lt_paperCk (N := N) hd hε hLh hMh L hpos hh_lip hh_bdd X
  have hCk := paperCk_nonneg N d L ε hLh hMh
  exact (hlt.trans_eq (mul_one _).symm).trans_le
    (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg X]) hCk)

/-- Degenerate boundary case: for `h = 0` with `L_h = M_h = 0`, both sides of the linear-growth
inequality vanish, showing that strict `<` requires `0 < L_h + L * M_h`. -/
theorem counterexample_K_linear_growth_strict_const [NeZero N] (L : ℕ) (ε : ℝ)
    (X : EuclideanSpace ℝ (Fin (N * d))) :
    ‖empGainVecIter ε (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) L X‖ =
      paperCk N d L ε 0 0 * (1 + ‖X‖) := by
  rw [empGainVecIter_eq_zero_of_const_h ε L (fun _ _ ↦ rfl) X, norm_zero, paperCk_apply]
  ring

end LinearGrowth

/-! ### Part 2: Global Lipschitz Regularity of Finite-`N` Coefficients -/

section GlobalLipschitz

private abbrev StateVec (N d : ℕ) := EuclideanSpace ℝ (Fin (N * d))

private def IsGlobLip {E : Type*} [SeminormedAddCommGroup E] (f : StateVec N d → E) : Prop :=
  ∃ C ≥ 0, ∀ X Y, ‖f X - f Y‖ ≤ C * ‖X - Y‖

private def IsBddLip {E : Type*} [SeminormedAddCommGroup E] (f : StateVec N d → E) : Prop :=
  (∃ B ≥ 0, ∀ X, ‖f X‖ ≤ B) ∧ IsGlobLip f

private lemma isBddLip_const {E : Type*} [SeminormedAddCommGroup E] (c : E) :
    IsBddLip (N := N) (d := d) (fun _ ↦ c) :=
  ⟨⟨‖c‖, norm_nonneg c, fun _ ↦ le_rfl⟩, ⟨0, le_rfl, fun _ _ ↦ by simp⟩⟩

private lemma isGlobLip_add {E : Type*} [SeminormedAddCommGroup E] {f g : StateVec N d → E}
    (hf : IsGlobLip f) (hg : IsGlobLip g) : IsGlobLip (fun X ↦ f X + g X) := by
  rcases hf with ⟨Cf, hCf, hfl⟩; rcases hg with ⟨Cg, hCg, hgl⟩
  refine ⟨Cf + Cg, add_nonneg hCf hCg, fun X Y ↦ ?_⟩
  rw [show (f X + g X) - (f Y + g Y) = (f X - f Y) + (g X - g Y) by abel]
  exact (norm_add_le _ _).trans ((add_le_add (hfl X Y) (hgl X Y)).trans_eq (by ring))

private lemma isGlobLip_sub {E : Type*} [SeminormedAddCommGroup E] {f g : StateVec N d → E}
    (hf : IsGlobLip f) (hg : IsGlobLip g) : IsGlobLip (fun X ↦ f X - g X) := by
  rcases hf with ⟨Cf, hCf, hfl⟩; rcases hg with ⟨Cg, hCg, hgl⟩
  refine ⟨Cf + Cg, add_nonneg hCf hCg, fun X Y ↦ ?_⟩
  rw [show (f X - g X) - (f Y - g Y) = (f X - f Y) - (g X - g Y) by abel]
  exact (norm_sub_le _ _).trans ((add_le_add (hfl X Y) (hgl X Y)).trans_eq (by ring))

private lemma isBddLip_add {E : Type*} [SeminormedAddCommGroup E] {f g : StateVec N d → E}
    (hf : IsBddLip f) (hg : IsBddLip g) : IsBddLip (fun X ↦ f X + g X) := by
  rcases hf.1 with ⟨Bf, hBf, hfb⟩; rcases hg.1 with ⟨Bg, hBg, hgb⟩
  refine ⟨⟨Bf + Bg, add_nonneg hBf hBg, fun X ↦ (norm_add_le _ _).trans
    (add_le_add (hfb X) (hgb X))⟩, isGlobLip_add hf.2 hg.2⟩

private lemma isBddLip_sub {E : Type*} [SeminormedAddCommGroup E] {f g : StateVec N d → E}
    (hf : IsBddLip f) (hg : IsBddLip g) : IsBddLip (fun X ↦ f X - g X) := by
  rcases hf.1 with ⟨Bf, hBf, hfb⟩; rcases hg.1 with ⟨Bg, hBg, hgb⟩
  refine ⟨⟨Bf + Bg, add_nonneg hBf hBg, fun X ↦ (norm_sub_le _ _).trans
    (add_le_add (hfb X) (hgb X))⟩, isGlobLip_sub hf.2 hg.2⟩

private lemma isBddLip_sum {ι E : Type*} [SeminormedAddCommGroup E] (s : Finset ι)
    {f : ι → StateVec N d → E} (hf : ∀ i ∈ s, IsBddLip (f i)) :
    IsBddLip (fun X ↦ ∑ i ∈ s, f i X) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isBddLip_const (0 : E)
  | insert a s ha ih =>
    rw [show (fun X ↦ ∑ i ∈ insert a s, f i X) = fun X ↦ f a X + ∑ i ∈ s, f i X from
      funext fun X ↦ Finset.sum_insert ha]
    exact isBddLip_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma isBddLip_mul {f g : StateVec N d → ℝ} (hf : IsBddLip f) (hg : IsBddLip g) :
    IsBddLip (fun X ↦ f X * g X) := by
  rcases hf with ⟨⟨Bf, hBf, hfb⟩, ⟨Cf, hCf, hfl⟩⟩
  rcases hg with ⟨⟨Bg, hBg, hgb⟩, ⟨Cg, hCg, hgl⟩⟩
  refine ⟨⟨Bf * Bg, mul_nonneg hBf hBg, fun X ↦ ?_⟩,
    ⟨Cf * Bg + Bf * Cg, by positivity, fun X Y ↦ ?_⟩⟩
  · rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (by simpa [Real.norm_eq_abs] using hfb X)
      (by simpa [Real.norm_eq_abs] using hgb X) (abs_nonneg _) hBf
  · rw [Real.norm_eq_abs, show f X * g X - f Y * g Y = (f X - f Y) * g X + f Y * (g X - g Y) by
      ring]
    have htri := abs_add_le ((f X - f Y) * g X) (f Y * (g X - g Y))
    simp only [abs_mul] at htri
    exact htri.trans ((add_le_add (mul_le_mul (by simpa [Real.norm_eq_abs] using hfl X Y)
        (by simpa [Real.norm_eq_abs] using hgb X) (abs_nonneg _) (by positivity))
      (mul_le_mul (by simpa [Real.norm_eq_abs] using hfb Y)
        (by simpa [Real.norm_eq_abs] using hgl X Y) (abs_nonneg _) hBf)).trans_eq (by ring))

private lemma isBddLip_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : StateVec N d → ℝ} {g : StateVec N d → E} (hf : IsBddLip f) (hg : IsBddLip g) :
    IsBddLip (fun X ↦ f X • g X) := by
  rcases hf with ⟨⟨Bf, hBf, hfb⟩, ⟨Cf, hCf, hfl⟩⟩
  rcases hg with ⟨⟨Bg, hBg, hgb⟩, ⟨Cg, hCg, hgl⟩⟩
  refine ⟨⟨Bf * Bg, mul_nonneg hBf hBg, fun X ↦ ?_⟩,
    ⟨Cf * Bg + Bf * Cg, by positivity, fun X Y ↦ ?_⟩⟩
  · rw [norm_smul]; exact mul_le_mul (hfb X) (hgb X) (norm_nonneg _) hBf
  · rw [show f X • g X - f Y • g Y = (f X - f Y) • g X + f Y • (g X - g Y) by
      rw [sub_smul, smul_sub]; abel]
    have htri := norm_add_le ((f X - f Y) • g X) (f Y • (g X - g Y))
    simp only [norm_smul] at htri
    exact htri.trans ((add_le_add (mul_le_mul (hfl X Y) (hgb X) (norm_nonneg _) (by positivity))
      (mul_le_mul (hfb Y) (hgl X Y) (norm_nonneg _) hBf)).trans_eq (by ring))

private lemma isBddLip_inv {f : StateVec N d → ℝ} {c : ℝ} (hc : 0 < c)
    (hlo : ∀ X, c ≤ f X) (hf : IsGlobLip f) : IsBddLip (fun X ↦ (f X)⁻¹) := by
  rcases hf with ⟨C, hC, hfl⟩
  have hpos : ∀ X, 0 < f X := fun X ↦ lt_of_lt_of_le hc (hlo X)
  refine ⟨⟨c⁻¹, inv_nonneg.mpr hc.le, fun X ↦ ?_⟩, ⟨C / c ^ 2, by positivity, fun X Y ↦ ?_⟩⟩
  · rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hpos X))]
    exact inv_anti₀ hc (hlo X)
  · have hdiff : (f X)⁻¹ - (f Y)⁻¹ = (f Y - f X) / (f X * f Y) := by
      field_simp [(hpos X).ne', (hpos Y).ne']
    have hden : c ^ 2 ≤ f X * f Y := by rw [sq]; exact mul_le_mul (hlo X) (hlo Y) hc.le (hpos X).le
    rw [Real.norm_eq_abs, hdiff, abs_div, abs_of_pos (mul_pos (hpos X) (hpos Y)), abs_sub_comm]
    have hfl' : |f X - f Y| ≤ C * ‖X - Y‖ := by simpa [Real.norm_eq_abs] using hfl X Y
    exact (div_le_div₀ (by positivity) hfl' (sq_pos_of_pos hc) hden).trans_eq (by ring)

private lemma isBddLip_sqrt {f : StateVec N d → ℝ} {c : ℝ} (hc : 0 < c)
    (hlo : ∀ X, c ≤ f X) (hf : IsBddLip f) : IsBddLip (fun X ↦ Real.sqrt (f X)) := by
  rcases hf with ⟨⟨B, hB, hfb⟩, ⟨C, hC, hfl⟩⟩
  have hpos : ∀ X, 0 < f X := fun X ↦ lt_of_lt_of_le hc (hlo X)
  refine ⟨⟨Real.sqrt B, Real.sqrt_nonneg B, fun X ↦ ?_⟩,
    ⟨C / (2 * Real.sqrt c), by positivity, fun X Y ↦ ?_⟩⟩
  · rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (by simpa [Real.norm_eq_abs, abs_of_pos (hpos X)] using hfb X)
  · have hsum_pos : 0 < Real.sqrt (f X) + Real.sqrt (f Y) :=
      add_pos (Real.sqrt_pos.mpr (hpos X)) (Real.sqrt_pos.mpr (hpos Y))
    have hdiff : Real.sqrt (f X) - Real.sqrt (f Y) =
        (f X - f Y) / (Real.sqrt (f X) + Real.sqrt (f Y)) := by
      rw [eq_div_iff hsum_pos.ne']
      calc (Real.sqrt (f X) - Real.sqrt (f Y)) * (Real.sqrt (f X) + Real.sqrt (f Y))
          = Real.sqrt (f X) ^ 2 - Real.sqrt (f Y) ^ 2 := by ring
        _ = f X - f Y := by rw [Real.sq_sqrt (hpos X).le, Real.sq_sqrt (hpos Y).le]
    have hden : 2 * Real.sqrt c ≤ Real.sqrt (f X) + Real.sqrt (f Y) := by
      linarith [Real.sqrt_le_sqrt (hlo X), Real.sqrt_le_sqrt (hlo Y)]
    rw [Real.norm_eq_abs, hdiff, abs_div, abs_of_pos hsum_pos]
    have hfl' : |f X - f Y| ≤ C * ‖X - Y‖ := by simpa [Real.norm_eq_abs] using hfl X Y
    exact (div_le_div₀ (by positivity) hfl' (by positivity) hden).trans_eq (by ring)

private lemma norm_coord_sub_le (X Y : StateVec N d) (i : Fin N) :
    ‖(particleEquiv N d).symm X i - (particleEquiv N d).symm Y i‖ ≤ ‖X - Y‖ := by
  have hlin : (particleEquiv N d).symm X i - (particleEquiv N d).symm Y i =
      (particleEquiv N d).symm (X - Y) i := by rw [map_sub]; rfl
  rw [hlin]
  exact norm_particleEquiv_symm_apply_le N d (X - Y) i

private lemma isBddLip_gaussKernel {ε : ℝ} (hε : 0 < ε) (i j : Fin N) :
    IsBddLip (N := N) (d := d)
      (fun X ↦ gaussKernel ε ((particleEquiv N d).symm X i) ((particleEquiv N d).symm X j)) := by
  refine ⟨⟨1, zero_le_one, fun X ↦ ?_⟩,
    ⟨2 * gaussLipConst ε, mul_nonneg (by norm_num) (gaussLipConst_nonneg ε), fun X Y ↦ ?_⟩⟩
  · rw [Real.norm_eq_abs, abs_of_nonneg (gaussKernel_nonneg ε _ _)]
    exact gaussKernel_le_one hε.le _ _
  · rw [Real.norm_eq_abs]
    refine (abs_gaussKernel_sub_le_add hε _ _ _ _).trans ?_
    exact (mul_le_mul_of_nonneg_left
      (add_le_add (norm_coord_sub_le X Y i) (norm_coord_sub_le X Y j))
      (gaussLipConst_nonneg ε)).trans_eq (by ring)

private lemma isBddLip_weightedDisp {ε : ℝ} (hε : 0 < ε) (i j : Fin N) :
    IsBddLip (N := N) (d := d)
      (fun X ↦ weightedDisp ε ((particleEquiv N d).symm X j - (particleEquiv N d).symm X i)) := by
  refine ⟨⟨Real.sqrt (2 * ε) * Real.exp (-(1 / 2)), by positivity, fun X ↦ ?_⟩,
    ⟨2, by norm_num, fun X Y ↦ ?_⟩⟩
  · dsimp only
    rw [weightedDisp_sub_eq, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (gaussKernel_nonneg ε _ _), mul_comm]
    exact norm_mul_gaussKernel_le hε _ _
  · dsimp only
    refine (norm_weightedDisp_sub_le hε _ _).trans ?_
    rw [show ((particleEquiv N d).symm X j - (particleEquiv N d).symm X i) -
        ((particleEquiv N d).symm Y j - (particleEquiv N d).symm Y i) =
        ((particleEquiv N d).symm X j - (particleEquiv N d).symm Y j) -
        ((particleEquiv N d).symm X i - (particleEquiv N d).symm Y i) by abel]
    exact (norm_sub_le _ _).trans ((add_le_add (norm_coord_sub_le X Y j)
      (norm_coord_sub_le X Y i)).trans_eq (by ring))

private lemma isBddLip_empDegree {ε : ℝ} (hε : 0 < ε) (j : Fin N) :
    IsBddLip (N := N) (d := d) (fun X ↦ empDegree ε ((particleEquiv N d).symm X) j) := by
  rw [show (fun X : StateVec N d ↦ empDegree ε ((particleEquiv N d).symm X) j) =
      fun X ↦ ∑ l : Fin N, gaussKernel ε ((particleEquiv N d).symm X j)
        ((particleEquiv N d).symm X l) from funext fun X ↦ empDegree_apply ε _ j]
  exact isBddLip_sum Finset.univ fun l _ ↦ isBddLip_gaussKernel hε j l

private lemma isBddLip_inv_sqrt_empDegree {ε : ℝ} (hε : 0 < ε) (j : Fin N) :
    IsBddLip (N := N) (d := d)
      (fun X ↦ (Real.sqrt (empDegree ε ((particleEquiv N d).symm X) j))⁻¹) :=
  isBddLip_inv zero_lt_one
    (fun X ↦ by simpa using Real.sqrt_le_sqrt (one_le_empDegree ε ((particleEquiv N d).symm X) j))
    (isBddLip_sqrt zero_lt_one (fun X ↦ one_le_empDegree ε _ j) (isBddLip_empDegree hε j)).2

private lemma isBddLip_qTilde {ε : ℝ} (hε : 0 < ε) (i j : Fin N) :
    IsBddLip (N := N) (d := d) (fun X ↦ qTilde ε ((particleEquiv N d).symm X) i j) := by
  rw [show (fun X : StateVec N d ↦ qTilde ε ((particleEquiv N d).symm X) i j) =
      fun X ↦ gaussKernel ε ((particleEquiv N d).symm X i) ((particleEquiv N d).symm X j) *
        (Real.sqrt (empDegree ε ((particleEquiv N d).symm X) j))⁻¹ from
      funext fun X ↦ by rw [qTilde_apply, div_eq_mul_inv]]
  exact isBddLip_mul (isBddLip_gaussKernel hε i j) (isBddLip_inv_sqrt_empDegree hε j)

private lemma isBddLip_sEps {ε : ℝ} (hε : 0 < ε) (i : Fin N) :
    IsBddLip (N := N) (d := d) (fun X ↦ sEps ε ((particleEquiv N d).symm X) i) := by
  rw [show (fun X : StateVec N d ↦ sEps ε ((particleEquiv N d).symm X) i) =
      fun X ↦ ∑ l : Fin N, qTilde ε ((particleEquiv N d).symm X) i l from
      funext fun X ↦ sEps_apply ε _ i]
  exact isBddLip_sum Finset.univ fun l _ ↦ isBddLip_qTilde hε i l

private lemma isBddLip_inv_sEps {ε : ℝ} (hε : 0 < ε) (i : Fin N) :
    IsBddLip (N := N) (d := d) (fun X ↦ (sEps ε ((particleEquiv N d).symm X) i)⁻¹) :=
  isBddLip_inv (inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Fin.pos i))))
    (fun _ ↦ inv_sqrt_le_sEps hε.le _ i) (isBddLip_sEps hε i).2

private lemma isBddLip_markovMat {ε : ℝ} (hε : 0 < ε) (i j : Fin N) :
    IsBddLip (N := N) (d := d) (fun X ↦ markovMat ε ((particleEquiv N d).symm X) i j) := by
  rw [show (fun X : StateVec N d ↦ markovMat ε ((particleEquiv N d).symm X) i j) =
      fun X ↦ qTilde ε ((particleEquiv N d).symm X) i j *
        (sEps ε ((particleEquiv N d).symm X) i)⁻¹ from
      funext fun X ↦ by rw [markovMat_apply, div_eq_mul_inv]]
  exact isBddLip_mul (isBddLip_qTilde hε i j) (isBddLip_inv_sEps hε i)

private lemma isBddLip_markovMat_pow {ε : ℝ} (hε : 0 < ε) (n : ℕ) (i j : Fin N) :
    IsBddLip (N := N) (d := d) (fun X ↦ ((markovMat ε ((particleEquiv N d).symm X)) ^ n) i j) := by
  induction n generalizing i j with
  | zero =>
    rw [show (fun X : StateVec N d ↦ ((markovMat ε ((particleEquiv N d).symm X)) ^ 0) i j) =
        fun _ ↦ (1 : Matrix (Fin N) (Fin N) ℝ) i j from funext fun _ ↦ by simp]
    exact isBddLip_const _
  | succ n ih =>
    rw [show (fun X : StateVec N d ↦ ((markovMat ε ((particleEquiv N d).symm X)) ^ (n + 1)) i j) =
        fun X ↦ ∑ k : Fin N, markovMat ε ((particleEquiv N d).symm X) i k *
          ((markovMat ε ((particleEquiv N d).symm X)) ^ n) k j from
        funext fun X ↦ by rw [pow_succ', Matrix.mul_apply]]
    exact isBddLip_sum Finset.univ fun k _ ↦ isBddLip_mul (isBddLip_markovMat hε i k) (ih k j)

private lemma isBddLip_statDist [NeZero N] {ε : ℝ} (hε : 0 < ε) (i : Fin N) :
    IsBddLip (N := N) (d := d) (fun X ↦ statDist ε ((particleEquiv N d).symm X) i) := by
  have hwt (j : Fin N) : IsBddLip (N := N) (d := d)
      (fun X ↦ sEps ε ((particleEquiv N d).symm X) j /
        Real.sqrt (empDegree ε ((particleEquiv N d).symm X) j)) := by
    rw [show (fun X : StateVec N d ↦ sEps ε ((particleEquiv N d).symm X) j /
          Real.sqrt (empDegree ε ((particleEquiv N d).symm X) j)) =
        fun X ↦ sEps ε ((particleEquiv N d).symm X) j *
          (Real.sqrt (empDegree ε ((particleEquiv N d).symm X) j))⁻¹ from
        funext fun _ ↦ div_eq_mul_inv _ _]
    exact isBddLip_mul (isBddLip_sEps hε j) (isBddLip_inv_sqrt_empDegree hε j)
  have hden := isBddLip_sum Finset.univ fun j _ ↦ hwt j
  have hlo : ∀ X : StateVec N d, (1 : ℝ) ≤
      ∑ j : Fin N, sEps ε ((particleEquiv N d).symm X) j /
        Real.sqrt (empDegree ε ((particleEquiv N d).symm X) j) := fun X ↦ by
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
    have hterm : ∀ j : Fin N, (N : ℝ)⁻¹ ≤
        sEps ε ((particleEquiv N d).symm X) j /
          Real.sqrt (empDegree ε ((particleEquiv N d).symm X) j) := fun j ↦ by
      have hs := inv_sqrt_le_sEps hε.le ((particleEquiv N d).symm X) j
      have hd := Real.sqrt_le_sqrt (empDegree_le_card hε.le ((particleEquiv N d).symm X) j)
      have hdpos : 0 < Real.sqrt (empDegree ε ((particleEquiv N d).symm X) j) :=
        Real.sqrt_pos.mpr (empDegree_pos ε _ j)
      have hsqN : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
        Real.mul_self_sqrt hNpos.le
      calc (N : ℝ)⁻¹
          = (Real.sqrt (N : ℝ))⁻¹ / Real.sqrt (N : ℝ) := by
            rw [div_eq_mul_inv, ← mul_inv, hsqN]
        _ ≤ sEps ε ((particleEquiv N d).symm X) j / Real.sqrt (N : ℝ) :=
            div_le_div_of_nonneg_right hs (Real.sqrt_nonneg _)
        _ ≤ sEps ε ((particleEquiv N d).symm X) j /
              Real.sqrt (empDegree ε ((particleEquiv N d).symm X) j) :=
            div_le_div_of_nonneg_left (sEps_pos ε _ j).le hdpos hd
    calc (1 : ℝ) = ∑ _j : Fin N, (N : ℝ)⁻¹ := by simp [hNpos.ne']
      _ ≤ ∑ j : Fin N, sEps ε ((particleEquiv N d).symm X) j /
            Real.sqrt (empDegree ε ((particleEquiv N d).symm X) j) :=
          Finset.sum_le_sum fun j _ ↦ hterm j
  rw [show (fun X : StateVec N d ↦ statDist ε ((particleEquiv N d).symm X) i) =
      fun X ↦ (sEps ε ((particleEquiv N d).symm X) i /
        Real.sqrt (empDegree ε ((particleEquiv N d).symm X) i)) *
        (∑ j : Fin N, sEps ε ((particleEquiv N d).symm X) j /
          Real.sqrt (empDegree ε ((particleEquiv N d).symm X) j))⁻¹ from
      funext fun X ↦ by rw [statDist_apply, div_eq_mul_inv]]
  exact isBddLip_mul (hwt i) (isBddLip_inv zero_lt_one hlo hden.2)

private lemma isBddLip_h_coord {L_h M_h : ℝ} (hLh : 0 ≤ L_h) (hMh : 0 ≤ M_h)
    {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_lip : ∀ x y, |h x - h y| ≤ L_h * ‖x - y‖) (hh_bdd : ∀ x, |h x| ≤ M_h) (i : Fin N) :
    IsBddLip (N := N) (d := d) (fun X ↦ h ((particleEquiv N d).symm X i)) :=
  ⟨⟨M_h, hMh, fun X ↦ by simpa [Real.norm_eq_abs] using hh_bdd _⟩,
    ⟨L_h, hLh, fun X Y ↦ by
      rw [Real.norm_eq_abs]
      exact (hh_lip _ _).trans (mul_le_mul_of_nonneg_left (norm_coord_sub_le X Y i) hLh)⟩⟩

private lemma isBddLip_empMeanUnif {L_h M_h : ℝ} (hLh : 0 ≤ L_h) (hMh : 0 ≤ M_h)
    {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_lip : ∀ x y, |h x - h y| ≤ L_h * ‖x - y‖) (hh_bdd : ∀ x, |h x| ≤ M_h) :
    IsBddLip (N := N) (d := d) (fun X ↦ empMeanUnif ((particleEquiv N d).symm X) h) := by
  rw [show (fun X : StateVec N d ↦ empMeanUnif ((particleEquiv N d).symm X) h) =
      fun X ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, h ((particleEquiv N d).symm X i) from
      funext fun X ↦ empMeanUnif_apply _ h]
  exact isBddLip_mul (isBddLip_const _)
    (isBddLip_sum Finset.univ fun i _ ↦ isBddLip_h_coord hLh hMh hh_lip hh_bdd i)

private lemma isBddLip_empMeanPi [NeZero N] {ε L_h M_h : ℝ} (hε : 0 < ε)
    (hLh : 0 ≤ L_h) (hMh : 0 ≤ M_h) {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_lip : ∀ x y, |h x - h y| ≤ L_h * ‖x - y‖) (hh_bdd : ∀ x, |h x| ≤ M_h) :
    IsBddLip (N := N) (d := d) (fun X ↦ empMeanPi ε ((particleEquiv N d).symm X) h) := by
  rw [show (fun X : StateVec N d ↦ empMeanPi ε ((particleEquiv N d).symm X) h) =
      fun X ↦ ∑ i : Fin N, statDist ε ((particleEquiv N d).symm X) i *
        h ((particleEquiv N d).symm X i) from funext fun X ↦ empMeanPi_apply ε _ h]
  exact isBddLip_sum Finset.univ fun i _ ↦
    isBddLip_mul (isBddLip_statDist hε i) (isBddLip_h_coord hLh hMh hh_lip hh_bdd i)

private lemma isBddLip_rIter [NeZero N] {ε L_h M_h : ℝ} (hε : 0 < ε)
    (hLh : 0 ≤ L_h) (hMh : 0 ≤ M_h) {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_lip : ∀ x y, |h x - h y| ≤ L_h * ‖x - y‖) (hh_bdd : ∀ x, |h x| ≤ M_h)
    (L : ℕ) (j : Fin N) :
    IsBddLip (N := N) (d := d) (fun X ↦ rIter ε ((particleEquiv N d).symm X) h L j) := by
  have hch (l : Fin N) : IsBddLip (N := N) (d := d)
      (fun X ↦ centeredHVec ε ((particleEquiv N d).symm X) h l) := by
    rw [show (fun X : StateVec N d ↦ centeredHVec ε ((particleEquiv N d).symm X) h l) =
        fun X ↦ h ((particleEquiv N d).symm X l) - empMeanPi ε ((particleEquiv N d).symm X) h from
        funext fun X ↦ centeredHVec_apply ε _ h l]
    exact isBddLip_sub (isBddLip_h_coord hLh hMh hh_lip hh_bdd l)
      (isBddLip_empMeanPi hε hLh hMh hh_lip hh_bdd)
  have hpow (n : ℕ) : IsBddLip (N := N) (d := d)
      (fun X ↦ ((markovMat ε ((particleEquiv N d).symm X)) ^ n).mulVec
        (centeredHVec ε ((particleEquiv N d).symm X) h) j) := by
    rw [show (fun X : StateVec N d ↦ ((markovMat ε ((particleEquiv N d).symm X)) ^ n).mulVec
          (centeredHVec ε ((particleEquiv N d).symm X) h) j) =
        fun X ↦ ∑ l : Fin N, ((markovMat ε ((particleEquiv N d).symm X)) ^ n) j l *
          centeredHVec ε ((particleEquiv N d).symm X) h l from
        funext fun _ ↦ by rw [Matrix.mulVec, dotProduct]]
    exact isBddLip_sum Finset.univ fun l _ ↦ isBddLip_mul (isBddLip_markovMat_pow hε n j l) (hch l)
  have hphi : IsBddLip (N := N) (d := d)
      (fun X ↦ phiIter ε ((particleEquiv N d).symm X) h L j) := by
    rw [show (fun X : StateVec N d ↦ phiIter ε ((particleEquiv N d).symm X) h L j) =
        fun X ↦ ε * ∑ n ∈ Finset.range (L + 1),
          ((markovMat ε ((particleEquiv N d).symm X)) ^ n).mulVec
            (centeredHVec ε ((particleEquiv N d).symm X) h) j from
        funext fun X ↦ phiIter_apply ε _ h L j]
    exact isBddLip_mul (isBddLip_const ε)
      (isBddLip_sum (Finset.range (L + 1)) fun n _ ↦ hpow n)
  rw [show (fun X : StateVec N d ↦ rIter ε ((particleEquiv N d).symm X) h L j) =
      fun X ↦ phiIter ε ((particleEquiv N d).symm X) h L j +
        ε * h ((particleEquiv N d).symm X j) from funext fun X ↦ rIter_apply ε _ h L j]
  exact isBddLip_add hphi
    (isBddLip_mul (isBddLip_const ε) (isBddLip_h_coord hLh hMh hh_lip hh_bdd j))

private lemma isBddLip_empGainIter_coord [NeZero N] {ε L_h M_h : ℝ} (hε : 0 < ε)
    (hLh : 0 ≤ L_h) (hMh : 0 ≤ M_h) {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_lip : ∀ x y, |h x - h y| ≤ L_h * ‖x - y‖) (hh_bdd : ∀ x, |h x| ≤ M_h)
    (L : ℕ) (i : Fin N) :
    IsBddLip (N := N) (d := d) (fun X ↦ empGainIter ε ((particleEquiv N d).symm X) h L i) := by
  have hfun : (fun X : StateVec N d ↦ empGainIter ε ((particleEquiv N d).symm X) h L i) =
      fun X ↦ (1 / (2 * ε)) • ∑ j : Fin N, ∑ k : Fin N,
        ((sEps ε ((particleEquiv N d).symm X) i)⁻¹ *
          (Real.sqrt (empDegree ε ((particleEquiv N d).symm X) j))⁻¹ *
          markovMat ε ((particleEquiv N d).symm X) i k *
          (rIter ε ((particleEquiv N d).symm X) h L j -
            rIter ε ((particleEquiv N d).symm X) h L k)) •
          weightedDisp ε ((particleEquiv N d).symm X j - (particleEquiv N d).symm X i) := by
    funext X
    rw [empGainIter_apply, empGainOfR_eq_shifted]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [weightedDisp_sub_eq, gaussKernel_symm, smul_smul, markovMat_apply, qTilde_apply]
    congr 1; ring
  rw [hfun]
  refine isBddLip_smul (isBddLip_const _)
    (isBddLip_sum Finset.univ fun j _ ↦ isBddLip_sum Finset.univ fun k _ ↦
      isBddLip_smul ?_ (isBddLip_weightedDisp hε i j))
  exact isBddLip_mul
    (isBddLip_mul (isBddLip_mul (isBddLip_inv_sEps hε i) (isBddLip_inv_sqrt_empDegree hε j))
      (isBddLip_markovMat hε i k))
    (isBddLip_sub (isBddLip_rIter hε hLh hMh hh_lip hh_bdd L j)
      (isBddLip_rIter hε hLh hMh hh_lip hh_bdd L k))

private lemma isGlobLip_particleEquiv {f : StateVec N d → Fin N → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ i : Fin N, IsGlobLip (fun X ↦ f X i)) :
    IsGlobLip (fun X ↦ particleEquiv N d (f X)) := by
  choose C hC hlip using hf
  refine ⟨Real.sqrt (∑ i : Fin N, C i ^ 2), Real.sqrt_nonneg _, fun X Y ↦ ?_⟩
  have hsq : ‖particleEquiv N d (f X) - particleEquiv N d (f Y)‖ ^ 2 ≤
      (Real.sqrt (∑ i : Fin N, C i ^ 2) * ‖X - Y‖) ^ 2 := by
    rw [← map_sub, norm_sq_particleEquiv, mul_pow,
      Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (C i)), Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc ‖(f X - f Y) i‖ ^ 2 = ‖f X i - f Y i‖ ^ 2 := rfl
      _ ≤ (C i * ‖X - Y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hlip i X Y) 2
      _ = C i ^ 2 * ‖X - Y‖ ^ 2 := mul_pow _ _ 2
  nlinarith [norm_nonneg (particleEquiv N d (f X) - particleEquiv N d (f Y)),
    mul_nonneg (Real.sqrt_nonneg (∑ i : Fin N, C i ^ 2)) (norm_nonneg (X - Y))]

/-- **Global Lipschitz regularity of `empGainVecIter`**: for fixed `N ≥ 1`, `L : ℕ`, `ε > 0`, and
globally Lipschitz bounded `h`, the stacked empirical gain map is globally Lipschitz on
`EuclideanSpace ℝ (Fin (N * d))`. -/
theorem exists_lipschitz_empGainVecIter [NeZero N] {ε L_h M_h : ℝ} (hε : 0 < ε)
    (hLh : 0 ≤ L_h) (hMh : 0 ≤ M_h) {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_lip : ∀ x y, |h x - h y| ≤ L_h * ‖x - y‖) (hh_bdd : ∀ x, |h x| ≤ M_h) (L : ℕ) :
    ∃ L_K ≥ 0, ∀ X Y : EuclideanSpace ℝ (Fin (N * d)),
      ‖empGainVecIter ε h L X - empGainVecIter ε h L Y‖ ≤ L_K * ‖X - Y‖ := by
  rw [empGainVecIter_def ε h L]
  exact isGlobLip_particleEquiv fun i ↦ (isBddLip_empGainIter_coord hε hLh hMh hh_lip hh_bdd L i).2

/-- **Global Lipschitz regularity of `empDriftVecIter`**: for fixed `N ≥ 1`, `L : ℕ`, `ε > 0`,
globally Lipschitz `M`, and globally Lipschitz bounded `h`, the stacked empirical drift map is
globally Lipschitz on `EuclideanSpace ℝ (Fin (N * d))`. -/
theorem exists_lipschitz_empDriftVecIter [NeZero N] {ε L_M L_h M_h : ℝ} (hε : 0 < ε)
    (hLM : 0 ≤ L_M) (hLh : 0 ≤ L_h) (hMh : 0 ≤ M_h)
    {M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hM_lip : ∀ x y, ‖M x - M y‖ ≤ L_M * ‖x - y‖)
    {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_lip : ∀ x y, |h x - h y| ≤ L_h * ‖x - y‖) (hh_bdd : ∀ x, |h x| ≤ M_h) (L : ℕ) :
    ∃ L_B ≥ 0, ∀ X Y : EuclideanSpace ℝ (Fin (N * d)),
      ‖empDriftVecIter ε M h L X - empDriftVecIter ε M h L Y‖ ≤ L_B * ‖X - Y‖ := by
  rw [empDriftVecIter_def ε M h L]
  refine isGlobLip_particleEquiv fun i ↦ ?_
  rw [show (fun X : StateVec N d ↦ empDriftIter ε ((particleEquiv N d).symm X) M h L i) =
      fun X ↦ M ((particleEquiv N d).symm X i) -
        ((1 / 2 : ℝ) * (h ((particleEquiv N d).symm X i) +
          empMeanUnif ((particleEquiv N d).symm X) h)) •
          empGainIter ε ((particleEquiv N d).symm X) h L i from
      funext fun X ↦ empDriftIter_apply ε _ M h L i]
  have hM_coord : IsGlobLip (N := N) (d := d) (fun X ↦ M ((particleEquiv N d).symm X i)) :=
    ⟨L_M, hLM, fun X Y ↦
      (hM_lip _ _).trans (mul_le_mul_of_nonneg_left (norm_coord_sub_le X Y i) hLM)⟩
  have hprod := isBddLip_smul
    (isBddLip_mul (isBddLip_const (1 / 2 : ℝ))
      (isBddLip_add (isBddLip_h_coord hLh hMh hh_lip hh_bdd i)
        (isBddLip_empMeanUnif hLh hMh hh_lip hh_bdd)))
    (isBddLip_empGainIter_coord hε hLh hMh hh_lip hh_bdd L i)
  exact isGlobLip_sub hM_coord hprod.2

end GlobalLipschitz

/-! ### Part 3: Main Theorem 1 (Well-Posedness of the Finite-`N` FPF System) -/

section WellPosedness

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- Full drift coefficient `B(X) + h(S_t) • K_ε^{(L)}(X)` of the `N`-particle diffusion map FPF
SDE driven by `dZ_t = h(S_t) dt + dW_t`. -/
def finiteNDrift (ε : ℝ) (M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℕ) (S : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℝ≥0) (ω : Ω) (X : EuclideanSpace ℝ (Fin (N * d))) :
    EuclideanSpace ℝ (Fin (N * d)) :=
  empDriftVecIter ε M h L X + h (S t ω) • empGainVecIter ε h L X

/-- Definitional unfolding of `finiteNDrift`. -/
theorem finiteNDrift_def (ε : ℝ) (M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℕ) (S : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) :
    finiteNDrift (N := N) ε M h L S =
      fun t ω X ↦ empDriftVecIter ε M h L X + h (S t ω) • empGainVecIter ε h L X := by rfl

/-- Pointwise evaluation of `finiteNDrift`. -/
@[simp] theorem finiteNDrift_apply (ε : ℝ)
    (M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℕ) (S : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℝ≥0) (ω : Ω) (X : EuclideanSpace ℝ (Fin (N * d))) :
    finiteNDrift ε M h L S t ω X =
      empDriftVecIter ε M h L X + h (S t ω) • empGainVecIter ε h L X := by rfl

/-- Diffusion coefficient `K_ε^{(L)}(X)` of the `N`-particle diffusion map FPF SDE. -/
def finiteNDiffusion (ε : ℝ) (h : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℕ)
    (_t : ℝ≥0) (_ω : Ω) (X : EuclideanSpace ℝ (Fin (N * d))) :
    EuclideanSpace ℝ (Fin (N * d)) :=
  empGainVecIter ε h L X

/-- Definitional unfolding of `finiteNDiffusion`. -/
theorem finiteNDiffusion_def (ε : ℝ) (h : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℕ) :
    finiteNDiffusion (N := N) (Ω := Ω) ε h L = fun _ _ X ↦ empGainVecIter ε h L X := by rfl

/-- Pointwise evaluation of `finiteNDiffusion`. -/
@[simp] theorem finiteNDiffusion_apply (ε : ℝ) (h : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℕ)
    (t : ℝ≥0) (ω : Ω) (X : EuclideanSpace ℝ (Fin (N * d))) :
    finiteNDiffusion ε h L t ω X = empGainVecIter ε h L X := by rfl

/-- Uniform-in-`(t, ω)` global Lipschitz regularity of `finiteNDrift`. -/
theorem exists_lipschitz_finiteNDrift [NeZero N] {ε L_M L_h M_h : ℝ} (hε : 0 < ε)
    (hLM : 0 ≤ L_M) (hLh : 0 ≤ L_h) (hMh : 0 ≤ M_h)
    {M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hM_lip : ∀ x y, ‖M x - M y‖ ≤ L_M * ‖x - y‖)
    {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_lip : ∀ x y, |h x - h y| ≤ L_h * ‖x - y‖) (hh_bdd : ∀ x, |h x| ≤ M_h)
    (L : ℕ) (S : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) :
    ∃ L_b ≥ 0, ∀ t ω (X Y : EuclideanSpace ℝ (Fin (N * d))),
      ‖finiteNDrift ε M h L S t ω X - finiteNDrift ε M h L S t ω Y‖ ≤ L_b * ‖X - Y‖ := by
  obtain ⟨L_B, hLB, hB_lip⟩ := exists_lipschitz_empDriftVecIter (N := N) hε hLM hLh hMh hM_lip
    hh_lip hh_bdd L
  obtain ⟨L_K, hLK, hK_lip⟩ := exists_lipschitz_empGainVecIter (N := N) hε hLh hMh hh_lip hh_bdd L
  refine ⟨L_B + M_h * L_K, by positivity, fun t ω X Y ↦ ?_⟩
  rw [finiteNDrift_apply, finiteNDrift_apply,
    show (empDriftVecIter ε M h L X + h (S t ω) • empGainVecIter ε h L X) -
        (empDriftVecIter ε M h L Y + h (S t ω) • empGainVecIter ε h L Y) =
        (empDriftVecIter ε M h L X - empDriftVecIter ε M h L Y) +
          h (S t ω) • (empGainVecIter ε h L X - empGainVecIter ε h L Y) by rw [smul_sub]; abel]
  have htri := norm_add_le (empDriftVecIter ε M h L X - empDriftVecIter ε M h L Y)
    (h (S t ω) • (empGainVecIter ε h L X - empGainVecIter ε h L Y))
  rw [norm_smul, Real.norm_eq_abs] at htri
  exact htri.trans ((add_le_add (hB_lip X Y)
    (mul_le_mul (hh_bdd _) (hK_lip X Y) (norm_nonneg _) hMh)).trans_eq (by ring))

/-- Strong solution predicate for the `L`-iterate `N`-particle diffusion map FPF SDE
`dX_t = (B(X_t) + h(S_t) • K_ε^{(L)}(X_t)) dt + dV_t + K_ε^{(L)}(X_t) dW_t`. -/
def SolvesFiniteNFPF (hW : IsFilteredPreBrownianReal ℱ W P)
    (ε : ℝ) (M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℕ)
    (S : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin (N * d)))
    (X₀ : Ω → EuclideanSpace ℝ (Fin (N * d)))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin (N * d))) : Prop :=
  SolvesItoSDE hW (finiteNDrift ε M h L S) (finiteNDiffusion ε h L) V X₀ X

/-- Definitional unfolding of `SolvesFiniteNFPF`. -/
theorem solvesFiniteNFPF_def (hW : IsFilteredPreBrownianReal ℱ W P)
    (ε : ℝ) (M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℕ)
    (S : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin (N * d)))
    (X₀ : Ω → EuclideanSpace ℝ (Fin (N * d))) :
    SolvesFiniteNFPF hW ε M h L S V X₀ =
      SolvesItoSDE hW (finiteNDrift ε M h L S) (finiteNDiffusion ε h L) V X₀ := by rfl

/-- Characterization of `SolvesFiniteNFPF` via `SolvesItoSDE`. -/
@[simp] theorem solvesFiniteNFPF_iff {hW : IsFilteredPreBrownianReal ℱ W P}
    {ε : ℝ} {M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℕ}
    {S : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin (N * d))}
    {X₀ : Ω → EuclideanSpace ℝ (Fin (N * d))}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin (N * d))} :
    SolvesFiniteNFPF hW ε M h L S V X₀ X ↔
      SolvesItoSDE hW (finiteNDrift ε M h L S) (finiteNDiffusion ε h L) V X₀ X := by rfl

private lemma continuous_of_lip_real {L_h : ℝ} (hLh : 0 ≤ L_h)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh_lip : ∀ x y, |h x - h y| ≤ L_h * ‖x - y‖) :
    Continuous h := by
  rw [Metric.continuous_iff]
  intro x δ hδ
  refine ⟨δ / (L_h + 1), by positivity, fun y hy ↦ ?_⟩
  rw [Real.dist_eq]; rw [dist_eq_norm] at hy
  have h1 := hh_lip y x
  have h2 : (L_h + 1) * ‖y - x‖ < δ :=
    (mul_lt_mul_of_pos_left hy (by positivity)).trans_eq (mul_div_cancel₀ δ (by positivity))
  nlinarith [norm_nonneg (y - x)]

/-- **Main Theorem 1 (Well-posedness of the finite-`N` diffusion map FPF system)**:
for fixed `N ≥ 1`, `L : ℕ`, `ε > 0`, globally Lipschitz `M`, and globally Lipschitz bounded `h`,
the `N`-particle diffusion map FPF system admits a unique strong solution up to
`P`-indistinguishability. -/
theorem theorem_wellposed_finiteN [NeZero N]
    (hW : IsFilteredPreBrownianReal ℱ W P) (hWc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {ε L_M L_h M_h : ℝ} (hε : 0 < ε) (hLM : 0 ≤ L_M) (hLh : 0 ≤ L_h) (hMh : 0 ≤ M_h)
    {M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hM_lip : ∀ x y, ‖M x - M y‖ ≤ L_M * ‖x - y‖)
    {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_lip : ∀ x y, |h x - h y| ≤ L_h * ‖x - y‖) (hh_bdd : ∀ x, |h x| ≤ M_h)
    (L : ℕ) {S : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hS_sa : StronglyAdapted ℱ S) (hS_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ S t ω))
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin (N * d))}
    (hV_sa : StronglyAdapted ℱ V) (hV_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ V t ω))
    (hV_lp : ∀ T : ℝ≥0, MemLp (fun ω ↦ sSup ((fun s ↦ ‖V s ω‖) '' Set.Icc 0 T)) 2 P)
    {X₀ : Ω → EuclideanSpace ℝ (Fin (N * d))}
    (hX₀_meas : StronglyMeasurable[ℱ 0] X₀) (hX₀_lp : MemLp X₀ 2 P) :
    ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin (N * d)),
      SolvesFiniteNFPF hW ε M h L S V X₀ X ∧
      ∀ Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin (N * d)),
        SolvesFiniteNFPF hW ε M h L S V X₀ Y → Y ≡ᵐ[P] X := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hh_cont : Continuous h := continuous_of_lip_real hLh hh_lip
  obtain ⟨L_b, hLb, hb_lip⟩ :=
    exists_lipschitz_finiteNDrift (N := N) hε hLM hLh hMh hM_lip hh_lip hh_bdd L S
  obtain ⟨L_K, hLK, hK_lip⟩ :=
    exists_lipschitz_empGainVecIter (N := N) hε hLh hMh hh_lip hh_bdd L
  have hb_sa (x : StateVec N d) :
      StronglyAdapted ℱ (fun t ω ↦ finiteNDrift ε M h L S t ω x) := fun t ↦ by
    change StronglyMeasurable[ℱ t] (fun ω ↦ finiteNDrift ε M h L S t ω x)
    rw [show (fun ω ↦ finiteNDrift ε M h L S t ω x) =
        fun ω ↦ empDriftVecIter ε M h L x + h (S t ω) • empGainVecIter ε h L x from
        funext fun ω ↦ finiteNDrift_apply ε M h L S t ω x]
    exact stronglyMeasurable_const.add
      ((hh_cont.comp_stronglyMeasurable (hS_sa t)).smul stronglyMeasurable_const)
  have hb_cont (x : StateVec N d) :
      ∀ᵐ ω ∂P, Continuous (fun t ↦ finiteNDrift ε M h L S t ω x) := by
    filter_upwards [hS_cont] with ω hω
    rw [show (fun t ↦ finiteNDrift ε M h L S t ω x) =
        fun t ↦ empDriftVecIter ε M h L x + h (S t ω) • empGainVecIter ε h L x from
        funext fun t ↦ finiteNDrift_apply ε M h L S t ω x]
    exact continuous_const.add ((hh_cont.comp hω).smul continuous_const)
  have hσ_pred (x : StateVec N d) :
      IsStronglyPredictable ℱ (fun t ω ↦ finiteNDiffusion ε h L t ω x) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    change StronglyMeasurable (fun p : ℝ≥0 × Ω ↦ finiteNDiffusion ε h L p.1 p.2 x)
    rw [show (fun p : ℝ≥0 × Ω ↦ finiteNDiffusion ε h L p.1 p.2 x) =
        fun _ ↦ empGainVecIter ε h L x from funext fun _ ↦ finiteNDiffusion_apply ε h L _ _ x]
    exact stronglyMeasurable_const
  have hσ_lip : ∀ t (ω : Ω) (x y : StateVec N d),
      ‖finiteNDiffusion ε h L t ω x - finiteNDiffusion ε h L t ω y‖ ≤ L_K * ‖x - y‖ :=
    fun t ω x y ↦ by simpa only [finiteNDiffusion_apply] using hK_lip x y
  have hb₀_lp (T : ℝ≥0) :
      MemLp (fun p : ℝ≥0 × Ω ↦ ‖finiteNDrift (N := N) ε M h L S p.1 p.2 0‖) 2
        ((timeMeasure T).prod P) := by
    have hS_prod : AEStronglyMeasurable (Function.uncurry S) ((timeMeasure T).prod P) := by
      obtain ⟨S', hS'_pred, hS'_ind⟩ :=
        hS_sa.exists_isStronglyPredictable_indist_of_ae_isLeftContinuous
          (hS_cont.mono fun _ hω ↦ hω.isLeftContinuous)
      refine (hS'_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable.congr ?_
      exact ((Measure.quasiMeasurePreserving_snd (μ := timeMeasure T)
        (ν := P)).ae hS'_ind).mono fun p hp ↦ hp p.1
    have haesm : AEStronglyMeasurable
        (fun p : ℝ≥0 × Ω ↦ ‖finiteNDrift (N := N) ε M h L S p.1 p.2 0‖)
        ((timeMeasure T).prod P) := by
      rw [show (fun p : ℝ≥0 × Ω ↦ ‖finiteNDrift (N := N) ε M h L S p.1 p.2 0‖) =
          fun p ↦ ‖empDriftVecIter (N := N) ε M h L 0 +
            h (Function.uncurry S p) • empGainVecIter (N := N) ε h L 0‖ from
          funext fun p ↦ by rw [finiteNDrift_apply, Function.uncurry_apply_pair]]
      exact (aestronglyMeasurable_const.add
        ((hh_cont.comp_aestronglyMeasurable hS_prod).smul aestronglyMeasurable_const)).norm
    refine (memLp_const (‖empDriftVecIter (N := N) ε M h L 0‖ +
        M_h * ‖empGainVecIter (N := N) ε h L 0‖)).mono'
      haesm (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _), finiteNDrift_apply]
    have htri := norm_add_le (empDriftVecIter (N := N) ε M h L 0)
      (h (S p.1 p.2) • empGainVecIter (N := N) ε h L 0)
    rw [norm_smul, Real.norm_eq_abs] at htri
    exact htri.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hh_bdd _) (norm_nonneg _)))
  have hσ₀_lp (T : ℝ≥0) :
      MemLp (fun p : ℝ≥0 × Ω ↦ ‖finiteNDiffusion (N := N) ε h L p.1 p.2 0‖) 2
        ((timeMeasure T).prod P) := by
    rw [show (fun p : ℝ≥0 × Ω ↦ ‖finiteNDiffusion (N := N) ε h L p.1 p.2 0‖) =
        fun _ ↦ ‖empGainVecIter (N := N) ε h L 0‖ from
        funext fun p ↦ by rw [finiteNDiffusion_apply]]
    exact memLp_const _
  simpa only [solvesFiniteNFPF_iff] using
    existsUnique_solvesItoSDE_of_lipschitz_of_ae_continuous hW hWc hX₀_meas hX₀_lp
      hV_sa hV_cont hV_lp hb_sa hb_cont hσ_pred hLb hLK hb_lip hσ_lip hb₀_lp hσ₀_lp

/-- Continuous linear projection extracting the `i`-th particle from a stacked state vector. -/
private def particleProj (N d : ℕ) (i : Fin N) :
    EuclideanSpace ℝ (Fin (N * d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) i).comp
    (particleEquiv N d).symm.toContinuousLinearMap

private lemma particleProj_apply (i : Fin N) (v : EuclideanSpace ℝ (Fin (N * d))) :
    particleProj N d i v = (particleEquiv N d).symm v i := rfl

private lemma particleProj_particleEquiv (i : Fin N) (v : Fin N → EuclideanSpace ℝ (Fin d)) :
    particleProj N d i (particleEquiv N d v) = v i := by
  rw [particleProj_apply, ContinuousLinearEquiv.symm_apply_apply]

/-- **Particle-wise integral equation equivalence**: `X` solves the stacked finite-`N` FPF SDE
`SolvesFiniteNFPF` if and only if it satisfies the regularity conditions and every particle
`X^i_t = (particleEquiv N d).symm (X t ω) i` satisfies the coordinatewise integral form of the
interacting particle system `dX_t^i = M(X_t^i) dt + dV_t^i + K_ε^{(L)}(X_t^i, ρ_t^N)
(dZ_t - (1/2)(h(X_t^i) + \hat{h}_t^N) dt)` with `dZ_t = h(S_t) dt + dW_t`. -/
theorem solvesFiniteNFPF_iff_particle_eq_ae (hW : IsFilteredPreBrownianReal ℱ W P)
    {ε : ℝ} {M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℕ}
    {S : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin (N * d))}
    {X₀ : Ω → EuclideanSpace ℝ (Fin (N * d))}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin (N * d))} :
    SolvesFiniteNFPF hW ε M h L S V X₀ X ↔
      StronglyAdapted ℱ X ∧ (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) ∧
      (∀ T : ℝ≥0, MemLp (fun ω ↦ sSup ((fun s ↦ ‖X s ω‖) '' Set.Icc 0 T)) 2 P) ∧
      BrownianIntegrableVec ℱ P (fun t ω ↦ empGainVecIter ε h L (X t ω)) ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        IntervalIntegrable (fun s : ℝ ↦ finiteNDrift ε M h L S s.toNNReal ω (X s.toNNReal ω))
          volume 0 (t : ℝ)) ∧
      (∀ᵐ ω ∂P, ∀ (t : ℝ≥0) (i : Fin N),
        (particleEquiv N d).symm (X t ω) i =
          (particleEquiv N d).symm (X₀ ω) i +
          (∫ s in (0 : ℝ)..(t : ℝ),
            (M ((particleEquiv N d).symm (X s.toNNReal ω) i) +
              (h (S s.toNNReal ω) - (1 / 2 : ℝ) * (h ((particleEquiv N d).symm (X s.toNNReal ω) i) +
                empMeanUnif ((particleEquiv N d).symm (X s.toNNReal ω)) h)) •
              empGainIter ε ((particleEquiv N d).symm (X s.toNNReal ω)) h L i)) +
          ((particleEquiv N d).symm (V t ω) i - (particleEquiv N d).symm (V 0 ω) i) +
          itoIntegralVec hW
            (fun s ω' ↦ empGainIter ε ((particleEquiv N d).symm (X s ω')) h L i) t ω) := by
  have hproj_rhs {ω : Ω} {t : ℝ≥0}
      (hint : IntervalIntegrable
        (fun s : ℝ ↦ finiteNDrift ε M h L S s.toNNReal ω (X s.toNNReal ω)) volume 0 (t : ℝ))
      (i : Fin N) :
      particleProj N d i
        (X₀ ω + (∫ s in (0 : ℝ)..(t : ℝ), finiteNDrift ε M h L S s.toNNReal ω (X s.toNNReal ω)) +
          (V t ω - V 0 ω) +
          itoIntegralVec hW (fun s ω' ↦ finiteNDiffusion ε h L s ω' (X s ω')) t ω) =
        (particleEquiv N d).symm (X₀ ω) i +
          (∫ s in (0 : ℝ)..(t : ℝ),
            (M ((particleEquiv N d).symm (X s.toNNReal ω) i) +
              (h (S s.toNNReal ω) - (1 / 2 : ℝ) * (h ((particleEquiv N d).symm (X s.toNNReal ω) i) +
                empMeanUnif ((particleEquiv N d).symm (X s.toNNReal ω)) h)) •
              empGainIter ε ((particleEquiv N d).symm (X s.toNNReal ω)) h L i)) +
          ((particleEquiv N d).symm (V t ω) i - (particleEquiv N d).symm (V 0 ω) i) +
          itoIntegralVec hW
            (fun s ω' ↦ empGainIter ε ((particleEquiv N d).symm (X s ω')) h L i) t ω := by
    have hito : particleProj N d i
        (itoIntegralVec hW (fun s ω' ↦ finiteNDiffusion ε h L s ω' (X s ω')) t ω) =
        itoIntegralVec hW
          (fun s ω' ↦ empGainIter ε ((particleEquiv N d).symm (X s ω')) h L i) t ω := by
      ext j
      rw [particleProj_apply, particleEquiv_symm_apply, itoIntegralVec_apply_coord,
        itoIntegralVec_apply_coord,
        show (fun s ω' ↦ finiteNDiffusion ε h L s ω' (X s ω') (finProdFinEquiv (i, j))) =
          fun s ω' ↦ empGainIter ε ((particleEquiv N d).symm (X s ω')) h L i j from by
          ext s ω'; rw [finiteNDiffusion_apply, empGainVecIter_apply, particleEquiv_apply_coord]]
    have hdrift : (∫ s in (0 : ℝ)..(t : ℝ),
        particleProj N d i (finiteNDrift ε M h L S s.toNNReal ω (X s.toNNReal ω))) =
        ∫ s in (0 : ℝ)..(t : ℝ),
          (M ((particleEquiv N d).symm (X s.toNNReal ω) i) +
            (h (S s.toNNReal ω) - (1 / 2 : ℝ) * (h ((particleEquiv N d).symm (X s.toNNReal ω) i) +
              empMeanUnif ((particleEquiv N d).symm (X s.toNNReal ω)) h)) •
            empGainIter ε ((particleEquiv N d).symm (X s.toNNReal ω)) h L i) :=
      intervalIntegral.integral_congr fun s _ ↦ by
        rw [finiteNDrift_apply, map_add, map_smul, empDriftVecIter_apply, empGainVecIter_apply,
          particleProj_particleEquiv, particleProj_particleEquiv, empDriftIter_apply, sub_smul]
        abel
    simp only [map_add, map_sub]
    rw [← (particleProj N d i).intervalIntegral_comp_comm hint, hdrift, hito]; rfl
  rw [solvesFiniteNFPF_iff, solvesItoSDE_iff]
  have hbi_iff :
      BrownianIntegrableVec ℱ P (fun t ω ↦ finiteNDiffusion ε h L t ω (X t ω)) ↔
        BrownianIntegrableVec ℱ P (fun t ω ↦ empGainVecIter ε h L (X t ω)) := by
    simp only [finiteNDiffusion_apply]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨h1, h2, h3, hbi_iff.mp h4, h5, ?_⟩
    filter_upwards [h5, h6] with ω h5ω h6ω t i
    exact (congrArg (particleProj N d i) (h6ω t)).trans (hproj_rhs (h5ω t) i)
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨h1, h2, h3, hbi_iff.mpr h4, h5, ?_⟩
    filter_upwards [h5, h6] with ω h5ω h6ω t
    apply (particleEquiv N d).symm.injective
    ext i j
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v j) (h6ω t i)
    have hr := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v j) (hproj_rhs (h5ω t) i)
    exact hi.trans hr.symm

end WellPosedness

/-! ### Part 4: Intended-Domain Non-Vacuity Witness on Canonical Wiener Space -/

section WienerWitness

/-- **Non-degenerate canonical Wiener witness for Theorem 1**: on the canonical glued Wiener
probability space with `d = 1`, `N = 2`, `L = 1`, `ε = 1`, linear restoring drift `M x = -x`,
bounded globally Lipschitz nonlinear observation `h x = Real.sin (x 0)`, adapted Brownian-driven
signal `S_t = W_t`, zero particle noise `V = 0`, and distinct initial particles `(0, 1)`, the
finite-`N` FPF system admits a unique strong solution `X`, and `0` is not a solution. -/
theorem exists_finiteNFPF_wiener_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ) (_ : @IsProbabilityMeasure Ω mΩ P)
      (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (hW : IsFilteredPreBrownianReal ℱ W P)
      (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin (2 * 1))),
      Nontrivial Ω ∧ (∀ ω, Continuous (fun t ↦ W t ω)) ∧
      let M : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ -x
      let h : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ Real.sin (x 0)
      let S : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1) :=
        fun t ω ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ W t ω)
      let x₀ : EuclideanSpace ℝ (Fin (2 * 1)) :=
        particleEquiv 2 1 (fun i ↦ if i = 0 then 0 else WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))
      SolvesFiniteNFPF hW 1 M h 1 S 0 (fun _ ↦ x₀) X ∧
      (∀ Y, SolvesFiniteNFPF hW 1 M h 1 S 0 (fun _ ↦ x₀) Y → Y ≡ᵐ[P] X) ∧
      ¬ SolvesFiniteNFPF hW 1 M h 1 S 0 (fun _ ↦ x₀) 0 := by
  let hm (t : ℝ≥0) := (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ := Filtration.natural gluedWienerProcess hm
  let hW := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
  let M : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ -x
  let h : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ Real.sin (x 0)
  let S : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → EuclideanSpace ℝ (Fin 1) :=
    fun t ω ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ gluedWienerProcess t ω)
  let x₀ : EuclideanSpace ℝ (Fin (2 * 1)) :=
    particleEquiv 2 1 (fun i ↦ if i = 0 then 0 else WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))
  have hnt : Nontrivial (ℕ → C(unitInterval, ℝ)) :=
    ⟨0, fun _ ↦ ContinuousMap.const unitInterval 1,
      fun heq ↦ zero_ne_one (congrArg (fun f : ℕ → C(unitInterval, ℝ) ↦ f 0 0) heq)⟩
  have hM_lip : ∀ x y : EuclideanSpace ℝ (Fin 1), ‖M x - M y‖ ≤ 1 * ‖x - y‖ := fun x y ↦ by
    dsimp only [M]; rw [show -x - -y = -(x - y) by abel, norm_neg, one_mul]
  have hh_lip : ∀ x y : EuclideanSpace ℝ (Fin 1), |h x - h y| ≤ 1 * ‖x - y‖ := fun x y ↦ by
    dsimp only [h]; rw [one_mul]
    calc |Real.sin (x 0) - Real.sin (y 0)| ≤ |x 0 - y 0| := Real.abs_sin_sub_sin_le (x 0) (y 0)
      _ = ‖(x - y) 0‖ := rfl
      _ ≤ ‖x - y‖ := PiLp.norm_apply_le (x - y) 0
  have hh_bdd : ∀ x : EuclideanSpace ℝ (Fin 1), |h x| ≤ 1 := fun x ↦ Real.abs_sin_le_one (x 0)
  have hS_sa : StronglyAdapted ℱ S := fun t ↦
    ((PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
      (continuous_pi fun _ ↦ continuous_id)).comp_stronglyMeasurable
      (hW.adapted t).stronglyMeasurable
  have hS_cont : ∀ᵐ ω ∂stdWienerInfinitePi, Continuous (fun t ↦ S t ω) :=
    Filter.Eventually.of_forall fun ω ↦
      ((PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
        (continuous_pi fun _ ↦ continuous_id)).comp (continuous_gluedWienerProcess ω)
  have hV_lp (T : ℝ≥0) :
      MemLp (fun _ : ℕ → C(unitInterval, ℝ) ↦
        sSup ((fun s : ℝ≥0 ↦ ‖(0 : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) →
          EuclideanSpace ℝ (Fin (2 * 1))) s 0‖) '' Set.Icc 0 T)) 2 stdWienerInfinitePi := by
    have himg : ((fun _ : ℝ≥0 ↦ (0 : ℝ)) '' Set.Icc (0 : ℝ≥0) T) = {0} :=
      (Set.nonempty_Icc.mpr (zero_le : (0 : ℝ≥0) ≤ T)).image_const 0
    have hfun : (fun _ : ℕ → C(unitInterval, ℝ) ↦
        sSup ((fun s : ℝ≥0 ↦ ‖(0 : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) →
          EuclideanSpace ℝ (Fin (2 * 1))) s 0‖) '' Set.Icc 0 T)) = fun _ ↦ (0 : ℝ) := by
      ext _; simp [himg]
    rw [hfun]; exact memLp_const 0
  obtain ⟨X, hX, huniq⟩ := theorem_wellposed_finiteN (N := 2) (d := 1) hW
    (Filter.Eventually.of_forall continuous_gluedWienerProcess) zero_lt_one zero_le_one zero_le_one
    zero_le_one hM_lip hh_lip hh_bdd 1 hS_sa hS_cont
    (fun _ ↦ stronglyMeasurable_const) (Filter.Eventually.of_forall fun _ ↦ continuous_const)
    hV_lp stronglyMeasurable_const (memLp_const x₀)
  refine ⟨ℕ → C(unitInterval, ℝ), inferInstance, stdWienerInfinitePi, inferInstance, ℱ,
    gluedWienerProcess, hW, X, hnt, continuous_gluedWienerProcess, hX, huniq, fun h0 ↦ ?_⟩
  rw [solvesFiniteNFPF_iff, solvesItoSDE_iff] at h0
  have h0_eq :
      (0 : (ℕ → C(unitInterval, ℝ)) → EuclideanSpace ℝ (Fin (2 * 1))) =ᵐ[stdWienerInfinitePi]
        fun _ ↦ x₀ := by
    filter_upwards [h0.2.2.2.2.2, itoIntegralVec_zero_ae_eq hW
        (Filter.Eventually.of_forall continuous_gluedWienerProcess) h0.2.2.2.1] with ω hω hI0
    have h0' := hω 0
    simp only [Pi.zero_apply, NNReal.coe_zero, intervalIntegral.integral_same, add_zero,
      sub_self] at h0' hI0
    rwa [hI0, add_zero] at h0'
  obtain ⟨ω, hω⟩ := h0_eq.exists
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin (2 * 1)) ↦ v (finProdFinEquiv (1, 0))) hω
  simp only [Pi.zero_apply, PiLp.zero_apply, x₀, particleEquiv_apply_coord] at hcoord
  norm_num at hcoord

end WienerWitness

end
end

end Papers.arxiv_2109_02761

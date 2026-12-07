module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongming Chen, Chen Ling, Liqun Qi, Hong
   Yan, "A regularization-patching dual quaternion optimization method for solving the hand-eye
   calibration problem", arXiv:2209.07870 (v1), https://arxiv.org/abs/2209.07870. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_07870.QuaternionMatrices

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counterexample to Maximization Sense in Equation (31)

In `Hand-eye-calibration.tex` (lines 642–648), the text preceding Equation (31)
states that once the optimal standard parts `(x_st, z_st)` are determined, `(x_I, z_I)` are
chosen on the orthogonal subspace `x_stᵀ x_I = 0`, `z_stᵀ z_I = 0` "such that the patching
function `‖g_I(x, z)‖₂²` is minimized", whereas the display Equation (31) writes
`\max_{\overrightarrow{x_I}, \overrightarrow{z_I}}` instead of `\min`.

This module formalizes the mathematical counterexample demonstrating that the maximization
problem in Equation (31) is unbounded above and admits no global maximum for any
sample size `n ≥ 1`, any unit dual quaternion measurements `(a^{(i)}, b^{(i)})_{i=1}^n`, and
any unit vectors `x_st, z_st ∈ ℝ⁴`:

1. `eq3_16_plus_obj` and `eq3_16_plus_obj_def`: the quadratic sum-of-squares objective
   `‖g_I(x, z)‖₂²`.
2. `eq3_16_plus_unbounded_above`: for every `n > 0`, unit dual quaternion sequences `a, b`,
   unit vectors `x_st, z_st`, and real bound `M`, there exist feasible `(x_inf, z_inf)` with
   `M < eq3_16_plus_obj a b x_st z_st x_inf z_inf`.
3. `eq3_16_plus_no_global_max`: consequently, no feasible pair `(x_inf, z_inf)` achieves a
   global maximum of `eq3_16_plus_obj` when `n > 0`.
4. `eq3_16_plus_concrete_n1_witness`: an explicit `n = 1` witness with `a 0 = 1`, `b 0 = 1`,
   `x_st = z_st = (1, 0, 0, 0)ᵀ`, `x_inf = (0, t, 0, 0)ᵀ`, `z_inf = 0` giving objective `t²`.
5. `eq3_16_plus_nondegenerate_n2_witness`: a non-degenerate `n = 2` rigid-motion witness with
   `a 0 ≠ 1`, `b 0 ≠ 1`, `x_st ≠ z_st`, `x_inf = (0, t, 0, 0)ᵀ`, and `z_inf = 0`, giving exact
   objective value `2 t² + t + 2` for every `t : ℝ`.
6. `eq3_16_plus_min_nonneg`: the repaired minimization objective is nonnegative on the feasible
   subspace.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Quaternion
open scoped Matrix BigOperators

namespace Papers.arxiv_2209_07870

section Eq316PlusErratum

/-- Patching objective `‖g_I(x, z)‖₂² = ∑_{i=1}^n ‖M(a_st^{(i)}) x_I + M(a_I^{(i)}) x_st -
W(b_I^{(i)}) z_st - W(b_st^{(i)}) z_I‖₂²` in Equation (31) of
`Hand-eye-calibration.tex`. -/
def eq3_16_plus_obj {n : ℕ} (a b : DQVec n) (x_st z_st x_inf z_inf : Fin 4 → ℝ) : ℝ :=
  ∑ i : Fin n,
    let r := leftQuatMat (dqSt (a i)) *ᵥ x_inf + leftQuatMat (dqInf (a i)) *ᵥ x_st -
      rightQuatMat (dqInf (b i)) *ᵥ z_st - rightQuatMat (dqSt (b i)) *ᵥ z_inf
    dotProduct r r

/-- Unfolding formula for `eq3_16_plus_obj`. -/
theorem eq3_16_plus_obj_def {n : ℕ} (a b : DQVec n) (x_st z_st x_inf z_inf : Fin 4 → ℝ) :
    eq3_16_plus_obj a b x_st z_st x_inf z_inf =
      ∑ i : Fin n,
        dotProduct
          (leftQuatMat (dqSt (a i)) *ᵥ x_inf + leftQuatMat (dqInf (a i)) *ᵥ x_st -
            rightQuatMat (dqInf (b i)) *ᵥ z_st - rightQuatMat (dqSt (b i)) *ᵥ z_inf)
          (leftQuatMat (dqSt (a i)) *ᵥ x_inf + leftQuatMat (dqInf (a i)) *ᵥ x_st -
            rightQuatMat (dqInf (b i)) *ᵥ z_st - rightQuatMat (dqSt (b i)) *ᵥ z_inf) := by
  rw [eq3_16_plus_obj]

private lemma dotProduct_self_nonneg (v : Fin 4 → ℝ) : 0 ≤ dotProduct v v := by
  simp only [dotProduct, Fin.sum_univ_four]
  exact add_nonneg
    (add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _))
    (mul_self_nonneg _)

private lemma exists_unit_orth_vec4 {x : Fin 4 → ℝ} (hx : dotProduct x x = 1) :
    ∃ u : Fin 4 → ℝ, dotProduct x u = 0 ∧ dotProduct u u = 1 := by
  refine ⟨![-x 1, x 0, x 3, -x 2], ?_, ?_⟩
  · simp only [dotProduct, Fin.sum_univ_four]
    change x 0 * (-x 1) + x 1 * x 0 + x 2 * x 3 + x 3 * (-x 2) = 0
    ring
  · simp only [dotProduct, Fin.sum_univ_four] at hx ⊢
    change (-x 1) * (-x 1) + x 0 * x 0 + x 3 * x 3 + (-x 2) * (-x 2) = 1
    linarith

private lemma dotProduct_leftQuatMat_mulVec {q : ℍ[ℝ]} (hq : normSq q = 1)
    (u v : Fin 4 → ℝ) :
    dotProduct (leftQuatMat q *ᵥ u) (leftQuatMat q *ᵥ v) = dotProduct u v := by
  rw [← Matrix.transpose_transpose (leftQuatMat q), Matrix.mulVec_transpose,
    Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.transpose_transpose,
    (prop_2_1_v q).1, hq, one_smul, Matrix.vecMul_one]

private lemma dotProduct_smul_add_self (t : ℝ) (p c : Fin 4 → ℝ) :
    dotProduct (t • p + c) (t • p + c) =
      t ^ 2 * dotProduct p p + 2 * t * dotProduct p c + dotProduct c c := by
  simp only [dotProduct_add, add_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm c p]
  ring

/-- **Erratum (`Hand-eye-calibration.tex`, Eq. (31))**: for every sample count `n > 0`,
every pair of unit dual quaternion sequences `a, b : DQVec n`, every pair of unit vectors
`x_st, z_st : Fin 4 → ℝ`, and every bound `M : ℝ`, there exist feasible infinitesimal vectors
`(x_inf, z_inf)` with `x_stᵀ x_inf = 0` and `z_stᵀ z_inf = 0` whose objective value in Equation
(31) strictly exceeds `M`. -/
theorem eq3_16_plus_unbounded_above {n : ℕ} (hn : 0 < n) (a b : DQVec n)
    (ha : ∀ i, IsUnitDQ (a i)) (_hb : ∀ i, IsUnitDQ (b i))
    {x_st z_st : Fin 4 → ℝ} (hx : dotProduct x_st x_st = 1) (_hz : dotProduct z_st z_st = 1)
    (M : ℝ) :
    ∃ x_inf z_inf : Fin 4 → ℝ,
      dotProduct x_st x_inf = 0 ∧ dotProduct z_st z_inf = 0 ∧
        M < eq3_16_plus_obj a b x_st z_st x_inf z_inf := by
  obtain ⟨u, hxu, huu⟩ := exists_unit_orth_vec4 hx
  let p : Fin n → Fin 4 → ℝ := fun i ↦ leftQuatMat (dqSt (a i)) *ᵥ u
  let c : Fin n → Fin 4 → ℝ := fun i ↦
    leftQuatMat (dqInf (a i)) *ᵥ x_st - rightQuatMat (dqInf (b i)) *ᵥ z_st
  let B : ℝ := ∑ i : Fin n, dotProduct (p i) (c i)
  let t : ℝ := max 1 (|M| + 2 * |B| + 1)
  refine ⟨t • u, 0, ?_, ?_, ?_⟩
  · rw [dotProduct_smul, hxu, smul_eq_mul, mul_zero]
  · simp
  · have ht1 : 1 ≤ t := le_max_left 1 (|M| + 2 * |B| + 1)
    have ht0 : 0 ≤ t := zero_le_one.trans ht1
    have ht2 : |M| + 2 * |B| + 1 ≤ t := le_max_right 1 (|M| + 2 * |B| + 1)
    have hquad : t * (|M| + 2 * |B| + 1) ≤ t ^ 2 := by
      simpa [sq] using mul_le_mul_of_nonneg_left ht2 ht0
    have hM_le : M ≤ t * |M| :=
      (le_abs_self M).trans (by simpa using mul_le_mul_of_nonneg_right ht1 (abs_nonneg M))
    have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnt_sq : t ^ 2 ≤ (n : ℝ) * t ^ 2 := by
      simpa using mul_le_mul_of_nonneg_right hn_real (sq_nonneg t)
    have hB_bound : -2 * |B| * t ≤ 2 * B * t := by
      have hB_neg : -|B| ≤ B := neg_abs_le B
      nlinarith
    have hsum_lower : (n : ℝ) * t ^ 2 + 2 * B * t ≤
        eq3_16_plus_obj a b x_st z_st (t • u) 0 := by
      rw [eq3_16_plus_obj_def]
      have hterm : ∀ i : Fin n,
          t ^ 2 + 2 * t * dotProduct (p i) (c i) ≤
            dotProduct
              (leftQuatMat (dqSt (a i)) *ᵥ (t • u) + leftQuatMat (dqInf (a i)) *ᵥ x_st -
                rightQuatMat (dqInf (b i)) *ᵥ z_st - rightQuatMat (dqSt (b i)) *ᵥ 0)
              (leftQuatMat (dqSt (a i)) *ᵥ (t • u) + leftQuatMat (dqInf (a i)) *ᵥ x_st -
                rightQuatMat (dqInf (b i)) *ᵥ z_st - rightQuatMat (dqSt (b i)) *ᵥ 0) := by
        intro i
        have hr : leftQuatMat (dqSt (a i)) *ᵥ (t • u) + leftQuatMat (dqInf (a i)) *ᵥ x_st -
            rightQuatMat (dqInf (b i)) *ᵥ z_st - rightQuatMat (dqSt (b i)) *ᵥ 0 =
            t • p i + c i := by
          simp [p, c, Matrix.mulVec_smul, add_sub_assoc]
        rw [hr, dotProduct_smul_add_self]
        have hp_norm : dotProduct (p i) (p i) = 1 := by
          simp only [p, dotProduct_leftQuatMat_mulVec (ha i).normSq_dqSt, huu]
        rw [hp_norm, mul_one]
        linarith [dotProduct_self_nonneg (c i)]
      calc
        (n : ℝ) * t ^ 2 + 2 * B * t
            = ∑ _i : Fin n, (t ^ 2 + 2 * t * dotProduct (p _i) (c _i)) := by
                simp only [B, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                  Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
                ring
        _ ≤ ∑ i : Fin n,
              dotProduct
                (leftQuatMat (dqSt (a i)) *ᵥ (t • u) + leftQuatMat (dqInf (a i)) *ᵥ x_st -
                  rightQuatMat (dqInf (b i)) *ᵥ z_st - rightQuatMat (dqSt (b i)) *ᵥ 0)
                (leftQuatMat (dqSt (a i)) *ᵥ (t • u) + leftQuatMat (dqInf (a i)) *ᵥ x_st -
                  rightQuatMat (dqInf (b i)) *ᵥ z_st - rightQuatMat (dqSt (b i)) *ᵥ 0) :=
              Finset.sum_le_sum fun i _ ↦ hterm i
    linarith

/-- **Nonexistence of a global maximum in Equation (31)**: for every `n > 0`, unit
dual quaternion measurements `a, b : DQVec n`, and unit vectors `x_st, z_st : Fin 4 → ℝ`, no
feasible `(x_inf, z_inf)` attains a global maximum of `eq3_16_plus_obj`. -/
theorem eq3_16_plus_no_global_max {n : ℕ} (hn : 0 < n) (a b : DQVec n)
    (ha : ∀ i, IsUnitDQ (a i)) (hb : ∀ i, IsUnitDQ (b i))
    {x_st z_st : Fin 4 → ℝ} (hx : dotProduct x_st x_st = 1) (hz : dotProduct z_st z_st = 1) :
    ¬ ∃ x_inf z_inf : Fin 4 → ℝ,
      dotProduct x_st x_inf = 0 ∧ dotProduct z_st z_inf = 0 ∧
        ∀ x_inf' z_inf' : Fin 4 → ℝ,
          dotProduct x_st x_inf' = 0 → dotProduct z_st z_inf' = 0 →
            eq3_16_plus_obj a b x_st z_st x_inf' z_inf' ≤
              eq3_16_plus_obj a b x_st z_st x_inf z_inf := by
  rintro ⟨x_inf, z_inf, _, _, hmax⟩
  obtain ⟨x_inf', z_inf', hx', hz', hgt⟩ :=
    eq3_16_plus_unbounded_above hn a b ha hb hx hz (eq3_16_plus_obj a b x_st z_st x_inf z_inf)
  exact not_le_of_gt hgt (hmax x_inf' z_inf' hx' hz')

/-- **Concrete `n = 1` counterexample witness**: taking `a 0 = 1`, `b 0 = 1`,
`x_st = z_st = ![1, 0, 0, 0]`, `x_inf = ![0, t, 0, 0]`, and `z_inf = 0` yields a feasible point
for every `t : ℝ` with objective value `eq3_16_plus_obj = t ^ 2`, diverging as `t → ∞`. -/
theorem eq3_16_plus_concrete_n1_witness (t : ℝ) :
    let a : DQVec 1 := fun _ ↦ 1
    let b : DQVec 1 := fun _ ↦ 1
    let x_st : Fin 4 → ℝ := ![1, 0, 0, 0]
    let z_st : Fin 4 → ℝ := ![1, 0, 0, 0]
    let x_inf : Fin 4 → ℝ := ![0, t, 0, 0]
    let z_inf : Fin 4 → ℝ := 0
    (∀ i, IsUnitDQ (a i)) ∧ (∀ i, IsUnitDQ (b i)) ∧
      dotProduct x_st x_st = 1 ∧ dotProduct z_st z_st = 1 ∧
      dotProduct x_st x_inf = 0 ∧ dotProduct z_st z_inf = 0 ∧
      eq3_16_plus_obj a b x_st z_st x_inf z_inf = t ^ 2 := by
  refine ⟨fun _ ↦ IsUnitDQ.one, fun _ ↦ IsUnitDQ.one, ?_, ?_, ?_, ?_, ?_⟩
  · simp [dotProduct, Fin.sum_univ_four]
  · simp [dotProduct, Fin.sum_univ_four]
  · simp [dotProduct, Fin.sum_univ_four]
  · simp
  · rw [eq3_16_plus_obj_def]
    simp [dotProduct, Fin.sum_univ_four, sq]

/-- **Non-degenerate `n = 2` counterexample witness**: taking two distinct rigid motions
`a 0 ≠ 1`, `b 0 ≠ 1`, distinct unit vectors `x_st ≠ z_st`, `x_inf = ![0, t, 0, 0]`, and
`z_inf = 0` gives a feasible point for every `t : ℝ` with exact objective value
`eq3_16_plus_obj a b x_st z_st x_inf z_inf = 2 * t ^ 2 + t + 2`, diverging quadratically as
`t → ∞`. -/
theorem eq3_16_plus_nondegenerate_n2_witness (t : ℝ) :
    let a : DQVec 2 := ![rotTransToDQ ⟨0, 1, 0, 0⟩ ![1, 0, 0], rotTransToDQ ⟨0, 0, 1, 0⟩ ![0, 2, 0]]
    let b : DQVec 2 := ![rotTransToDQ ⟨0, 0, 0, 1⟩ ![0, 0, 1], rotTransToDQ ⟨0, 1, 0, 0⟩ ![1, 1, 0]]
    let x_st : Fin 4 → ℝ := ![1, 0, 0, 0]
    let z_st : Fin 4 → ℝ := ![0, 1, 0, 0]
    let x_inf : Fin 4 → ℝ := ![0, t, 0, 0]
    let z_inf : Fin 4 → ℝ := 0
    a 0 ≠ 1 ∧ b 0 ≠ 1 ∧ x_st ≠ z_st ∧
      (∀ i, IsUnitDQ (a i)) ∧ (∀ i, IsUnitDQ (b i)) ∧
      dotProduct x_st x_st = 1 ∧ dotProduct z_st z_st = 1 ∧
      dotProduct x_st x_inf = 0 ∧ dotProduct z_st z_inf = 0 ∧
      eq3_16_plus_obj a b x_st z_st x_inf z_inf = 2 * t ^ 2 + t + 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have hre := congrArg (fun q ↦ (dqSt q).re) h
    simp [dqSt_rotTransToDQ] at hre
  · intro h
    have hre := congrArg (fun q ↦ (dqSt q).re) h
    simp [dqSt_rotTransToDQ] at hre
  · intro h
    have h0 := congrFun h 0
    simp at h0
  · intro i
    fin_cases i
    · exact isUnitDQ_rotTransToDQ (by simp [Quaternion.normSq_def']) _
    · exact isUnitDQ_rotTransToDQ (by simp [Quaternion.normSq_def']) _
  · intro i
    fin_cases i
    · exact isUnitDQ_rotTransToDQ (by simp [Quaternion.normSq_def']) _
    · exact isUnitDQ_rotTransToDQ (by simp [Quaternion.normSq_def']) _
  · simp [dotProduct, Fin.sum_univ_four]
  · simp [dotProduct, Fin.sum_univ_four]
  · simp [dotProduct, Fin.sum_univ_four]
  · simp
  · rw [eq3_16_plus_obj_def, Fin.sum_univ_two]
    simp [dotProduct, Fin.sum_univ_four, Matrix.mulVec]
    ring

/-- **Nonnegativity of the repaired minimization objective**: for every `n : ℕ`, data `a, b`, and
feasible `(x_inf, z_inf)` satisfying `x_stᵀ x_inf = 0` and `z_stᵀ z_inf = 0`, the patching
objective `eq3_16_plus_obj` is nonnegative (and hence bounded below by `0`). -/
theorem eq3_16_plus_min_nonneg {n : ℕ} (a b : DQVec n)
    (x_st z_st x_inf z_inf : Fin 4 → ℝ)
    (_hx : dotProduct x_st x_inf = 0) (_hz : dotProduct z_st z_inf = 0) :
    0 ≤ eq3_16_plus_obj a b x_st z_st x_inf z_inf := by
  rw [eq3_16_plus_obj_def]
  exact Finset.sum_nonneg fun i _ ↦ dotProduct_self_nonneg _

end Eq316PlusErratum

end Papers.arxiv_2209_07870

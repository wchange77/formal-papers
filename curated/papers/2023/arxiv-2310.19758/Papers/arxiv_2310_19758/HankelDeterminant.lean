module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franz Achleitner, Anton Arnold, Ansgar
   Jüngel, "Hypocoercivity for Linear ODEs and Strong Stability for Runge--Kutta Methods",
   arXiv:2310.19758, https://arxiv.org/abs/2310.19758. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.Cauchy
public import Mathlib.Algebra.Order.Star.Rat

import PaperLib.Analysis.Matrix.HilbertCholesky
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Leading-Order Hankel Determinant for Runge–Kutta Strong Stability Counterexamples

This module formalizes the exact determinant calculation in the Appendix of Achleitner, Arnold,
and Jüngel (`arXiv:2310.19758`, equations `\eqref{mij}`–`\eqref{detM}`):
1. The leading-order rational matrix $\mathbf{C}_m = (m_{ij} - \delta_{0i}\delta_{0j}
   \frac{2}{(2m+1)!})_{0 \le i,j \le m}$ of size $(m+1) \times (m+1)$, where
   $$m_{ij} := \frac{2}{(2m+1-(i+j))!} \binom{2m-(i+j)}{m-i}
     = \frac{2}{(2m+1-(i+j))(m-i)!(m-j)!}.$$
2. Reduction of $\det(m_{ij})$ and its $(0,0)$-minor to the classical Hilbert matrix determinant
   `Matrix.det_hilbertMatrix` via index reversal `Fin.revPerm`.
3. The closed-form product formula
   $$\det \mathbf{C}_m = 2^{m+1} \left(\prod_{i=0}^m \frac{1}{(m-i)!}\right)^2
     \det(\mathrm{Hilbert}_{m+1}) \left(1 - \binom{2m}{m}\right),$$
   its strict negativity for all $m \ge 1$ (in particular $m = p/2$ for $p \in 4\mathbb{N}$), and
   the explicit $m = 2$ ($p = 4$) witness $\det \mathbf{C}_2 = -1/216$.

## Main declarations

* `leadingBaseEntry`, `leadingBaseEntry_eq_factorial`, `leadingBaseMatrix`
* `leadingMatrix`, `leadingMatrix_apply`
* `det_leadingBaseMatrix`, `det_leadingMatrix`, `det_leadingMatrix_neg`, `det_leadingMatrix_two`

## Source correspondence

* `RK-kreta_arXiv.tex` (`Appendix: Proof of Lemma \ref{lem:detM}`):
  - `\label{mij}` -> `leadingBaseEntry`, `leadingBaseEntry_eq_factorial`
  - `\label{det1}` -> `det_leadingMatrix_laplace`, `det_leadingBaseMatrix`, `det_leadingMatrix`
  - equation (325) -> `det_leadingMatrix_two`
-/

public section

namespace Papers.arxiv_2310_19758

/-! ### 1. Leading-Order Matrix Entries and Laplace Expansion -/

section Definitions

/-- The unshifted leading-order coefficient $m_{ij} = \frac{2}{(2m+1-(i+j))!}
\binom{2m-(i+j)}{m-i}$ for $0 \le i, j \le m$. -/
def leadingBaseEntry (m : ℕ) (i j : Fin (m + 1)) : ℚ :=
  (2 : ℚ) / (((2 * m + 1 - (i.1 + j.1)).factorial : ℚ)) *
    ((2 * m - (i.1 + j.1)).choose (m - i.1) : ℚ)

/-- Factorial identity `leadingBaseEntry m i j =
2 / ((2*m + 1 - (i + j)) * (m - i)! * (m - j)!)`. -/
theorem leadingBaseEntry_eq_factorial (m : ℕ) (i j : Fin (m + 1)) :
    leadingBaseEntry m i j =
      (2 : ℚ) /
        (((2 * m + 1 - (i.1 + j.1) : ℕ) : ℚ) *
          ((m - i.1).factorial : ℚ) * ((m - j.1).factorial : ℚ)) := by
  unfold leadingBaseEntry
  have hi : i.1 ≤ m := Nat.lt_succ_iff.mp i.2
  have hj : j.1 ≤ m := Nat.lt_succ_iff.mp j.2
  have hle : m - i.1 ≤ 2 * m - (i.1 + j.1) := by omega
  have hsub : 2 * m - (i.1 + j.1) - (m - i.1) = m - j.1 := by omega
  have hsucc : 2 * m + 1 - (i.1 + j.1) = (2 * m - (i.1 + j.1)) + 1 := by omega
  have hchoose := Nat.choose_mul_factorial_mul_factorial hle
  rw [hsub] at hchoose
  have hchoose_q :
      (((2 * m - (i.1 + j.1)).choose (m - i.1) : ℚ) *
        ((m - i.1).factorial : ℚ) * ((m - j.1).factorial : ℚ)) =
      ((2 * m - (i.1 + j.1)).factorial : ℚ) := by
    exact_mod_cast hchoose
  have hfac_succ :
      ((2 * m + 1 - (i.1 + j.1)).factorial : ℚ) =
        ((2 * m + 1 - (i.1 + j.1) : ℕ) : ℚ) * ((2 * m - (i.1 + j.1)).factorial : ℚ) := by
    rw [hsucc, Nat.factorial_succ]
    push_cast
    ring
  have h1 : ((2 * m + 1 - (i.1 + j.1) : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by omega)
  have h2 : ((2 * m - (i.1 + j.1)).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h3 : ((m - i.1).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h4 : ((m - j.1).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h5 : (((2 * m - (i.1 + j.1)).choose (m - i.1) : ℚ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hle))
  rw [hfac_succ, ← hchoose_q]
  field_simp

/-- The $(m+1) \times (m+1)$ matrix $(m_{ij})_{0 \le i,j \le m}$. -/
def leadingBaseMatrix (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ :=
  Matrix.of (leadingBaseEntry m)

/-- The leading-order determinant matrix $\mathbf{C}_m$ with entry
$m_{ij} - \delta_{0i}\delta_{0j} \frac{2}{(2m+1)!}$. -/
def leadingMatrix (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ :=
  Matrix.of fun i j ↦
    leadingBaseEntry m i j - if i = 0 ∧ j = 0 then (2 : ℚ) / ((2 * m + 1).factorial : ℚ) else 0

/-- Entrywise evaluation of `leadingMatrix`. -/
@[simp, grind =]
theorem leadingMatrix_apply (m : ℕ) (i j : Fin (m + 1)) :
    leadingMatrix m i j =
      leadingBaseEntry m i j -
        if i = 0 ∧ j = 0 then (2 : ℚ) / ((2 * m + 1).factorial : ℚ) else 0 := by
  unfold leadingMatrix
  rfl

/-- Rank-one `(0,0)`-perturbation determinant identity (`\eqref{det1}`):
$\det \mathbf{C}_m = \det(m_{ij})_{0 \le i,j \le m} - \frac{2}{(2m+1)!}
\det(m_{ij})_{1 \le i,j \le m}$. -/
theorem det_leadingMatrix_laplace (m : ℕ) :
    (leadingMatrix m).det =
      (leadingBaseMatrix m).det -
        ((2 : ℚ) / ((2 * m + 1).factorial : ℚ)) *
          ((leadingBaseMatrix m).submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_row_zero, Matrix.det_succ_row_zero (A := leadingBaseMatrix m)]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, leadingMatrix_apply, and_self, ↓reduceIte,
    leadingBaseMatrix, Matrix.of_apply, Fin.succAbove_zero]
  have htail :
      ∑ x : Fin m, (-1 : ℚ) ^ x.succ.1 *
          (leadingBaseEntry m 0 x.succ -
            if True ∧ x.succ = 0 then
              (2 : ℚ) / ((2 * m + 1).factorial : ℚ) else 0) *
          ((leadingMatrix m).submatrix Fin.succ x.succ.succAbove).det =
      ∑ x : Fin m, (-1 : ℚ) ^ x.succ.1 *
          leadingBaseEntry m 0 x.succ *
          ((Matrix.of (leadingBaseEntry m)).submatrix Fin.succ x.succ.succAbove).det := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hx : x.succ ≠ 0 := Fin.succ_ne_zero x
    simp only [hx, and_false, ↓reduceIte, sub_zero]
    congr 2
    ext a b
    have ha : a.succ ≠ 0 := Fin.succ_ne_zero a
    simp [leadingMatrix_apply, ha]
  have h00 :
      (leadingMatrix m).submatrix Fin.succ Fin.succ =
        (Matrix.of (leadingBaseEntry m)).submatrix Fin.succ Fin.succ := by
    ext a b
    have ha : a.succ ≠ 0 := Fin.succ_ne_zero a
    simp [leadingMatrix_apply, ha]
  rw [htail, h00]
  ring

end Definitions

/-! ### 2. Exact Evaluation via Hilbert Matrix Determinants -/

section ExactEvaluation

/-- Exact formula for $\det(m_{ij})_{0 \le i,j \le m}$ via `Matrix.det_hilbertMatrix`. -/
theorem det_leadingBaseMatrix (m : ℕ) :
    (leadingBaseMatrix m).det =
      (2 : ℚ) ^ (m + 1) *
        (∏ i : Fin (m + 1), (1 : ℚ) / (((m - i.1).factorial : ℚ))) ^ 2 *
        (Matrix.hilbertMatrix ℚ (m + 1)).det := by
  let d : Fin (m + 1) → ℚ := fun i ↦ (1 : ℚ) / (((m - i.1).factorial : ℚ))
  let Hrev : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ :=
    (Matrix.hilbertMatrix ℚ (m + 1)).submatrix Fin.revPerm Fin.revPerm
  have hfac :
      leadingBaseMatrix m =
        Matrix.diagonal (fun i ↦ (2 : ℚ) * d i) * Hrev * Matrix.diagonal d := by
    ext i j
    simp only [leadingBaseMatrix, Matrix.of_apply, leadingBaseEntry_eq_factorial,
      Matrix.mul_diagonal, Matrix.diagonal_mul, Hrev, Matrix.submatrix_apply,
      Matrix.hilbertMatrix_apply, Fin.revPerm_apply, Fin.val_rev, d]
    have hi : i.1 ≤ m := Nat.lt_succ_iff.mp i.2
    have hj : j.1 ≤ m := Nat.lt_succ_iff.mp j.2
    have hdenom :
        (((m + 1 - (i.1 + 1) : ℕ) : ℚ) + ((m + 1 - (j.1 + 1) : ℕ) : ℚ) + 1) =
          ((2 * m + 1 - (i.1 + j.1) : ℕ) : ℚ) := by
      have hnat : (m + 1 - (i.1 + 1)) + (m + 1 - (j.1 + 1)) + 1 = 2 * m + 1 - (i.1 + j.1) := by
        omega
      exact_mod_cast hnat
    rw [hdenom]
    ring
  rw [hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hH : Hrev.det = (Matrix.hilbertMatrix ℚ (m + 1)).det :=
    Matrix.det_submatrix_equiv_self Fin.revPerm _
  rw [hH]
  ring

private lemma det_leadingBaseMatrix_minor (m : ℕ) :
    ((leadingBaseMatrix (m + 1)).submatrix Fin.succ Fin.succ).det =
      (2 : ℚ) ^ (m + 1) *
        (∏ i : Fin (m + 1), (1 : ℚ) / (((m - i.1).factorial : ℚ))) ^ 2 *
        (Matrix.hilbertMatrix ℚ (m + 1)).det := by
  have hsub : (leadingBaseMatrix (m + 1)).submatrix Fin.succ Fin.succ = leadingBaseMatrix m := by
    ext i j
    simp only [Matrix.submatrix_apply, leadingBaseMatrix, Matrix.of_apply,
      leadingBaseEntry_eq_factorial, Fin.val_succ]
    have h1 : 2 * (m + 1) + 1 - (i.1 + 1 + (j.1 + 1)) = 2 * m + 1 - (i.1 + j.1) := by omega
    have h2 : m + 1 - (i.1 + 1) = m - i.1 := by omega
    have h3 : m + 1 - (j.1 + 1) = m - j.1 := by omega
    rw [h1, h2, h3]
  rw [hsub, det_leadingBaseMatrix]

private lemma factorial_mul_prod_add_one (a b : ℕ) :
    a.factorial * ∏ x : Fin b, (a + 1 + x.1) = (a + b).factorial := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← mul_assoc, ih]
    have hsucc : a + (b + 1) = (a + b) + 1 := by omega
    rw [hsucc, Nat.factorial_succ]
    ring

private lemma det_hilbertMatrix_ratio (m : ℕ) :
    (Matrix.hilbertMatrix ℚ m).det =
      (Matrix.hilbertMatrix ℚ (m + 1)).det *
        (((2 * m + 1).factorial : ℚ) / (((m.factorial : ℚ) ^ 2))) *
        ((2 * m).choose m : ℚ) := by
  rw [Matrix.det_hilbertMatrix (K := ℚ) m, Matrix.det_hilbertMatrix (K := ℚ) (m + 1)]
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  have hsplit :
      (∏ x : Fin m, ((x.1.factorial : ℚ) ^ 3 / ((m + 1 + x.1).factorial : ℚ))) =
        (∏ x : Fin m, ((x.1.factorial : ℚ) ^ 3 / ((m + x.1).factorial : ℚ))) /
          (∏ x : Fin m, ((m + 1 + x.1 : ℕ) : ℚ)) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    have hsucc : m + 1 + x.1 = (m + x.1) + 1 := by omega
    rw [hsucc, Nat.factorial_succ]
    push_cast
    have hf1 : ((m + x.1 + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    have hf2 : ((m + x.1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
  have hprod_linear :
      (∏ x : Fin m, ((m + 1 + x.1 : ℕ) : ℚ)) =
        ((2 * m).factorial : ℚ) / (m.factorial : ℚ) := by
    have hnat : (m.factorial : ℚ) * (∏ x : Fin m, ((m + 1 + x.1 : ℕ) : ℚ)) =
        ((2 * m).factorial : ℚ) := by
      have h1 := factorial_mul_prod_add_one m m
      have h2 : m + m = 2 * m := by omega
      rw [h2] at h1
      exact_mod_cast h1
    have hm_ne : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [eq_div_iff hm_ne, mul_comm]
    exact hnat
  have hchoose :
      ((2 * m).choose m : ℚ) = ((2 * m).factorial : ℚ) / ((m.factorial : ℚ) ^ 2) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le_mul_of_pos_left m two_pos)
    have hsub : 2 * m - m = m := by omega
    rw [hsub] at hnat
    have hq : ((2 * m).choose m : ℚ) * (m.factorial : ℚ) * (m.factorial : ℚ) =
        ((2 * m).factorial : ℚ) := by exact_mod_cast hnat
    have hm_ne : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [eq_div_iff (pow_ne_zero 2 hm_ne)]
    linarith [hq]
  have hplus : m + 1 + m = 2 * m + 1 := by omega
  rw [hsplit, hprod_linear, hplus, hchoose]
  have hf1 : ((2 * m + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2 : ((2 * m).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf3 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

/-- **Closed-form determinant formula (`\eqref{det1}` / line 348)**:
$\det \mathbf{C}_m = 2^{m+1} \left(\prod_{i=0}^m \frac{1}{(m-i)!}\right)^2
\det(\mathrm{Hilbert}_{m+1}) \left(1 - \binom{2m}{m}\right)$. -/
theorem det_leadingMatrix (m : ℕ) :
    (leadingMatrix m).det =
      (2 : ℚ) ^ (m + 1) *
        (∏ i : Fin (m + 1), (1 : ℚ) / (((m - i.1).factorial : ℚ))) ^ 2 *
        (Matrix.hilbertMatrix ℚ (m + 1)).det *
        (1 - ((2 * m).choose m : ℚ)) := by
  rw [det_leadingMatrix_laplace, det_leadingBaseMatrix]
  cases m with
  | zero =>
    rw [Matrix.det_hilbertMatrix (K := ℚ) 1]
    norm_num
  | succ k =>
    rw [det_leadingBaseMatrix_minor k, det_hilbertMatrix_ratio (k + 1)]
    have hprod_split :
        (∏ i : Fin (k + 2), (1 : ℚ) / (((k + 1 - i.1).factorial : ℚ))) =
          ((1 : ℚ) / (((k + 1).factorial : ℚ))) *
            (∏ i : Fin (k + 1), (1 : ℚ) / (((k - i.1).factorial : ℚ))) := by
      rw [Fin.prod_univ_succ]
      simp
    rw [hprod_split]
    have hfac1 : (((k + 1).factorial : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfac2 : ((2 * (k + 1) + 1).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
    ring

private lemma two_le_two_mul_choose {m : ℕ} (hm : 1 ≤ m) : 2 ≤ (2 * m).choose m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h1, Nat.choose_succ_succ, Nat.choose_succ_left (2 * k) k.succ (Nat.succ_pos k)]
    simp only [Nat.succ_sub_one]
    omega

/-- For every $m \ge 1$, the leading-order determinant $\det \mathbf{C}_m$ is strictly negative. -/
theorem det_leadingMatrix_neg {m : ℕ} (hm : 1 ≤ m) :
    (leadingMatrix m).det < 0 := by
  rw [det_leadingMatrix]
  have hpos1 : (0 : ℚ) < (2 : ℚ) ^ (m + 1) := by positivity
  have hpos2 :
      (0 : ℚ) < (∏ i : Fin (m + 1), (1 : ℚ) / (((m - i.1).factorial : ℚ))) ^ 2 := by
    refine sq_pos_of_pos (Finset.prod_pos fun i _ ↦ ?_)
    positivity
  have hpos3 : (0 : ℚ) < (Matrix.hilbertMatrix ℚ (m + 1)).det := by
    have hreal : (0 : ℝ) < (Matrix.hilbertMatrix ℝ (m + 1)).det :=
      Matrix.hilbertMatrix_det_pos (m + 1)
    have hcast : (((Matrix.hilbertMatrix ℚ (m + 1)).det : ℚ) : ℝ) =
        (Matrix.hilbertMatrix ℝ (m + 1)).det := by
      rw [Matrix.det_hilbertMatrix (K := ℚ), Matrix.det_hilbertMatrix (K := ℝ)]
      push_cast
      rfl
    exact_mod_cast hcast ▸ hreal
  have hchoose : (1 : ℚ) < ((2 * m).choose m : ℚ) :=
    by exact_mod_cast (lt_of_lt_of_le one_lt_two (two_le_two_mul_choose hm))
  have hneg : 1 - ((2 * m).choose m : ℚ) < 0 := by linarith
  nlinarith [mul_pos (mul_pos hpos1 hpos2) hpos3]

/-- Concrete $m = 2$ ($p = 4$, $N = 3$) witness (`RK-kreta_arXiv.tex:325`):
$\det \mathbf{C}_2 = -1 / 216$. -/
theorem det_leadingMatrix_two :
    (leadingMatrix 2).det = -1 / 216 := by
  rw [det_leadingMatrix 2, Matrix.det_hilbertMatrix (K := ℚ) 3]
  simp [Fin.prod_univ_three, Nat.factorial, Nat.choose]
  norm_num

end ExactEvaluation

end Papers.arxiv_2310_19758

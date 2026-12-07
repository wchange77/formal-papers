module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Jalilian, A. Abdi, G. Hojjati, "Variable
   stepsize SDIMSIMs for ordinary differential equations", arXiv:2105.05668,
   https://arxiv.org/abs/2105.05668. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_05668.OrderConditions

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Explicit Variable-Stepsize SDIMSIM of Order $p = 3$

Construction and algebraic verification of the explicit variable-stepsize second derivative
diagonally implicit multistage integration method (VS SDIMSIM) of order $p = 3$ from
Subsection 3.3 (``, `main.tex:754-908`) of Jalilian, Abdi, and Hojjati
(`arXiv:2105.05668`), under standard Lean axioms.

## Main declarations

- `vsSdimsimOrderThreeWeight`, `vsSdimsimOrderThree`: explicit three-stage, three-value VS SDIMSIM
  of order $p = 3$ and stage order $q = 3$ on $\rho = 2$ past stepsize ratios (`main.tex:756,
  780-908`), with rank-one weight vector $v_3 = [0, 12072/9889, -2183/9889]^T$.
- `vsSdimsimOrderThree_isExplicit`, `vsSdimsimOrderThree_hasRankOneV`,
  `vsSdimsimOrderThree_satisfiesOrderConditions`, `vsSdimsimOrderThree_principalErrorConst`:
  proofs that `vsSdimsimOrderThree` is explicit, has rank-one propagation matrix $V(\sigma) =
  e v_3^T$ with $v_3^T e = 1$, satisfies the order-3 matrix conditions `\eqref{OC.Matrix}` for all
  stepsize ratios with $\sigma_{n,1} \ne 0$, $\sigma_{n,2} \ne 0$, and
  $\sigma_{n,1} + \sigma_{n,2} \ne 0$, and attains constant-stepsize principal error constant
  $\mathcal{C}_3 = 10^{-3}$.

## Source correspondence

- `main.tex` (``, `arXiv:2105.05668`):
  - Order $p = 3$ tableau (`main.tex:756, 780-908`): `vsSdimsimOrderThreeWeight`,
    `vsSdimsimOrderThree`, `vsSdimsimOrderThree_isExplicit`, `vsSdimsimOrderThree_hasRankOneV`,
    `vsSdimsimOrderThree_satisfiesOrderConditions`, `vsSdimsimOrderThree_principalErrorConst`.
-/

public section

namespace Papers.arxiv_2105_05668

/-! ### Explicit VS SDIMSIM of Order $p = 3$ (``, `main.tex:754-908`) -/

/-- Entry $(i, j)$ of the first-derivative stage matrix $A(\sigma)$ for the explicit order-$3$
VS SDIMSIM. -/
noncomputable def ord3A (s1 s2 : ℝ) (i j : Fin 3) : ℝ :=
  match (i : ℕ), (j : ℕ) with
  | 1, 0 =>
      (5 + 2 * s2 + 20 * s1 * s2 + 20 * s1 ^ 2 + 4 * s1) / (40 * s1 * (s1 + s2))
  | 2, 0 =>
      (-55 - 52 * s2 + 60 * s1 * s2 + 60 * s1 ^ 2 - 104 * s1) / (80 * s1 * (s1 + s2))
  | 2, 1 => 1 / 4
  | _, _ => 0

/-- Entry $(i, j)$ of the second-derivative stage matrix $\overline{A}(\sigma)$ for the explicit
order-$3$ VS SDIMSIM. -/
noncomputable def ord3Abar (i j : Fin 3) : ℝ :=
  match (i : ℕ), (j : ℕ) with
  | 1, 0 => 1 / 10
  | 2, 0 => 1 / 5
  | 2, 1 => 1 / 2
  | _, _ => 0

private noncomputable def ord3u21 (s1 s2 : ℝ) : ℝ :=
  (-6 * s1 * s2 - 5 * s2 - 10 * s1 - 6 * s1 ^ 2 - 2 * s2 ^ 2 +
    40 * s1 ^ 2 * s2 ^ 2 + 80 * s1 ^ 3 * s2 + 40 * s1 ^ 4) /
    (40 * s1 ^ 2 * (s1 + s2) ^ 2)

private noncomputable def ord3u31 (s1 s2 : ℝ) : ℝ :=
  (156 * s1 * s2 + 55 * s2 + 110 * s1 + 156 * s1 ^ 2 + 52 * s2 ^ 2 +
    80 * s1 ^ 2 * s2 ^ 2 + 160 * s1 ^ 3 * s2 + 80 * s1 ^ 4) /
    (80 * s1 ^ 2 * (s1 + s2) ^ 2)

/-- Entry $(i, j)$ of the input-to-stage matrix $U(\sigma)$ for the explicit order-$3$ VS SDIMSIM.
-/
noncomputable def ord3U (s1 s2 : ℝ) (i j : Fin 3) : ℝ :=
  match (i : ℕ), (j : ℕ) with
  | 0, 0 => 1
  | 1, 0 => ord3u21 s1 s2
  | 1, 1 => (5 + 2 * (s1 + s2)) / (40 * s1 ^ 2 * s2)
  | 1, 2 => -(5 + 2 * s1) / (40 * s2 * (s1 + s2) ^ 2)
  | 2, 0 => ord3u31 s1 s2
  | 2, 1 => -(55 + 52 * (s1 + s2)) / (80 * s1 ^ 2 * s2)
  | 2, 2 => (55 + 52 * s1) / (80 * s2 * (s1 + s2) ^ 2)
  | _, _ => 0

private noncomputable def ord3b11 (s1 s2 : ℝ) : ℝ :=
  s1 - 2183 / 9889 * s2 + 3 / 2 * s1 ^ 2 + 2 / 3 * s1 ^ 3 - 6549 / 9889 * s1 * s2 +
    407 / 750 - 4366 / 29667 * s2 ^ 3 - 4366 / 9889 * s1 * s2 ^ 2 -
    4366 / 9889 * s1 ^ 2 * s2 - 6549 / 19778 * s2 ^ 2

private noncomputable def ord3b12 (s1 s2 : ℝ) : ℝ :=
  88 / 375 + 8732 / 9889 * s1 * s2 ^ 2 + 8732 / 9889 * s1 * s2 + 4366 / 9889 * s2 ^ 2 -
    4 / 3 * s1 ^ 3 - 2 * s1 ^ 2 + 8732 / 9889 * s1 ^ 2 * s2 + 8732 / 29667 * s2 ^ 3

private noncomputable def ord3b13 (s1 s2 : ℝ) : ℝ :=
  167 / 750 - 4366 / 9889 * s1 * s2 ^ 2 - 2183 / 9889 * s1 * s2 - 2183 / 19778 * s2 ^ 2 +
    2 / 3 * s1 ^ 3 + 1 / 2 * s1 ^ 2 - 4366 / 9889 * s1 ^ 2 * s2 - 4366 / 29667 * s2 ^ 3

private noncomputable def ord3b21 (s1 s2 : ℝ) : ℝ :=
  -171 / 500 + s1 - 2183 / 9889 * s2 + 3 / 2 * s1 ^ 2 + 2 / 3 * s1 ^ 3 -
    6549 / 9889 * s1 * s2 - 4366 / 29667 * s2 ^ 3 - 4366 / 9889 * s1 * s2 ^ 2 -
    4366 / 9889 * s1 ^ 2 * s2 - 6549 / 19778 * s2 ^ 2

private noncomputable def ord3b22 (s1 s2 : ℝ) : ℝ :=
  8732 / 9889 * s1 * s2 ^ 2 + 8732 / 9889 * s1 * s2 + 4366 / 9889 * s2 ^ 2 -
    4 / 3 * s1 ^ 3 - 2 * s1 ^ 2 + 8732 / 9889 * s1 ^ 2 * s2 + 8732 / 29667 * s2 ^ 3

private noncomputable def ord3b23 (s1 s2 : ℝ) : ℝ :=
  171 / 500 - 4366 / 9889 * s1 * s2 ^ 2 - 2183 / 9889 * s1 * s2 - 2183 / 19778 * s2 ^ 2 +
    2 / 3 * s1 ^ 3 + 1 / 2 * s1 ^ 2 - 4366 / 9889 * s1 ^ 2 * s2 - 4366 / 29667 * s2 ^ 3

private noncomputable def ord3b31 (s1 s2 : ℝ) : ℝ :=
  -89 / 10 - 4366 / 9889 * s1 * s2 ^ 2 - 6549 / 9889 * s1 * s2 - 2183 / 9889 * s2 -
    6549 / 19778 * s2 ^ 2 - 4366 / 9889 * s1 ^ 2 * s2 - 4366 / 29667 * s2 ^ 3

private noncomputable def ord3b32 (s1 s2 : ℝ) : ℝ :=
  248 / 25 + 8732 / 9889 * s1 * s2 ^ 2 + 8732 / 9889 * s1 * s2 + 4366 / 9889 * s2 ^ 2 +
    8732 / 9889 * s1 ^ 2 * s2 + 8732 / 29667 * s2 ^ 3

private noncomputable def ord3b33 (s1 s2 : ℝ) : ℝ :=
  -51 / 50 - 2183 / 9889 * s1 * s2 - 2183 / 19778 * s2 ^ 2 - 4366 / 9889 * s1 ^ 2 * s2 -
    4366 / 9889 * s1 * s2 ^ 2 - 4366 / 29667 * s2 ^ 3

/-- Entry $(i, j)$ of the first-derivative output matrix $B(\sigma)$ for the explicit order-$3$
VS SDIMSIM. -/
noncomputable def ord3B (s1 s2 : ℝ) (i j : Fin 3) : ℝ :=
  match (i : ℕ), (j : ℕ) with
  | 0, 0 => ord3b11 s1 s2
  | 0, 1 => ord3b12 s1 s2
  | 0, 2 => ord3b13 s1 s2
  | 1, 0 => ord3b21 s1 s2
  | 1, 1 => ord3b22 s1 s2
  | 1, 2 => ord3b23 s1 s2
  | 2, 0 => ord3b31 s1 s2
  | 2, 1 => ord3b32 s1 s2
  | _, _ => ord3b33 s1 s2

/-- Entry $(i, j)$ of the second-derivative output matrix $\overline{B}(\sigma)$ for the explicit
order-$3$ VS SDIMSIM. -/
noncomputable def ord3Bbar (i j : Fin 3) : ℝ :=
  match (i : ℕ), (j : ℕ) with
  | 0, 0 => 67 / 500
  | 0, 2 => 13 / 500
  | 1, 1 => -171 / 500
  | 2, 0 => -321 / 100
  | 2, 2 => -73 / 100
  | _, _ => 0

/-- Entry $j$ of the rank-one weight vector $v_3$ for the explicit order-$3$ VS SDIMSIM. -/
noncomputable def ord3V (j : Fin 3) : ℝ :=
  match (j : ℕ) with
  | 0 => 0
  | 1 => 12072 / 9889
  | _ => -2183 / 9889

/-- Component $i$ of the abscissa vector $c = [0, 1/2, 1]^T$ for the explicit order-$3$
VS SDIMSIM. -/
noncomputable def ord3c (i : Fin 3) : ℝ :=
  match (i : ℕ) with
  | 0 => 0
  | 1 => 1 / 2
  | _ => 1

/-- Rank-one zero-stability weight vector $v_3 = [0, 12072/9889, -2183/9889]^T$ for the explicit
order-$3$ VS SDIMSIM (`main.tex:803-808`). -/
noncomputable def vsSdimsimOrderThreeWeight (j : Fin 3) : ℝ :=
  ord3V j

/-- Definitional unfolding of `vsSdimsimOrderThreeWeight`. -/
lemma vsSdimsimOrderThreeWeight_def :
    vsSdimsimOrderThreeWeight = fun j : Fin 3 ↦ ord3V j := by rfl

/-- Componentwise evaluation of `vsSdimsimOrderThreeWeight`. -/
@[simp, grind =] lemma vsSdimsimOrderThreeWeight_apply (j : Fin 3) :
    vsSdimsimOrderThreeWeight j = ord3V j := by rfl

/-- Explicit three-stage, three-value VS SDIMSIM of order $p = 3$ and stage order $q = 3$ with
abscissa vector $c = [0, 1/2, 1]^T$ (``, `main.tex:756, 780-908`). -/
noncomputable def vsSdimsimOrderThree : VSSDIMSIM 3 3 2 where
  A σ := Matrix.of fun i j ↦ ord3A (σ 0) (σ 1) i j
  Abar _ := Matrix.of fun i j ↦ ord3Abar i j
  U σ := Matrix.of fun i j ↦ ord3U (σ 0) (σ 1) i j
  B σ := Matrix.of fun i j ↦ ord3B (σ 0) (σ 1) i j
  Bbar _ := Matrix.of fun i j ↦ ord3Bbar i j
  V _ := Matrix.of fun _ j ↦ ord3V j
  c _ := ord3c

/-- Definitional unfolding of `vsSdimsimOrderThree`. -/
lemma vsSdimsimOrderThree_def :
    vsSdimsimOrderThree =
      { A := fun σ ↦ Matrix.of fun i j ↦ ord3A (σ 0) (σ 1) i j
        Abar := fun _ ↦ Matrix.of fun i j ↦ ord3Abar i j
        U := fun σ ↦ Matrix.of fun i j ↦ ord3U (σ 0) (σ 1) i j
        B := fun σ ↦ Matrix.of fun i j ↦ ord3B (σ 0) (σ 1) i j
        Bbar := fun _ ↦ Matrix.of fun i j ↦ ord3Bbar i j
        V := fun _ ↦ Matrix.of fun _ j ↦ ord3V j
        c := fun _ ↦ ord3c } := by rfl

/-- Entrywise evaluation of `vsSdimsimOrderThree.A`. -/
@[simp, grind =] lemma vsSdimsimOrderThree_A_apply (σ : Fin 2 → ℝ) (i j : Fin 3) :
    vsSdimsimOrderThree.A σ i j = ord3A (σ 0) (σ 1) i j := by rfl

/-- Entrywise evaluation of `vsSdimsimOrderThree.Abar`. -/
@[simp, grind =] lemma vsSdimsimOrderThree_Abar_apply (σ : Fin 2 → ℝ) (i j : Fin 3) :
    vsSdimsimOrderThree.Abar σ i j = ord3Abar i j := by rfl

/-- Entrywise evaluation of `vsSdimsimOrderThree.U`. -/
@[simp, grind =] lemma vsSdimsimOrderThree_U_apply (σ : Fin 2 → ℝ) (i j : Fin 3) :
    vsSdimsimOrderThree.U σ i j = ord3U (σ 0) (σ 1) i j := by rfl

/-- Entrywise evaluation of `vsSdimsimOrderThree.B`. -/
@[simp, grind =] lemma vsSdimsimOrderThree_B_apply (σ : Fin 2 → ℝ) (i j : Fin 3) :
    vsSdimsimOrderThree.B σ i j = ord3B (σ 0) (σ 1) i j := by rfl

/-- Entrywise evaluation of `vsSdimsimOrderThree.Bbar`. -/
@[simp, grind =] lemma vsSdimsimOrderThree_Bbar_apply (σ : Fin 2 → ℝ) (i j : Fin 3) :
    vsSdimsimOrderThree.Bbar σ i j = ord3Bbar i j := by rfl

/-- Entrywise evaluation of `vsSdimsimOrderThree.V`. -/
@[simp, grind =] lemma vsSdimsimOrderThree_V_apply (σ : Fin 2 → ℝ) (i j : Fin 3) :
    vsSdimsimOrderThree.V σ i j = ord3V j := by rfl

/-- Componentwise evaluation of `vsSdimsimOrderThree.c`. -/
@[simp, grind =] lemma vsSdimsimOrderThree_c_apply (σ : Fin 2 → ℝ) (i : Fin 3) :
    vsSdimsimOrderThree.c σ i = ord3c i := by rfl

/-- `vsSdimsimOrderThree` is an explicit VS SDIMSIM ($A_{ij} = \overline{A}_{ij} = 0$ for
$i \le j$). -/
theorem vsSdimsimOrderThree_isExplicit : vsSdimsimOrderThree.IsExplicit := by
  rw [VSSDIMSIM.isExplicit_def]
  intro σ i j hij
  fin_cases i <;> fin_cases j <;> simp_all [ord3A, ord3Abar]

/-- `vsSdimsimOrderThree` has rank-one propagation matrix $V(\sigma) = e v_3^T$ with
$v_3^T e = 1$ (`main.tex:803-808`). -/
theorem vsSdimsimOrderThree_hasRankOneV :
    vsSdimsimOrderThree.HasRankOneV (fun _ ↦ vsSdimsimOrderThreeWeight) := by
  rw [VSSDIMSIM.hasRankOneV_def]
  intro σ
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec_apply, ord3V]
  · simp only [Fin.sum_univ_three, vsSdimsimOrderThreeWeight_apply, ord3V]
    norm_num

/-- `vsSdimsimOrderThree` satisfies the order-$p = 3$ and stage-order-$q = 3$ matrix conditions
`\eqref{OC.Matrix}` with $\beta = I_3$ for every stepsize ratio vector $\sigma = [\sigma_{n,1},
\sigma_{n,2}]^T$ with $\sigma_{n,1} \ne 0$, $\sigma_{n,2} \ne 0$, and
$\sigma_{n,1} + \sigma_{n,2} \ne 0$ (``, `main.tex:754-908`). -/
theorem vsSdimsimOrderThree_satisfiesOrderConditions {σ : Fin 2 → ℝ}
    (h0 : σ 0 ≠ 0) (h1 : σ 1 ≠ 0) (h01 : σ 0 + σ 1 ≠ 0) :
    vsSdimsimOrderThree.SatisfiesOrderConditions 3 1 σ := by
  rw [VSSDIMSIM.satisfiesOrderConditions_def]
  dsimp only
  have hU1 : vsSdimsimOrderThree.U σ * (1 : Matrix (Fin 3) (Fin (2 + 1)) ℝ) =
      vsSdimsimOrderThree.U σ := Matrix.mul_one _
  have hV1 : vsSdimsimOrderThree.V σ * (1 : Matrix (Fin 3) (Fin (2 + 1)) ℝ) =
      vsSdimsimOrderThree.V σ := Matrix.mul_one _
  have h1T : (1 : Matrix (Fin 3) (Fin (2 + 1)) ℝ) * futureHistoryTaylorMatrix 2 3 σ =
      futureHistoryTaylorMatrix 2 3 σ := Matrix.one_mul _
  rw [hU1, hV1, h1T]
  refine ⟨?_, ?_⟩
  · ext i μ
    fin_cases i <;> fin_cases μ <;>
      (simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_succ,
        Fin.val_zero, Fin.val_succ, stageTaylorMatrix_apply, nilpotentShiftMatrix_apply,
        nilpotentShiftMatrix_pow_apply, pastHistoryTaylorMatrix_apply, Finset.sum_filter,
        vsSdimsimOrderThree_c_apply, vsSdimsimOrderThree_A_apply,
        vsSdimsimOrderThree_Abar_apply, vsSdimsimOrderThree_U_apply]
       unfold ord3c ord3A ord3Abar ord3U ord3u21 ord3u31
       norm_num [Nat.factorial])
    all_goals field_simp [h0, h1, h01]
    all_goals ring
  · ext i μ
    fin_cases i <;> fin_cases μ <;>
      (simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_succ,
        Fin.val_zero, Fin.val_succ, futureHistoryTaylorMatrix_apply, stageTaylorMatrix_apply,
        nilpotentShiftMatrix_apply, nilpotentShiftMatrix_pow_apply, pastHistoryTaylorMatrix_apply,
        Finset.sum_filter, vsSdimsimOrderThree_c_apply, vsSdimsimOrderThree_B_apply,
        vsSdimsimOrderThree_Bbar_apply, vsSdimsimOrderThree_V_apply]
       unfold ord3c ord3B ord3b11 ord3b12 ord3b13 ord3b21 ord3b22 ord3b23 ord3b31 ord3b32
         ord3b33 ord3Bbar ord3V
       norm_num [Nat.factorial])
    all_goals ring

/-- At constant stepsize $\sigma = [1, 1]^T$, the principal error constant
$\mathcal{C}_3 = |v_3^T \phi_3(e)|$ of `vsSdimsimOrderThree` equals $10^{-3}$ (`main.tex:778`). -/
theorem vsSdimsimOrderThree_principalErrorConst :
    |∑ i : Fin 3,
      vsSdimsimOrderThreeWeight i * vsSdimsimOrderThree.lteCoeff 3 1 (fun _ ↦ 1) i| =
      1 / 1000 := by
  simp only [VSSDIMSIM.lteCoeff_apply, ite_eq_right (by decide : (3 : ℕ) ≠ 0),
    Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Fin.ext_iff,
    Matrix.one_apply, futureHistoryTaylorCol_apply, pastHistoryTaylorCol_apply,
    stageTaylorCol_apply, Finset.sum_filter, vsSdimsimOrderThreeWeight_apply,
    vsSdimsimOrderThree_c_apply, vsSdimsimOrderThree_B_apply, vsSdimsimOrderThree_Bbar_apply,
    vsSdimsimOrderThree_V_apply]
  unfold ord3c ord3B ord3b11 ord3b12 ord3b13 ord3b21 ord3b22 ord3b23 ord3b31 ord3b32 ord3b33
    ord3Bbar ord3V
  norm_num [Nat.factorial]

end Papers.arxiv_2105_05668

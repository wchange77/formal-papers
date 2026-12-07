module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angela Monti, Fasma Diele, "Exponential
   Consensus through Z-Control in High-Order Multi-Agent Systems", arXiv:2511.19252 (v1),
   https://arxiv.org/abs/2511.19252v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_19252.ConsensusModel

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Second- and Third-Order Cucker–Smale Flocking Models and Direct Z-Control

Under standard Lean axioms, Cucker–Smale flocking interaction weights, first- and second-order jet
weight matrices, exact `HasDerivAt` jet calculus along state trajectories in a real inner product
space, pairwise consensus interaction expansions, and direct Z-control exponential consensus for
second-order velocity flocking and third-order acceleration flocking.

## Main declarations

- `csDistSq1`, `csDistSq1_self`, `one_le_csDistSq1`, `csDistSq1_pos`, `csDistSq1_symm`
- `csWeight`, `csWeight_diag`, `csWeight_apply_of_ne`, `isSymm_csWeight`,
  `isWeightBalanced_csWeight`, `isNonnegWeightMatrix_csWeight`, `csWeight_pos_of_ne`,
  `isStronglyConnected_csWeight`, `sum_csWeight_smul_sub_eq`
- `csDerivWeight`, `csDerivWeight_diag`, `csDerivWeight_apply_of_ne`, `isSymm_csDerivWeight`,
  `csDerivWeight_nonpos`, `csDerivWeight_neg_of_ne`, `csDerivWeight_mul_inner_eq_unconditional`
- `csSecondDerivWeight0`, `csSecondDerivWeight0_diag`, `csSecondDerivWeight0_apply_of_ne`,
  `csSecondDerivWeight0_eq_unconditional`, `isSymm_csSecondDerivWeight0`
- `hasDerivAt_norm_sub_sq`, `hasDerivAt_csDistSq1`, `hasDerivAt_csWeight`,
  `hasDerivAt_csWeight_of_add`, `hasDerivAt_csWeight_vel`, `hasDerivAt_outWeight`,
  `hasDerivAt_outWeight_csWeight`, `hasDerivAt_csDerivWeight_mul_inner`,
  `hasDerivAt_csDerivWeight_mul_inner_uncontrolled`
- `cs_interaction_diff_expand`, `smul_cs_interaction_diff_expand`,
  `sum_cs_interaction_diff_expand`, `hasDerivAt_interaction_sum`,
  `hasDerivAt_csWeight_interaction_sum`, `hasDerivAt_interaction_diff_expand`
- `csDirectZControl`, `cuckerSmale2_directZControl_consensus`,
  `cuckerSmale3_directZControl_consensus`, `cuckerSmale2_direct_beta1_witness`,
  `cuckerSmale3_direct_beta1_witness`

## Source correspondence

Corresponds to `arXiv:2511.19252v1`, Section 4.2 and Section 4.3:
- Section 4.2, Equation `(4.3)` (`\eqref{eq:CS}`) and Section 4.3, Equation `(4.9)`
  (`\eqref{eq:CS3}`): `csDistSq1`, `csWeight`, `isSymm_csWeight`, `isWeightBalanced_csWeight`,
  `isNonnegWeightMatrix_csWeight`, `csWeight_pos_of_ne`, `isStronglyConnected_csWeight`,
  `sum_csWeight_smul_sub_eq`.
- Section 4.2.1 (direct control on velocities) and Section 4.3.1 (direct control on accelerations):
  `csDirectZControl`, `cuckerSmale2_directZControl_consensus`,
  `cuckerSmale3_directZControl_consensus`, `cuckerSmale2_direct_beta1_witness`,
  `cuckerSmale3_direct_beta1_witness`.
- Section 4.2.2, Equations `(4.5)`–`(4.6)` (`\eqref{eq:bij}`, `\eqref{eq:def_ri}`), Section 4.3.2,
  and Section 4.3.3, Equations `(4.15)`–`(4.20)` (`\eqref{eq:dot-aij}`, `\eqref{eq:ddot-aij}`,
  `\eqref{eq:dotz}`, `\eqref{eq:ddotz-pre}`, `\eqref{eq:ddotz}`, `\eqref{eq:dddotz}`):
  `csDerivWeight`, `csDerivWeight_mul_inner_eq_unconditional`, `csSecondDerivWeight0`,
  `csSecondDerivWeight0_eq_unconditional`, `hasDerivAt_norm_sub_sq`, `hasDerivAt_csDistSq1`,
  `hasDerivAt_csWeight`, `hasDerivAt_csWeight_of_add`, `hasDerivAt_csWeight_vel`,
  `hasDerivAt_outWeight_csWeight`, `hasDerivAt_csDerivWeight_mul_inner`,
  `hasDerivAt_csDerivWeight_mul_inner_uncontrolled`, `cs_interaction_diff_expand`,
  `smul_cs_interaction_diff_expand`, `sum_cs_interaction_diff_expand`,
  `hasDerivAt_interaction_sum`, `hasDerivAt_csWeight_interaction_sum`,
  `hasDerivAt_interaction_diff_expand`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_19252

open scoped Matrix

/-! ### 1. Cucker–Smale Weight Matrices and Algebraic Properties -/

section DistSq1

variable {ι E : Type*} [NormedAddCommGroup E]

/-- Regularized squared inter-agent distance `1 + ‖x i - x j‖ ^ 2` appearing in the denominator of
the Cucker–Smale communication kernel. -/
noncomputable def csDistSq1 (x : ι → E) (i j : ι) : ℝ :=
  1 + ‖x i - x j‖ ^ 2

theorem csDistSq1_def (x : ι → E) (i j : ι) :
    csDistSq1 x i j = 1 + ‖x i - x j‖ ^ 2 := rfl

@[simp, grind =]
theorem csDistSq1_apply (x : ι → E) (i j : ι) :
    csDistSq1 x i j = 1 + ‖x i - x j‖ ^ 2 := rfl

/-- Along the diagonal `i = j`, `csDistSq1 x i i = 1`. -/
theorem csDistSq1_self (x : ι → E) (i : ι) :
    csDistSq1 x i i = 1 := by
  simp [csDistSq1_apply]

/-- Every regularized squared distance `csDistSq1 x i j` is bounded below by `1`. -/
theorem one_le_csDistSq1 (x : ι → E) (i j : ι) :
    1 ≤ csDistSq1 x i j := by
  rw [csDistSq1_apply]
  linarith [sq_nonneg ‖x i - x j‖]

/-- Every regularized squared distance `csDistSq1 x i j` is strictly positive. -/
theorem csDistSq1_pos (x : ι → E) (i j : ι) :
    0 < csDistSq1 x i j :=
   zero_lt_one.trans_le (one_le_csDistSq1 x i j)

/-- Symmetry of the regularized squared inter-agent distance: `csDistSq1 x j i = csDistSq1 x i j`.
-/
theorem csDistSq1_symm (x : ι → E) (i j : ι) :
    csDistSq1 x j i = csDistSq1 x i j := by
  rw [csDistSq1_apply, csDistSq1_apply, norm_sub_rev]

end DistSq1

section CSWeightsNormed

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]

/-- Loopless Cucker–Smale communication weight matrix with off-diagonal entries
`(K / card ι) * (1 + ‖x i - x j‖ ^ 2) ^ (-β)` and zero diagonal entries. -/
noncomputable def csWeight (K β : ℝ) (x : ι → E) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦
    if i = j then 0 else (K / (Fintype.card ι : ℝ)) * (csDistSq1 x i j) ^ (-β)

theorem csWeight_def (K β : ℝ) (x : ι → E) :
    csWeight K β x =
      Matrix.of fun i j ↦
        if i = j then 0 else (K / (Fintype.card ι : ℝ)) * (csDistSq1 x i j) ^ (-β) := rfl

@[simp, grind =]
theorem csWeight_apply (K β : ℝ) (x : ι → E) (i j : ι) :
    csWeight K β x i j =
      if i = j then 0 else (K / (Fintype.card ι : ℝ)) * (csDistSq1 x i j) ^ (-β) := rfl

/-- Diagonal entries of `csWeight K β x` vanish identically. -/
theorem csWeight_diag (K β : ℝ) (x : ι → E) (i : ι) :
    csWeight K β x i i = 0 := by
  simp [csWeight_apply]

/-- Off-diagonal entries `i ≠ j` of `csWeight K β x` equal
`(K / card ι) * (csDistSq1 x i j) ^ (-β)`. -/
theorem csWeight_apply_of_ne (K β : ℝ) (x : ι → E) {i j : ι} (hij : i ≠ j) :
    csWeight K β x i j = (K / (Fintype.card ι : ℝ)) * (csDistSq1 x i j) ^ (-β) := by
  simp [csWeight_apply, hij]

/-- `csWeight K β x` is symmetric for every `K`, `β`, and configuration `x`. -/
theorem isSymm_csWeight (K β : ℝ) (x : ι → E) :
    (csWeight K β x).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, csWeight_apply, eq_comm (a := j) (b := i),
    csDistSq1_symm x j i]

/-- `csWeight K β x` is weight-balanced for every `K`, `β`, and configuration `x`. -/
theorem isWeightBalanced_csWeight (K β : ℝ) (x : ι → E) :
    (csWeight K β x).IsWeightBalanced :=
  (isSymm_csWeight K β x).isWeightBalanced

/-- In-weights and out-weights of `csWeight K β x` coincide at every agent `i`. -/
theorem inWeight_csWeight_eq_outWeight (K β : ℝ) (x : ι → E) (i : ι) :
    (csWeight K β x).inWeight i = (csWeight K β x).outWeight i :=
  ((isWeightBalanced_csWeight K β x).outWeight_eq_inWeight i).symm

/-- For `0 ≤ K`, `csWeight K β x` is a nonnegative weight matrix. -/
theorem isNonnegWeightMatrix_csWeight {K : ℝ} (hK : 0 ≤ K) (β : ℝ) (x : ι → E) :
    (csWeight K β x).IsNonnegWeightMatrix := by
  rw [Matrix.isNonnegWeightMatrix_iff]
  intro i j
  rw [csWeight_apply]
  split_ifs with hij
  · exact le_rfl
  · exact mul_nonneg (div_nonneg hK (Nat.cast_nonneg _))
      (Real.rpow_nonneg (csDistSq1_pos x i j).le (-β))

/-- For `0 ≤ K`, every out-weight `(csWeight K β x).outWeight i` is nonnegative. -/
theorem outWeight_csWeight_nonneg {K : ℝ} (hK : 0 ≤ K) (β : ℝ) (x : ι → E) (i : ι) :
    0 ≤ (csWeight K β x).outWeight i :=
  Matrix.outWeight_nonneg (isNonnegWeightMatrix_csWeight hK β x) i

/-- For `0 < K` and `i ≠ j`, the off-diagonal Cucker–Smale weight `csWeight K β x i j` is strictly
positive. -/
theorem csWeight_pos_of_ne {K : ℝ} (hK : 0 < K) (β : ℝ) (x : ι → E) {i j : ι} (hij : i ≠ j) :
    0 < csWeight K β x i j := by
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i⟩)
  rw [csWeight_apply_of_ne K β x hij]
  exact mul_pos (div_pos hK hcard) (Real.rpow_pos_of_pos (csDistSq1_pos x i j) (-β))

/-- For `0 < K`, the loopless complete communication graph induced by `csWeight K β x` is strongly
connected for every `β : ℝ` and configuration `x : ι → E`. -/
theorem isStronglyConnected_csWeight {K : ℝ} (hK : 0 < K) (β : ℝ) (x : ι → E) :
    (csWeight K β x).IsStronglyConnected := by
  rw [Matrix.isStronglyConnected_iff]
  intro i j
  by_cases hij : i = j
  · subst hij
    exact .refl
  · exact .single ((Matrix.supportDigraph_adj _ i j).mpr (csWeight_pos_of_ne hK β x hij))

/-- Self-loop invariance of the Cucker–Smale pairwise interaction sum: omitting or including the
diagonal `j = i` kernel value leaves `∑ j, csWeight K β x i j • (w j - w i)` unchanged because
`w i - w i = 0`. -/
theorem sum_csWeight_smul_sub_eq {F : Type*} [AddCommGroup F] [Module ℝ F]
    (K β : ℝ) (x : ι → E) (w : ι → F) (i : ι) :
    ∑ j, csWeight K β x i j • (w j - w i) =
      ∑ j, ((K / (Fintype.card ι : ℝ)) * (csDistSq1 x i j) ^ (-β)) • (w j - w i) := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij
    simp
  · rw [csWeight_apply_of_ne K β x hij]

/-- First-order Cucker–Smale derivative weight matrix with off-diagonal entries
`-(2 * β * K / card ι) * (csDistSq1 x i j) ^ (-β - 1)` and zero diagonal entries. -/
noncomputable def csDerivWeight (K β : ℝ) (x : ι → E) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦
    if i = j then 0 else -(2 * β * K / (Fintype.card ι : ℝ)) * (csDistSq1 x i j) ^ (-β - 1)

theorem csDerivWeight_def (K β : ℝ) (x : ι → E) :
    csDerivWeight K β x =
      Matrix.of fun i j ↦
        if i = j then 0
        else -(2 * β * K / (Fintype.card ι : ℝ)) * (csDistSq1 x i j) ^ (-β - 1) := rfl

@[simp, grind =]
theorem csDerivWeight_apply (K β : ℝ) (x : ι → E) (i j : ι) :
    csDerivWeight K β x i j =
      if i = j then 0
      else -(2 * β * K / (Fintype.card ι : ℝ)) * (csDistSq1 x i j) ^ (-β - 1) := rfl

/-- Diagonal entries of `csDerivWeight K β x` vanish identically. -/
theorem csDerivWeight_diag (K β : ℝ) (x : ι → E) (i : ι) :
    csDerivWeight K β x i i = 0 := by
  simp [csDerivWeight_apply]

/-- Off-diagonal entries `i ≠ j` of `csDerivWeight K β x` equal
`-(2 * β * K / card ι) * (csDistSq1 x i j) ^ (-β - 1)`. -/
theorem csDerivWeight_apply_of_ne (K β : ℝ) (x : ι → E) {i j : ι} (hij : i ≠ j) :
    csDerivWeight K β x i j =
      -(2 * β * K / (Fintype.card ι : ℝ)) * (csDistSq1 x i j) ^ (-β - 1) := by
  simp [csDerivWeight_apply, hij]

/-- `csDerivWeight K β x` is symmetric for every `K`, `β`, and configuration `x`. -/
theorem isSymm_csDerivWeight (K β : ℝ) (x : ι → E) :
    (csDerivWeight K β x).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, csDerivWeight_apply, eq_comm (a := j) (b := i),
    csDistSq1_symm x j i]

/-- For `0 ≤ K` and `0 ≤ β`, every entry of `csDerivWeight K β x` is nonpositive. -/
theorem csDerivWeight_nonpos {K β : ℝ} (hK : 0 ≤ K) (hβ : 0 ≤ β) (x : ι → E) (i j : ι) :
    csDerivWeight K β x i j ≤ 0 := by
  rw [csDerivWeight_apply]
  split_ifs with hij
  · exact le_rfl
  · have hcoeff : 0 ≤ 2 * β * K / (Fintype.card ι : ℝ) := by positivity
    have hrpow : 0 ≤ (csDistSq1 x i j) ^ (-β - 1) :=
      Real.rpow_nonneg (csDistSq1_pos x i j).le (-β - 1)
    nlinarith

/-- For `0 < K`, `0 < β`, and `i ≠ j`, `csDerivWeight K β x i j` is strictly negative. -/
theorem csDerivWeight_neg_of_ne {K β : ℝ} (hK : 0 < K) (hβ : 0 < β) (x : ι → E)
    {i j : ι} (hij : i ≠ j) :
    csDerivWeight K β x i j < 0 := by
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i⟩)
  have hcoeff : 0 < 2 * β * K / (Fintype.card ι : ℝ) := div_pos (by positivity) hcard
  have hrpow : 0 < (csDistSq1 x i j) ^ (-β - 1) :=
    Real.rpow_pos_of_pos (csDistSq1_pos x i j) (-β - 1)
  rw [csDerivWeight_apply_of_ne K β x hij, neg_mul]
  exact neg_lt_zero.mpr (mul_pos hcoeff hrpow)

end CSWeightsNormed

section CSWeightsInner

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma inner_sub_rev (a b c d : E) :
    inner ℝ (b - a) (d - c) = inner ℝ (a - b) (c - d) := by
  rw [← neg_sub a b, ← neg_sub c d, inner_neg_left, inner_neg_right, neg_neg]

section FintypeDecidable

variable [Fintype ι] [DecidableEq ι]

/-- Because `x i - x i = 0` annihilates the inner product at `i = j`, multiplying
`csDerivWeight K β x i j` by `inner ℝ (x i - x j) (y i - y j)` agrees unconditionally for all
`i, j : ι` with the off-diagonal power formula. -/
theorem csDerivWeight_mul_inner_eq_unconditional (K β : ℝ) (x y : ι → E) (i j : ι) :
    csDerivWeight K β x i j * inner ℝ (x i - x j) (y i - y j) =
      -(2 * β * K / (Fintype.card ι : ℝ)) * (csDistSq1 x i j) ^ (-β - 1) *
        inner ℝ (x i - x j) (y i - y j) := by
  by_cases hij : i = j
  · subst hij
    simp
  · rw [csDerivWeight_apply_of_ne K β x hij]

/-- Uncontrolled part of the second time derivative of the Cucker–Smale weight matrix along a
second-order jet `(x, v, z)`. -/
noncomputable def csSecondDerivWeight0 (K β : ℝ) (x v z : ι → E) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦
    if i = j then 0
    else (1 / (Fintype.card ι : ℝ)) *
      (4 * β * (β + 1) * K * (csDistSq1 x i j) ^ (-β - 2) *
          (inner ℝ (x i - x j) (v i - v j)) ^ 2 -
        2 * β * K * (csDistSq1 x i j) ^ (-β - 1) *
          (‖v i - v j‖ ^ 2 + inner ℝ (x i - x j) (z i - z j)))

theorem csSecondDerivWeight0_def (K β : ℝ) (x v z : ι → E) :
    csSecondDerivWeight0 K β x v z =
      Matrix.of fun i j ↦
        if i = j then 0
        else (1 / (Fintype.card ι : ℝ)) *
          (4 * β * (β + 1) * K * (csDistSq1 x i j) ^ (-β - 2) *
              (inner ℝ (x i - x j) (v i - v j)) ^ 2 -
            2 * β * K * (csDistSq1 x i j) ^ (-β - 1) *
              (‖v i - v j‖ ^ 2 + inner ℝ (x i - x j) (z i - z j))) := rfl

@[simp, grind =]
theorem csSecondDerivWeight0_apply (K β : ℝ) (x v z : ι → E) (i j : ι) :
    csSecondDerivWeight0 K β x v z i j =
      if i = j then 0
      else (1 / (Fintype.card ι : ℝ)) *
        (4 * β * (β + 1) * K * (csDistSq1 x i j) ^ (-β - 2) *
            (inner ℝ (x i - x j) (v i - v j)) ^ 2 -
          2 * β * K * (csDistSq1 x i j) ^ (-β - 1) *
            (‖v i - v j‖ ^ 2 + inner ℝ (x i - x j) (z i - z j))) := rfl

/-- Diagonal entries of `csSecondDerivWeight0 K β x v z` vanish identically. -/
theorem csSecondDerivWeight0_diag (K β : ℝ) (x v z : ι → E) (i : ι) :
    csSecondDerivWeight0 K β x v z i i = 0 := by
  simp [csSecondDerivWeight0_apply]

/-- Off-diagonal entries `i ≠ j` of `csSecondDerivWeight0 K β x v z` evaluate directly to the
second-order Cucker–Smale jet formula. -/
theorem csSecondDerivWeight0_apply_of_ne (K β : ℝ) (x v z : ι → E) {i j : ι} (hij : i ≠ j) :
    csSecondDerivWeight0 K β x v z i j =
      (1 / (Fintype.card ι : ℝ)) *
        (4 * β * (β + 1) * K * (csDistSq1 x i j) ^ (-β - 2) *
            (inner ℝ (x i - x j) (v i - v j)) ^ 2 -
          2 * β * K * (csDistSq1 x i j) ^ (-β - 1) *
            (‖v i - v j‖ ^ 2 + inner ℝ (x i - x j) (z i - z j))) := by
  simp [csSecondDerivWeight0_apply, hij]

/-- Unconditional representation of `csSecondDerivWeight0`: the off-diagonal jet formula already
evaluates to `0` at `i = j` because `x i - x i = 0` and `v i - v i = 0`. -/
theorem csSecondDerivWeight0_eq_unconditional (K β : ℝ) (x v z : ι → E) (i j : ι) :
    csSecondDerivWeight0 K β x v z i j =
      (1 / (Fintype.card ι : ℝ)) *
        (4 * β * (β + 1) * K * (csDistSq1 x i j) ^ (-β - 2) *
            (inner ℝ (x i - x j) (v i - v j)) ^ 2 -
          2 * β * K * (csDistSq1 x i j) ^ (-β - 1) *
            (‖v i - v j‖ ^ 2 + inner ℝ (x i - x j) (z i - z j))) := by
  by_cases hij : i = j
  · subst hij
    simp
  · exact csSecondDerivWeight0_apply_of_ne K β x v z hij

/-- `csSecondDerivWeight0 K β x v z` is symmetric for all parameters `K, β` and configurations
`x, v, z`. -/
theorem isSymm_csSecondDerivWeight0 (K β : ℝ) (x v z : ι → E) :
    (csSecondDerivWeight0 K β x v z).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, csSecondDerivWeight0_eq_unconditional,
    csSecondDerivWeight0_eq_unconditional, csDistSq1_symm x j i,
    inner_sub_rev (x i) (x j) (v i) (v j), norm_sub_rev (v j) (v i),
    inner_sub_rev (x i) (x j) (z i) (z j)]

end FintypeDecidable

/-! ### 2. Exact `HasDerivAt` First- and Second-Order Jet Calculus -/

/-- Time derivative of a squared norm difference `s ↦ ‖f s - g s‖ ^ 2` in any real inner product
space `E`. -/
theorem hasDerivAt_norm_sub_sq {f g : ℝ → E} {df dg : E} {t : ℝ}
    (hf : HasDerivAt f df t) (hg : HasDerivAt g dg t) :
    HasDerivAt (fun s ↦ ‖f s - g s‖ ^ 2) (2 * inner ℝ (f t - g t) (df - dg)) t :=
  (hf.sub hg).norm_sq

/-- Time derivative of the regularized squared inter-agent distance `s ↦ csDistSq1 (x s) i j`. -/
theorem hasDerivAt_csDistSq1 {x : ℝ → ι → E} {dx : ι → E} {t : ℝ} {i j : ι}
    (hxi : HasDerivAt (fun s ↦ x s i) (dx i) t)
    (hxj : HasDerivAt (fun s ↦ x s j) (dx j) t) :
    HasDerivAt (fun s ↦ csDistSq1 (x s) i j)
      (2 * inner ℝ (x t i - x t j) (dx i - dx j)) t := by
  have hd := (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_norm_sub_sq hxi hxj)
  simpa only [csDistSq1_apply, zero_add] using hd

section JetWeights

variable [Fintype ι] [DecidableEq ι]

/-- Exact time derivative of every entry `s ↦ csWeight K β (x s) i j` (for both `i = j` and
`i ≠ j`) and arbitrary `K, β : ℝ`. -/
theorem hasDerivAt_csWeight (K β : ℝ) {x : ℝ → ι → E} {dx : ι → E} {t : ℝ} {i j : ι}
    (hxi : HasDerivAt (fun s ↦ x s i) (dx i) t)
    (hxj : HasDerivAt (fun s ↦ x s j) (dx j) t) :
    HasDerivAt (fun s ↦ csWeight K β (x s) i j)
      (csDerivWeight K β (x t) i j * inner ℝ (x t i - x t j) (dx i - dx j)) t := by
  by_cases hij : i = j
  · subst hij
    have hfn : (fun s ↦ csWeight K β (x s) i i) = fun _ ↦ (0 : ℝ) := by
      ext s
      exact csWeight_diag K β (x s) i
    rw [hfn, csDerivWeight_diag, zero_mul]
    exact hasDerivAt_const t (0 : ℝ)
  · have hfn : (fun s ↦ csWeight K β (x s) i j) =
        fun s ↦ (K / (Fintype.card ι : ℝ)) * (csDistSq1 (x s) i j) ^ (-β) := by
      ext s
      exact csWeight_apply_of_ne K β (x s) hij
    have hdist := hasDerivAt_csDistSq1 hxi hxj
    have hrpow := (hdist.rpow_const (p := -β) (Or.inl (csDistSq1_pos (x t) i j).ne')).const_mul
      (K / (Fintype.card ι : ℝ))
    have hrhs : (K / (Fintype.card ι : ℝ)) *
          ((2 * inner ℝ (x t i - x t j) (dx i - dx j)) * (-β) *
            (csDistSq1 (x t) i j) ^ (-β - 1)) =
        csDerivWeight K β (x t) i j * inner ℝ (x t i - x t j) (dx i - dx j) := by
      rw [csDerivWeight_apply_of_ne K β (x t) hij]
      ring
    rw [hfn, ← hrhs]
    exact hrpow

/-- Time derivative of `s ↦ csWeight K β (x s) i j` under position-actuated kinematics
`dx k = v k + u k`, splitting linearly into the drift inner product and the control inner product.
-/
theorem hasDerivAt_csWeight_of_add (K β : ℝ) {x : ℝ → ι → E} {v u : ι → E} {t : ℝ} {i j : ι}
    (hxi : HasDerivAt (fun s ↦ x s i) (v i + u i) t)
    (hxj : HasDerivAt (fun s ↦ x s j) (v j + u j) t) :
    HasDerivAt (fun s ↦ csWeight K β (x s) i j)
      (csDerivWeight K β (x t) i j * inner ℝ (x t i - x t j) (v i - v j) +
        csDerivWeight K β (x t) i j * inner ℝ (x t i - x t j) (u i - u j)) t := by
  have hd := hasDerivAt_csWeight K β (dx := fun k ↦ v k + u k) hxi hxj
  have hsplit : (v i + u i) - (v j + u j) = (v i - v j) + (u i - u j) := by abel
  simpa only [hsplit, inner_add_right, mul_add] using hd

/-- Time derivative of `s ↦ csWeight K β (x s) i j` along a position-velocity trajectory pair
`(x, v)` satisfying `d/dt (x t k) = v t k` at `k = i, j`. -/
theorem hasDerivAt_csWeight_vel (K β : ℝ) {x v : ℝ → ι → E} {t : ℝ} {i j : ι}
    (hxi : HasDerivAt (fun s ↦ x s i) (v t i) t)
    (hxj : HasDerivAt (fun s ↦ x s j) (v t j) t) :
    HasDerivAt (fun s ↦ csWeight K β (x s) i j)
      (csDerivWeight K β (x t) i j * inner ℝ (x t i - x t j) (v t i - v t j)) t :=
  hasDerivAt_csWeight K β (dx := v t) hxi hxj

/-- Time derivative of the Cucker–Smale row sum `s ↦ (csWeight K β (x s)).outWeight i`. -/
theorem hasDerivAt_outWeight_csWeight (K β : ℝ) {x : ℝ → ι → E} {dx : ι → E} {t : ℝ}
    (hx : ∀ k, HasDerivAt (fun s ↦ x s k) (dx k) t) (i : ι) :
    HasDerivAt (fun s ↦ (csWeight K β (x s)).outWeight i)
      (∑ k, csDerivWeight K β (x t) i k * inner ℝ (x t i - x t k) (dx i - dx k)) t := by
  simp only [Matrix.outWeight_def]
  exact HasDerivAt.fun_sum fun k _ ↦ hasDerivAt_csWeight K β (hx i) (hx k)

/-- Second-order Cucker–Smale jet derivative: for all `i, j : ι` (both `i = j` and `i ≠ j`) under
velocity-actuated kinematics `d/dt x = v` and `d/dt v = z + u`, the first-order weight derivative
`s ↦ csDerivWeight K β (x s) i j * inner ℝ (x s i - x s j) (v s i - v s j)` differentiates to
`csSecondDerivWeight0 K β (x t) (v t) (z t) i j` plus the linear-in-`u` term
`csDerivWeight K β (x t) i j * inner ℝ (x t i - x t j) (u t i - u t j)`. -/
theorem hasDerivAt_csDerivWeight_mul_inner (K β : ℝ) {x v z u : ℝ → ι → E} {t : ℝ} {i j : ι}
    (hxi : HasDerivAt (fun s ↦ x s i) (v t i) t)
    (hxj : HasDerivAt (fun s ↦ x s j) (v t j) t)
    (hvi : HasDerivAt (fun s ↦ v s i) (z t i + u t i) t)
    (hvj : HasDerivAt (fun s ↦ v s j) (z t j + u t j) t) :
    HasDerivAt
      (fun s ↦ csDerivWeight K β (x s) i j * inner ℝ (x s i - x s j) (v s i - v s j))
      (csSecondDerivWeight0 K β (x t) (v t) (z t) i j +
        csDerivWeight K β (x t) i j * inner ℝ (x t i - x t j) (u t i - u t j)) t := by
  by_cases hij : i = j
  · subst hij
    have hfn : (fun s ↦ csDerivWeight K β (x s) i i *
          inner ℝ (x s i - x s i) (v s i - v s i)) = fun _ ↦ (0 : ℝ) := by
      ext s
      rw [csDerivWeight_diag, zero_mul]
    rw [hfn, csSecondDerivWeight0_diag, csDerivWeight_diag, zero_mul, add_zero]
    exact hasDerivAt_const t (0 : ℝ)
  · have hfn : (fun s ↦ csDerivWeight K β (x s) i j *
          inner ℝ (x s i - x s j) (v s i - v s j)) =
        fun s ↦ (-(2 * β * K / (Fintype.card ι : ℝ)) * (csDistSq1 (x s) i j) ^ (-β - 1)) *
          inner ℝ (x s i - x s j) (v s i - v s j) := by
      ext s
      rw [csDerivWeight_apply_of_ne K β (x s) hij]
    have hdist := hasDerivAt_csDistSq1 (dx := v t) hxi hxj
    have hexp_eq : (-β - 1) - 1 = -β - 2 := by ring
    have hb : HasDerivAt
        (fun s ↦ -(2 * β * K / (Fintype.card ι : ℝ)) * (csDistSq1 (x s) i j) ^ (-β - 1))
        (-(2 * β * K / (Fintype.card ι : ℝ)) *
          ((2 * inner ℝ (x t i - x t j) (v t i - v t j)) * (-β - 1) *
            (csDistSq1 (x t) i j) ^ (-β - 2))) t := by
      have hr := (hdist.rpow_const (p := -β - 1)
        (Or.inl (csDistSq1_pos (x t) i j).ne')).const_mul
        (-(2 * β * K / (Fintype.card ι : ℝ)))
      rwa [hexp_eq] at hr
    have hinner : HasDerivAt (fun s ↦ inner ℝ (x s i - x s j) (v s i - v s j))
        (inner ℝ (x t i - x t j) ((z t i + u t i) - (z t j + u t j)) +
          ‖v t i - v t j‖ ^ 2) t := by
      have hi := (hxi.fun_sub hxj).inner ℝ (hvi.fun_sub hvj)
      rwa [real_inner_self_eq_norm_sq] at hi
    have hprod := hb.fun_mul hinner
    have hvsplit : (z t i + u t i) - (z t j + u t j) =
        (z t i - z t j) + (u t i - u t j) := by abel
    have hrhs : (-(2 * β * K / (Fintype.card ι : ℝ)) *
            ((2 * inner ℝ (x t i - x t j) (v t i - v t j)) * (-β - 1) *
              (csDistSq1 (x t) i j) ^ (-β - 2))) *
          inner ℝ (x t i - x t j) (v t i - v t j) +
        (-(2 * β * K / (Fintype.card ι : ℝ)) * (csDistSq1 (x t) i j) ^ (-β - 1)) *
          (inner ℝ (x t i - x t j) ((z t i + u t i) - (z t j + u t j)) +
            ‖v t i - v t j‖ ^ 2) =
        csSecondDerivWeight0 K β (x t) (v t) (z t) i j +
          csDerivWeight K β (x t) i j * inner ℝ (x t i - x t j) (u t i - u t j) := by
      rw [hvsplit, inner_add_right, csSecondDerivWeight0_apply_of_ne K β (x t) (v t) (z t) hij,
        csDerivWeight_apply_of_ne K β (x t) hij]
      ring
    rw [hfn, ← hrhs]
    exact hprod

/-- Uncontrolled (`u = 0`) specialization of `hasDerivAt_csDerivWeight_mul_inner`: when
`d/dt x = v` and `d/dt v = z`, the derivative of
`s ↦ csDerivWeight K β (x s) i j * inner ℝ (x s i - x s j) (v s i - v s j)` equals
`csSecondDerivWeight0 K β (x t) (v t) (z t) i j`. -/
theorem hasDerivAt_csDerivWeight_mul_inner_uncontrolled (K β : ℝ) {x v z : ℝ → ι → E} {t : ℝ}
    {i j : ι}
    (hxi : HasDerivAt (fun s ↦ x s i) (v t i) t)
    (hxj : HasDerivAt (fun s ↦ x s j) (v t j) t)
    (hvi : HasDerivAt (fun s ↦ v s i) (z t i) t)
    (hvj : HasDerivAt (fun s ↦ v s j) (z t j) t) :
    HasDerivAt
      (fun s ↦ csDerivWeight K β (x s) i j * inner ℝ (x s i - x s j) (v s i - v s j))
      (csSecondDerivWeight0 K β (x t) (v t) (z t) i j) t := by
  have hvi' : HasDerivAt (fun s ↦ v s i) (z t i + (0 : ℝ → ι → E) t i) t := by simpa using hvi
  have hvj' : HasDerivAt (fun s ↦ v s j) (z t j + (0 : ℝ → ι → E) t j) t := by simpa using hvj
  simpa using hasDerivAt_csDerivWeight_mul_inner K β hxi hxj hvi' hvj'

end JetWeights

end CSWeightsInner

section InteractionAlgebraAndDeriv

variable {ι : Type*} [Fintype ι]

section AlgebraOnly

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Pairwise difference of two consensus interaction sums expressed in terms of row-weight
differences `A j k - A i k` and out-weights `A.outWeight`. -/
theorem cs_interaction_diff_expand (A : Matrix ι ι ℝ) (w : ι → E) (i j : ι) :
    (∑ k, A j k • (w k - w j)) - (∑ k, A i k • (w k - w i)) =
      (∑ k, (A j k - A i k) • w k) - A.outWeight j • w j + A.outWeight i • w i := by
  have hrow : ∀ a : ι, ∑ k, A a k • (w k - w a) = (∑ k, A a k • w k) - A.outWeight a • w a :=
    fun a ↦ by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, Matrix.outWeight_def]
  have hdiff : (∑ k, A j k • w k) - (∑ k, A i k • w k) = ∑ k, (A j k - A i k) • w k := by
    simp_rw [sub_smul, Finset.sum_sub_distrib]
  rw [hrow j, hrow i, ← hdiff]
  abel

/-- Single-edge scaled consensus difference identity expanding
`A i j • ((∑ k, A j k • (w k - w j)) - (∑ k, A i k • (w k - w i)))`. -/
theorem smul_cs_interaction_diff_expand (A : Matrix ι ι ℝ) (w : ι → E) (i j : ι) :
    A i j • ((∑ k, A j k • (w k - w j)) - (∑ k, A i k • (w k - w i))) =
      (∑ k, (A i j * (A j k - A i k)) • w k) + (A i j * A.outWeight i) • w i -
        (A i j * A.outWeight j) • w j := by
  rw [cs_interaction_diff_expand, smul_add, smul_sub, Finset.smul_sum]
  simp_rw [smul_smul]
  abel

/-- Weighted sum of pairwise consensus interaction differences: expands
`∑ j, A i j • ((∑ k, A j k • (w k - w j)) - (∑ k, A i k • (w k - w i)))` in terms of `A`,
`A.outWeight i ^ 2`, and `A.outWeight j`. -/
theorem sum_cs_interaction_diff_expand (A : Matrix ι ι ℝ) (w : ι → E) (i : ι) :
    ∑ j, A i j • ((∑ k, A j k • (w k - w j)) - (∑ k, A i k • (w k - w i))) =
      (∑ j, ∑ k, (A i j * (A j k - A i k)) • w k) + ((A.outWeight i) ^ 2) • w i -
        ∑ j, (A i j * A.outWeight j) • w j := by
  simp_rw [smul_cs_interaction_diff_expand, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_smul, ← Finset.sum_mul, ← Matrix.outWeight_def, sq]

end AlgebraOnly

section DerivOutWeight

/-- Time derivative of the weighted out-degree `s ↦ (A s).outWeight i` for any differentiable
matrix trajectory `A : ℝ → Matrix ι ι ℝ`. -/
theorem hasDerivAt_outWeight {A : ℝ → Matrix ι ι ℝ} {dA : Matrix ι ι ℝ} {t : ℝ} {i : ι}
    (hA : ∀ k, HasDerivAt (fun s ↦ A s i k) (dA i k) t) :
    HasDerivAt (fun s ↦ (A s).outWeight i) (∑ k, dA i k) t := by
  simp only [Matrix.outWeight_def]
  exact HasDerivAt.fun_sum fun k _ ↦ hA k

end DerivOutWeight

section DerivNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Product-rule time derivative of a pairwise consensus interaction sum
`s ↦ ∑ j, A s i j • (w s j - w s i)`. -/
theorem hasDerivAt_interaction_sum {A : ℝ → Matrix ι ι ℝ} {dA : Matrix ι ι ℝ}
    {w : ℝ → ι → E} {dw : ι → E} {t : ℝ} {i : ι}
    (hA : ∀ j, HasDerivAt (fun s ↦ A s i j) (dA i j) t)
    (hw : ∀ j, HasDerivAt (fun s ↦ w s j) (dw j) t) :
    HasDerivAt (fun s ↦ ∑ j, A s i j • (w s j - w s i))
      (∑ j, (dA i j • (w t j - w t i) + A t i j • (dw j - dw i))) t := by
  refine HasDerivAt.fun_sum fun j _ ↦ ?_
  have hterm := (hA j).fun_smul ((hw j).fun_sub (hw i))
  rwa [add_comm] at hterm

/-- Expanded time derivative of the difference of two consensus interaction sums
`s ↦ (∑ k, A s j k • (w s k - w s j)) - (∑ k, A s i k • (w s k - w s i))` in terms of row-weight
derivatives and out-weight derivatives. -/
theorem hasDerivAt_interaction_diff_expand {A : ℝ → Matrix ι ι ℝ} {dA : Matrix ι ι ℝ}
    {w : ℝ → ι → E} {dw : ι → E} {t : ℝ} {i j : ι}
    (hAi : ∀ k, HasDerivAt (fun s ↦ A s i k) (dA i k) t)
    (hAj : ∀ k, HasDerivAt (fun s ↦ A s j k) (dA j k) t)
    (hw : ∀ k, HasDerivAt (fun s ↦ w s k) (dw k) t) :
    HasDerivAt
      (fun s ↦ (∑ k, A s j k • (w s k - w s j)) - (∑ k, A s i k • (w s k - w s i)))
      ((∑ k, (dA j k - dA i k) • w t k) + (∑ k, (A t j k - A t i k) • dw k) -
        (∑ k, dA j k) • w t j - (A t).outWeight j • dw j +
        (∑ k, dA i k) • w t i + (A t).outWeight i • dw i) t := by
  have hfn : (fun s ↦ (∑ k, A s j k • (w s k - w s j)) - (∑ k, A s i k • (w s k - w s i))) =
      fun s ↦ (∑ k, (A s j k - A s i k) • w s k) - (A s).outWeight j • w s j +
        (A s).outWeight i • w s i := by
    ext s
    exact cs_interaction_diff_expand (A s) (w s) i j
  have hsum : HasDerivAt (fun s ↦ ∑ k, (A s j k - A s i k) • w s k)
      ((∑ k, (A t j k - A t i k) • dw k) + ∑ k, (dA j k - dA i k) • w t k) t := by
    have hs := HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦
      ((hAj k).fun_sub (hAi k)).fun_smul (hw k)
    simpa only [Finset.sum_add_distrib] using hs
  have hj_out := (hasDerivAt_outWeight hAj).fun_smul (hw j)
  have hi_out := (hasDerivAt_outWeight hAi).fun_smul (hw i)
  have hcomb := (hsum.fun_sub hj_out).fun_add hi_out
  have hrhs : ((∑ k, (A t j k - A t i k) • dw k) + ∑ k, (dA j k - dA i k) • w t k) -
        ((A t).outWeight j • dw j + (∑ k, dA j k) • w t j) +
        ((A t).outWeight i • dw i + (∑ k, dA i k) • w t i) =
      (∑ k, (dA j k - dA i k) • w t k) + (∑ k, (A t j k - A t i k) • dw k) -
        (∑ k, dA j k) • w t j - (A t).outWeight j • dw j +
        (∑ k, dA i k) • w t i + (A t).outWeight i • dw i := by abel
  rw [hfn, ← hrhs]
  exact hcomb

end DerivNormedSpace

section DerivCSInteraction

variable [DecidableEq ι] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Product-rule time derivative of the Cucker–Smale pairwise interaction sum
`s ↦ ∑ j, csWeight K β (x s) i j • (w s j - w s i)`. -/
theorem hasDerivAt_csWeight_interaction_sum (K β : ℝ) {x w : ℝ → ι → E} {dx dw : ι → E}
    {t : ℝ} {i : ι}
    (hx : ∀ j, HasDerivAt (fun s ↦ x s j) (dx j) t)
    (hw : ∀ j, HasDerivAt (fun s ↦ w s j) (dw j) t) :
    HasDerivAt (fun s ↦ ∑ j, csWeight K β (x s) i j • (w s j - w s i))
      (∑ j, ((csDerivWeight K β (x t) i j * inner ℝ (x t i - x t j) (dx i - dx j)) •
        (w t j - w t i) + csWeight K β (x t) i j • (dw j - dw i))) t :=
  hasDerivAt_interaction_sum
    (dA := Matrix.of fun a b ↦
      csDerivWeight K β (x t) a b * inner ℝ (x t a - x t b) (dx a - dx b))
    (fun j ↦ hasDerivAt_csWeight K β (hx i) (hx j)) hw

end DerivCSInteraction

end InteractionAlgebraAndDeriv

/-! ### 3. Second-Order and Third-Order Cucker–Smale Direct Z-Control -/

section CSDirectZControl

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Direct Z-control feedback law specialized to the Cucker–Smale communication matrix
`csWeight K β x`: `-lam • (w i - agentMean w) - ∑ j, csWeight K β x i j • (w j - w i)`. -/
noncomputable def csDirectZControl (lam K β : ℝ) (x w : ι → E) (i : ι) : E :=
  directZControl lam (csWeight K β x) w i

theorem csDirectZControl_def (lam K β : ℝ) (x w : ι → E) (i : ι) :
    csDirectZControl lam K β x w i = directZControl lam (csWeight K β x) w i := rfl

/-- Explicit agentwise formula for `csDirectZControl` in terms of `agentMean w` and
`csWeight K β x`. -/
theorem csDirectZControl_apply (lam K β : ℝ) (x w : ι → E) (i : ι) :
    csDirectZControl lam K β x w i =
      -lam • (w i - agentMean w) - ∑ j, csWeight K β x i j • (w j - w i) :=
  rfl

/-- Unconditional kernel representation of `csDirectZControl` obtained by self-loop invariance. -/
theorem csDirectZControl_eq_unconditional (lam K β : ℝ) (x w : ι → E) (i : ι) :
    csDirectZControl lam K β x w i =
      -lam • (w i - agentMean w) -
        ∑ j, ((K / (Fintype.card ι : ℝ)) * (csDistSq1 x i j) ^ (-β)) • (w j - w i) := by
  rw [csDirectZControl_apply, sum_csWeight_smul_sub_eq]

/-- Direct Z-control exponential velocity consensus for the second-order Cucker–Smale flocking
system on a nonempty finite agent set: for `0 < lam` and arbitrary `K, β : ℝ` (including the
conditional flocking regime `β > 1 / 2`), every controlled solution preserves the mean velocity
`agentMean (x 1 t) = agentMean (x 1 0)`, satisfies `d/dt e_i = -lam • e_i`, exhibits exact
exponential velocity error decay at rate `lam` and consensus parameter decay at rate `2 * lam`, and
achieves asymptotic velocity consensus. -/
theorem cuckerSmale2_directZControl_consensus [Nonempty ι] {lam K β : ℝ} (hlam : 0 < lam)
    {x : Fin 2 → ℝ → ι → E}
    (hx : IsDirectControlledSol (csWeight K β)
      (fun t ↦ csDirectZControl lam K β (x 0 t) (x 1 t)) x) :
    (∀ t : ℝ, agentMean (x 1 t) = agentMean (x 1 0)) ∧
      (∀ (t : ℝ) (i : ι), HasDerivAt (fun s ↦ topConsensusError (x 1) s i)
        (-lam • topConsensusError (x 1) t i) t) ∧
      (∀ (t : ℝ) (i : ι), topConsensusError (x 1) t i =
        Real.exp (-lam * t) • topConsensusError (x 1) 0 i) ∧
      (∀ t : ℝ, consensusParam (x 1 t) = Real.exp (-2 * lam * t) * consensusParam (x 1 0)) ∧
      AchievesTopConsensus (x 1) ∧
      Filter.Tendsto (fun t ↦ consensusParam (x 1 t)) Filter.atTop (nhds 0) := by
  have hbal : ∀ t : ℝ, (csWeight K β (x 0 t)).IsWeightBalanced :=
    fun t ↦ isWeightBalanced_csWeight K β (x 0 t)
  have hlast : (1 : Fin 2) = Fin.last 1 := rfl
  have hx' : IsDirectControlledSol (csWeight K β)
      (fun t ↦ directZControl lam (csWeight K β (x 0 t)) (x (Fin.last 1) t)) x := hx
  rw [hlast]
  exact ⟨agentMean_top_eq_initial_of_directZControl hx' hbal,
    hasDerivAt_topConsensusError_of_directZControl hx' hbal,
    topConsensusError_eq_exp_smul_of_directZControl hx' hbal,
    consensusParam_eq_exp_mul_initial_of_directZControl hx' hbal,
    achievesTopConsensus_of_directZControl hlam hx' hbal,
    tendsto_consensusParam_of_directZControl hlam hx' hbal⟩

/-- Direct Z-control exponential acceleration consensus for the third-order generalized
Cucker–Smale flocking system on a nonempty finite agent set: for `0 < lam` and arbitrary
`K, β : ℝ` (including `β > 1 / 2`), every controlled solution preserves the mean acceleration
`agentMean (x 2 t) = agentMean (x 2 0)`, satisfies `d/dt e_i = -lam • e_i`, exhibits exact
exponential acceleration error decay at rate `lam` and consensus parameter decay at rate `2 * lam`,
and achieves asymptotic acceleration consensus. -/
theorem cuckerSmale3_directZControl_consensus [Nonempty ι] {lam K β : ℝ} (hlam : 0 < lam)
    {x : Fin 3 → ℝ → ι → E}
    (hx : IsDirectControlledSol (csWeight K β)
      (fun t ↦ csDirectZControl lam K β (x 0 t) (x 2 t)) x) :
    (∀ t : ℝ, agentMean (x 2 t) = agentMean (x 2 0)) ∧
      (∀ (t : ℝ) (i : ι), HasDerivAt (fun s ↦ topConsensusError (x 2) s i)
        (-lam • topConsensusError (x 2) t i) t) ∧
      (∀ (t : ℝ) (i : ι), topConsensusError (x 2) t i =
        Real.exp (-lam * t) • topConsensusError (x 2) 0 i) ∧
      (∀ t : ℝ, consensusParam (x 2 t) = Real.exp (-2 * lam * t) * consensusParam (x 2 0)) ∧
      AchievesTopConsensus (x 2) ∧
      Filter.Tendsto (fun t ↦ consensusParam (x 2 t)) Filter.atTop (nhds 0) := by
  have hbal : ∀ t : ℝ, (csWeight K β (x 0 t)).IsWeightBalanced :=
    fun t ↦ isWeightBalanced_csWeight K β (x 0 t)
  have hlast : (2 : Fin 3) = Fin.last 2 := rfl
  have hx' : IsDirectControlledSol (csWeight K β)
      (fun t ↦ directZControl lam (csWeight K β (x 0 t)) (x (Fin.last 2) t)) x := hx
  rw [hlast]
  exact ⟨agentMean_top_eq_initial_of_directZControl hx' hbal,
    hasDerivAt_topConsensusError_of_directZControl hx' hbal,
    topConsensusError_eq_exp_smul_of_directZControl hx' hbal,
    consensusParam_eq_exp_mul_initial_of_directZControl hx' hbal,
    achievesTopConsensus_of_directZControl hlam hx' hbal,
    tendsto_consensusParam_of_directZControl hlam hx' hbal⟩

end CSDirectZControl

section ConcreteCSWitnesses

private noncomputable def csWitnessInitialProfile : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  fun i ↦ (i : ℝ) • WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))

private lemma consensusParam_csWitnessInitialProfile_pos :
    0 < consensusParam csWitnessInitialProfile := by
  refine lt_of_le_of_ne (consensusParam_nonneg csWitnessInitialProfile) fun h0 ↦ ?_
  have hall := (consensusParam_eq_zero_iff csWitnessInitialProfile).mp h0.symm
  have h01 : csWitnessInitialProfile 0 = csWitnessInitialProfile 1 :=
    (hall 0).trans (hall 1).symm
  have hcoord : ((csWitnessInitialProfile 0).ofLp 0 : ℝ) =
      (csWitnessInitialProfile 1).ofLp 0 :=
    congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) h01
  norm_num [csWitnessInitialProfile] at hcoord

private lemma csWeight_one_one_properties
    (y : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    (csWeight 1 1 y).IsNonnegWeightMatrix ∧
      (csWeight 1 1 y).IsSymm ∧
      (csWeight 1 1 y).IsWeightBalanced ∧
      (csWeight 1 1 y).IsStronglyConnected :=
  ⟨isNonnegWeightMatrix_csWeight zero_le_one 1 y,
    isSymm_csWeight 1 1 y,
    isWeightBalanced_csWeight 1 1 y,
    isStronglyConnected_csWeight zero_lt_one 1 y⟩

/-- Concrete global trajectory witness for the second-order Cucker–Smale direct Z-control system on
`Fin 3` in `EuclideanSpace ℝ (Fin 2)` in the `K = 1`, `β = 1 > 1 / 2`, `lam = 1` regime: strictly
positive initial velocity dispersion `0 < consensusParam (x 1 0)`, nonnegativity, symmetry, weight
balance, strong connectivity, `IsDirectControlledSol` evolution, mean velocity conservation, and
asymptotic velocity consensus hold simultaneously. -/
theorem cuckerSmale2_direct_beta1_witness :
    ∃ x : Fin 2 → ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2),
      0 < consensusParam (x 1 0) ∧
      (∀ t : ℝ,
        (csWeight 1 1 (x 0 t)).IsNonnegWeightMatrix ∧
        (csWeight 1 1 (x 0 t)).IsSymm ∧
        (csWeight 1 1 (x 0 t)).IsWeightBalanced ∧
        (csWeight 1 1 (x 0 t)).IsStronglyConnected) ∧
      IsDirectControlledSol (csWeight 1 1)
        (fun t ↦ csDirectZControl 1 1 1 (x 0 t) (x 1 t)) x ∧
      (∀ t : ℝ, agentMean (x 1 t) = agentMean (x 1 0)) ∧
      AchievesTopConsensus (x 1) := by
  let x : Fin 2 → ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    directZTrajectory 1 1 csWitnessInitialProfile
  have hsol : IsDirectControlledSol (csWeight 1 1)
      (fun t ↦ csDirectZControl 1 1 1 (x 0 t) (x 1 t)) x :=
    isDirectControlledSol_directZTrajectory 1 one_ne_zero (csWeight 1 1) csWitnessInitialProfile
  have hcons := cuckerSmale2_directZControl_consensus zero_lt_one hsol
  refine ⟨x, ?_, fun t ↦ csWeight_one_one_properties (x 0 t), hsol, hcons.1, hcons.2.2.2.2.1⟩
  have hx0 : x 1 0 = csWitnessInitialProfile :=
    directZTrajectory_last_zero 1 1 csWitnessInitialProfile
  rw [hx0]
  exact consensusParam_csWitnessInitialProfile_pos

/-- Concrete global trajectory witness for the third-order generalized Cucker–Smale direct
Z-control system on `Fin 3` in `EuclideanSpace ℝ (Fin 2)` in the `K = 1`, `β = 1 > 1 / 2`,
`lam = 1` regime: strictly positive initial acceleration dispersion `0 < consensusParam (x 2 0)`,
nonnegativity, symmetry, weight balance, strong connectivity, `IsDirectControlledSol` evolution,
mean acceleration conservation, and asymptotic acceleration consensus hold simultaneously. -/
theorem cuckerSmale3_direct_beta1_witness :
    ∃ x : Fin 3 → ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2),
      0 < consensusParam (x 2 0) ∧
      (∀ t : ℝ,
        (csWeight 1 1 (x 0 t)).IsNonnegWeightMatrix ∧
        (csWeight 1 1 (x 0 t)).IsSymm ∧
        (csWeight 1 1 (x 0 t)).IsWeightBalanced ∧
        (csWeight 1 1 (x 0 t)).IsStronglyConnected) ∧
      IsDirectControlledSol (csWeight 1 1)
        (fun t ↦ csDirectZControl 1 1 1 (x 0 t) (x 2 t)) x ∧
      (∀ t : ℝ, agentMean (x 2 t) = agentMean (x 2 0)) ∧
      AchievesTopConsensus (x 2) := by
  let x : Fin 3 → ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    directZTrajectory 2 1 csWitnessInitialProfile
  have hsol : IsDirectControlledSol (csWeight 1 1)
      (fun t ↦ csDirectZControl 1 1 1 (x 0 t) (x 2 t)) x :=
    isDirectControlledSol_directZTrajectory 2 one_ne_zero (csWeight 1 1) csWitnessInitialProfile
  have hcons := cuckerSmale3_directZControl_consensus zero_lt_one hsol
  refine ⟨x, ?_, fun t ↦ csWeight_one_one_properties (x 0 t), hsol, hcons.1, hcons.2.2.2.2.1⟩
  have hx0 : x 2 0 = csWitnessInitialProfile :=
    directZTrajectory_last_zero 2 1 csWitnessInitialProfile
  rw [hx0]
  exact consensusParam_csWitnessInitialProfile_pos

end ConcreteCSWitnesses

end Papers.arxiv_2511_19252

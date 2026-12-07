module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander Stotsky, "Performance Enhancement of the Recursive Least Squares Algorithms with Rank
Two Updates", arXiv:2507.11095 (v1), https://arxiv.org/abs/2507.11095. Original paper
copyright (c) 2025 Alexander Stotsky, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.Woodbury
public import Mathlib.Analysis.SpecificLimits.Basic
public import Papers.arxiv_2507_11095.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix

/-!
# Moving-Window Least Squares, Rank-Two Woodbury Recursion, and Rank-One Limit

Formalizes Section 2 of Alexander Stotsky,
*Performance Enhancement of the Recursive Least Squares Algorithms with Rank Two Updates*
(`arXiv:2507.11095v1`, `Lambda_2_Arxiv1.tex`).

## Main declarations

- **Moving-window least-squares optimality (Eqs. (1)–(2))**:
  - `Papers.arxiv_2507_11095.perfIndex_eq_quadratic_expansion`,
    `Papers.arxiv_2507_11095.perfIndex_eq_add_quadForm_of_normal_eq`,
    `Papers.arxiv_2507_11095.perfIndex_le_of_normal_eq`,
    `Papers.arxiv_2507_11095.isMin_perfIndex_iff_normal_eq`,
    `Papers.arxiv_2507_11095.existsUnique_isMin_perfIndex_of_isUnit`.
- **Rank-two moving-window update identities (Eq. (3))**:
  - `Papers.arxiv_2507_11095.rankTwoRegMatrix_mul_sign_mul_transpose`,
    `Papers.arxiv_2507_11095.infoMatrix_eq_rankTwoUpdate`,
    `Papers.arxiv_2507_11095.rhsVec_eq_rankTwoUpdate`,
    `Papers.arxiv_2507_11095.rankTwoRhsUpdate_eq_mulVec`.
- **Matrix inversion lemma and recursive RLSR2 algorithm (Footnote 1, Eqs. (4)–(5))**:
  - `Papers.arxiv_2507_11095.woodbury_inv_eq`,
    `Papers.arxiv_2507_11095.isUnit_infoMatrix_iff_isUnit_capacitance`,
    `Papers.arxiv_2507_11095.inv_infoMatrix_eq_rlsr2GainStep`,
    `Papers.arxiv_2507_11095.inv_infoMatrix_eq_rlsr2GainStep_of_isUnit`,
    `Papers.arxiv_2507_11095.rlsr2ParamStep_eq_rlsr2GainStep_mulVec`,
    `Papers.arxiv_2507_11095.rlsr2ParamStep_eq_inv_infoMatrix_mulVec`,
    `Papers.arxiv_2507_11095.rlsr2_trajectory_eq_inv_infoMatrix`.
- **Rank-one RLS updates as limiting form (Eqs. (6)–(7))**:
  - `Papers.arxiv_2507_11095.rankOneTruncRegMatrix`,
    `Papers.arxiv_2507_11095.capacitanceMatrix_trunc`,
    `Papers.arxiv_2507_11095.isUnit_capacitanceMatrix_trunc_iff`,
    `Papers.arxiv_2507_11095.rlsr2GainStep_trunc_eq_rlsr1GainStep`,
    `Papers.arxiv_2507_11095.rlsr2ParamStep_trunc_eq_rlsr1ParamStep`,
    `Papers.arxiv_2507_11095.harmonicRegressor_abs_le_one`,
    `Papers.arxiv_2507_11095.tendsto_scaledDowndateRegressor_atTop`,
    `Papers.arxiv_2507_11095.tendsto_rankTwoRegMatrix_atTop`,
    `Papers.arxiv_2507_11095.tendsto_rankTwoRhsUpdate_atTop`,
    `Papers.arxiv_2507_11095.tendsto_rlsr2GainStep_atTop`,
    `Papers.arxiv_2507_11095.tendsto_rlsr2ParamStep_atTop`.

## Source correspondence

- Eq. (1)–(2): `perfIndex_eq_quadratic_expansion`,
  `isMin_perfIndex_iff_normal_eq`, `existsUnique_isMin_perfIndex_of_isUnit`.
- Eq. (3): `infoMatrix_eq_rankTwoUpdate`, `rhsVec_eq_rankTwoUpdate`.
- Footnote 1 & Eq. (4): `woodbury_inv_eq`,
  `inv_infoMatrix_eq_rlsr2GainStep`, `inv_infoMatrix_eq_rlsr2GainStep_of_isUnit`.
- Eq. (5) & initialization: `rlsr2ParamStep_eq_rlsr2GainStep_mulVec`,
  `rlsr2ParamStep_eq_inv_infoMatrix_mulVec`, `rlsr2_trajectory_eq_inv_infoMatrix`.
- Section 2.2, Eqs. (6)–(7):
  `rlsr2GainStep_trunc_eq_rlsr1GainStep`, `rlsr2ParamStep_trunc_eq_rlsr1ParamStep`,
  `tendsto_rlsr2GainStep_atTop`, `tendsto_rlsr2ParamStep_atTop`.

## Formalization Notes

Eq. (7) in `arXiv:2507.11095v1` writes `θ_k` instead of `θ_{k-1}` inside the
innovation `[y_k - φ_kᵀ θ_{k-1}]`, and the middle expression of Eq. (5) (line 261) omits
`Γ_{k-1}` before `d_k`. The theorems here prove the repaired identities; counterexamples to
both literal source expressions appear in `Witnesses.lean` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2507_11095

open scoped Matrix

/-! ### Moving-window least-squares normal equations and global optimality (Eqs. (1)–(2)) -/

section NormalEquations

variable {n : Type*} [Fintype n]

private lemma infoMatrix_mulVec_eq (φ : ℤ → n → ℝ) (w : ℕ) (lam : ℝ) (k : ℤ) (v : n → ℝ) :
    infoMatrix φ w lam k *ᵥ v =
      ∑ j ∈ Finset.Icc (k - (w : ℤ) + 1) k, lam ^ (k - j) • ((φ j ⬝ᵥ v) • φ j) := by
  ext r
  rw [Matrix.mulVec_apply_eq_sum]
  simp only [infoMatrix_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dotProduct]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring

private lemma dotProduct_infoMatrix_mulVec (φ : ℤ → n → ℝ) (w : ℕ) (lam : ℝ) (k : ℤ)
    (v : n → ℝ) :
    v ⬝ᵥ (infoMatrix φ w lam k *ᵥ v) =
      ∑ j ∈ Finset.Icc (k - (w : ℤ) + 1) k, lam ^ (k - j) * (φ j ⬝ᵥ v) ^ 2 := by
  rw [infoMatrix_mulVec_eq]
  simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sq, Finset.sum_mul, Finset.mul_sum]
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring

private lemma rhsVec_sub_infoMatrix_mulVec (φ : ℤ → n → ℝ) (y : ℤ → ℝ) (w : ℕ) (lam : ℝ)
    (k : ℤ) (θk : n → ℝ) :
    rhsVec φ y w lam k - infoMatrix φ w lam k *ᵥ θk =
      ∑ j ∈ Finset.Icc (k - (w : ℤ) + 1) k, lam ^ (k - j) • ((y j - φ j ⬝ᵥ θk) • φ j) := by
  ext r
  simp only [Pi.sub_apply, rhsVec_apply, infoMatrix_mulVec_eq, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Exact quadratic expansion of `perfIndex φ y w lam k θ` around any reference vector `θk`:
`S_k(θ) = S_k(θk) + 2 ((θk - θ) ⬝ᵥ (b_k - A_k θk)) + (θ - θk) ⬝ᵥ (A_k (θ - θk))`. -/
theorem perfIndex_eq_quadratic_expansion (φ : ℤ → n → ℝ) (y : ℤ → ℝ) (w : ℕ) (lam : ℝ)
    (k : ℤ) (θ θk : n → ℝ) :
    perfIndex φ y w lam k θ =
      perfIndex φ y w lam k θk +
        2 * ((θk - θ) ⬝ᵥ (rhsVec φ y w lam k - infoMatrix φ w lam k *ᵥ θk)) +
        (θ - θk) ⬝ᵥ (infoMatrix φ w lam k *ᵥ (θ - θk)) := by
  have hcross :
      2 * ((θk - θ) ⬝ᵥ (rhsVec φ y w lam k - infoMatrix φ w lam k *ᵥ θk)) =
        ∑ j ∈ Finset.Icc (k - (w : ℤ) + 1) k,
          lam ^ (k - j) * (2 * (y j - φ j ⬝ᵥ θk) * (φ j ⬝ᵥ (θk - θ))) := by
    rw [rhsVec_sub_infoMatrix_mulVec]
    simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.sub_apply]
    ring
  have hquad :
      (θ - θk) ⬝ᵥ (infoMatrix φ w lam k *ᵥ (θ - θk)) =
        ∑ j ∈ Finset.Icc (k - (w : ℤ) + 1) k, lam ^ (k - j) * (φ j ⬝ᵥ (θk - θ)) ^ 2 := by
    rw [dotProduct_infoMatrix_mulVec]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hneg : φ j ⬝ᵥ (θ - θk) = -(φ j ⬝ᵥ (θk - θ)) := by
      simp only [dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [hneg, neg_sq]
  rw [perfIndex_def, perfIndex_def, hcross, hquad, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsplit : y j - φ j ⬝ᵥ θ = (y j - φ j ⬝ᵥ θk) + φ j ⬝ᵥ (θk - θ) := by
    simp only [dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hsplit]
  ring

/-- Excess identity when `θk` solves the normal equations `A_k θk = b_k`:
`S_k(θ) = S_k(θk) + (θ - θk) ⬝ᵥ (A_k (θ - θk))`. -/
theorem perfIndex_eq_add_quadForm_of_normal_eq (φ : ℤ → n → ℝ) (y : ℤ → ℝ) (w : ℕ) (lam : ℝ)
    (k : ℤ) {θk : n → ℝ} (hnorm : infoMatrix φ w lam k *ᵥ θk = rhsVec φ y w lam k)
    (θ : n → ℝ) :
    perfIndex φ y w lam k θ =
      perfIndex φ y w lam k θk + (θ - θk) ⬝ᵥ (infoMatrix φ w lam k *ᵥ (θ - θk)) := by
  rw [perfIndex_eq_quadratic_expansion φ y w lam k θ θk, hnorm, sub_self, dotProduct_zero,
    mul_zero, add_zero]

/-- Any solution `θk` of the normal equations `A_k θk = b_k` globally minimizes `S_k` when
`0 ≤ λ`. -/
theorem perfIndex_le_of_normal_eq (φ : ℤ → n → ℝ) (y : ℤ → ℝ) (w : ℕ) {lam : ℝ}
    (hlam : 0 ≤ lam) (k : ℤ) {θk : n → ℝ}
    (hnorm : infoMatrix φ w lam k *ᵥ θk = rhsVec φ y w lam k) (θ : n → ℝ) :
    perfIndex φ y w lam k θk ≤ perfIndex φ y w lam k θ := by
  rw [perfIndex_eq_add_quadForm_of_normal_eq φ y w lam k hnorm θ]
  have hq : 0 ≤ (θ - θk) ⬝ᵥ (infoMatrix φ w lam k *ᵥ (θ - θk)) := by
    simpa using (posSemidef_infoMatrix φ w hlam k).dotProduct_mulVec_nonneg (θ - θk)
  linarith

/-- First-order variational characterization (Eq. (2)): when `0 ≤ λ`, `θk` is a global minimizer
of `perfIndex φ y w lam k` iff `infoMatrix φ w lam k *ᵥ θk = rhsVec φ y w lam k`. -/
theorem isMin_perfIndex_iff_normal_eq (φ : ℤ → n → ℝ) (y : ℤ → ℝ) (w : ℕ) {lam : ℝ}
    (hlam : 0 ≤ lam) (k : ℤ) (θk : n → ℝ) :
    (∀ θ : n → ℝ, perfIndex φ y w lam k θk ≤ perfIndex φ y w lam k θ) ↔
      infoMatrix φ w lam k *ᵥ θk = rhsVec φ y w lam k := by
  refine ⟨fun hmin ↦ ?_, fun hnorm θ ↦ perfIndex_le_of_normal_eq φ y w hlam k hnorm θ⟩
  set r : n → ℝ := rhsVec φ y w lam k - infoMatrix φ w lam k *ᵥ θk
  by_contra hne
  have hr_ne : r ≠ 0 := fun hr0 ↦ hne (sub_eq_zero.mp hr0).symm
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hr_ne
  have hr_pos : 0 < r ⬝ᵥ r := by
    rw [dotProduct]
    exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (r i))
      ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
  have hAr_nn : 0 ≤ r ⬝ᵥ (infoMatrix φ w lam k *ᵥ r) := by
    simpa using (posSemidef_infoMatrix φ w hlam k).dotProduct_mulVec_nonneg r
  set t : ℝ := (r ⬝ᵥ r) / (1 + r ⬝ᵥ (infoMatrix φ w lam k *ᵥ r))
  have ht_pos : 0 < t := div_pos hr_pos (by linarith)
  have hle := hmin (θk + t • r)
  rw [perfIndex_eq_quadratic_expansion φ y w lam k (θk + t • r) θk] at hle
  have hsub1 : θk - (θk + t • r) = (-t) • r := by ext i; simp [sub_eq_add_neg]
  have hsub2 : (θk + t • r) - θk = t • r := by ext i; simp
  rw [hsub1, hsub2, smul_dotProduct, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul] at hle
  have hmul : t * (r ⬝ᵥ (infoMatrix φ w lam k *ᵥ r)) ≤ r ⬝ᵥ r := by
    rw [show t * (r ⬝ᵥ (infoMatrix φ w lam k *ᵥ r)) =
        (r ⬝ᵥ r) * ((r ⬝ᵥ (infoMatrix φ w lam k *ᵥ r)) /
          (1 + r ⬝ᵥ (infoMatrix φ w lam k *ᵥ r))) by dsimp [t]; ring]
    exact mul_le_of_le_one_right hr_pos.le ((div_le_one (by linarith)).mpr (by linarith))
  have hval : 2 * (-t * (r ⬝ᵥ r)) + t * (t * (r ⬝ᵥ (infoMatrix φ w lam k *ᵥ r))) < 0 := by
    nlinarith
  linarith

/-- Unique global minimizer when `0 ≤ λ` and `infoMatrix φ w lam k` is invertible (Eq. (2)):
`θ_k = A_k⁻¹ *ᵥ b_k`. -/
theorem existsUnique_isMin_perfIndex_of_isUnit [DecidableEq n] (φ : ℤ → n → ℝ) (y : ℤ → ℝ)
    (w : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) (k : ℤ) (hA : IsUnit (infoMatrix φ w lam k)) :
    ∃! θk : n → ℝ, ∀ θ : n → ℝ, perfIndex φ y w lam k θk ≤ perfIndex φ y w lam k θ := by
  have hAdet := (Matrix.isUnit_iff_isUnit_det _).mp hA
  refine ⟨(infoMatrix φ w lam k)⁻¹ *ᵥ rhsVec φ y w lam k, ?_, ?_⟩
  · refine (isMin_perfIndex_iff_normal_eq φ y w hlam k _).mpr ?_
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hAdet, Matrix.one_mulVec]
  · intro θk hmin
    have hnorm := (isMin_perfIndex_iff_normal_eq φ y w hlam k θk).mp hmin
    calc
      θk = 1 *ᵥ θk := (Matrix.one_mulVec θk).symm
      _ = ((infoMatrix φ w lam k)⁻¹ * infoMatrix φ w lam k) *ᵥ θk := by
          rw [Matrix.nonsing_inv_mul _ hAdet]
      _ = (infoMatrix φ w lam k)⁻¹ *ᵥ (infoMatrix φ w lam k *ᵥ θk) :=
          (Matrix.mulVec_mulVec _ _ _).symm
      _ = (infoMatrix φ w lam k)⁻¹ *ᵥ rhsVec φ y w lam k := by rw [hnorm]

end NormalEquations

/-! ### Exact rank-two moving-window update identities (Eq. (3)) -/

section RankTwoIdentities

variable {n : Type*}

/-- Factorization `Q_k * D * Q_kᵀ = φ_k ⊗ φ_k - λ^w • (φ_{k-w} ⊗ φ_{k-w})` when `0 ≤ λ`. -/
theorem rankTwoRegMatrix_mul_sign_mul_transpose (φ : ℤ → n → ℝ) (w : ℕ) {lam : ℝ}
    (hlam : 0 ≤ lam) (k : ℤ) :
    rankTwoRegMatrix φ w lam k * rankTwoSignMatrix * (rankTwoRegMatrix φ w lam k)ᵀ =
      Matrix.vecMulVec (φ k) (φ k) -
        lam ^ w • Matrix.vecMulVec (φ (k - (w : ℤ))) (φ (k - (w : ℤ))) := by
  have hsq : Real.sqrt (lam ^ w) * Real.sqrt (lam ^ w) = lam ^ w :=
    Real.mul_self_sqrt (pow_nonneg hlam w)
  ext r c
  simp only [Matrix.mul_apply, Matrix.transpose_apply, rankTwoSignMatrix_apply,
    Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    rankTwoRegMatrix_apply_zero, rankTwoRegMatrix_apply_one, scaledDowndateRegressor_apply]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [h01, h10, ↓reduceIte]
  calc
    (φ k r * 1 + Real.sqrt (lam ^ w) * φ (k - (w : ℤ)) r * 0) * φ k c +
        (φ k r * 0 + Real.sqrt (lam ^ w) * φ (k - (w : ℤ)) r * -1) *
          (Real.sqrt (lam ^ w) * φ (k - (w : ℤ)) c)
        = φ k r * φ k c -
            (Real.sqrt (lam ^ w) * Real.sqrt (lam ^ w)) *
              (φ (k - (w : ℤ)) r * φ (k - (w : ℤ)) c) := by ring
    _ = φ k r * φ k c - lam ^ w * (φ (k - (w : ℤ)) r * φ (k - (w : ℤ)) c) := by rw [hsq]

/-- Rank-two update of the information matrix (Eq. (3)):
for `0 ≤ λ` and `1 ≤ w`, `A_k = λ • A_{k-1} + Q_k * D * Q_kᵀ`. -/
theorem infoMatrix_eq_rankTwoUpdate (φ : ℤ → n → ℝ) {w : ℕ} (hw : 1 ≤ w) {lam : ℝ}
    (hlam : 0 ≤ lam) (k : ℤ) :
    infoMatrix φ w lam k =
      lam • infoMatrix φ w lam (k - 1) +
        rankTwoRegMatrix φ w lam k * rankTwoSignMatrix * (rankTwoRegMatrix φ w lam k)ᵀ := by
  obtain ⟨w', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hw)
  rw [rankTwoRegMatrix_mul_sign_mul_transpose φ (w' + 1) hlam k, infoMatrix_eq_sum_range,
    infoMatrix_eq_sum_range, Finset.smul_sum, Finset.sum_range_succ', Finset.sum_range_succ]
  have htail :
      ∑ m ∈ Finset.range w',
          lam ^ (m + 1) • Matrix.vecMulVec (φ (k - ((m + 1 : ℕ) : ℤ)))
            (φ (k - ((m + 1 : ℕ) : ℤ))) =
        ∑ m ∈ Finset.range w',
          lam • (lam ^ m • Matrix.vecMulVec (φ (k - 1 - (m : ℤ))) (φ (k - 1 - (m : ℤ)))) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hidx : k - ((m + 1 : ℕ) : ℤ) = k - 1 - (m : ℤ) := by push_cast; ring
    rw [hidx, pow_succ', smul_smul]
  have hzero :
      lam ^ (0 : ℕ) • Matrix.vecMulVec (φ (k - ((0 : ℕ) : ℤ))) (φ (k - ((0 : ℕ) : ℤ))) =
        Matrix.vecMulVec (φ k) (φ k) := by
    simp
  have hlast :
      lam • (lam ^ w' • Matrix.vecMulVec (φ (k - 1 - (w' : ℤ))) (φ (k - 1 - (w' : ℤ)))) =
        lam ^ (w' + 1) • Matrix.vecMulVec (φ (k - ((w' + 1 : ℕ) : ℤ)))
          (φ (k - ((w' + 1 : ℕ) : ℤ))) := by
    have hidx : k - 1 - (w' : ℤ) = k - ((w' + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hidx, pow_succ', smul_smul]
  rw [htail, hzero, hlast]
  abel

/-- Rank-two update of the right-hand side vector (Eq. (3)):
for `1 ≤ w`, `b_k = λ • b_{k-1} + d_k`. -/
theorem rhsVec_eq_rankTwoUpdate (φ : ℤ → n → ℝ) (y : ℤ → ℝ) {w : ℕ} (hw : 1 ≤ w) (lam : ℝ)
    (k : ℤ) :
    rhsVec φ y w lam k =
      lam • rhsVec φ y w lam (k - 1) + rankTwoRhsUpdate φ y w lam k := by
  obtain ⟨w', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hw)
  rw [rhsVec_eq_sum_range, rhsVec_eq_sum_range, Finset.smul_sum, Finset.sum_range_succ',
    Finset.sum_range_succ]
  have htail :
      ∑ m ∈ Finset.range w',
          lam ^ (m + 1) • (y (k - ((m + 1 : ℕ) : ℤ)) • φ (k - ((m + 1 : ℕ) : ℤ))) =
        ∑ m ∈ Finset.range w',
          lam • (lam ^ m • (y (k - 1 - (m : ℤ)) • φ (k - 1 - (m : ℤ)))) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hidx : k - ((m + 1 : ℕ) : ℤ) = k - 1 - (m : ℤ) := by push_cast; ring
    rw [hidx, pow_succ']
    simp only [smul_smul, mul_assoc]
  have hzero :
      lam ^ (0 : ℕ) • (y (k - ((0 : ℕ) : ℤ)) • φ (k - ((0 : ℕ) : ℤ))) = y k • φ k := by
    simp
  have hlast :
      lam • (lam ^ w' • (y (k - 1 - (w' : ℤ)) • φ (k - 1 - (w' : ℤ)))) =
        (lam ^ (w' + 1) * y (k - ((w' + 1 : ℕ) : ℤ))) • φ (k - ((w' + 1 : ℕ) : ℤ)) := by
    have hidx : k - 1 - (w' : ℤ) = k - ((w' + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hidx, pow_succ']
    ext i
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [htail, hzero, hlast, rankTwoRhsUpdate_def]
  abel

/-- Matrix-vector factorization `d_k = Q_k * D *ᵥ ỹ_k` linking Section 2 and Section 4. -/
theorem rankTwoRhsUpdate_eq_mulVec (φ : ℤ → n → ℝ) (y : ℤ → ℝ) (w : ℕ) {lam : ℝ}
    (hlam : 0 ≤ lam) (k : ℤ) :
    rankTwoRhsUpdate φ y w lam k =
      (rankTwoRegMatrix φ w lam k * rankTwoSignMatrix) *ᵥ augmentedOutput y w lam k := by
  have hsq : Real.sqrt (lam ^ w) * Real.sqrt (lam ^ w) = lam ^ w :=
    Real.mul_self_sqrt (pow_nonneg hlam w)
  ext i
  rw [Matrix.mulVec_apply_eq_sum]
  simp only [rankTwoRhsUpdate_apply, Matrix.mul_apply, rankTwoSignMatrix_apply, Fin.sum_univ_two,
    rankTwoRegMatrix_apply_zero, rankTwoRegMatrix_apply_one, scaledDowndateRegressor_apply,
    augmentedOutput_zero, augmentedOutput_one]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [h01, h10, ↓reduceIte]
  calc
    y k * φ k i - lam ^ w * y (k - (w : ℤ)) * φ (k - (w : ℤ)) i
        = y k * φ k i - (Real.sqrt (lam ^ w) * Real.sqrt (lam ^ w)) *
            y (k - (w : ℤ)) * φ (k - (w : ℤ)) i := by rw [hsq]
    _ = (φ k i * 1 + Real.sqrt (lam ^ w) * φ (k - (w : ℤ)) i * 0) * y k +
          (φ k i * 0 + Real.sqrt (lam ^ w) * φ (k - (w : ℤ)) i * -1) *
            (Real.sqrt (lam ^ w) * y (k - (w : ℤ))) := by ring

end RankTwoIdentities

/-! ### Woodbury matrix inversion lemma and RLSR2 recursion (Footnote 1, Eqs. (4)–(5)) -/

section WoodburyAndRLSR2

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Matrix inversion lemma** (Woodbury identity, Footnote 1):
`(X + Y * W * Z)⁻¹ = X⁻¹ - X⁻¹ * Y * (W⁻¹ + Z * X⁻¹ * Y)⁻¹ * Z * X⁻¹`. -/
theorem woodbury_inv_eq {k : Type*} [Fintype k] [DecidableEq k] {X : Matrix n n ℝ}
    (Y : Matrix n k ℝ) {W : Matrix k k ℝ} (Z : Matrix k n ℝ) (hX : IsUnit X) (hW : IsUnit W)
    (hC : IsUnit (W⁻¹ + Z * X⁻¹ * Y)) :
    (X + Y * W * Z)⁻¹ = X⁻¹ - X⁻¹ * Y * (W⁻¹ + Z * X⁻¹ * Y)⁻¹ * Z * X⁻¹ :=
  Matrix.add_mul_mul_inv_eq_sub X Y W Z hX hW hC

private lemma isUnit_smul_matrix_iff {m : Type*} [Fintype m] [DecidableEq m] {c : ℝ}
    (hc : c ≠ 0) (A : Matrix m m ℝ) : IsUnit (c • A) ↔ IsUnit A := by
  have hsmul : c • A = (c • (1 : Matrix m m ℝ)) * A := by rw [Matrix.smul_mul, Matrix.one_mul]
  have hcU : IsUnit (c • (1 : Matrix m m ℝ)) :=
    isUnit_iff_exists_inv.mpr ⟨c⁻¹ • 1, by simp [smul_smul, hc]⟩
  rw [hsmul, IsUnit.mul_iff]
  exact and_iff_right hcU

private lemma inv_smul_matrix_eq {m : Type*} [Fintype m] [DecidableEq m] {c : ℝ} (hc : c ≠ 0)
    (A : Matrix m m ℝ) : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  by_cases hA : IsUnit A
  · exact Matrix.inv_eq_right_inv (by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
        Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA)])
  · have hnotA : ¬ IsUnit A.det := mt (Matrix.isUnit_iff_isUnit_det A).mpr hA
    have hcA : ¬ IsUnit (c • A).det := by
      rwa [← Matrix.isUnit_iff_isUnit_det, isUnit_smul_matrix_iff hc]
    rw [Matrix.nonsing_inv_apply_not_isUnit (c • A) hcA,
      Matrix.nonsing_inv_apply_not_isUnit A hnotA, smul_zero]

/-- Invertibility equivalence between the updated information matrix `A_k` and the `2 × 2`
capacitance matrix `S = capacitanceMatrix (A_{k-1}⁻¹) Q_k lam`. -/
theorem isUnit_infoMatrix_iff_isUnit_capacitance (φ : ℤ → n → ℝ) {w : ℕ} (hw : 1 ≤ w)
    {lam : ℝ} (hlam : 0 < lam) (k : ℤ) (hA : IsUnit (infoMatrix φ w lam (k - 1))) :
    IsUnit (infoMatrix φ w lam k) ↔
      IsUnit (capacitanceMatrix (infoMatrix φ w lam (k - 1))⁻¹
        (rankTwoRegMatrix φ w lam k) lam) := by
  rw [infoMatrix_eq_rankTwoUpdate φ hw hlam.le k]
  have hX : IsUnit (lam • infoMatrix φ w lam (k - 1)) :=
    (isUnit_smul_matrix_iff hlam.ne' _).mpr hA
  have hiff := Matrix.isUnit_add_mul_mul_iff (rankTwoRegMatrix φ w lam k)
    (rankTwoRegMatrix φ w lam k)ᵀ hX isUnit_rankTwoSignMatrix
  rw [inv_smul_matrix_eq hlam.ne', inv_rankTwoSignMatrix] at hiff
  have hcap :
      rankTwoSignMatrix + (rankTwoRegMatrix φ w lam k)ᵀ *
          (lam⁻¹ • (infoMatrix φ w lam (k - 1))⁻¹) * rankTwoRegMatrix φ w lam k =
        lam⁻¹ • capacitanceMatrix (infoMatrix φ w lam (k - 1))⁻¹
          (rankTwoRegMatrix φ w lam k) lam := by
    rw [capacitanceMatrix_def, smul_add, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul,
      Matrix.mul_smul, Matrix.smul_mul]
  rw [hcap, isUnit_smul_matrix_iff (inv_ne_zero hlam.ne')] at hiff
  exact hiff

/-- **RLSR2 recursive matrix inverse update** (Eq. (4)):
when `0 < λ`, `1 ≤ w`, `A_{k-1}` is invertible, and the capacitance matrix `S` is invertible,
`A_k⁻¹ = rlsr2GainStep (A_{k-1}⁻¹) Q_k lam`. -/
theorem inv_infoMatrix_eq_rlsr2GainStep (φ : ℤ → n → ℝ) {w : ℕ} (hw : 1 ≤ w) {lam : ℝ}
    (hlam : 0 < lam) (k : ℤ) (hA : IsUnit (infoMatrix φ w lam (k - 1)))
    (hS : IsUnit (capacitanceMatrix (infoMatrix φ w lam (k - 1))⁻¹
      (rankTwoRegMatrix φ w lam k) lam)) :
    (infoMatrix φ w lam k)⁻¹ =
      rlsr2GainStep (infoMatrix φ w lam (k - 1))⁻¹ (rankTwoRegMatrix φ w lam k) lam := by
  set Aprev := infoMatrix φ w lam (k - 1)
  set Q := rankTwoRegMatrix φ w lam k
  set S := capacitanceMatrix Aprev⁻¹ Q lam
  have hX : IsUnit (lam • Aprev) := (isUnit_smul_matrix_iff hlam.ne' Aprev).mpr hA
  have hXinv : (lam • Aprev)⁻¹ = lam⁻¹ • Aprev⁻¹ := inv_smul_matrix_eq hlam.ne' Aprev
  have hcap :
      rankTwoSignMatrix⁻¹ + Qᵀ * (lam • Aprev)⁻¹ * Q = lam⁻¹ • S := by
    rw [inv_rankTwoSignMatrix, hXinv, Matrix.mul_smul, Matrix.smul_mul]
    simp only [S, capacitanceMatrix_def, smul_add, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]
  have hC : IsUnit (rankTwoSignMatrix⁻¹ + Qᵀ * (lam • Aprev)⁻¹ * Q) := by
    rw [hcap]
    exact (isUnit_smul_matrix_iff (inv_ne_zero hlam.ne') S).mpr hS
  rw [infoMatrix_eq_rankTwoUpdate φ hw hlam.le k,
    woodbury_inv_eq Q (W := rankTwoSignMatrix) Qᵀ hX isUnit_rankTwoSignMatrix hC,
    hcap, hXinv, inv_smul_matrix_eq (inv_ne_zero hlam.ne') S, inv_inv, rlsr2GainStep_def]
  simp only [S, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hlam.ne', one_smul,
    smul_sub]

/-- **RLSR2 recursive matrix inverse update** assuming invertibility of `A_k` directly. -/
theorem inv_infoMatrix_eq_rlsr2GainStep_of_isUnit (φ : ℤ → n → ℝ) {w : ℕ} (hw : 1 ≤ w)
    {lam : ℝ} (hlam : 0 < lam) (k : ℤ) (hAprev : IsUnit (infoMatrix φ w lam (k - 1)))
    (hAk : IsUnit (infoMatrix φ w lam k)) :
    (infoMatrix φ w lam k)⁻¹ =
      rlsr2GainStep (infoMatrix φ w lam (k - 1))⁻¹ (rankTwoRegMatrix φ w lam k) lam :=
  inv_infoMatrix_eq_rlsr2GainStep φ hw hlam k hAprev
    ((isUnit_infoMatrix_iff_isUnit_capacitance φ hw hlam k hAprev).mp hAk)

/-- Algebraic equivalence between the RLSR2 parameter update (Eq. (5)) and the product
`rlsr2GainStep Γ Q lam *ᵥ (lam • b_prev + d)` whenever `θ = Γ *ᵥ b_prev` and `lam ≠ 0`. -/
theorem rlsr2ParamStep_eq_rlsr2GainStep_mulVec (Γ : Matrix n n ℝ) (Q : Matrix n (Fin 2) ℝ)
    (b_prev d : n → ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    rlsr2ParamStep (Γ *ᵥ b_prev) Γ Q d lam =
      rlsr2GainStep Γ Q lam *ᵥ (lam • b_prev + d) := by
  rw [rlsr2ParamStep_def, rlsr2GainStep_def]
  set M : Matrix n n ℝ := Γ * Q * (capacitanceMatrix Γ Q lam)⁻¹ * Qᵀ
  calc
    (1 - M) *ᵥ (Γ *ᵥ b_prev + lam⁻¹ • (Γ *ᵥ d))
        = (1 - M) *ᵥ (Γ *ᵥ (b_prev + lam⁻¹ • d)) := by
          rw [← Matrix.mulVec_smul, ← Matrix.mulVec_add]
    _ = ((1 - M) * Γ) *ᵥ (b_prev + lam⁻¹ • d) := by rw [Matrix.mulVec_mulVec]
    _ = (Γ - M * Γ) *ᵥ (b_prev + lam⁻¹ • d) := by rw [Matrix.sub_mul, Matrix.one_mul]
    _ = (lam⁻¹ • (Γ - M * Γ)) *ᵥ (lam • (b_prev + lam⁻¹ • d)) := by
          rw [Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hlam, one_smul]
    _ = (lam⁻¹ • (Γ - M * Γ)) *ᵥ (lam • b_prev + d) := by
          rw [smul_add, smul_smul, mul_inv_cancel₀ hlam, one_smul]

/-- **RLSR2 recursive parameter update** (Eq. (5)):
when `0 < λ`, `1 ≤ w`, `A_{k-1}` and `A_k` are invertible, `Γ_{k-1} = A_{k-1}⁻¹`, and
`θ_{k-1} = Γ_{k-1} *ᵥ b_{k-1}`, `rlsr2ParamStep` equals the exact least-squares minimizer
`A_k⁻¹ *ᵥ b_k`. -/
theorem rlsr2ParamStep_eq_inv_infoMatrix_mulVec (φ : ℤ → n → ℝ) (y : ℤ → ℝ) {w : ℕ}
    (hw : 1 ≤ w) {lam : ℝ} (hlam : 0 < lam) (k : ℤ)
    (hAprev : IsUnit (infoMatrix φ w lam (k - 1))) (hAk : IsUnit (infoMatrix φ w lam k)) :
    rlsr2ParamStep ((infoMatrix φ w lam (k - 1))⁻¹ *ᵥ rhsVec φ y w lam (k - 1))
        (infoMatrix φ w lam (k - 1))⁻¹ (rankTwoRegMatrix φ w lam k)
        (rankTwoRhsUpdate φ y w lam k) lam =
      (infoMatrix φ w lam k)⁻¹ *ᵥ rhsVec φ y w lam k := by
  rw [rlsr2ParamStep_eq_rlsr2GainStep_mulVec _ _ _ _ hlam.ne',
    ← inv_infoMatrix_eq_rlsr2GainStep_of_isUnit φ hw hlam k hAprev hAk,
    ← rhsVec_eq_rankTwoUpdate φ y hw lam k]

/-- **Multi-step initialized RLSR2 trajectory** (Eqs. (4)–(5) from initialization `Γ_w = A_w⁻¹`,
`A_w θ_w = b_w`, line 264): iterating `rlsr2GainStep` and `rlsr2ParamStep` recovers `A_{k₀+m}⁻¹`
and the global least-squares minimizer `A_{k₀+m}⁻¹ *ᵥ b_{k₀+m}` at every step `m`. -/
theorem rlsr2_trajectory_eq_inv_infoMatrix (φ : ℤ → n → ℝ) (y : ℤ → ℝ) {w : ℕ} (hw : 1 ≤ w)
    {lam : ℝ} (hlam : 0 < lam) (k₀ : ℤ)
    (Γ : ℕ → Matrix n n ℝ) (θ : ℕ → n → ℝ)
    (hΓ0 : Γ 0 = (infoMatrix φ w lam k₀)⁻¹)
    (hθ0 : θ 0 = Γ 0 *ᵥ rhsVec φ y w lam k₀)
    (hΓ_step : ∀ j : ℕ,
      Γ (j + 1) = rlsr2GainStep (Γ j) (rankTwoRegMatrix φ w lam (k₀ + (j + 1 : ℕ))) lam)
    (hθ_step : ∀ j : ℕ,
      θ (j + 1) = rlsr2ParamStep (θ j) (Γ j) (rankTwoRegMatrix φ w lam (k₀ + (j + 1 : ℕ)))
        (rankTwoRhsUpdate φ y w lam (k₀ + (j + 1 : ℕ))) lam)
    (m : ℕ) (hunit : ∀ j : ℕ, j ≤ m → IsUnit (infoMatrix φ w lam (k₀ + (j : ℤ)))) :
    Γ m = (infoMatrix φ w lam (k₀ + (m : ℤ)))⁻¹ ∧
      θ m = (infoMatrix φ w lam (k₀ + (m : ℤ)))⁻¹ *ᵥ rhsVec φ y w lam (k₀ + (m : ℤ)) := by
  induction m with
  | zero =>
    simp only [Nat.cast_zero, add_zero]
    exact ⟨hΓ0, hθ0.trans (by rw [hΓ0])⟩
  | succ m ih =>
    obtain ⟨ihΓ, ihθ⟩ := ih fun j hj ↦ hunit j (Nat.le_succ_of_le hj)
    have hAprev : IsUnit (infoMatrix φ w lam (k₀ + ((m + 1 : ℕ) : ℤ) - 1)) := by
      have hk : k₀ + ((m + 1 : ℕ) : ℤ) - 1 = k₀ + (m : ℤ) := by push_cast; ring
      rw [hk]
      exact hunit m (Nat.le_succ m)
    have hAk : IsUnit (infoMatrix φ w lam (k₀ + ((m + 1 : ℕ) : ℤ))) :=
      hunit (m + 1) le_rfl
    have hkprev : k₀ + (m : ℤ) = k₀ + ((m + 1 : ℕ) : ℤ) - 1 := by push_cast; ring
    refine ⟨?_, ?_⟩
    · rw [hΓ_step m, ihΓ, hkprev]
      exact (inv_infoMatrix_eq_rlsr2GainStep_of_isUnit φ hw hlam
        (k₀ + ((m + 1 : ℕ) : ℤ)) hAprev hAk).symm
    · rw [hθ_step m, ihθ, ihΓ, hkprev]
      exact rlsr2ParamStep_eq_inv_infoMatrix_mulVec φ y hw hlam
        (k₀ + ((m + 1 : ℕ) : ℤ)) hAprev hAk

end WoodburyAndRLSR2

/-! ### Rank-one RLS updates as limiting form of rank-two updates (Eqs. (6)–(7)) -/

section RankOneLimit

variable {n : Type*}

/-- Truncated regressor matrix `Q_trunc = [φ_k | 0]` obtained in the limit `λ ^ w → 0`. -/
def rankOneTruncRegMatrix (φk : n → ℝ) : Matrix n (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if j = 0 then φk i else 0

/-- Definitional formula for `rankOneTruncRegMatrix`. -/
theorem rankOneTruncRegMatrix_def (φk : n → ℝ) :
    rankOneTruncRegMatrix φk = Matrix.of fun i j ↦ if j = 0 then φk i else 0 := by
  rfl

/-- Entrywise formula for column `0` of `rankOneTruncRegMatrix`. -/
@[simp, grind =]
theorem rankOneTruncRegMatrix_apply_zero (φk : n → ℝ) (i : n) :
    rankOneTruncRegMatrix φk i 0 = φk i := by
  rfl

/-- Entrywise formula for column `1` of `rankOneTruncRegMatrix`. -/
@[simp, grind =]
theorem rankOneTruncRegMatrix_apply_one (φk : n → ℝ) (i : n) :
    rankOneTruncRegMatrix φk i 1 = 0 := by
  rfl

private lemma vecMulVec_mulVec_real [Fintype n] (u v w : n → ℝ) :
    Matrix.vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  ext i
  simp only [Matrix.mulVec_apply_eq_sum, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    dotProduct]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

section RankOneAlgebra

variable [Fintype n]

/-- Capacitance matrix for `Q_trunc = [φ_k | 0]` is diagonal:
`diag(λ + φ_kᵀ Γ φ_k, -λ)`. -/
theorem capacitanceMatrix_trunc (Γ : Matrix n n ℝ) (φk : n → ℝ) (lam : ℝ) :
    capacitanceMatrix Γ (rankOneTruncRegMatrix φk) lam =
      Matrix.diagonal (fun j : Fin 2 ↦ if j = 0 then lam + φk ⬝ᵥ (Γ *ᵥ φk) else -lam) := by
  ext i j
  fin_cases i <;> fin_cases j
  · change capacitanceMatrix Γ (rankOneTruncRegMatrix φk) lam 0 0 =
        Matrix.diagonal (fun j : Fin 2 ↦ if j = 0 then lam + φk ⬝ᵥ (Γ *ᵥ φk) else -lam) 0 0
    simp only [capacitanceMatrix_def, Matrix.add_apply, Matrix.smul_apply, rankTwoSignMatrix_apply,
      ↓reduceIte, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
      rankOneTruncRegMatrix_apply_zero, Matrix.diagonal_apply, dotProduct,
      Matrix.mulVec_apply_eq_sum, Finset.sum_mul, Finset.mul_sum]
    rw [mul_one]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
  · change capacitanceMatrix Γ (rankOneTruncRegMatrix φk) lam 0 1 = 0
    simp [capacitanceMatrix_def, rankTwoSignMatrix_apply, Matrix.mul_apply]
  · change capacitanceMatrix Γ (rankOneTruncRegMatrix φk) lam 1 0 = 0
    simp [capacitanceMatrix_def, rankTwoSignMatrix_apply, Matrix.mul_apply]
  · change capacitanceMatrix Γ (rankOneTruncRegMatrix φk) lam 1 1 = -lam
    simp [capacitanceMatrix_def, rankTwoSignMatrix_apply, Matrix.mul_apply]

/-- For `λ ≠ 0`, `capacitanceMatrix Γ (rankOneTruncRegMatrix φk) lam` is invertible iff
`λ + φ_kᵀ Γ φ_k ≠ 0`. -/
theorem isUnit_capacitanceMatrix_trunc_iff (Γ : Matrix n n ℝ) (φk : n → ℝ) {lam : ℝ}
    (hlam : lam ≠ 0) :
    IsUnit (capacitanceMatrix Γ (rankOneTruncRegMatrix φk) lam) ↔
      lam + φk ⬝ᵥ (Γ *ᵥ φk) ≠ 0 := by
  rw [capacitanceMatrix_trunc, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal,
    Fin.prod_univ_two, isUnit_iff_ne_zero]
  simp [hlam]

private lemma trunc_inv_mul_transpose_eq (Γ : Matrix n n ℝ) (φk : n → ℝ) {lam : ℝ}
    (hlam : lam ≠ 0) :
    rankOneTruncRegMatrix φk * (capacitanceMatrix Γ (rankOneTruncRegMatrix φk) lam)⁻¹ *
        (rankOneTruncRegMatrix φk)ᵀ =
      (lam + φk ⬝ᵥ (Γ *ᵥ φk))⁻¹ • Matrix.vecMulVec φk φk := by
  rw [capacitanceMatrix_trunc]
  set d : Fin 2 → ℝ := fun j ↦ if j = 0 then lam + φk ⬝ᵥ (Γ *ᵥ φk) else -lam
  have hdet0 : (Matrix.diagonal d).det = (lam + φk ⬝ᵥ (Γ *ᵥ φk)) * (-lam) := by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]; simp [d]
  by_cases hden : lam + φk ⬝ᵥ (Γ *ᵥ φk) = 0
  · have hnotU : ¬ IsUnit (Matrix.diagonal d).det := by
      rw [hdet0, hden, zero_mul]; exact not_isUnit_zero
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hnotU, Matrix.mul_zero, Matrix.zero_mul, hden]
    simp
  · have hinv : (Matrix.diagonal d)⁻¹ =
        Matrix.diagonal (fun j : Fin 2 ↦ (d j)⁻¹) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [d, mul_inv_cancel₀ hden, mul_inv_cancel₀ hlam]
    rw [hinv]
    ext r c
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Fin.sum_univ_two,
      Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, rankOneTruncRegMatrix_apply_zero,
      rankOneTruncRegMatrix_apply_one, d]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [h10, ↓reduceIte, zero_mul, mul_zero, add_zero]
    ring

/-- **Rank-one gain update as limiting specialization of rank-two update** (Eq. (6)):
substituting `Q_trunc = [φ_k | 0]` into `rlsr2GainStep` yields `rlsr1GainStep`. -/
theorem rlsr2GainStep_trunc_eq_rlsr1GainStep (Γ : Matrix n n ℝ) (φk : n → ℝ) {lam : ℝ}
    (hlam : lam ≠ 0) :
    rlsr2GainStep Γ (rankOneTruncRegMatrix φk) lam = rlsr1GainStep Γ φk lam := by
  rw [rlsr2GainStep_def, rlsr1GainStep_def]
  have hmid :
      Γ * rankOneTruncRegMatrix φk * (capacitanceMatrix Γ (rankOneTruncRegMatrix φk) lam)⁻¹ *
          (rankOneTruncRegMatrix φk)ᵀ * Γ =
        (lam + φk ⬝ᵥ (Γ *ᵥ φk))⁻¹ • Matrix.vecMulVec (Γ *ᵥ φk) (φk ᵥ* Γ) := by
    calc
      Γ * rankOneTruncRegMatrix φk * (capacitanceMatrix Γ (rankOneTruncRegMatrix φk) lam)⁻¹ *
          (rankOneTruncRegMatrix φk)ᵀ * Γ
          = Γ * (rankOneTruncRegMatrix φk *
              (capacitanceMatrix Γ (rankOneTruncRegMatrix φk) lam)⁻¹ *
              (rankOneTruncRegMatrix φk)ᵀ) * Γ := by simp only [Matrix.mul_assoc]
      _ = Γ * ((lam + φk ⬝ᵥ (Γ *ᵥ φk))⁻¹ • Matrix.vecMulVec φk φk) * Γ := by
          rw [trunc_inv_mul_transpose_eq Γ φk hlam]
      _ = (lam + φk ⬝ᵥ (Γ *ᵥ φk))⁻¹ • (Γ * Matrix.vecMulVec φk φk * Γ) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul]
      _ = (lam + φk ⬝ᵥ (Γ *ᵥ φk))⁻¹ • Matrix.vecMulVec (Γ *ᵥ φk) (φk ᵥ* Γ) := by
          congr 1
          ext r c
          simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec_apply_eq_sum,
            Matrix.vecMul, dotProduct, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hmid]

/-- **Rank-one parameter update as limiting specialization of rank-two update** (repaired Eq.
(7)): substituting `Q_trunc = [φ_k | 0]` and `d_trunc = y_k • φ_k` into `rlsr2ParamStep`
yields `rlsr1ParamStep θ Γ φk yk lam = θ + (λ + φ_kᵀ Γ φ_k)⁻¹ • ((y_k - φ_k ⬝ᵥ θ) • (Γ *ᵥ φ_k))`.
-/
theorem rlsr2ParamStep_trunc_eq_rlsr1ParamStep [DecidableEq n] (θ : n → ℝ) (Γ : Matrix n n ℝ)
    (φk : n → ℝ) (yk : ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (hden : lam + φk ⬝ᵥ (Γ *ᵥ φk) ≠ 0) :
    rlsr2ParamStep θ Γ (rankOneTruncRegMatrix φk) (yk • φk) lam =
      rlsr1ParamStep θ Γ φk yk lam := by
  rw [rlsr2ParamStep_def, rlsr1ParamStep_def]
  have hmid :
      Γ * rankOneTruncRegMatrix φk * (capacitanceMatrix Γ (rankOneTruncRegMatrix φk) lam)⁻¹ *
          (rankOneTruncRegMatrix φk)ᵀ =
        (lam + φk ⬝ᵥ (Γ *ᵥ φk))⁻¹ • Matrix.vecMulVec (Γ *ᵥ φk) φk := by
    calc
      Γ * rankOneTruncRegMatrix φk * (capacitanceMatrix Γ (rankOneTruncRegMatrix φk) lam)⁻¹ *
          (rankOneTruncRegMatrix φk)ᵀ
          = Γ * (rankOneTruncRegMatrix φk *
              (capacitanceMatrix Γ (rankOneTruncRegMatrix φk) lam)⁻¹ *
              (rankOneTruncRegMatrix φk)ᵀ) := by simp only [Matrix.mul_assoc]
      _ = Γ * ((lam + φk ⬝ᵥ (Γ *ᵥ φk))⁻¹ • Matrix.vecMulVec φk φk) := by
          rw [trunc_inv_mul_transpose_eq Γ φk hlam]
      _ = (lam + φk ⬝ᵥ (Γ *ᵥ φk))⁻¹ • (Γ * Matrix.vecMulVec φk φk) := by
          rw [Matrix.mul_smul]
      _ = (lam + φk ⬝ᵥ (Γ *ᵥ φk))⁻¹ • Matrix.vecMulVec (Γ *ᵥ φk) φk := by
          congr 1
          ext r c
          simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec_apply_eq_sum,
            Finset.sum_mul, mul_assoc]
  rw [hmid, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec_real,
    Matrix.mulVec_smul, dotProduct_add]
  have hdot : φk ⬝ᵥ (lam⁻¹ • (yk • (Γ *ᵥ φk))) = lam⁻¹ * yk * (φk ⬝ᵥ (Γ *ᵥ φk)) := by
    rw [dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  rw [hdot]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hc1 : lam⁻¹ * yk - (lam + φk ⬝ᵥ (Γ *ᵥ φk))⁻¹ * (lam⁻¹ * yk * (φk ⬝ᵥ (Γ *ᵥ φk))) =
      (lam + φk ⬝ᵥ (Γ *ᵥ φk))⁻¹ * yk := by
    field_simp
    ring
  calc
    θ i + lam⁻¹ * (yk * (Γ *ᵥ φk) i) -
        (lam + φk ⬝ᵥ (Γ *ᵥ φk))⁻¹ * ((φk ⬝ᵥ θ + lam⁻¹ * yk * (φk ⬝ᵥ (Γ *ᵥ φk))) * (Γ *ᵥ φk) i)
        = θ i + (lam⁻¹ * yk - (lam + φk ⬝ᵥ (Γ *ᵥ φk))⁻¹ * (lam⁻¹ * yk * (φk ⬝ᵥ (Γ *ᵥ φk)))) *
            (Γ *ᵥ φk) i - (lam + φk ⬝ᵥ (Γ *ᵥ φk))⁻¹ * (φk ⬝ᵥ θ) * (Γ *ᵥ φk) i := by ring
    _ = θ i + (lam + φk ⬝ᵥ (Γ *ᵥ φk))⁻¹ * yk * (Γ *ᵥ φk) i -
          (lam + φk ⬝ᵥ (Γ *ᵥ φk))⁻¹ * (φk ⬝ᵥ θ) * (Γ *ᵥ φk) i := by rw [hc1]
    _ = θ i + (lam + φk ⬝ᵥ (Γ *ᵥ φk))⁻¹ * ((yk - φk ⬝ᵥ θ) * (Γ *ᵥ φk) i) := by ring

end RankOneAlgebra

/-- Pointwise bound `|harmonicRegressor q k i| ≤ 1` for every frequency vector `q` and time `k`.
-/
theorem harmonicRegressor_abs_le_one {m : ℕ} (q : Fin m → ℝ) (k : ℤ) (i : Fin m × Fin 2) :
    |harmonicRegressor q k i| ≤ 1 := by
  rw [harmonicRegressor_def]
  dsimp only
  split_ifs
  · exact Real.abs_cos_le_one _
  · exact Real.abs_sin_le_one _

/-- As `w → ∞` with `0 ≤ λ < 1` and bounded regressors `φ`, the scaled downdate regressor
`φ̃_{k-w}` converges to `0`. -/
theorem tendsto_scaledDowndateRegressor_atTop (φ : ℤ → n → ℝ) {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam1 : lam < 1) (k : ℤ) (hφ : ∃ C : ℝ, ∀ j : ℤ, ∀ i : n, |φ j i| ≤ C) :
    Filter.Tendsto (fun w : ℕ ↦ scaledDowndateRegressor φ w lam k) Filter.atTop (nhds 0) := by
  obtain ⟨C, hC⟩ := hφ
  rw [tendsto_pi_nhds]
  intro i
  have hsqrt : Filter.Tendsto (fun w : ℕ ↦ Real.sqrt (lam ^ w)) Filter.atTop (nhds 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hlam0 hlam1
    simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hpow
  have hbound : Filter.Tendsto (fun w : ℕ ↦ Real.sqrt (lam ^ w) * C) Filter.atTop (nhds 0) := by
    simpa using hsqrt.mul_const C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hbound.neg) hbound ?_ ?_
  · intro w
    have hle : |scaledDowndateRegressor φ w lam k i| ≤ Real.sqrt (lam ^ w) * C := by
      rw [scaledDowndateRegressor_apply, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hC _ i) (Real.sqrt_nonneg _)
    exact neg_le_of_abs_le hle
  · intro w
    have hle : |scaledDowndateRegressor φ w lam k i| ≤ Real.sqrt (lam ^ w) * C := by
      rw [scaledDowndateRegressor_apply, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hC _ i) (Real.sqrt_nonneg _)
    exact (abs_le.mp hle).2

/-- As `w → ∞` with `0 ≤ λ < 1` and bounded regressors `φ`, `rankTwoRegMatrix φ w lam k`
converges to `rankOneTruncRegMatrix (φ k)`. -/
theorem tendsto_rankTwoRegMatrix_atTop (φ : ℤ → n → ℝ) {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam1 : lam < 1) (k : ℤ) (hφ : ∃ C : ℝ, ∀ j : ℤ, ∀ i : n, |φ j i| ≤ C) :
    Filter.Tendsto (fun w : ℕ ↦ rankTwoRegMatrix φ w lam k) Filter.atTop
      (nhds (rankOneTruncRegMatrix (φ k))) := by
  have hsd := tendsto_scaledDowndateRegressor_atTop φ hlam0 hlam1 k hφ
  change Filter.Tendsto (fun w i j ↦ rankTwoRegMatrix φ w lam k i j) Filter.atTop
    (nhds fun i j ↦ rankOneTruncRegMatrix (φ k) i j)
  rw [tendsto_pi_nhds]
  intro i
  rw [tendsto_pi_nhds]
  intro j
  fin_cases j
  · change Filter.Tendsto (fun w ↦ rankTwoRegMatrix φ w lam k i 0) Filter.atTop
      (nhds (rankOneTruncRegMatrix (φ k) i 0))
    simp only [rankTwoRegMatrix_apply_zero, rankOneTruncRegMatrix_apply_zero]
    exact tendsto_const_nhds
  · change Filter.Tendsto (fun w ↦ rankTwoRegMatrix φ w lam k i 1) Filter.atTop
      (nhds (rankOneTruncRegMatrix (φ k) i 1))
    simp only [rankTwoRegMatrix_apply_one, rankOneTruncRegMatrix_apply_one]
    exact tendsto_pi_nhds.mp hsd i

/-- As `w → ∞` with `0 ≤ λ < 1` and bounded regressors `φ` and signal `y`,
`rankTwoRhsUpdate φ y w lam k` converges to `y k • φ k`. -/
theorem tendsto_rankTwoRhsUpdate_atTop (φ : ℤ → n → ℝ) (y : ℤ → ℝ) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (k : ℤ)
    (hφ : ∃ C : ℝ, ∀ j : ℤ, ∀ i : n, |φ j i| ≤ C) (hy : ∃ Y : ℝ, ∀ j : ℤ, |y j| ≤ Y) :
    Filter.Tendsto (fun w : ℕ ↦ rankTwoRhsUpdate φ y w lam k) Filter.atTop (nhds (y k • φ k)) := by
  obtain ⟨C, hC⟩ := hφ
  obtain ⟨Y, hY⟩ := hy
  rw [tendsto_pi_nhds]
  intro i
  have hpow : Filter.Tendsto (fun w : ℕ ↦ lam ^ w * (Y * C)) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hlam0 hlam1).mul_const (Y * C)
  have htail :
      Filter.Tendsto (fun w : ℕ ↦ lam ^ w * y (k - (w : ℤ)) * φ (k - (w : ℤ)) i) Filter.atTop
        (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hpow.neg) hpow ?_ ?_
    · intro w
      have hle : |lam ^ w * y (k - (w : ℤ)) * φ (k - (w : ℤ)) i| ≤ lam ^ w * (Y * C) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hlam0 w), mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hY _) (hC _ i) (abs_nonneg _)
            ((abs_nonneg _).trans (hY 0))) (pow_nonneg hlam0 w)
      exact neg_le_of_abs_le hle
    · intro w
      have hle : |lam ^ w * y (k - (w : ℤ)) * φ (k - (w : ℤ)) i| ≤ lam ^ w * (Y * C) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hlam0 w), mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hY _) (hC _ i) (abs_nonneg _)
            ((abs_nonneg _).trans (hY 0))) (pow_nonneg hlam0 w)
      exact (abs_le.mp hle).2
  simpa [rankTwoRhsUpdate_apply, sub_zero] using tendsto_const_nhds.sub htail

section AnalyticLimits

variable [Fintype n]

private lemma tendsto_matrix_mul_of_tendsto {l m p : Type*} [Fintype m]
    {A : ℕ → Matrix l m ℝ} {B : ℕ → Matrix m p ℝ} {A₀ : Matrix l m ℝ} {B₀ : Matrix m p ℝ}
    (hA : Filter.Tendsto A Filter.atTop (nhds A₀))
    (hB : Filter.Tendsto B Filter.atTop (nhds B₀)) :
    Filter.Tendsto (fun w ↦ A w * B w) Filter.atTop (nhds (A₀ * B₀)) := by
  change Filter.Tendsto (fun w i j ↦ (A w * B w) i j) Filter.atTop
    (nhds fun i j ↦ (A₀ * B₀) i j)
  rw [tendsto_pi_nhds]
  intro i
  rw [tendsto_pi_nhds]
  intro j
  simp only [Matrix.mul_apply]
  refine tendsto_finsetSum _ fun r _ ↦ ?_
  have hAi : Filter.Tendsto (fun w ↦ A w i r) Filter.atTop (nhds (A₀ i r)) :=
    (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hA) i)) r
  have hBj : Filter.Tendsto (fun w ↦ B w r j) Filter.atTop (nhds (B₀ r j)) :=
    (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hB) r)) j
  exact hAi.mul hBj

private lemma tendsto_matrix_transpose_of_tendsto {l m : Type*}
    {A : ℕ → Matrix l m ℝ} {A₀ : Matrix l m ℝ}
    (hA : Filter.Tendsto A Filter.atTop (nhds A₀)) :
    Filter.Tendsto (fun w ↦ (A w)ᵀ) Filter.atTop (nhds A₀ᵀ) := by
  change Filter.Tendsto (fun w i j ↦ (A w)ᵀ i j) Filter.atTop (nhds fun i j ↦ A₀ᵀ i j)
  rw [tendsto_pi_nhds]
  intro i
  rw [tendsto_pi_nhds]
  intro j
  exact (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hA) j)) i

private lemma tendsto_inv_capacitanceMatrix {Q : ℕ → Matrix n (Fin 2) ℝ}
    {Q₀ : Matrix n (Fin 2) ℝ} (Γ : Matrix n n ℝ) {lam : ℝ}
    (hQ : Filter.Tendsto Q Filter.atTop (nhds Q₀))
    (hS : IsUnit (capacitanceMatrix Γ Q₀ lam)) :
    Filter.Tendsto (fun w ↦ (capacitanceMatrix Γ (Q w) lam)⁻¹) Filter.atTop
      (nhds (capacitanceMatrix Γ Q₀ lam)⁻¹) := by
  have hcap : Filter.Tendsto (fun w ↦ capacitanceMatrix Γ (Q w) lam) Filter.atTop
      (nhds (capacitanceMatrix Γ Q₀ lam)) := by
    simp only [capacitanceMatrix_def]
    exact tendsto_const_nhds.add
      (tendsto_matrix_mul_of_tendsto
        (tendsto_matrix_mul_of_tendsto (tendsto_matrix_transpose_of_tendsto hQ) tendsto_const_nhds)
        hQ)
  have hdet : (capacitanceMatrix Γ Q₀ lam).det ≠ 0 := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hS
    exact hS
  have hinv : ContinuousAt (Inv.inv : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ)
      (capacitanceMatrix Γ Q₀ lam) :=
    continuousAt_matrix_inv (capacitanceMatrix Γ Q₀ lam)
      (by simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hdet)
  exact hinv.tendsto.comp hcap

/-- **Analytic limit of RLSR2 gain update as `w → ∞`** (`0 < λ < 1`):
under bounded regressors and `λ + φ_kᵀ Γ φ_k ≠ 0`, `rlsr2GainStep` converges to `rlsr1GainStep`.
-/
theorem tendsto_rlsr2GainStep_atTop (Γ : Matrix n n ℝ) (φ : ℤ → n → ℝ) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (k : ℤ)
    (hφ : ∃ C : ℝ, ∀ j : ℤ, ∀ i : n, |φ j i| ≤ C)
    (hden : lam + φ k ⬝ᵥ (Γ *ᵥ φ k) ≠ 0) :
    Filter.Tendsto (fun w : ℕ ↦ rlsr2GainStep Γ (rankTwoRegMatrix φ w lam k) lam) Filter.atTop
      (nhds (rlsr1GainStep Γ (φ k) lam)) := by
  rw [← rlsr2GainStep_trunc_eq_rlsr1GainStep Γ (φ k) hlam0.ne']
  set Q₀ := rankOneTruncRegMatrix (φ k)
  have hQ := tendsto_rankTwoRegMatrix_atTop φ hlam0.le hlam1 k hφ
  have hS : IsUnit (capacitanceMatrix Γ Q₀ lam) :=
    (isUnit_capacitanceMatrix_trunc_iff Γ (φ k) hlam0.ne').mpr hden
  have hSinv := tendsto_inv_capacitanceMatrix Γ hQ hS
  simp only [rlsr2GainStep_def]
  refine Filter.Tendsto.const_smul (tendsto_const_nhds.sub ?_) _
  exact tendsto_matrix_mul_of_tendsto
    (tendsto_matrix_mul_of_tendsto
      (tendsto_matrix_mul_of_tendsto (tendsto_matrix_mul_of_tendsto tendsto_const_nhds hQ) hSinv)
      (tendsto_matrix_transpose_of_tendsto hQ))
    tendsto_const_nhds

/-- **Analytic limit of RLSR2 parameter update as `w → ∞`** (`0 < λ < 1`):
under bounded regressors and signal and `λ + φ_kᵀ Γ φ_k ≠ 0`, `rlsr2ParamStep` converges to the
repaired rank-one update `rlsr1ParamStep`. -/
theorem tendsto_rlsr2ParamStep_atTop [DecidableEq n] (θ : n → ℝ) (Γ : Matrix n n ℝ)
    (φ : ℤ → n → ℝ) (y : ℤ → ℝ) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (k : ℤ)
    (hφ : ∃ C : ℝ, ∀ j : ℤ, ∀ i : n, |φ j i| ≤ C) (hy : ∃ Y : ℝ, ∀ j : ℤ, |y j| ≤ Y)
    (hden : lam + φ k ⬝ᵥ (Γ *ᵥ φ k) ≠ 0) :
    Filter.Tendsto
        (fun w : ℕ ↦ rlsr2ParamStep θ Γ (rankTwoRegMatrix φ w lam k)
          (rankTwoRhsUpdate φ y w lam k) lam)
        Filter.atTop (nhds (rlsr1ParamStep θ Γ (φ k) (y k) lam)) := by
  rw [← rlsr2ParamStep_trunc_eq_rlsr1ParamStep θ Γ (φ k) (y k) hlam0.ne' hden]
  set Q₀ := rankOneTruncRegMatrix (φ k)
  have hQ := tendsto_rankTwoRegMatrix_atTop φ hlam0.le hlam1 k hφ
  have hd := tendsto_rankTwoRhsUpdate_atTop φ y hlam0.le hlam1 k hφ hy
  have hS : IsUnit (capacitanceMatrix Γ Q₀ lam) :=
    (isUnit_capacitanceMatrix_trunc_iff Γ (φ k) hlam0.ne').mpr hden
  have hSinv := tendsto_inv_capacitanceMatrix Γ hQ hS
  have hmat :
      Filter.Tendsto
        (fun w ↦ 1 - Γ * rankTwoRegMatrix φ w lam k *
          (capacitanceMatrix Γ (rankTwoRegMatrix φ w lam k) lam)⁻¹ *
          (rankTwoRegMatrix φ w lam k)ᵀ)
        Filter.atTop (nhds (1 - Γ * Q₀ * (capacitanceMatrix Γ Q₀ lam)⁻¹ * Q₀ᵀ)) :=
    tendsto_const_nhds.sub
      (tendsto_matrix_mul_of_tendsto
        (tendsto_matrix_mul_of_tendsto (tendsto_matrix_mul_of_tendsto tendsto_const_nhds hQ) hSinv)
        (tendsto_matrix_transpose_of_tendsto hQ))
  have hvec :
      Filter.Tendsto (fun w ↦ θ + lam⁻¹ • (Γ *ᵥ rankTwoRhsUpdate φ y w lam k)) Filter.atTop
        (nhds (θ + lam⁻¹ • (Γ *ᵥ (y k • φ k)))) := by
    refine tendsto_const_nhds.add (Filter.Tendsto.const_smul ?_ _)
    rw [tendsto_pi_nhds]
    intro i
    simp only [Matrix.mulVec_apply_eq_sum]
    refine tendsto_finsetSum _ fun j _ ↦ ?_
    exact tendsto_const_nhds.mul ((tendsto_pi_nhds.mp hd) j)
  simp only [rlsr2ParamStep_def]
  rw [tendsto_pi_nhds]
  intro i
  simp only [Matrix.mulVec_apply_eq_sum]
  refine tendsto_finsetSum _ fun j _ ↦ ?_
  have hMij := (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hmat) i)) j
  have hvj := (tendsto_pi_nhds.mp hvec) j
  exact hMij.mul hvj

end AnalyticLimits

end RankOneLimit

end Papers.arxiv_2507_11095

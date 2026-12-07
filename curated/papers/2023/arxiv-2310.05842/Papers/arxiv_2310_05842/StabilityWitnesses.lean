module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yixuan He, Gesine Reinert, David Wipf,
   Mihai Cucuringu, "Robust Angular Synchronization via Directed Graph Neural Networks",
   arXiv:2310.05842 (v1), https://arxiv.org/abs/2310.05842. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_05842.Stability

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Stability Non-Vacuity Witness and Discrepancy Counterexamples (`arXiv:2310.05842v1`)

This module formalizes the `n = 3, k = 2` joint non-vacuity witness for
`prop_stability_constrained_two_pi` and concrete offset-graph counterexamples witnessing the
statement discrepancies in Section 5.4 and Appendix A.2 of Yixuan He, Gesine Reinert, David Wipf,
and Mihai Cucuringu, *Robust Angular Synchronization via Directed Graph Neural Networks*
(`arXiv:2310.05842v1`), under standard Lean axioms:

1. **Joint non-vacuity witness**: `exists_joint_witness_prop_stability_constrained` on `n = 3`,
   `k = 2`, and `τ = 1/2`.
2. **Target-perturbation subscript discrepancy (`B_t ε_s` vs `B_t ε_t`)**: uniform family refutation
   `not_prop_stability_typo_eps_s` across valid `IsOffsetAdjacency` star graphs on `m + 2` nodes
   and concrete `n = 3` explicit-constant refutation `not_prop_stability_typo_eps_s_explicit`, both
   satisfying `IsOffsetAdjacency` and `0 < nonzeroCount`.
3. **Non-commutative factorization and omitted readout/target norm bounds**:
   `not_dimpa_bound_noncomm_paper_B_s0` and `not_prop_stability_omitted_readout_norm` (with nonzero
   offset graphs `0 < nonzeroCount`).

## Main declarations

- `Papers.arxiv_2310_05842.exists_joint_witness_prop_stability_constrained`.
- `Papers.arxiv_2310_05842.not_prop_stability_typo_eps_s`,
  `Papers.arxiv_2310_05842.not_prop_stability_typo_eps_s_explicit`,
  `Papers.arxiv_2310_05842.not_dimpa_bound_noncomm_paper_B_s0`,
  `Papers.arxiv_2310_05842.not_prop_stability_omitted_readout_norm`.

## Source correspondence

Anchored to `ICLR2024.tex` (`arXiv:2310.05842v1`), Section 5.4 and
Appendix A.2 (Propositions 2 and 4, Eqs. (14) and (28),
`ICLR2024.tex:342-344, 540-642`).
-/

public section

namespace Papers.arxiv_2310_05842

open scoped BigOperators Matrix Matrix.Norms.Frobenius

private lemma frobenius_le_of_sum_sq_le {m n : Type*} [Fintype m] [Fintype n]
    {M : Matrix m n ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∑ i, ∑ j, (M i j) ^ 2 ≤ c ^ 2) :
    ‖M‖ ≤ c := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, ← Real.sqrt_sq hc]
  refine Real.sqrt_le_sqrt ?_
  have heq : (∑ i, ∑ j, ‖M i j‖ ^ (2 : ℝ)) = ∑ i, ∑ j, (M i j) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rwa [heq]

private lemma frobenius_lt_of_sum_sq_lt {m n : Type*} [Fintype m] [Fintype n]
    {M : Matrix m n ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∑ i, ∑ j, (M i j) ^ 2 < c ^ 2) :
    ‖M‖ < c := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, ← Real.sqrt_sq hc]
  refine Real.sqrt_lt_sqrt
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) ?_
  have heq : (∑ i, ∑ j, ‖M i j‖ ^ (2 : ℝ)) = ∑ i, ∑ j, (M i j) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rwa [heq]

private lemma isOffsetAdjacency_of_single_edge {n : ℕ} {i₀ j₀ : Fin n} (hne : i₀ ≠ j₀)
    {w : ℝ} (hw0 : 0 ≤ w) (hw2pi : w < 2 * Real.pi) :
    IsOffsetAdjacency (Matrix.of fun i j : Fin n ↦ if i = i₀ ∧ j = j₀ then w else 0) := by
  rw [isOffsetAdjacency_iff, isOneSidedAdjacency_iff]
  refine ⟨⟨fun i ↦ ?_, fun i j ↦ ?_⟩, fun i j ↦ ?_⟩
  · simp only [Matrix.of_apply, ite_eq_right_iff, and_imp]
    rintro rfl h; exact absurd h hne
  · by_cases h : i = i₀ ∧ j = j₀
    · right; rcases h with ⟨rfl, rfl⟩; simp [hne.symm]
    · left; simp [h]
  · simp only [Matrix.of_apply]
    split_ifs
    · exact ⟨hw0, hw2pi⟩
    · exact ⟨le_rfl, Real.two_pi_pos⟩

/-- Joint non-vacuity witness for `prop_stability_constrained_two_pi` on `n = 3` nodes and `k = 2`
groups with self-loop weight `τ = 1/2`: exhibits two distinct nonzero offset adjacency matrices
`A ≠ Â`, distinct features `X ≠ X̂`, and nonzero weights jointly satisfying all unit-norm
constraints while producing distinct initial angle matrices `r₀ ≠ r̂₀`. -/
theorem exists_joint_witness_prop_stability_constrained :
    ∃ (A A_hat : Matrix (Fin 3) (Fin 3) ℝ) (X X_hat : Matrix (Fin 3) (Fin 2) ℝ)
      (a_s1 a_s2 a_t1 a_t2 : ℝ) (W_s0 W_t0 W_s1 W_t1 a_s a_t : Matrix (Fin 2) (Fin 2) ℝ)
      (b : Fin 2 → ℝ),
      let τ : ℝ := 1 / 2
      IsOffsetAdjacency A ∧ IsOffsetAdjacency A_hat ∧ A ≠ A_hat ∧
      0 < nonzeroCount A ∧ 0 < nonzeroCount A_hat ∧ X ≠ X_hat ∧
      W_s0 ≠ 0 ∧ W_s1 ≠ 0 ∧ W_t0 ≠ 0 ∧ W_t1 ≠ 0 ∧ a_s ≠ 0 ∧ a_t ≠ 0 ∧
      ‖W_s0‖ ≤ 1 ∧ ‖W_s1‖ ≤ 1 ∧ ‖W_t0‖ ≤ 1 ∧ ‖W_t1‖ ≤ 1 ∧ ‖a_s‖ ≤ 1 ∧ ‖a_t‖ ≤ 1 ∧
      ‖X * W_s0‖ ≤ 1 ∧ ‖X * W_t0‖ ≤ 1 ∧
      ‖a_s1 • (1 : Matrix (Fin 3) (Fin 3) ℝ) + a_s2 • dimpaRowNorm τ A‖ +
        |a_s2| * ‖dimpaRowNorm τ A_hat‖ ≤ 1 ∧
      ‖a_t1 • (1 : Matrix (Fin 3) (Fin 3) ℝ) + a_t2 • dimpaTargetNorm τ A‖ +
        |a_t2| * ‖dimpaTargetNorm τ A_hat‖ ≤ 1 ∧
      ‖(1 : Matrix (Fin 3) (Fin 3) ℝ) + a_s1 • dimpaRowNorm τ A_hat +
        a_s2 • dimpaRowNorm τ A_hat ^ 2‖ ≤ 1 ∧
      ‖(1 : Matrix (Fin 3) (Fin 3) ℝ) + a_t1 • dimpaTargetNorm τ A_hat +
        a_t2 • dimpaTargetNorm τ A_hat ^ 2‖ ≤ 1 ∧
      ‖dimpaRowNorm τ A - dimpaRowNorm τ A_hat‖ < 1 ∧
      ‖dimpaTargetNorm τ A - dimpaTargetNorm τ A_hat‖ < 1 ∧
      ‖X - X_hat‖ < 1 ∧
      initialAnglesDimpa
          (dimpaEmbed2Hop a_s1 a_s2 (dimpaRowNorm τ A) X W_s0 W_s1)
          (dimpaEmbed2Hop a_t1 a_t2 (dimpaTargetNorm τ A) X W_t0 W_t1) a_s a_t b ≠
        initialAnglesDimpa
          (dimpaEmbed2Hop a_s1 a_s2 (dimpaRowNorm τ A_hat) X_hat W_s0 W_s1)
          (dimpaEmbed2Hop a_t1 a_t2 (dimpaTargetNorm τ A_hat) X_hat W_t0 W_t1) a_s a_t b := by
  let A : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if i = 1 ∧ j = 2 then (1 / 10 : ℝ) else 0
  let A_hat : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then (1 / 10 : ℝ) else 0
  let X : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1 / 2, 0], ![0, 1 / 2], ![0, 0]]
  let X_hat : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1 / 4, 0], ![0, 1 / 2], ![0, 0]]
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 2, 0], ![0, 1 / 2]]
  have h10_lt : (1 / 10 : ℝ) < 2 * Real.pi := by linarith [Real.two_le_pi]
  have hA_off : IsOffsetAdjacency A :=
    isOffsetAdjacency_of_single_edge (by decide) (by norm_num) h10_lt
  have hAhat_off : IsOffsetAdjacency A_hat :=
    isOffsetAdjacency_of_single_edge (by decide) (by norm_num) h10_lt
  have hW_ne : W ≠ 0 := fun h ↦ by
    have := congr_fun (congr_fun h 0) 0; norm_num [W] at this
  have hW_norm : ‖W‖ ≤ 1 := frobenius_le_of_sum_sq_le zero_le_one
    (by simp [W, Fin.sum_univ_two]; norm_num)
  have hXW_norm : ‖X * W‖ ≤ 1 := frobenius_le_of_sum_sq_le zero_le_one
    (by simp [X, W, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]; norm_num)
  have hAhat_s_norm : ‖dimpaRowNorm (1 / 2) A_hat‖ ≤ 7 / 4 :=
    frobenius_le_of_sum_sq_le (by norm_num)
      (by simp [A_hat, Fin.sum_univ_three, Matrix.one_apply]; norm_num)
  have hAhat_t_norm : ‖dimpaTargetNorm (1 / 2) A_hat‖ ≤ 7 / 4 :=
    frobenius_le_of_sum_sq_le (by norm_num) (by
      simp [dimpaTargetNorm_def, A_hat, Fin.sum_univ_three, Matrix.one_apply, Function.swap]
      norm_num)
  have hGs_part :
      ‖(-1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
          (1 / 40 : ℝ) • dimpaRowNorm (1 / 2) A‖ ≤ 9 / 10 :=
    frobenius_le_of_sum_sq_le (by norm_num)
      (by simp [A, Fin.sum_univ_three, Matrix.one_apply]; norm_num)
  have hGt_part :
      ‖(-1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
          (1 / 40 : ℝ) • dimpaTargetNorm (1 / 2) A‖ ≤ 9 / 10 :=
    frobenius_le_of_sum_sq_le (by norm_num) (by
      simp [dimpaTargetNorm_def, A, Fin.sum_univ_three, Matrix.one_apply, Function.swap]
      norm_num)
  refine ⟨A, A_hat, X, X_hat, -1 / 2, 1 / 40, -1 / 2, 1 / 40, W, W, W, W, W, W, ![0, 0],
    hA_off, hAhat_off, ?_, ?_, ?_, ?_, hW_ne, hW_ne, hW_ne, hW_ne, hW_ne, hW_ne,
    hW_norm, hW_norm, hW_norm, hW_norm, hW_norm, hW_norm, hXW_norm, hXW_norm,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have := congr_fun (congr_fun h 1) 2; norm_num [A, A_hat] at this
  · exact nonzeroCount_pos_iff.mpr ⟨1, 2, by norm_num [A]⟩
  · exact nonzeroCount_pos_iff.mpr ⟨0, 1, by norm_num [A_hat]⟩
  · intro h; have := congr_fun (congr_fun h 0) 0; norm_num [X, X_hat] at this
  · have habs : |(1 / 40 : ℝ)| = 1 / 40 := by norm_num
    linarith
  · have habs : |(1 / 40 : ℝ)| = 1 / 40 := by norm_num
    linarith
  · exact frobenius_le_of_sum_sq_le zero_le_one (by
      simp [sq, A_hat, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
      norm_num)
  · exact frobenius_le_of_sum_sq_le zero_le_one (by
      simp [dimpaTargetNorm_def, sq, A_hat, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.one_apply, Function.swap]
      norm_num)
  · exact frobenius_lt_of_sum_sq_lt zero_le_one
      (by simp [A, A_hat, Fin.sum_univ_three, Matrix.one_apply]; norm_num)
  · exact frobenius_lt_of_sum_sq_lt zero_le_one (by
      simp [dimpaTargetNorm_def, A, A_hat, Fin.sum_univ_three, Matrix.one_apply, Function.swap]
      norm_num)
  · exact frobenius_lt_of_sum_sq_lt zero_le_one
      (by simp [X, X_hat, Fin.sum_univ_three, Fin.sum_univ_two]; norm_num)
  · intro heq
    have h00 := congr_fun (congr_fun heq 0) 0
    rw [initialAnglesDimpa_apply, initialAnglesDimpa_apply,
      mul_right_inj' Real.two_pi_pos.ne', Real.sigmoid_inj] at h00
    revert h00
    simp [dimpaEmbed2Hop_def, dimpaTargetNorm_def, sq, A, A_hat, X, X_hat, W, Matrix.mul_apply,
      Fin.sum_univ_three, Fin.sum_univ_two, Matrix.one_apply, Function.swap]
    norm_num

private lemma fin0_ne_fin1 (m : ℕ) : (0 : Fin (m + 2)) ≠ 1 :=
  Fin.ne_of_val_ne (by simp)

private lemma fin1_ne_fin0 (m : ℕ) : (1 : Fin (m + 2)) ≠ 0 :=
  (fin0_ne_fin1 m).symm

private lemma sum_fin_add_two {α : Type*} [AddCommMonoid α] (m : ℕ) (f : Fin (m + 2) → α) :
    ∑ u : Fin (m + 2), f u = f 0 + f 1 + ∑ k : Fin m, f k.succ.succ := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.succ_zero_eq_one, add_assoc]

private noncomputable def starTargetPerturbAdj (m : ℕ) :
    Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then 1 / 2 else if i = 0 ∧ 2 ≤ (j : ℕ) then 1 else 0

private noncomputable def starBaseAdj (m : ℕ) :
    Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ 2 ≤ (j : ℕ) then 1 else 0

private lemma starTargetPerturbAdj_row_ne_zero {m : ℕ} {i j : Fin (m + 2)} (hi : i ≠ 0) :
    starTargetPerturbAdj m i j = 0 := by
  dsimp only [starTargetPerturbAdj, Matrix.of_apply]
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hi),
    ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hi)]

private lemma starBaseAdj_row_ne_zero {m : ℕ} {i j : Fin (m + 2)} (hi : i ≠ 0) :
    starBaseAdj m i j = 0 := by
  dsimp only [starBaseAdj, Matrix.of_apply]
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hi)]

private lemma starTargetPerturbAdj_00 (m : ℕ) : starTargetPerturbAdj m 0 0 = 0 := by
  dsimp only [starTargetPerturbAdj, Matrix.of_apply]
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 (fin0_ne_fin1 m)),
    ite_eq_right_iff.mpr (fun h ↦ by simp at h)]

private lemma starTargetPerturbAdj_01 (m : ℕ) : starTargetPerturbAdj m 0 1 = 1 / 2 := by
  dsimp only [starTargetPerturbAdj, Matrix.of_apply]
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, rfl⟩ h)]

private lemma starTargetPerturbAdj_0_succ_succ (m : ℕ) (k : Fin m) :
    starTargetPerturbAdj m 0 k.succ.succ = 1 := by
  dsimp only [starTargetPerturbAdj, Matrix.of_apply]
  have hk1 : k.succ.succ ≠ (1 : Fin (m + 2)) := Fin.ne_of_val_ne (by simp)
  have hk2 : 2 ≤ (k.succ.succ : ℕ) := by simp
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hk1),
    ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, hk2⟩ h)]

private lemma starBaseAdj_00 (m : ℕ) : starBaseAdj m 0 0 = 0 := by
  dsimp only [starBaseAdj, Matrix.of_apply]
  rw [ite_eq_right_iff.mpr (fun h ↦ by simp at h)]

private lemma starBaseAdj_01 (m : ℕ) : starBaseAdj m 0 1 = 0 := by
  dsimp only [starBaseAdj, Matrix.of_apply]
  rw [ite_eq_right_iff.mpr (fun h ↦ by simp at h)]

private lemma starBaseAdj_02 (m : ℕ) (h2 : 2 < m + 2) :
    starBaseAdj m 0 ⟨2, h2⟩ = 1 := by
  dsimp only [starBaseAdj, Matrix.of_apply]
  exact ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, by simp⟩ h)

private lemma starBaseAdj_0_succ_succ (m : ℕ) (k : Fin m) :
    starBaseAdj m 0 k.succ.succ = 1 := by
  dsimp only [starBaseAdj, Matrix.of_apply]
  have hk2 : 2 ≤ (k.succ.succ : ℕ) := by simp
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, hk2⟩ h)]

private lemma isOffsetAdjacency_starTargetPerturbAdj (m : ℕ) :
    IsOffsetAdjacency (starTargetPerturbAdj m) := by
  rw [isOffsetAdjacency_iff, isOneSidedAdjacency_iff]
  refine ⟨⟨fun i ↦ ?_, fun i j ↦ ?_⟩, fun i j ↦ ?_⟩
  · by_cases hi : i = 0
    · subst hi; exact starTargetPerturbAdj_00 m
    · exact starTargetPerturbAdj_row_ne_zero hi
  · by_cases hi : i = 0
    · by_cases hj : j = 0
      · subst hi hj; left; exact starTargetPerturbAdj_00 m
      · right; exact starTargetPerturbAdj_row_ne_zero hj
    · left; exact starTargetPerturbAdj_row_ne_zero hi
  · dsimp only [starTargetPerturbAdj, Matrix.of_apply]
    split_ifs
    · exact ⟨by norm_num, by linarith [Real.two_le_pi]⟩
    · exact ⟨zero_le_one, by linarith [Real.two_le_pi]⟩
    · exact ⟨le_rfl, Real.two_pi_pos⟩

private lemma isOffsetAdjacency_starBaseAdj (m : ℕ) :
    IsOffsetAdjacency (starBaseAdj m) := by
  rw [isOffsetAdjacency_iff, isOneSidedAdjacency_iff]
  refine ⟨⟨fun i ↦ ?_, fun i j ↦ ?_⟩, fun i j ↦ ?_⟩
  · by_cases hi : i = 0
    · subst hi; exact starBaseAdj_00 m
    · exact starBaseAdj_row_ne_zero hi
  · by_cases hi : i = 0
    · by_cases hj : j = 0
      · subst hi hj; left; exact starBaseAdj_00 m
      · right; exact starBaseAdj_row_ne_zero hj
    · left; exact starBaseAdj_row_ne_zero hi
  · dsimp only [starBaseAdj, Matrix.of_apply]
    split_ifs
    · exact ⟨zero_le_one, by linarith [Real.two_le_pi]⟩
    · exact ⟨le_rfl, Real.two_pi_pos⟩

private lemma starTargetPerturbAdj_rowSum0 (m : ℕ) :
    ∑ u : Fin (m + 2),
        (starTargetPerturbAdj m + (1 / 2 : ℝ) • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)) 0 u =
      (m : ℝ) + 1 := by
  rw [sum_fin_add_two]
  have h0 : (starTargetPerturbAdj m +
      (1 / 2 : ℝ) • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)) 0 0 = 1 / 2 := by
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, starTargetPerturbAdj_00,
      smul_eq_mul, mul_one, zero_add]
  have h1 : (starTargetPerturbAdj m +
      (1 / 2 : ℝ) • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)) 0 1 = 1 / 2 := by
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne (fin0_ne_fin1 m),
      starTargetPerturbAdj_01, smul_eq_mul, mul_zero, add_zero]
  have hk : ∀ k : Fin m, (starTargetPerturbAdj m +
      (1 / 2 : ℝ) • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)) 0 k.succ.succ = 1 := by
    intro k
    have hne : (0 : Fin (m + 2)) ≠ k.succ.succ := Fin.ne_of_val_ne (by simp)
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hne,
      starTargetPerturbAdj_0_succ_succ, smul_eq_mul, mul_zero, add_zero]
  rw [h0, h1, Finset.sum_congr rfl fun k _ ↦ hk k, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  ring

private lemma starBaseAdj_rowSum0 (m : ℕ) :
    ∑ u : Fin (m + 2),
        (starBaseAdj m + (1 / 2 : ℝ) • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)) 0 u =
      (m : ℝ) + 1 / 2 := by
  rw [sum_fin_add_two]
  have h0 : (starBaseAdj m +
      (1 / 2 : ℝ) • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)) 0 0 = 1 / 2 := by
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, starBaseAdj_00,
      smul_eq_mul, mul_one, zero_add]
  have h1 : (starBaseAdj m +
      (1 / 2 : ℝ) • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)) 0 1 = 0 := by
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne (fin0_ne_fin1 m), starBaseAdj_01,
      smul_eq_mul, mul_zero, add_zero]
  have hk : ∀ k : Fin m, (starBaseAdj m +
      (1 / 2 : ℝ) • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)) 0 k.succ.succ = 1 := by
    intro k
    have hne : (0 : Fin (m + 2)) ≠ k.succ.succ := Fin.ne_of_val_ne (by simp)
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hne,
      starBaseAdj_0_succ_succ, smul_eq_mul, mul_zero, add_zero]
  rw [h0, h1, Finset.sum_congr rfl fun k _ ↦ hk k, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  ring

private lemma frobenius_starTargetPerturb_rowDiff_lt {m : ℕ} (hm : 1 ≤ m) :
    ‖dimpaRowNorm (1 / 2) (starTargetPerturbAdj m) -
        dimpaRowNorm (1 / 2) (starBaseAdj m)‖ < 1 / ((m : ℝ) + 1) := by
  refine frobenius_lt_of_sum_sq_lt (by positivity) ?_
  have hrow_ne : ∀ i : Fin (m + 2), i ≠ 0 →
      ∀ j : Fin (m + 2),
        dimpaRowNorm (1 / 2) (starTargetPerturbAdj m) i j -
          dimpaRowNorm (1 / 2) (starBaseAdj m) i j = 0 := by
    intro i hi j
    have heq : ∀ u : Fin (m + 2),
        (starTargetPerturbAdj m + (1 / 2 : ℝ) • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)) i u =
          (starBaseAdj m + (1 / 2 : ℝ) • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)) i u := by
      intro u
      rw [Matrix.add_apply, Matrix.add_apply, starTargetPerturbAdj_row_ne_zero hi,
        starBaseAdj_row_ne_zero hi]
    rw [dimpaRowNorm_apply, dimpaRowNorm_apply, heq j,
      Finset.sum_congr rfl fun u _ ↦ heq u, sub_self]
  rw [Fin.sum_univ_succ]
  have htail :
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 2),
          ((dimpaRowNorm (1 / 2) (starTargetPerturbAdj m) -
              dimpaRowNorm (1 / 2) (starBaseAdj m)) i.succ j) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Matrix.sub_apply, hrow_ne i.succ (Fin.succ_ne_zero i) j, sq, mul_zero]
  rw [htail, add_zero, sum_fin_add_two]
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hm_half : (3 / 2 : ℝ) ≤ (m : ℝ) + 1 / 2 := by
    have : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
    linarith
  have hm_half_pos : (0 : ℝ) < (m : ℝ) + 1 / 2 := by linarith
  have hd0 :
      (dimpaRowNorm (1 / 2) (starTargetPerturbAdj m) -
          dimpaRowNorm (1 / 2) (starBaseAdj m)) 0 0 =
        (1 / 2) / ((m : ℝ) + 1) - (1 / 2) / ((m : ℝ) + 1 / 2) := by
    rw [Matrix.sub_apply, dimpaRowNorm_apply, dimpaRowNorm_apply,
      starTargetPerturbAdj_rowSum0, starBaseAdj_rowSum0]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      starTargetPerturbAdj_00, starBaseAdj_00, smul_eq_mul, mul_one, zero_add]
  have hd1 :
      (dimpaRowNorm (1 / 2) (starTargetPerturbAdj m) -
          dimpaRowNorm (1 / 2) (starBaseAdj m)) 0 1 =
        (1 / 2) / ((m : ℝ) + 1) := by
    rw [Matrix.sub_apply, dimpaRowNorm_apply, dimpaRowNorm_apply,
      starTargetPerturbAdj_rowSum0, starBaseAdj_rowSum0]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne (fin0_ne_fin1 m),
      starTargetPerturbAdj_01, starBaseAdj_01, smul_eq_mul, mul_zero, add_zero, zero_div, sub_zero]
  have hdk : ∀ k : Fin m,
      (dimpaRowNorm (1 / 2) (starTargetPerturbAdj m) -
          dimpaRowNorm (1 / 2) (starBaseAdj m)) 0 k.succ.succ =
        1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 1 / 2) := by
    intro k
    have hne : (0 : Fin (m + 2)) ≠ k.succ.succ := Fin.ne_of_val_ne (by simp)
    rw [Matrix.sub_apply, dimpaRowNorm_apply, dimpaRowNorm_apply,
      starTargetPerturbAdj_rowSum0, starBaseAdj_rowSum0]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hne,
      starTargetPerturbAdj_0_succ_succ, starBaseAdj_0_succ_succ, smul_eq_mul, mul_zero, add_zero]
  rw [hd0, hd1, Finset.sum_congr rfl fun k _ ↦ by rw [hdk k], Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hdiff_id : 1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 1 / 2) =
      -(1 / (2 * ((m : ℝ) + 1) * ((m : ℝ) + 1 / 2))) := by
    field_simp [hm1.ne', hm_half_pos.ne']; ring
  have hdiff0_id : (1 / 2) / ((m : ℝ) + 1) - (1 / 2) / ((m : ℝ) + 1 / 2) =
      -(1 / (4 * ((m : ℝ) + 1) * ((m : ℝ) + 1 / 2))) := by
    field_simp [hm1.ne', hm_half_pos.ne']; ring
  rw [hdiff0_id, hdiff_id]
  have ht0 : (-(1 / (4 * ((m : ℝ) + 1) * ((m : ℝ) + 1 / 2)))) ^ 2 ≤
      (1 / 16) / ((m : ℝ) + 1) ^ 2 := by
    rw [neg_sq, div_pow, one_pow, mul_pow, mul_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have hden : (1 : ℝ) ≤ ((m : ℝ) + 1 / 2) ^ 2 := by nlinarith
    have h4 : (4 : ℝ) ^ 2 = 16 := by norm_num
    rw [h4]
    nlinarith [sq_nonneg ((m : ℝ) + 1)]
  have ht1 : ((1 / 2) / ((m : ℝ) + 1)) ^ 2 = (1 / 4) / ((m : ℝ) + 1) ^ 2 := by
    rw [div_pow, div_pow]; ring
  have htk : (m : ℝ) * (-(1 / (2 * ((m : ℝ) + 1) * ((m : ℝ) + 1 / 2)))) ^ 2 ≤
      (1 / 4) / ((m : ℝ) + 1) ^ 2 := by
    rw [neg_sq, div_pow, one_pow, mul_pow, mul_pow, mul_one_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq_ge : (m : ℝ) ≤ ((m : ℝ) + 1 / 2) ^ 2 := by
      have : 0 ≤ (m : ℝ) ^ 2 + 1 / 4 := by positivity
      linarith
    have h2 : (2 : ℝ) ^ 2 = 4 := by norm_num
    rw [h2]
    nlinarith [sq_nonneg ((m : ℝ) + 1)]
  have hsum_lt :
      (1 / 16) / ((m : ℝ) + 1) ^ 2 + (1 / 4) / ((m : ℝ) + 1) ^ 2 +
          (1 / 4) / ((m : ℝ) + 1) ^ 2 < (1 / ((m : ℝ) + 1)) ^ 2 := by
    rw [div_pow, one_pow, ← add_div, ← add_div]
    exact div_lt_div_of_pos_right (by norm_num) (by positivity)
  linarith

private lemma frobenius_starTargetPerturb_colDiff_lt (m : ℕ) :
    ‖dimpaTargetNorm (1 / 2) (starTargetPerturbAdj m) -
        dimpaTargetNorm (1 / 2) (starBaseAdj m)‖ < 1 := by
  refine frobenius_lt_of_sum_sq_lt zero_le_one ?_
  have hrow_ne : ∀ i : Fin (m + 2), i ≠ 1 →
      ∀ j : Fin (m + 2),
        dimpaTargetNorm (1 / 2) (starTargetPerturbAdj m) i j -
          dimpaTargetNorm (1 / 2) (starBaseAdj m) i j = 0 := by
    intro i hi j
    have heq : ∀ u : Fin (m + 2),
        ((starTargetPerturbAdj m)ᵀ +
            (1 / 2 : ℝ) • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)) i u =
          ((starBaseAdj m)ᵀ +
            (1 / 2 : ℝ) • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)) i u := by
      intro u
      rw [Matrix.add_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.transpose_apply]
      congr 1
      by_cases hu : u = 0
      · subst hu
        dsimp only [starTargetPerturbAdj, starBaseAdj, Matrix.of_apply]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 hi]
      · rw [starTargetPerturbAdj_row_ne_zero hu, starBaseAdj_row_ne_zero hu]
    rw [dimpaTargetNorm_def, dimpaTargetNorm_def, dimpaRowNorm_apply, dimpaRowNorm_apply,
      heq j, Finset.sum_congr rfl fun u _ ↦ heq u, sub_self]
  rw [sum_fin_add_two]
  have hne01 : (0 : Fin (m + 2)) ≠ 1 := fin0_ne_fin1 m
  have h0 : ∑ j : Fin (m + 2),
      ((dimpaTargetNorm (1 / 2) (starTargetPerturbAdj m) -
          dimpaTargetNorm (1 / 2) (starBaseAdj m)) 0 j) ^ 2 = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      rw [Matrix.sub_apply, hrow_ne 0 hne01 j, sq, mul_zero]
  have hk : ∑ k : Fin m, ∑ j : Fin (m + 2),
      ((dimpaTargetNorm (1 / 2) (starTargetPerturbAdj m) -
          dimpaTargetNorm (1 / 2) (starBaseAdj m)) k.succ.succ j) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    have hne1 : k.succ.succ ≠ (1 : Fin (m + 2)) := Fin.ne_of_val_ne (by simp)
    rw [Matrix.sub_apply, hrow_ne k.succ.succ hne1 j, sq, mul_zero]
  have hrow1_A :
      ∑ u : Fin (m + 2),
          ((starTargetPerturbAdj m)ᵀ +
            (1 / 2 : ℝ) • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)) 1 u = 1 := by
    rw [sum_fin_add_two]
    have hu0 : ((starTargetPerturbAdj m)ᵀ +
        (1 / 2 : ℝ) • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)) 1 0 = 1 / 2 := by
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply,
        Matrix.one_apply_ne (fin1_ne_fin0 m), starTargetPerturbAdj_01, smul_eq_mul, mul_zero,
        add_zero]
    have hu1 : ((starTargetPerturbAdj m)ᵀ +
        (1 / 2 : ℝ) • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)) 1 1 = 1 / 2 := by
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply, Matrix.one_apply_eq,
        starTargetPerturbAdj_row_ne_zero (fin1_ne_fin0 m), smul_eq_mul, mul_one, zero_add]
    have huk : ∀ k : Fin m, ((starTargetPerturbAdj m)ᵀ +
        (1 / 2 : ℝ) • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)) 1 k.succ.succ = 0 := by
      intro k
      have hne0 : (k.succ.succ : Fin (m + 2)) ≠ 0 := Fin.ne_of_val_ne (by simp)
      have hne1 : (1 : Fin (m + 2)) ≠ k.succ.succ := Fin.ne_of_val_ne (by simp)
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply,
        Matrix.one_apply_ne hne1, starTargetPerturbAdj_row_ne_zero hne0, smul_eq_mul, mul_zero,
        add_zero]
    rw [hu0, hu1, Finset.sum_congr rfl fun k _ ↦ huk k, Finset.sum_const_zero, add_zero]
    norm_num
  have hrow1_B :
      ∑ u : Fin (m + 2),
          ((starBaseAdj m)ᵀ +
            (1 / 2 : ℝ) • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)) 1 u = 1 / 2 := by
    rw [sum_fin_add_two]
    have hu0 : ((starBaseAdj m)ᵀ +
        (1 / 2 : ℝ) • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)) 1 0 = 0 := by
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply,
        Matrix.one_apply_ne (fin1_ne_fin0 m), starBaseAdj_01, smul_eq_mul, mul_zero, add_zero]
    have hu1 : ((starBaseAdj m)ᵀ +
        (1 / 2 : ℝ) • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)) 1 1 = 1 / 2 := by
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply, Matrix.one_apply_eq,
        starBaseAdj_row_ne_zero (fin1_ne_fin0 m), smul_eq_mul, mul_one, zero_add]
    have huk : ∀ k : Fin m, ((starBaseAdj m)ᵀ +
        (1 / 2 : ℝ) • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)) 1 k.succ.succ = 0 := by
      intro k
      have hne0 : (k.succ.succ : Fin (m + 2)) ≠ 0 := Fin.ne_of_val_ne (by simp)
      have hne1 : (1 : Fin (m + 2)) ≠ k.succ.succ := Fin.ne_of_val_ne (by simp)
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply,
        Matrix.one_apply_ne hne1, starBaseAdj_row_ne_zero hne0, smul_eq_mul, mul_zero, add_zero]
    rw [hu0, hu1, Finset.sum_congr rfl fun k _ ↦ huk k, Finset.sum_const_zero, add_zero, zero_add]
  have hrow1 : ∑ j : Fin (m + 2),
      ((dimpaTargetNorm (1 / 2) (starTargetPerturbAdj m) -
          dimpaTargetNorm (1 / 2) (starBaseAdj m)) 1 j) ^ 2 = 1 / 2 := by
    rw [sum_fin_add_two]
    have hj0 :
        (dimpaTargetNorm (1 / 2) (starTargetPerturbAdj m) -
            dimpaTargetNorm (1 / 2) (starBaseAdj m)) 1 0 = 1 / 2 := by
      rw [Matrix.sub_apply, dimpaTargetNorm_def, dimpaTargetNorm_def, dimpaRowNorm_apply,
        dimpaRowNorm_apply, hrow1_A, hrow1_B]
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply,
        Matrix.one_apply_ne (fin1_ne_fin0 m), starTargetPerturbAdj_01, starBaseAdj_01,
        smul_eq_mul, mul_zero, add_zero, zero_div, div_one, sub_zero]
    have hj1 :
        (dimpaTargetNorm (1 / 2) (starTargetPerturbAdj m) -
            dimpaTargetNorm (1 / 2) (starBaseAdj m)) 1 1 = -(1 / 2) := by
      rw [Matrix.sub_apply, dimpaTargetNorm_def, dimpaTargetNorm_def, dimpaRowNorm_apply,
        dimpaRowNorm_apply, hrow1_A, hrow1_B]
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply, Matrix.one_apply_eq,
        starTargetPerturbAdj_row_ne_zero (fin1_ne_fin0 m),
        starBaseAdj_row_ne_zero (fin1_ne_fin0 m), smul_eq_mul, mul_one, zero_add]
      norm_num
    have hjk : ∀ k : Fin m,
        (dimpaTargetNorm (1 / 2) (starTargetPerturbAdj m) -
            dimpaTargetNorm (1 / 2) (starBaseAdj m)) 1 k.succ.succ = 0 := by
      intro k
      have hne0 : (k.succ.succ : Fin (m + 2)) ≠ 0 := Fin.ne_of_val_ne (by simp)
      have hne1 : (1 : Fin (m + 2)) ≠ k.succ.succ := Fin.ne_of_val_ne (by simp)
      rw [Matrix.sub_apply, dimpaTargetNorm_def, dimpaTargetNorm_def, dimpaRowNorm_apply,
        dimpaRowNorm_apply, hrow1_A, hrow1_B]
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply,
        Matrix.one_apply_ne hne1, starTargetPerturbAdj_row_ne_zero hne0,
        starBaseAdj_row_ne_zero hne0, smul_eq_mul, mul_zero, add_zero, zero_div, sub_self]
    rw [hj0, hj1, Finset.sum_congr rfl fun k _ ↦ by rw [hjk k, sq, mul_zero],
      Finset.sum_const_zero, add_zero]
    norm_num
  rw [h0, hrow1, hk]
  norm_num

/-- Uniform counterexample to the `B_t ε_s` perturbation-bound typo across valid offset graphs:
exhibits fixed unit-norm weights `(‖W_{s0}‖, ..., ‖a_t‖ ≤ 1)` with `τ = 1/2` such that for any
proposed constants `B_s, B_t, B_f : ℝ`, there exist offset adjacency matrices `A, Â` on `m + 2`
nodes (`IsOffsetAdjacency A`, `IsOffsetAdjacency Â`, `0 < nonzeroCount A`, `0 < nonzeroCount Â`),
unit-norm features `X`, and positive thresholds `ε_s, ε_t, ε_f > 0` satisfying
`‖A_s - Â_s‖ < ε_s`, `‖A_t - Â_t‖ < ε_t`, `‖X - X‖ < ε_f`, yet
`B_s ε_s + B_t ε_s + B_f ε_f < ‖r₀ - r̂₀‖`. -/
theorem not_prop_stability_typo_eps_s :
    ∃ (W_s0 W_t0 W_s1 W_t1 a_s a_t : Matrix (Fin 1) (Fin 1) ℝ) (b : Fin 1 → ℝ)
      (a_s1 a_s2 a_t1 a_t2 : ℝ),
      let τ : ℝ := 1 / 2
      ‖W_s0‖ ≤ 1 ∧ ‖W_s1‖ ≤ 1 ∧ ‖W_t0‖ ≤ 1 ∧ ‖W_t1‖ ≤ 1 ∧ ‖a_s‖ ≤ 1 ∧ ‖a_t‖ ≤ 1 ∧
      ∀ B_s B_t B_f : ℝ,
        ∃ (m : ℕ) (A A_hat : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)
          (X : Matrix (Fin (m + 2)) (Fin 1) ℝ) (ε_s ε_t ε_f : ℝ),
          1 ≤ m ∧ IsOffsetAdjacency A ∧ IsOffsetAdjacency A_hat ∧
          0 < nonzeroCount A ∧ 0 < nonzeroCount A_hat ∧
          ‖X‖ ≤ 1 ∧ ‖X * W_t0‖ ≤ 1 ∧ 0 < ε_s ∧ 0 < ε_t ∧ 0 < ε_f ∧
          ‖dimpaRowNorm τ A - dimpaRowNorm τ A_hat‖ < ε_s ∧
          ‖dimpaTargetNorm τ A - dimpaTargetNorm τ A_hat‖ < ε_t ∧
          ‖X - X‖ < ε_f ∧
          B_s * ε_s + B_t * ε_s + B_f * ε_f <
            ‖initialAnglesDimpa
                (dimpaEmbed2Hop a_s1 a_s2 (dimpaRowNorm τ A) X W_s0 W_s1)
                (dimpaEmbed2Hop a_t1 a_t2 (dimpaTargetNorm τ A) X W_t0 W_t1) a_s a_t b -
              initialAnglesDimpa
                (dimpaEmbed2Hop a_s1 a_s2 (dimpaRowNorm τ A_hat) X W_s0 W_s1)
                (dimpaEmbed2Hop a_t1 a_t2 (dimpaTargetNorm τ A_hat) X W_t0 W_t1) a_s a_t b‖ := by
  have hone1 : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ ≤ 1 :=
    frobenius_le_of_sum_sq_le zero_le_one (by simp)
  refine ⟨0, 1, 0, 1, 0, 1, ![0], 0, 0, 1, 0,
    by simp, by simp, hone1, hone1, by simp, hone1, ?_⟩
  intro B_s B_t B_f
  let c : ℝ := 2 * Real.pi * (Real.sigmoid (1 / 2) - 1 / 2)
  have hsig_gt : (1 / 2 : ℝ) < Real.sigmoid (1 / 2) := by
    have h0 : (1 / 2 : ℝ) = Real.sigmoid 0 := by rw [Real.sigmoid_zero]; norm_num
    rw [h0]
    exact Real.sigmoid_strictMono (by norm_num)
  have hc_pos : 0 < c := mul_pos Real.two_pi_pos (sub_pos.mpr hsig_gt)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (|B_s| + |B_t| + 1) / c)
  let m : ℕ := max N 1
  have hm1 : 1 ≤ m := le_max_right N 1
  have hmN : N ≤ m := le_max_left N 1
  let A := starTargetPerturbAdj m
  let A_hat := starBaseAdj m
  let X : Matrix (Fin (m + 2)) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let ε_s : ℝ := 1 / ((m : ℝ) + 1)
  let ε_f : ℝ := c / (2 * (|B_f| + 1))
  have hX_norm : ‖X‖ ≤ 1 := by
    refine frobenius_le_of_sum_sq_le zero_le_one ?_
    rw [Fin.sum_univ_succ]
    simp [X]
  have hnz_A : 0 < nonzeroCount A :=
    nonzeroCount_pos_iff.mpr ⟨0, 1, by dsimp only [A]; rw [starTargetPerturbAdj_01]; norm_num⟩
  have hnz_Ahat : 0 < nonzeroCount A_hat := by
    refine nonzeroCount_pos_iff.mpr ⟨0, ⟨2, by omega⟩, ?_⟩
    change starBaseAdj m 0 ⟨2, by omega⟩ ≠ 0
    rw [starBaseAdj_02]
    exact one_ne_zero
  have heps_s_pos : 0 < ε_s := by positivity
  have heps_f_pos : 0 < ε_f := by positivity
  have hr0_10 :
      initialAnglesDimpa
          (dimpaEmbed2Hop 0 0 (dimpaRowNorm (1 / 2) A) X (0 : Matrix (Fin 1) (Fin 1) ℝ) 0)
          (dimpaEmbed2Hop 1 0 (dimpaTargetNorm (1 / 2) A) X (1 : Matrix (Fin 1) (Fin 1) ℝ) 1)
          0 1 ![0] 1 0 =
        2 * Real.pi * Real.sigmoid (1 / 2) := by
    rw [initialAnglesDimpa_apply]
    have hZ_t :
        dimpaEmbed2Hop 1 0 (dimpaTargetNorm (1 / 2) A) X
          (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 0 = 1 / 2 := by
      rw [dimpaEmbed2Hop_def]
      have hrelu : reluMatrix X = X := by
        ext i j; simp only [reluMatrix_apply, X, Matrix.of_apply]; split_ifs <;> norm_num
      rw [Matrix.mul_one, Matrix.mul_one, hrelu, zero_smul, add_zero, one_smul, Matrix.mul_apply,
        sum_fin_add_two]
      have hne10 : (1 : Fin (m + 2)) ≠ 0 := fin1_ne_fin0 m
      have hsum_k : ∀ k : Fin m,
          (1 + dimpaTargetNorm (1 / 2) A) 1 k.succ.succ * X k.succ.succ 0 = 0 := fun k ↦ by
        have hk0 : k.succ.succ ≠ (0 : Fin (m + 2)) := Fin.ne_of_val_ne (by simp)
        simp [X, hk0]
      rw [Finset.sum_congr rfl fun k _ ↦ hsum_k k, Finset.sum_const_zero, add_zero]
      have hX0 : X 0 0 = 1 := by simp [X]
      have hX1 : X 1 0 = 0 := by simp [X]
      have hA10 : dimpaTargetNorm (1 / 2) A 1 0 = 1 / 2 := by
        rw [dimpaTargetNorm_def, dimpaRowNorm_apply]
        have hsum1 :
            ∑ u : Fin (m + 2), ((starTargetPerturbAdj m)ᵀ +
              (1 / 2 : ℝ) • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)) 1 u = 1 := by
          rw [sum_fin_add_two]
          have hu0 : ((starTargetPerturbAdj m)ᵀ +
              (1 / 2 : ℝ) • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)) 1 0 = 1 / 2 := by
            simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply,
              Matrix.one_apply_ne (fin1_ne_fin0 m), starTargetPerturbAdj_01, smul_eq_mul,
              mul_zero, add_zero]
          have hu1 : ((starTargetPerturbAdj m)ᵀ +
              (1 / 2 : ℝ) • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)) 1 1 = 1 / 2 := by
            simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply,
              Matrix.one_apply_eq, starTargetPerturbAdj_row_ne_zero (fin1_ne_fin0 m), smul_eq_mul,
              mul_one, zero_add]
          have huk : ∀ k : Fin m, ((starTargetPerturbAdj m)ᵀ +
              (1 / 2 : ℝ) • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)) 1 k.succ.succ = 0 := by
            intro k
            have hne0 : (k.succ.succ : Fin (m + 2)) ≠ 0 := Fin.ne_of_val_ne (by simp)
            have hne1 : (1 : Fin (m + 2)) ≠ k.succ.succ := Fin.ne_of_val_ne (by simp)
            simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply,
              Matrix.one_apply_ne hne1, starTargetPerturbAdj_row_ne_zero hne0, smul_eq_mul,
              mul_zero, add_zero]
          rw [hu0, hu1, Finset.sum_congr rfl fun k _ ↦ huk k, Finset.sum_const_zero, add_zero]
          norm_num
        change (((starTargetPerturbAdj m)ᵀ +
            (1 / 2 : ℝ) • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)) 1 0) /
          ∑ u : Fin (m + 2), ((starTargetPerturbAdj m)ᵀ +
            (1 / 2 : ℝ) • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)) 1 u = 1 / 2
        rw [hsum1, div_one]
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply,
          Matrix.one_apply_ne (fin1_ne_fin0 m), starTargetPerturbAdj_01, smul_eq_mul, mul_zero,
          add_zero]
      rw [hX0, hX1, mul_zero, add_zero, mul_one, Matrix.add_apply, Matrix.one_apply_ne hne10,
        zero_add, hA10]
    simp only [Matrix.mul_zero, Matrix.mul_one, zero_add, Matrix.zero_apply,
      Matrix.cons_val_zero, add_zero, hZ_t]
  have hrhat0_10 :
      initialAnglesDimpa
          (dimpaEmbed2Hop 0 0 (dimpaRowNorm (1 / 2) A_hat) X (0 : Matrix (Fin 1) (Fin 1) ℝ) 0)
          (dimpaEmbed2Hop 1 0 (dimpaTargetNorm (1 / 2) A_hat) X
            (1 : Matrix (Fin 1) (Fin 1) ℝ) 1)
          0 1 ![0] 1 0 =
        2 * Real.pi * (1 / 2) := by
    rw [initialAnglesDimpa_apply]
    have hZ_t :
        dimpaEmbed2Hop 1 0 (dimpaTargetNorm (1 / 2) A_hat) X
          (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 0 = 0 := by
      rw [dimpaEmbed2Hop_def]
      have hrelu : reluMatrix X = X := by
        ext i j; simp only [reluMatrix_apply, X, Matrix.of_apply]; split_ifs <;> norm_num
      rw [Matrix.mul_one, Matrix.mul_one, hrelu, zero_smul, add_zero, one_smul, Matrix.mul_apply,
        sum_fin_add_two]
      have hne10 : (1 : Fin (m + 2)) ≠ 0 := fin1_ne_fin0 m
      have hsum_k : ∀ k : Fin m,
          (1 + dimpaTargetNorm (1 / 2) A_hat) 1 k.succ.succ * X k.succ.succ 0 = 0 := fun k ↦ by
        have hk0 : k.succ.succ ≠ (0 : Fin (m + 2)) := Fin.ne_of_val_ne (by simp)
        simp [X, hk0]
      rw [Finset.sum_congr rfl fun k _ ↦ hsum_k k, Finset.sum_const_zero, add_zero]
      have hX0 : X 0 0 = 1 := by simp [X]
      have hX1 : X 1 0 = 0 := by simp [X]
      have hB10 : dimpaTargetNorm (1 / 2) A_hat 1 0 = 0 := by
        rw [dimpaTargetNorm_def, dimpaRowNorm_apply]
        have hnum : ((starBaseAdj m)ᵀ +
            (1 / 2 : ℝ) • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)) 1 0 = 0 := by
          simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply,
            Matrix.one_apply_ne (fin1_ne_fin0 m), starBaseAdj_01, smul_eq_mul, mul_zero, add_zero]
        change (((starBaseAdj m)ᵀ +
            (1 / 2 : ℝ) • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)) 1 0) / _ = 0
        rw [hnum, zero_div]
      rw [hX0, hX1, mul_zero, add_zero, mul_one, Matrix.add_apply, Matrix.one_apply_ne hne10,
        zero_add, hB10]
    simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.zero_apply, Matrix.cons_val_zero, add_zero,
      hZ_t, Real.sigmoid_zero]
    norm_num
  have hc_le : c ≤
      ‖initialAnglesDimpa
          (dimpaEmbed2Hop 0 0 (dimpaRowNorm (1 / 2) A) X (0 : Matrix (Fin 1) (Fin 1) ℝ) 0)
          (dimpaEmbed2Hop 1 0 (dimpaTargetNorm (1 / 2) A) X (1 : Matrix (Fin 1) (Fin 1) ℝ) 1)
          0 1 ![0] -
        initialAnglesDimpa
          (dimpaEmbed2Hop 0 0 (dimpaRowNorm (1 / 2) A_hat) X (0 : Matrix (Fin 1) (Fin 1) ℝ) 0)
          (dimpaEmbed2Hop 1 0 (dimpaTargetNorm (1 / 2) A_hat) X
            (1 : Matrix (Fin 1) (Fin 1) ℝ) 1)
          0 1 ![0]‖ := by
    have hnorm10 := Matrix.norm_apply_le_frobenius_norm
      (initialAnglesDimpa
          (dimpaEmbed2Hop 0 0 (dimpaRowNorm (1 / 2) A) X (0 : Matrix (Fin 1) (Fin 1) ℝ) 0)
          (dimpaEmbed2Hop 1 0 (dimpaTargetNorm (1 / 2) A) X (1 : Matrix (Fin 1) (Fin 1) ℝ) 1)
          0 1 ![0] -
        initialAnglesDimpa
          (dimpaEmbed2Hop 0 0 (dimpaRowNorm (1 / 2) A_hat) X (0 : Matrix (Fin 1) (Fin 1) ℝ) 0)
          (dimpaEmbed2Hop 1 0 (dimpaTargetNorm (1 / 2) A_hat) X
            (1 : Matrix (Fin 1) (Fin 1) ℝ) 1)
          0 1 ![0]) 1 0
    rw [Matrix.sub_apply, hr0_10, hrhat0_10, Real.norm_eq_abs, ← mul_sub,
      abs_of_pos hc_pos] at hnorm10
    exact hnorm10
  have hm_lt : 2 * (|B_s| + |B_t| + 1) / c < (m : ℝ) + 1 := by
    have hNm : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hmN
    linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hst_bound : B_s * ε_s + B_t * ε_s < c / 2 := by
    have h1 : B_s * ε_s + B_t * ε_s ≤ (|B_s| + |B_t|) * ε_s := by
      have hsum : B_s + B_t ≤ |B_s| + |B_t| := add_le_add (le_abs_self B_s) (le_abs_self B_t)
      calc
        B_s * ε_s + B_t * ε_s = (B_s + B_t) * ε_s := by ring
        _ ≤ (|B_s| + |B_t|) * ε_s := mul_le_mul_of_nonneg_right hsum heps_s_pos.le
    have h2 : (|B_s| + |B_t| + 1) * ε_s < c / 2 := by
      have hmul := (div_lt_iff₀ hc_pos).mp hm_lt
      calc
        (|B_s| + |B_t| + 1) * ε_s = (|B_s| + |B_t| + 1) / ((m : ℝ) + 1) := by
            dsimp only [ε_s]; ring
        _ < c / 2 := by
            rw [div_lt_div_iff₀ hm1_pos (by norm_num)]
            linarith
    linarith
  have hf_bound : B_f * ε_f < c / 2 := by
    have h1 : B_f * ε_f ≤ |B_f| * ε_f := mul_le_mul_of_nonneg_right (le_abs_self B_f) heps_f_pos.le
    have hden : (0 : ℝ) < |B_f| + 1 := by positivity
    have h2 : |B_f| * ε_f < c / 2 := by
      calc
        |B_f| * ε_f = (|B_f| / (|B_f| + 1)) * (c / 2) := by
            dsimp only [ε_f]; field_simp [hden.ne']
        _ < 1 * (c / 2) := by
            refine mul_lt_mul_of_pos_right ((div_lt_one hden).mpr (by linarith)) (by positivity)
        _ = c / 2 := one_mul _
    linarith
  refine ⟨m, A, A_hat, X, ε_s, 1, ε_f, hm1,
    isOffsetAdjacency_starTargetPerturbAdj m, isOffsetAdjacency_starBaseAdj m,
    hnz_A, hnz_Ahat, hX_norm, by simpa [Matrix.mul_one] using hX_norm,
    heps_s_pos, zero_lt_one, heps_f_pos,
    frobenius_starTargetPerturb_rowDiff_lt hm1, frobenius_starTargetPerturb_colDiff_lt m,
    by simp [heps_f_pos], ?_⟩
  linarith

/-- Explicit-constant counterexample on `n = 3` nodes (`τ = 1/2`) to the literal `B_t ε_s` typo
using `gnnSyncSourceConst`, `gnnSyncTargetConst`, and `gnnSyncFeatConst` on valid offset graphs
with `IsOffsetAdjacency` and `0 < nonzeroCount`. -/
theorem not_prop_stability_typo_eps_s_explicit :
    ∃ (A A_hat : Matrix (Fin 3) (Fin 3) ℝ) (X : Matrix (Fin 3) (Fin 1) ℝ)
      (a_s1 a_s2 a_t1 a_t2 : ℝ) (W_s0 W_t0 W_s1 W_t1 a_s a_t : Matrix (Fin 1) (Fin 1) ℝ)
      (b : Fin 1 → ℝ) (ε_s ε_t ε_f : ℝ),
      let τ : ℝ := 1 / 2
      let A_s := dimpaRowNorm τ A
      let A_hat_s := dimpaRowNorm τ A_hat
      let A_t := dimpaTargetNorm τ A
      let A_hat_t := dimpaTargetNorm τ A_hat
      let B_s := gnnSyncSourceConst a_s a_s1 a_s2 A_s A_hat_s X W_s0 W_s1
      let B_t := gnnSyncTargetConst a_t a_t1 a_t2 A_t A_hat_t X W_t0 W_t1
      let B_f := gnnSyncFeatConst a_s a_t a_s1 a_s2 a_t1 a_t2 A_hat_s A_hat_t W_s0 W_t0 W_s1 W_t1
      IsOffsetAdjacency A ∧ IsOffsetAdjacency A_hat ∧
      0 < nonzeroCount A ∧ 0 < nonzeroCount A_hat ∧
      ‖A_s - A_hat_s‖ < ε_s ∧ ‖A_t - A_hat_t‖ < ε_t ∧ ‖X - X‖ < ε_f ∧
      B_s * ε_s + B_t * ε_s + B_f * ε_f <
        ‖initialAnglesDimpa
            (dimpaEmbed2Hop a_s1 a_s2 A_s X W_s0 W_s1)
            (dimpaEmbed2Hop a_t1 a_t2 A_t X W_t0 W_t1) a_s a_t b -
          initialAnglesDimpa
            (dimpaEmbed2Hop a_s1 a_s2 A_hat_s X W_s0 W_s1)
            (dimpaEmbed2Hop a_t1 a_t2 A_hat_t X W_t0 W_t1) a_s a_t b‖ := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 1 / 20, 6], ![0, 0, 0], ![0, 0, 0]]
  let A_hat : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 0, 6], ![0, 0, 0], ![0, 0, 0]]
  let X : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![1], ![0], ![0]]
  have h6_lt : (6 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
  have h20_lt : (1 / 20 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hA_off : IsOffsetAdjacency A := by
    rw [isOffsetAdjacency_iff, isOneSidedAdjacency_iff]
    refine ⟨⟨fun i ↦ by fin_cases i <;> simp [A],
      fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [A]⟩, fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> dsimp only [A, Matrix.of_apply]
    all_goals first
      | exact ⟨le_rfl, Real.two_pi_pos⟩
      | exact ⟨by norm_num, h20_lt⟩
      | exact ⟨by norm_num, h6_lt⟩
  have hAhat_off : IsOffsetAdjacency A_hat := by
    have hAhat_eq : A_hat =
        Matrix.of fun i j : Fin 3 ↦ if i = 0 ∧ j = 2 then (6 : ℝ) else 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A_hat]
    rw [hAhat_eq]
    exact isOffsetAdjacency_of_single_edge (by decide) (by norm_num) h6_lt
  have hnz_A : 0 < nonzeroCount A := nonzeroCount_pos_iff.mpr ⟨0, 1, by norm_num [A]⟩
  have hnz_Ahat : 0 < nonzeroCount A_hat := nonzeroCount_pos_iff.mpr ⟨0, 2, by norm_num [A_hat]⟩
  have hAs_lt : ‖dimpaRowNorm (1 / 2) A - dimpaRowNorm (1 / 2) A_hat‖ < 1 / 95 :=
    frobenius_lt_of_sum_sq_lt (by norm_num)
      (by simp [A, A_hat, Fin.sum_univ_three, Matrix.one_apply]; norm_num)
  have hAt_lt : ‖dimpaTargetNorm (1 / 2) A - dimpaTargetNorm (1 / 2) A_hat‖ < 1 :=
    frobenius_lt_of_sum_sq_lt zero_le_one (by
      simp [dimpaTargetNorm_def, A, A_hat, Fin.sum_univ_three, Matrix.one_apply, Function.swap]
      norm_num)
  refine ⟨A, A_hat, X, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, ![0], 1 / 95, 1, 1 / 10000,
    hA_off, hAhat_off, hnz_A, hnz_Ahat, hAs_lt, hAt_lt, by norm_num, ?_⟩
  have hBs : gnnSyncSourceConst (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0
      (dimpaRowNorm (1 / 2) A) (dimpaRowNorm (1 / 2) A_hat) X 0 0 = 0 := by
    simp [gnnSyncSourceConst_def]
  have hBt : gnnSyncTargetConst (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 0
      (dimpaTargetNorm (1 / 2) A) (dimpaTargetNorm (1 / 2) A_hat) X 1 1 =
      2 * Real.pi * Real.sqrt 3 := by
    have hnorm1 : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := by
      rw [Matrix.frobenius_norm_def]; simp
    have hI3 : ‖(1 : Matrix (Fin 3) (Fin 3) ℝ)‖ = Real.sqrt 3 := by
      rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
      simp [Matrix.one_apply]
    have hreluX : ‖reluMatrix X‖ = 1 := by
      rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
      simp [X, Fin.sum_univ_three]
    rw [gnnSyncTargetConst_def, dimpaGraphConst_def, hnorm1, mul_one]
    simp [hI3, hreluX]
  have hBf : gnnSyncFeatConst (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 0 0 1 0
      (dimpaRowNorm (1 / 2) A_hat) (dimpaTargetNorm (1 / 2) A_hat)
      (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 0 1 ≤
      2 * Real.pi * 4 := by
    have hnorm1 : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := by
      rw [Matrix.frobenius_norm_def]; simp
    have hPhat : ‖(1 : Matrix (Fin 3) (Fin 3) ℝ) +
        (1 : ℝ) • dimpaTargetNorm (1 / 2) A_hat +
        (0 : ℝ) • dimpaTargetNorm (1 / 2) A_hat ^ 2‖ ≤ 4 :=
      frobenius_le_of_sum_sq_le (by norm_num) (by
        simp [dimpaTargetNorm_def, A_hat, Fin.sum_univ_three, Matrix.one_apply, Function.swap]
        norm_num)
    rw [gnnSyncFeatConst_def, dimpaFeatConst_def, dimpaFeatConst_def, hnorm1]
    simp only [norm_zero, zero_mul, zero_add, one_mul, mul_one]
    exact mul_le_mul_of_nonneg_left hPhat Real.two_pi_pos.le
  have hsqrt3 : Real.sqrt 3 < 7 / 4 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hr0_10 :
      initialAnglesDimpa
          (dimpaEmbed2Hop 0 0 (dimpaRowNorm (1 / 2) A) X (0 : Matrix (Fin 1) (Fin 1) ℝ) 0)
          (dimpaEmbed2Hop 1 0 (dimpaTargetNorm (1 / 2) A) X
            (1 : Matrix (Fin 1) (Fin 1) ℝ) 1)
          0 1 ![0] 1 0 =
        2 * Real.pi * Real.sigmoid (1 / 11) := by
    rw [initialAnglesDimpa_apply]
    congr 2
    simp [dimpaEmbed2Hop_def, dimpaTargetNorm_def, A, X, Matrix.mul_apply,
      Fin.sum_univ_three, Matrix.one_apply, Function.swap]
    norm_num
  have hrhat0_10 :
      initialAnglesDimpa
          (dimpaEmbed2Hop 0 0 (dimpaRowNorm (1 / 2) A_hat) X (0 : Matrix (Fin 1) (Fin 1) ℝ) 0)
          (dimpaEmbed2Hop 1 0 (dimpaTargetNorm (1 / 2) A_hat) X
            (1 : Matrix (Fin 1) (Fin 1) ℝ) 1)
          0 1 ![0] 1 0 =
        2 * Real.pi * (1 / 2) := by
    have hsig0 : Real.sigmoid 0 = 1 / 2 := by rw [Real.sigmoid_zero]; norm_num
    rw [initialAnglesDimpa_apply, ← hsig0]
    congr 2
    simp [dimpaEmbed2Hop_def, dimpaTargetNorm_def, A_hat, X, Matrix.mul_apply,
      Fin.sum_univ_three, Matrix.one_apply, Function.swap]
  have hsig_lb : (1 / 2 : ℝ) + 1 / 46 ≤ Real.sigmoid (1 / 11) := by
    rw [Real.sigmoid_def]
    have hexp_pos : (12 / 11 : ℝ) ≤ Real.exp (1 / 11) := by
      linarith [Real.add_one_le_exp (1 / 11 : ℝ)]
    have hexp_neg : Real.exp (-(1 / 11 : ℝ)) ≤ 11 / 12 := by
      rw [Real.exp_neg]
      calc (Real.exp (1 / 11))⁻¹ ≤ (12 / 11 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hexp_pos
        _ = 11 / 12 := by norm_num
    have hpos : 0 < 1 + Real.exp (-(1 / 11 : ℝ)) := by positivity
    rw [le_inv_comm₀ (by norm_num) hpos]
    linarith
  have h10_le := Matrix.norm_apply_le_frobenius_norm
    (initialAnglesDimpa
        (dimpaEmbed2Hop 0 0 (dimpaRowNorm (1 / 2) A) X (0 : Matrix (Fin 1) (Fin 1) ℝ) 0)
        (dimpaEmbed2Hop 1 0 (dimpaTargetNorm (1 / 2) A) X
          (1 : Matrix (Fin 1) (Fin 1) ℝ) 1) 0 1 ![0] -
      initialAnglesDimpa
        (dimpaEmbed2Hop 0 0 (dimpaRowNorm (1 / 2) A_hat) X (0 : Matrix (Fin 1) (Fin 1) ℝ) 0)
        (dimpaEmbed2Hop 1 0 (dimpaTargetNorm (1 / 2) A_hat) X
          (1 : Matrix (Fin 1) (Fin 1) ℝ) 1) 0 1 ![0]) 1 0
  rw [Matrix.sub_apply, hr0_10, hrhat0_10, Real.norm_eq_abs, ← mul_sub] at h10_le
  have hsub_pos : 0 < 2 * Real.pi * (Real.sigmoid (1 / 11) - 1 / 2) :=
    mul_pos Real.two_pi_pos (by linarith)
  rw [abs_of_pos hsub_pos] at h10_le
  have hbound_lt :
      gnnSyncSourceConst (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 (dimpaRowNorm (1 / 2) A)
          (dimpaRowNorm (1 / 2) A_hat) X 0 0 * (1 / 95 : ℝ) +
        gnnSyncTargetConst (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 0 (dimpaTargetNorm (1 / 2) A)
          (dimpaTargetNorm (1 / 2) A_hat) X 1 1 * (1 / 95 : ℝ) +
        gnnSyncFeatConst (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 0 0 1 0 (dimpaRowNorm (1 / 2) A_hat)
          (dimpaTargetNorm (1 / 2) A_hat) (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 0 1 *
          (1 / 10000 : ℝ) <
        2 * Real.pi * (1 / 46) := by
    rw [hBs, hBt, zero_mul, zero_add]
    have h1 : 2 * Real.pi * Real.sqrt 3 * (1 / 95 : ℝ) < 2 * Real.pi * (7 / 4) * (1 / 95) := by
      have hpos : (0 : ℝ) < 2 * Real.pi * (1 / 95) := by positivity
      linarith [mul_lt_mul_of_pos_right hsqrt3 hpos]
    have h2 : gnnSyncFeatConst (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 0 0 1 0
        (dimpaRowNorm (1 / 2) A_hat) (dimpaTargetNorm (1 / 2) A_hat)
        (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 0 1 * (1 / 10000 : ℝ) ≤
        2 * Real.pi * 4 * (1 / 10000) := by nlinarith
    have hpi : 2 * Real.pi * (7 / 4) * (1 / 95 : ℝ) + 2 * Real.pi * 4 * (1 / 10000) <
        2 * Real.pi * (1 / 46) := by
      have : (7 / 4 : ℝ) * (1 / 95) + 4 * (1 / 10000) < 1 / 46 := by norm_num
      nlinarith [Real.two_pi_pos]
    linarith
  have hpi_le : 2 * Real.pi * (1 / 46 : ℝ) ≤
      2 * Real.pi * (Real.sigmoid (1 / 11) - 1 / 2) := by
    have : (1 / 46 : ℝ) ≤ Real.sigmoid (1 / 11) - 1 / 2 := by linarith
    nlinarith [Real.two_pi_pos]
  linarith

/-- Counterexample to the commuting quadratic factorization constant `B_{s0}` when `A_s` and `Â_s`
do not commute: exhibits offset adjacency matrices `A, Â` on `n = 2` with `τ = 1/2` and `X = X̂`
where `‖(a_{s1} • 1 + a_{s2} • (A_s + Â_s)) ReLU(X W_{s0}) W_{s1}‖ = 0` while `0 < ‖Z_s - Ẑ_s‖`. -/
theorem not_dimpa_bound_noncomm_paper_B_s0 :
    ∃ (A A_hat : Matrix (Fin 2) (Fin 2) ℝ) (X : Matrix (Fin 2) (Fin 2) ℝ)
      (a_s1 a_s2 : ℝ) (W_s0 W_s1 : Matrix (Fin 2) (Fin 2) ℝ),
      let τ : ℝ := 1 / 2
      let A_s := dimpaRowNorm τ A
      let A_hat_s := dimpaRowNorm τ A_hat
      IsOffsetAdjacency A ∧ IsOffsetAdjacency A_hat ∧
      ‖(a_s1 • (1 : Matrix (Fin 2) (Fin 2) ℝ) + a_s2 • (A_s + A_hat_s)) *
          reluMatrix (X * W_s0) * W_s1‖ = 0 ∧
      0 < ‖dimpaEmbed2Hop a_s1 a_s2 A_s X W_s0 W_s1 -
            dimpaEmbed2Hop a_s1 a_s2 A_hat_s X W_s0 W_s1‖ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then (1 / 2 : ℝ) else 0
  let A_hat : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then (1 / 2 : ℝ) else 0
  let W_s1 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![-1, 0]]
  have hhalf_lt : (1 / 2 : ℝ) < 2 * Real.pi := by linarith [Real.two_le_pi]
  refine ⟨A, A_hat, 1, -1, 1, 1, W_s1,
    isOffsetAdjacency_of_single_edge (by decide) (by norm_num) hhalf_lt,
    isOffsetAdjacency_of_single_edge (by decide) (by norm_num) hhalf_lt, ?_, ?_⟩
  · refine norm_eq_zero.mpr ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, A_hat, W_s1, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  · refine norm_pos_iff.mpr fun hzero ↦ ?_
    have h00 := congr_fun (congr_fun hzero 0) 0
    revert h00
    simp [dimpaEmbed2Hop_def, sq, A, A_hat, W_s1, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.one_apply]

/-- Counterexample showing that bounding `‖a_s‖_F` (and analogously `‖a_t‖_F` and `‖X W_{t0}‖_F`)
cannot be omitted from the unit-norm specialization: exhibits commuting nonzero offset-graph
operators (`0 < nonzeroCount A`, `0 < nonzeroCount Â`) satisfying all nine MLP and polynomial
Frobenius norm bounds `≤ 1`, yet violating `‖r₀ - r̂₀‖ < 2π (ε_s + ε_t + 2 ε_f)`. -/
theorem not_prop_stability_omitted_readout_norm :
    ∃ (A A_hat : Matrix (Fin 2) (Fin 2) ℝ) (X X_hat : Matrix (Fin 2) (Fin 1) ℝ)
      (a_s1 a_s2 a_t1 a_t2 : ℝ) (W_s0 W_t0 W_s1 W_t1 a_s a_t : Matrix (Fin 1) (Fin 1) ℝ)
      (b : Fin 1 → ℝ) (ε_s ε_t ε_f : ℝ),
      let τ : ℝ := 1 / 2
      let A_s := dimpaRowNorm τ A
      let A_hat_s := dimpaRowNorm τ A_hat
      let A_t := dimpaTargetNorm τ A
      let A_hat_t := dimpaTargetNorm τ A_hat
      IsOffsetAdjacency A ∧ IsOffsetAdjacency A_hat ∧
      0 < nonzeroCount A ∧ 0 < nonzeroCount A_hat ∧
      A_s * A_hat_s = A_hat_s * A_s ∧ A_t * A_hat_t = A_hat_t * A_t ∧
      ‖W_s0‖ ≤ 1 ∧ ‖W_s1‖ ≤ 1 ∧ ‖W_t0‖ ≤ 1 ∧ ‖W_t1‖ ≤ 1 ∧
      ‖a_s1 • (1 : Matrix (Fin 2) (Fin 2) ℝ) + a_s2 • (A_s + A_hat_s)‖ ≤ 1 ∧
      ‖a_t1 • (1 : Matrix (Fin 2) (Fin 2) ℝ) + a_t2 • (A_t + A_hat_t)‖ ≤ 1 ∧
      ‖X * W_s0‖ ≤ 1 ∧
      ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) + a_s1 • A_hat_s + a_s2 • A_hat_s ^ 2‖ ≤ 1 ∧
      ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) + a_t1 • A_hat_t + a_t2 • A_hat_t ^ 2‖ ≤ 1 ∧
      ‖A_s - A_hat_s‖ < ε_s ∧ ‖A_t - A_hat_t‖ < ε_t ∧ ‖X - X_hat‖ < ε_f ∧
      2 * Real.pi * (ε_s + ε_t + 2 * ε_f) <
        ‖initialAnglesDimpa
            (dimpaEmbed2Hop a_s1 a_s2 A_s X W_s0 W_s1)
            (dimpaEmbed2Hop a_t1 a_t2 A_t X W_t0 W_t1) a_s a_t b -
          initialAnglesDimpa
            (dimpaEmbed2Hop a_s1 a_s2 A_hat_s X_hat W_s0 W_s1)
            (dimpaEmbed2Hop a_t1 a_t2 A_hat_t X_hat W_t0 W_t1) a_s a_t b‖ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then (1 / 10 : ℝ) else 0
  let X : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1 / 10], ![0]]
  let a_s : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![100]]
  have h10_lt : (1 / 10 : ℝ) < 2 * Real.pi := by linarith [Real.two_le_pi]
  have hA_off : IsOffsetAdjacency A :=
    isOffsetAdjacency_of_single_edge (by decide) (by norm_num) h10_lt
  have hnz_A : 0 < nonzeroCount A := nonzeroCount_pos_iff.mpr ⟨0, 1, by norm_num [A]⟩
  have hnhalf_I : ‖(-1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ 1 :=
    frobenius_le_of_sum_sq_le zero_le_one (by simp [Matrix.one_apply]; norm_num)
  have hone1 : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ ≤ 1 :=
    frobenius_le_of_sum_sq_le zero_le_one (by simp)
  refine ⟨A, A, X, 0, -1 / 2, 0, -1 / 2, 0, 1, 0, 1, 0, a_s, 0, ![0],
    1 / 100, 1 / 100, 11 / 100, hA_off, hA_off, hnz_A, hnz_A, rfl, rfl,
    hone1, hone1, by simp, by simp,
    by simpa using hnhalf_I, by simpa using hnhalf_I,
    frobenius_le_of_sum_sq_le zero_le_one (by simp [X]; norm_num),
    ?_, ?_, by simp, by simp, ?_, ?_⟩
  · exact frobenius_le_of_sum_sq_le zero_le_one
      (by simp [A, Fin.sum_univ_two, Matrix.one_apply]; norm_num)
  · exact frobenius_le_of_sum_sq_le zero_le_one (by
      simp [dimpaTargetNorm_def, A, Fin.sum_univ_two, Matrix.one_apply, Function.swap]
      norm_num)
  · exact frobenius_lt_of_sum_sq_lt (by norm_num) (by simp [X]; norm_num)
  · let r₀ := initialAnglesDimpa
      (dimpaEmbed2Hop (-1 / 2) 0 (dimpaRowNorm (1 / 2) A) X 1 1)
      (dimpaEmbed2Hop (-1 / 2) 0 (dimpaTargetNorm (1 / 2) A) X 0 0) a_s 0 ![0]
    let r_hat₀ := initialAnglesDimpa
      (dimpaEmbed2Hop (-1 / 2) 0 (dimpaRowNorm (1 / 2) A) (0 : Matrix (Fin 2) (Fin 1) ℝ) 1 1)
      (dimpaEmbed2Hop (-1 / 2) 0 (dimpaTargetNorm (1 / 2) A) (0 : Matrix (Fin 2) (Fin 1) ℝ) 0 0)
      a_s 0 ![0]
    have h00_le : |r₀ 0 0 - r_hat₀ 0 0| ≤ ‖r₀ - r_hat₀‖ := by
      simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_frobenius_norm (r₀ - r_hat₀) 0 0
    have hr0 : r₀ 0 0 = 2 * Real.pi * Real.sigmoid (35 / 6) := by
      dsimp only [r₀]
      rw [initialAnglesDimpa_apply]
      congr 2
      simp [dimpaEmbed2Hop_def, A, X, a_s, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
      norm_num
    have hrhat0 : r_hat₀ 0 0 = 2 * Real.pi * (1 / 2) := by
      dsimp only [r_hat₀]
      rw [initialAnglesDimpa_apply]
      simp [dimpaEmbed2Hop_def, Matrix.mul_apply]
    have hsig : (6 / 7 : ℝ) ≤ Real.sigmoid (35 / 6) := by
      rw [Real.sigmoid_def]
      have hexp : (41 / 6 : ℝ) ≤ Real.exp (35 / 6) := by
        linarith [Real.add_one_le_exp (35 / 6 : ℝ)]
      have hexp_neg : Real.exp (-(35 / 6 : ℝ)) ≤ 6 / 41 := by
        rw [Real.exp_neg]
        calc (Real.exp (35 / 6))⁻¹ ≤ (41 / 6 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hexp
          _ = 6 / 41 := by norm_num
      have hpos : 0 < 1 + Real.exp (-(35 / 6 : ℝ)) := by positivity
      rw [le_inv_comm₀ (by norm_num) hpos]
      linarith
    have hdiff : 2 * Real.pi * (6 / 25) < |r₀ 0 0 - r_hat₀ 0 0| := by
      rw [hr0, hrhat0, ← mul_sub]
      have hsub_pos : 0 < 2 * Real.pi * (Real.sigmoid (35 / 6) - 1 / 2) :=
        mul_pos Real.two_pi_pos (by linarith)
      rw [abs_of_pos hsub_pos]
      exact mul_lt_mul_of_pos_left (by linarith) Real.two_pi_pos
    have hsum_eps :
        (1 / 100 : ℝ) + 1 / 100 + 2 * (11 / 100) = 6 / 25 := by norm_num
    rw [hsum_eps]
    exact lt_of_lt_of_le hdiff h00_le

end Papers.arxiv_2310_05842

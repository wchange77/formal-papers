module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Służalec, Marcin Łoś, Askold Vilkha,
   Maciej Paszyński, "Python library supporting Discrete Variational Formulations and training
   solutions with Collocation-based Robust Variational Physics Informed Neural Networks
   (DVF-CRVPINN)", arXiv:2604.15398 (v1), https://arxiv.org/abs/2604.15398v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15398.DiscreteBoundaryCutoff
public import Papers.arxiv_2604_15398.DiscreteBoundaryLayerField
import Papers.arxiv_2604_15398.DiscreteBoundaryLayerHardyX
import Papers.arxiv_2604_15398.DiscreteBoundaryLayerHardyY

/-!
# Corner-Cutoff Boundary-Layer Curl Field and Horizontal Component Stability

This module defines the corner-truncated boundary-layer streamfunction `psiCutVal`, its exact
divergence-free curl velocity corrector `wCutVh` in $V_h$, its boundary and edge vanishing
properties (needed for non-interference across the four edges of $\Omega_h$), the bottom inner-line
trace approximation estimate `sum_row_one_sub_wCut_x_sq_le`, and the uniform $H^1$ bounds on its
horizontal velocity component `(wCutVh hN c).x` (`norm_diffXPos_wCut_x_sq_le` and
`interior_diffYPos_wCut_x_sq_le`).

## Main declarations

* `Papers.arxiv_2604_15398.psiCutVal`: truncated boundary-layer streamfunction
  `cutoffChi (N - 1) i j * psiBase c (i, j)`.
* `Papers.arxiv_2604_15398.wCutVh`: corner-cutoff discrete curl corrector in $V_h$ with
  `divH_wCutVh : divH N (wCutVh hN c) = 0`.
* `Papers.arxiv_2604_15398.wCutVh_x_eq_zero_of`, `Papers.arxiv_2604_15398.wCutVh_y_eq_zero_of`:
  support localization guaranteeing non-interference with adjacent edges.
* `Papers.arxiv_2604_15398.sum_row_one_sub_wCut_x_sq_le`: trace remainder along $j = 1$.
* `Papers.arxiv_2604_15398.norm_diffXPos_wCut_x_sq_le`,
  `Papers.arxiv_2604_15398.interior_diffYPos_wCut_x_sq_le`: mesh-uniform derivative bounds for
  the horizontal component of `wCutVh`.

## Source correspondence

Supports Section 3 (`lem:babuska-aziz`, `lem:div-bound`, `paper.tex`,
`arXiv:2604.15398v1`).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators RealInnerProductSpace
open NumericalAnalysis

namespace Papers.arxiv_2604_15398

/-! ### 1. Corner-Cutoff Streamfunction, Curl Corrector, and Algebraic Expansions -/

/-- Corner-truncated boundary-layer streamfunction $\psi_{\mathrm{cut}}(i, j) =
\chi(N - 1, i, j) \psi_{\mathrm{base}}(i, j)$. -/
def psiCutVal {N : ℕ} (c : Fin (N - 2) → ℝ) (pt : GridPoint N) : ℝ :=
  cutoffChi (N - 1) pt.1.1 pt.2.1 * psiBase c pt

lemma psiCutVal_apply {N : ℕ} (c : Fin (N - 2) → ℝ) (pt : GridPoint N) :
    psiCutVal c pt = cutoffChi (N - 1) pt.1.1 pt.2.1 * psiBase c pt := by
  dsimp only [psiCutVal]

lemma psiCutVal_eq_zero_of {N : ℕ} (hN : 4 ≤ N) (c : Fin (N - 2) → ℝ) (i j : Fin (N + 1))
    (h : i.1 ≤ 1 ∨ N - 2 ≤ i.1 ∨ j.1 = 0 ∨ N - 3 ≤ j.1) :
    psiCutVal c (i, j) = 0 := by
  dsimp only [psiCutVal]
  rcases h with hi1 | hi2 | hj0 | hj3
  · have hcases : i.1 = 0 ∨ i.1 = 1 := by omega
    rcases hcases with h0 | h1
    · have hi0 : i = 0 := Fin.ext h0
      rw [hi0, psiBase_col_zero, mul_zero]
    · by_cases hj0' : j.1 = 0
      · have hjz : j = 0 := Fin.ext hj0'
        rw [hjz, psiBase_row_zero, mul_zero]
      · rw [h1, cutoffChi_one_of_pos (by omega) (by omega : 1 ≤ j.1), zero_mul]
  · have hm_eq : N - 1 - 1 = N - 2 := by omega
    by_cases hi_eq : i.1 = N - 2
    · by_cases hj0' : j.1 = 0
      · have hjz : j = 0 := Fin.ext hj0'
        rw [hjz, psiBase_row_zero, mul_zero]
      · have hcp := cutoffChi_pred_of_pos (m := N - 1) (j := j.1) (by omega) (by omega)
        rw [hm_eq] at hcp
        rw [hi_eq, hcp, zero_mul]
    · by_cases hi_pred : i.1 = N - 1
      · have hip : i = ⟨N - 1, by omega⟩ := Fin.ext hi_pred
        rw [hip, psiBase_col_pred hN, mul_zero]
      · have hil : i = Fin.last N := Fin.ext (by simp only [Fin.val_last]; omega)
        rw [hil, psiBase_col_last, mul_zero]
  · have hjz : j = 0 := Fin.ext hj0
    rw [hjz, psiBase_row_zero, mul_zero]
  · rw [cutoffChi_eq_zero_of_ge_sub_three hN i.1 j.1 hj3, zero_mul]

private def wCutDhPair {N : ℕ} (c : Fin (N - 2) → ℝ) : Dh N × Dh N :=
  curlVel (⟨psiCutVal c⟩ : Dh N)

private lemma wCutDhPair_fst_eq_zero_of {N : ℕ} (hN : 4 ≤ N) (c : Fin (N - 2) → ℝ)
    (i j : Fin (N + 1)) (h : i.1 ≤ 1 ∨ N - 2 ≤ i.1 ∨ j.1 = 0 ∨ N - 2 ≤ j.1) :
    (wCutDhPair c).1 (i, j) = 0 := by
  dsimp only [wCutDhPair]
  rw [curlVel_fst, DiscreteL2Space.neg_apply, diffYNeg_apply]
  split_ifs with hj
  · dsimp only [DiscreteL2Space.mk_apply]
    rcases h with hi1 | hi2 | hj0 | hj2
    · rw [psiCutVal_eq_zero_of hN c i j (Or.inl hi1),
        psiCutVal_eq_zero_of hN c i _ (Or.inl hi1), sub_self, zero_div, neg_zero]
    · rw [psiCutVal_eq_zero_of hN c i j (Or.inr (Or.inl hi2)),
        psiCutVal_eq_zero_of hN c i _ (Or.inr (Or.inl hi2)), sub_self, zero_div, neg_zero]
    · dsimp only at hj; omega
    · rw [psiCutVal_eq_zero_of hN c i j (Or.inr (Or.inr (Or.inr (by omega)))),
        psiCutVal_eq_zero_of hN c i _ (Or.inr (Or.inr (Or.inr (by dsimp only; omega)))),
        sub_self, zero_div, neg_zero]
  · exact neg_zero

private lemma wCutDhPair_snd_eq_zero_of {N : ℕ} (hN : 4 ≤ N) (c : Fin (N - 2) → ℝ)
    (i j : Fin (N + 1)) (h : i.1 ≤ 1 ∨ N - 1 ≤ i.1 ∨ j.1 = 0 ∨ N - 3 ≤ j.1) :
    (wCutDhPair c).2 (i, j) = 0 := by
  dsimp only [wCutDhPair]
  rw [curlVel_snd, diffXNeg_apply]
  split_ifs with hi
  · dsimp only [DiscreteL2Space.mk_apply]
    rcases h with hi1 | hi2 | hj0 | hj3
    · rw [psiCutVal_eq_zero_of hN c i j (Or.inl hi1),
        psiCutVal_eq_zero_of hN c _ j (Or.inl (by dsimp only; omega)), sub_self, zero_div]
    · rw [psiCutVal_eq_zero_of hN c i j (Or.inr (Or.inl (by omega))),
        psiCutVal_eq_zero_of hN c _ j (Or.inr (Or.inl (by dsimp only; omega))),
        sub_self, zero_div]
    · rw [psiCutVal_eq_zero_of hN c i j (Or.inr (Or.inr (Or.inl hj0))),
        psiCutVal_eq_zero_of hN c _ j (Or.inr (Or.inr (Or.inl hj0))), sub_self, zero_div]
    · rw [psiCutVal_eq_zero_of hN c i j (Or.inr (Or.inr (Or.inr hj3))),
        psiCutVal_eq_zero_of hN c _ j (Or.inr (Or.inr (Or.inr hj3))), sub_self, zero_div]
  · rfl

private lemma wCutDhPair_fst_mem_D0h {N : ℕ} (hN : 4 ≤ N) (c : Fin (N - 2) → ℝ) :
    (wCutDhPair c).1 ∈ D0hSubmodule N := by
  intro ⟨i, j⟩ hp
  rw [isBoundaryPoint_iff] at hp
  apply wCutDhPair_fst_eq_zero_of hN c i j
  dsimp only at hp
  rcases hp with h | h | h | h
  · left; omega
  · right; left; omega
  · right; right; left; omega
  · right; right; right; omega

private lemma wCutDhPair_snd_mem_D0h {N : ℕ} (hN : 4 ≤ N) (c : Fin (N - 2) → ℝ) :
    (wCutDhPair c).2 ∈ D0hSubmodule N := by
  intro ⟨i, j⟩ hp
  rw [isBoundaryPoint_iff] at hp
  apply wCutDhPair_snd_eq_zero_of hN c i j
  dsimp only at hp
  rcases hp with h | h | h | h
  · left; omega
  · right; left; omega
  · right; right; left; omega
  · right; right; right; omega

/-- Corner-cutoff discrete curl boundary-layer corrector `wCutVh hN c` in $V_h$. -/
def wCutVh {N : ℕ} (hN : 4 ≤ N) (c : Fin (N - 2) → ℝ) : Vh N :=
  ⟨⟨(wCutDhPair c).1, wCutDhPair_fst_mem_D0h hN c⟩,
   ⟨(wCutDhPair c).2, wCutDhPair_snd_mem_D0h hN c⟩⟩

lemma wCutVh_x_apply {N : ℕ} (hN : 4 ≤ N) (c : Fin (N - 2) → ℝ) (pt : GridPoint N) :
    (wCutVh hN c).x.val pt = -(diffYNeg N (⟨psiCutVal c⟩ : Dh N) pt) := by
  dsimp only [wCutVh, wCutDhPair]
  rw [curlVel_fst]
  rfl

lemma wCutVh_y_apply {N : ℕ} (hN : 4 ≤ N) (c : Fin (N - 2) → ℝ) (pt : GridPoint N) :
    (wCutVh hN c).y.val pt = diffXNeg N (⟨psiCutVal c⟩ : Dh N) pt := by
  dsimp only [wCutVh, wCutDhPair]
  rw [curlVel_snd]

theorem divH_wCutVh {N : ℕ} (hN : 4 ≤ N) (c : Fin (N - 2) → ℝ) :
    divH N (wCutVh hN c) = 0 := by
  rw [divH_apply]
  exact divH_curlVel_eq_zero (⟨psiCutVal c⟩ : Dh N)

lemma wCutVh_x_eq_zero_of {N : ℕ} (hN : 4 ≤ N) (c : Fin (N - 2) → ℝ) (i j : Fin (N + 1))
    (h : i.1 ≤ 1 ∨ N - 2 ≤ i.1 ∨ j.1 = 0 ∨ N - 2 ≤ j.1) :
    (wCutVh hN c).x.val (i, j) = 0 :=
  wCutDhPair_fst_eq_zero_of hN c i j h

lemma wCutVh_y_eq_zero_of {N : ℕ} (hN : 4 ≤ N) (c : Fin (N - 2) → ℝ) (i j : Fin (N + 1))
    (h : i.1 ≤ 1 ∨ N - 1 ≤ i.1 ∨ j.1 = 0 ∨ N - 3 ≤ j.1) :
    (wCutVh hN c).y.val (i, j) = 0 :=
  wCutDhPair_snd_eq_zero_of hN c i j h

lemma wCutVh_x_eq_prev {N : ℕ} [NeZero N] (hN : 4 ≤ N) (c : Fin (N - 2) → ℝ)
    (i j : Fin (N + 1)) (hj : 0 < j.1) :
    (wCutVh hN c).x.val (i, j) =
      cutoffChi (N - 1) i.1 j.1 * (wBase c).1 (i, j) -
        (cutoffChi (N - 1) i.1 j.1 - cutoffChi (N - 1) i.1 (j.1 - 1)) *
          (psiBase c (i, ⟨j.1 - 1, by omega⟩) / gridStep N) := by
  have hh : gridStep N ≠ 0 := gridStep_ne_zero N
  rw [wCutVh_x_apply, diffYNeg_apply, dite_eq_left hj]
  dsimp only [DiscreteL2Space.mk_apply, psiCutVal]
  have hdiff := psiBase_diff_y_eq c i j hj
  have hpsi : psiBase c (i, j) =
      psiBase c (i, ⟨j.1 - 1, by omega⟩) - gridStep N * (wBase c).1 (i, j) := by
    linarith
  rw [hpsi]
  field_simp [hh]
  ring

lemma wCutVh_x_eq_curr {N : ℕ} [NeZero N] (hN : 4 ≤ N) (c : Fin (N - 2) → ℝ)
    (i j : Fin (N + 1)) (hj : 0 < j.1) :
    (wCutVh hN c).x.val (i, j) =
      cutoffChi (N - 1) i.1 (j.1 - 1) * (wBase c).1 (i, j) -
        (cutoffChi (N - 1) i.1 j.1 - cutoffChi (N - 1) i.1 (j.1 - 1)) *
          (psiBase c (i, j) / gridStep N) := by
  have hh : gridStep N ≠ 0 := gridStep_ne_zero N
  rw [wCutVh_x_apply, diffYNeg_apply, dite_eq_left hj]
  dsimp only [DiscreteL2Space.mk_apply, psiCutVal]
  have hdiff := psiBase_diff_y_eq c i j hj
  have hpsi : psiBase c (i, ⟨j.1 - 1, by omega⟩) =
      psiBase c (i, j) + gridStep N * (wBase c).1 (i, j) := by
    linarith
  rw [hpsi]
  field_simp [hh]
  ring

lemma wCutVh_y_eq_prev {N : ℕ} [NeZero N] (hN : 4 ≤ N) (c : Fin (N - 2) → ℝ)
    (i j : Fin (N + 1)) (hi : 0 < i.1) :
    (wCutVh hN c).y.val (i, j) =
      cutoffChi (N - 1) i.1 j.1 * (wBase c).2 (i, j) +
        (cutoffChi (N - 1) i.1 j.1 - cutoffChi (N - 1) (i.1 - 1) j.1) *
          (psiBase c (⟨i.1 - 1, by omega⟩, j) / gridStep N) := by
  have hh : gridStep N ≠ 0 := gridStep_ne_zero N
  rw [wCutVh_y_apply, diffXNeg_apply, dite_eq_left hi]
  dsimp only [DiscreteL2Space.mk_apply, psiCutVal]
  have hdiff := psiBase_diff_x_eq c i j hi
  have hpsi : psiBase c (i, j) =
      psiBase c (⟨i.1 - 1, by omega⟩, j) + gridStep N * (wBase c).2 (i, j) := by
    linarith
  rw [hpsi]
  field_simp [hh]
  ring

lemma wCutVh_y_eq_curr {N : ℕ} [NeZero N] (hN : 4 ≤ N) (c : Fin (N - 2) → ℝ)
    (i j : Fin (N + 1)) (hi : 0 < i.1) :
    (wCutVh hN c).y.val (i, j) =
      cutoffChi (N - 1) (i.1 - 1) j.1 * (wBase c).2 (i, j) +
        (cutoffChi (N - 1) i.1 j.1 - cutoffChi (N - 1) (i.1 - 1) j.1) *
          (psiBase c (i, j) / gridStep N) := by
  have hh : gridStep N ≠ 0 := gridStep_ne_zero N
  rw [wCutVh_y_apply, diffXNeg_apply, dite_eq_left hi]
  dsimp only [DiscreteL2Space.mk_apply, psiCutVal]
  have hdiff := psiBase_diff_x_eq c i j hi
  have hpsi : psiBase c (⟨i.1 - 1, by omega⟩, j) =
      psiBase c (i, j) - gridStep N * (wBase c).2 (i, j) := by
    linarith
  rw [hpsi]
  field_simp [hh]
  ring

lemma wCutVh_x_row_one {N : ℕ} [NeZero N] (hN : 4 ≤ N) (c : Fin (N - 2) → ℝ)
    (i : Fin (N + 1)) :
    (wCutVh hN c).x.val (i, ⟨1, by omega⟩) =
      cutoffChi (N - 1) i.1 1 * (wBase c).1 (i, ⟨1, by omega⟩) := by
  rw [wCutVh_x_eq_prev hN c i ⟨1, by omega⟩ (by dsimp only; omega)]
  have h0 : (⟨(⟨1, by omega⟩ : Fin (N + 1)).1 - 1, by omega⟩ : Fin (N + 1)) = 0 :=
    Fin.ext rfl
  rw [h0, psiBase_row_zero, zero_div, mul_zero, sub_zero]

/-! ### 2. Bottom Inner-Line Trace Remainder Along $j = 1$ -/

/-- Mesh-uniform $L^2$ trace discrepancy between `(wBase c).1` and `(wCutVh hN c).x` along the
first interior line $j = 1$, needed for the $j = 0$ vertical difference step. -/
theorem sum_row_one_sub_wCut_x_sq_le {N : ℕ} [NeZero N] (hN : 4 ≤ N) (c : Fin (N - 2) → ℝ) :
    ∑ i : Fin (N + 1),
        ((wBase c).1 (i, ⟨1, by omega⟩) - (wCutVh hN c).x.val (i, ⟨1, by omega⟩)) ^ 2 ≤
      36 * Real.pi ^ 2 * traceEnergy c := by
  let m := N - 1
  have hm3 : 3 ≤ m := by omega
  have hterm : ∀ i : Fin (N + 1),
      ((wBase c).1 (i, ⟨1, by omega⟩) - (wCutVh hN c).x.val (i, ⟨1, by omega⟩)) ^ 2 ≤
        9 * ((wBase c).1 (i, ⟨1, by omega⟩) / (coneDist m i.1 : ℝ)) ^ 2 := by
    intro i
    rw [wCutVh_x_row_one hN]
    have hdiff_eq : (wBase c).1 (i, ⟨1, by omega⟩) -
        cutoffChi m i.1 1 * (wBase c).1 (i, ⟨1, by omega⟩) =
        (1 - cutoffChi m i.1 1) * (wBase c).1 (i, ⟨1, by omega⟩) := by
      ring
    rw [hdiff_eq]
    by_cases hi0 : i.1 = 0
    · have hieq : i = 0 := Fin.ext hi0
      rw [hieq, wBase_x_col_zero, mul_zero, zero_div, zero_pow two_ne_zero, mul_zero]
    · by_cases him : N - 1 ≤ i.1
      · have hzero : (wBase c).1 (i, ⟨1, by omega⟩) = 0 := by
          by_cases hipred : i.1 = N - 1
          · rw [show i = ⟨N - 1, by omega⟩ from Fin.ext hipred, wBase_x_col_pred hN]
          · rw [show i = Fin.last N from Fin.ext (by simp only [Fin.val_last]; omega),
              wBase_x_col_last]
        rw [hzero, mul_zero, zero_div, zero_pow two_ne_zero, mul_zero]
      · have hi1 : 1 ≤ i.1 := Nat.pos_of_ne_zero hi0
        have hi2 : i.1 ≤ m - 1 := by have hm_eq : m = N - 1 := rfl; omega
        by_cases hcd : 4 ≤ coneDist m i.1
        · rw [cutoffChi_row_one_eq_one_of_four_le_coneDist hm3 hi1 hi2 hcd, sub_self, zero_mul,
            zero_pow two_ne_zero]
          positivity
        · have hcd3 : coneDist m i.1 ≤ 3 := by omega
          have hcdR : (coneDist m i.1 : ℝ) ≤ 3 := by exact_mod_cast hcd3
          have hcd_pos : (0 : ℝ) < (coneDist m i.1 : ℝ) :=
            Nat.cast_pos.mpr (coneDist_pos m i.1)
          have hchi0 := cutoffChi_nonneg m i.1 1
          have hchi1 := cutoffChi_le_one m i.1 1
          have hfac : (1 - cutoffChi m i.1 1) ^ 2 ≤ 1 := by nlinarith
          have hcd_sq : (coneDist m i.1 : ℝ) ^ 2 ≤ 9 := by nlinarith
          have hrew : ((1 - cutoffChi m i.1 1) * (wBase c).1 (i, ⟨1, by omega⟩)) ^ 2 =
              (1 - cutoffChi m i.1 1) ^ 2 * (coneDist m i.1 : ℝ) ^ 2 *
                ((wBase c).1 (i, ⟨1, by omega⟩) / (coneDist m i.1 : ℝ)) ^ 2 := by
            field_simp [hcd_pos.ne']
          rw [hrew]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          calc (1 - cutoffChi m i.1 1) ^ 2 * (coneDist m i.1 : ℝ) ^ 2
              ≤ 1 * (coneDist m i.1 : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hfac (sq_nonneg _)
            _ = (coneDist m i.1 : ℝ) ^ 2 := one_mul _
            _ ≤ 9 := hcd_sq
  calc ∑ i : Fin (N + 1),
          ((wBase c).1 (i, ⟨1, by omega⟩) - (wCutVh hN c).x.val (i, ⟨1, by omega⟩)) ^ 2
      ≤ ∑ i : Fin (N + 1),
          9 * ((wBase c).1 (i, ⟨1, by omega⟩) / (coneDist m i.1 : ℝ)) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = 9 * ∑ i : Fin (N + 1),
          ((wBase c).1 (i, ⟨1, by omega⟩) / (coneDist m i.1 : ℝ)) ^ 2 :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 9 * (4 * Real.pi ^ 2 * traceEnergy c) :=
        mul_le_mul_of_nonneg_left (sum_wBase_x_row_one_div_coneDist_sq_le hN c) (by norm_num)
    _ = 36 * Real.pi ^ 2 * traceEnergy c := by ring

/-! ### 3. Horizontal Component $H^1$ Derivative Bounds for `wCutVh` -/

private lemma sq_sum_four_le (a b c d : ℝ) :
    (a + b - c - d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a + c), sq_nonneg (a + d),
    sq_nonneg (b + c), sq_nonneg (b + d), sq_nonneg (c - d)]

private lemma sq_sum_three_le (a b c : ℝ) :
    (a + b - c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a + c), sq_nonneg (b + c)]

private lemma sum_filter_j_pred_le {N : ℕ} (hN : 4 ≤ N) (g : Fin (N + 1) → ℝ)
    (hg : ∀ j, 0 ≤ g j) :
    ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 2 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
        g ⟨j.1 - 1, by omega⟩ ≤
      ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ, g j := by
  calc ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 2 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
          g ⟨j.1 - 1, by omega⟩
      = ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 3) Finset.univ, g j := by
        refine Finset.sum_bij (fun (j : Fin (N + 1)) _ ↦ (⟨j.1 - 1, by omega⟩ : Fin (N + 1)))
          (fun j hj ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hj).2; dsimp only; omega⟩)
          (fun j₁ hj₁ j₂ hj₂ h ↦ by
            have h1 := (Finset.mem_filter.mp hj₁).2
            have h2 := (Finset.mem_filter.mp hj₂).2
            exact Fin.ext (by have := Fin.mk.inj h; omega))
          (fun j hj ↦ ⟨⟨j.1 + 1, by have := (Finset.mem_filter.mp hj).2; omega⟩,
            Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hj).2; dsimp only; omega⟩,
            Fin.ext (by dsimp only; omega)⟩)
          (fun _ _ ↦ rfl)
    _ ≤ ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
          g j := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) (fun j _ _ ↦ hg j)
        have hj' := (Finset.mem_filter.mp hj).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩

private lemma sum_filter_ij_sub2_le {N : ℕ} (hN : 4 ≤ N) (f : GridPoint N → ℝ)
    (hf : ∀ pt, 0 ≤ f pt) :
    ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 2 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
      ∑ i : Fin N, f (⟨i.1 + 1, by omega⟩, ⟨j.1 - 1, by omega⟩) ≤
      ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
        ∑ i : Fin (N + 1), f (i, j) := by
  calc ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 2 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
          ∑ i : Fin N, f (⟨i.1 + 1, by omega⟩, ⟨j.1 - 1, by omega⟩)
      ≤ ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 2 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
          ∑ i : Fin (N + 1), f (i, ⟨j.1 - 1, by omega⟩) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [Fin.sum_univ_succ (f := fun i : Fin (N + 1) ↦ f (i, ⟨j.1 - 1, by omega⟩))]
        exact le_add_of_nonneg_left (hf _)
    _ ≤ ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
          ∑ i : Fin (N + 1), f (i, j) :=
        sum_filter_j_pred_le hN (fun j ↦ ∑ i : Fin (N + 1), f (i, j))
          fun _ ↦ Finset.sum_nonneg fun _ _ ↦ hf _

private lemma sum_filter_castSucc_sub2_le {N : ℕ} (hN : 4 ≤ N) (f : GridPoint N → ℝ)
    (hf : ∀ pt, 0 ≤ f pt) :
    ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 2 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
      ∑ i : Fin N, f (i.castSucc, ⟨j.1 - 1, by omega⟩) ≤
      ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
        ∑ i : Fin (N + 1), f (i, j) := by
  calc ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 2 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
          ∑ i : Fin N, f (i.castSucc, ⟨j.1 - 1, by omega⟩)
      ≤ ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 2 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
          ∑ i : Fin (N + 1), f (i, ⟨j.1 - 1, by omega⟩) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [Fin.sum_univ_castSucc (f := fun i : Fin (N + 1) ↦ f (i, ⟨j.1 - 1, by omega⟩))]
        exact le_add_of_nonneg_right (hf _)
    _ ≤ ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
          ∑ i : Fin (N + 1), f (i, j) :=
        sum_filter_j_pred_le hN (fun j ↦ ∑ i : Fin (N + 1), f (i, j))
          fun _ ↦ Finset.sum_nonneg fun _ _ ↦ hf _

/-- Mesh-uniform $x$-derivative $L^2_h$ stability bound for `(wCutVh hN c).x`. -/
theorem norm_diffXPos_wCut_x_sq_le {N : ℕ} [NeZero N] (hN : 4 ≤ N) (c : Fin (N - 2) → ℝ) :
    ‖diffXPos N (wCutVh hN c).x.val‖ ^ 2 ≤
      136327900 * Real.pi ^ 2 * traceEnergy c := by
  let m := N - 1
  have hm3 : 3 ≤ m := by omega
  have hh : gridStep N ≠ 0 := gridStep_ne_zero N
  rw [← real_inner_self_eq_norm_sq, DiscreteL2Space.inner_eq_sum, Fintype.sum_prod_type_right]
  have hfilt_j : ∑ j : Fin (N + 1), ∑ i : Fin (N + 1),
      diffXPos N (wCutVh hN c).x.val (i, j) * diffXPos N (wCutVh hN c).x.val (i, j) =
      ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
        ∑ i : Fin N, diffXPos N (wCutVh hN c).x.val (i.castSucc, j) ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : 1 ≤ j.1 ∧ j.1 ≤ N - 2
    · simp only [hj, and_self, ↓reduceIte]
      rw [Fin.sum_univ_castSucc]
      have hlast : diffXPos N (wCutVh hN c).x.val (Fin.last N, j) *
          diffXPos N (wCutVh hN c).x.val (Fin.last N, j) = 0 := by
        simp [diffXPos_apply]
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun i _ ↦ (sq _).symm
    · simp only [hj, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hdz : diffXPos N (wCutVh hN c).x.val (i, j) = 0 := by
        rw [diffXPos_apply]
        split_ifs with hilt
        · have hj_case : j.1 = 0 ∨ N - 2 ≤ j.1 := by omega
          rcases hj_case with hj0 | hj2
          · rw [wCutVh_x_eq_zero_of hN c _ j (Or.inr (Or.inr (Or.inl hj0))),
              wCutVh_x_eq_zero_of hN c _ j (Or.inr (Or.inr (Or.inl hj0))), sub_self, zero_div]
          · rw [wCutVh_x_eq_zero_of hN c _ j (Or.inr (Or.inr (Or.inr hj2))),
              wCutVh_x_eq_zero_of hN c _ j (Or.inr (Or.inr (Or.inr hj2))), sub_self, zero_div]
        · rfl
      rw [hdz, mul_zero]
  rw [hfilt_j, Finset.mul_sum]
  let T1 : Fin N → Fin (N + 1) → ℝ := fun i j ↦
    cutoffChi m (i.1 + 1) j.1 *
      ((wBase c).1 (⟨i.1 + 1, by omega⟩, j) - (wBase c).1 (i.castSucc, j))
  let T2 : Fin N → Fin (N + 1) → ℝ := fun i j ↦
    (cutoffChi m (i.1 + 1) j.1 - cutoffChi m i.1 j.1) * (wBase c).1 (i.castSucc, j)
  let T3 : Fin N → Fin (N + 1) → ℝ := fun i j ↦
    if hj : 0 < j.1 then
      (cutoffChi m (i.1 + 1) j.1 - cutoffChi m (i.1 + 1) (j.1 - 1)) *
        (wBase c).2 (⟨i.1 + 1, by omega⟩, ⟨j.1 - 1, by omega⟩)
    else 0
  let T4 : Fin N → Fin (N + 1) → ℝ := fun i j ↦
    if hj : 0 < j.1 then
      ((cutoffChi m (i.1 + 1) j.1 - cutoffChi m (i.1 + 1) (j.1 - 1)) -
        (cutoffChi m i.1 j.1 - cutoffChi m i.1 (j.1 - 1))) *
        (psiBase c (i.castSucc, ⟨j.1 - 1, by omega⟩) / gridStep N)
    else 0
  have hid : ∀ (i : Fin N) (j : Fin (N + 1)), 1 ≤ j.1 →
      (gridStep N) ^ 2 * diffXPos N (wCutVh hN c).x.val (i.castSucc, j) ^ 2 ≤
        4 * (T1 i j ^ 2 + T2 i j ^ 2 + T3 i j ^ 2 + T4 i j ^ 2) := by
    intro i j hj
    have hi_lt : (i.castSucc, j).1.1 < N := i.2
    rw [diffXPos_apply, dite_eq_left hi_lt, div_pow,
      mul_div_cancel₀ _ (sq_pos_of_pos (gridStep_pos N)).ne']
    have h1 := wCutVh_x_eq_prev hN c ⟨i.1 + 1, by omega⟩ j hj
    have h0 := wCutVh_x_eq_prev hN c i.castSucc j hj
    have hpsi := psiBase_diff_x_eq c ⟨i.1 + 1, by omega⟩ ⟨j.1 - 1, by omega⟩
      (by dsimp only; omega)
    simp only [Nat.add_sub_cancel] at hpsi
    have hval : (wCutVh hN c).x.val (⟨i.1 + 1, by omega⟩, j) -
        (wCutVh hN c).x.val (i.castSucc, j) =
        T1 i j + T2 i j - T3 i j - T4 i j := by
      rw [h1, h0]
      dsimp only [T1, T2, T3, T4]
      have hj_pos : 0 < j.1 := by omega
      rw [dite_eq_left hj_pos, dite_eq_left hj_pos]
      have hps : psiBase c (⟨i.1 + 1, by omega⟩, ⟨j.1 - 1, by omega⟩) =
          psiBase c (i.castSucc, ⟨j.1 - 1, by omega⟩) +
            gridStep N * (wBase c).2 (⟨i.1 + 1, by omega⟩, ⟨j.1 - 1, by omega⟩) :=
        eq_add_of_sub_eq' hpsi
      rw [hps]
      have hci : (i.castSucc : Fin (N + 1)).1 = i.1 := rfl
      rw [hci]
      have hm_eq : m = N - 1 := rfl
      rw [← hm_eq]
      field_simp [hh]
      ring
    change ((wCutVh hN c).x.val (⟨i.1 + 1, by omega⟩, j) -
        (wCutVh hN c).x.val (i.castSucc, j)) ^ 2 ≤ _
    rw [hval]
    exact sq_sum_four_le _ _ _ _
  have hS1 : ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
      ∑ i : Fin N, T1 i j ^ 2 ≤ Real.pi ^ 2 * traceEnergy c := by
    have hpt : ∀ j (i : Fin N),
        T1 i j ^ 2 ≤ (gridStep N) ^ 2 * diffXPos N (wBase c).1 (i.castSucc, j) ^ 2 := by
      intro j i
      dsimp only [T1]
      have hchi0 := cutoffChi_nonneg m (i.1 + 1) j.1
      have hchi1 := cutoffChi_le_one m (i.1 + 1) j.1
      have hsq : cutoffChi m (i.1 + 1) j.1 ^ 2 ≤ 1 := by nlinarith
      have hi_lt : (i.castSucc, j).1.1 < N := i.2
      rw [mul_pow, diffXPos_apply, dite_eq_left hi_lt, div_pow,
        mul_div_cancel₀ _ (sq_pos_of_pos (gridStep_pos N)).ne']
      exact mul_le_of_le_one_left (sq_nonneg _) hsq
    calc ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
            ∑ i : Fin N, T1 i j ^ 2
        ≤ ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
            ∑ i : Fin N, (gridStep N) ^ 2 * diffXPos N (wBase c).1 (i.castSucc, j) ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ hpt j i
      _ ≤ ∑ j : Fin (N + 1), ∑ i : Fin (N + 1),
            (gridStep N) ^ 2 * diffXPos N (wBase c).1 (i, j) ^ 2 := by
          refine le_trans (Finset.sum_le_sum fun j _ ↦ ?_)
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
              Finset.sum_nonneg fun _ _ ↦ by positivity)
          rw [Fin.sum_univ_castSucc]
          exact le_add_of_nonneg_right (by positivity)
      _ = ‖diffXPos N (wBase c).1‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, DiscreteL2Space.inner_eq_sum,
            Fintype.sum_prod_type_right, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
      _ ≤ Real.pi ^ 2 * traceEnergy c := norm_diffXPos_wBase_x_sq_le hN c
  have hS2 : ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
      ∑ i : Fin N, T2 i j ^ 2 ≤ 1152 * Real.pi ^ 2 * traceEnergy c := by
    have hpt : ∀ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
        ∀ i : Fin N,
          T2 i j ^ 2 ≤ 144 * ((wBase c).1 (i.castSucc, j) / (coneDist m i.1 : ℝ)) ^ 2 := by
      intro j hj i
      have hj' := (Finset.mem_filter.mp hj).2
      dsimp only [T2]
      by_cases hi0 : i.1 = 0
      · have hieq : i.castSucc = 0 := Fin.ext hi0
        rw [hieq, wBase_x_col_zero, mul_zero, zero_div, zero_pow two_ne_zero, mul_zero]
      · by_cases him : i.1 = N - 1
        · have hieq : i.castSucc = ⟨N - 1, by omega⟩ := Fin.ext him
          rw [hieq, wBase_x_col_pred hN, mul_zero, zero_div, zero_pow two_ne_zero, mul_zero]
        · have hi1 : 1 ≤ i.1 := Nat.pos_of_ne_zero hi0
          have hi2 : i.1 ≤ m - 1 := by have hm_eq : m = N - 1 := rfl; omega
          have hchi := (abs_cutoffChi_sub_x_le hm3 hi1 hi2 hj'.1).1
          rw [mul_pow, ← sq_abs (cutoffChi m (i.1 + 1) j.1 - cutoffChi m i.1 j.1)]
          have hsq : |cutoffChi m (i.1 + 1) j.1 - cutoffChi m i.1 j.1| ^ 2 ≤
              (12 / (coneDist m i.1 : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hchi 2
          calc |cutoffChi m (i.1 + 1) j.1 - cutoffChi m i.1 j.1| ^ 2 *
                (wBase c).1 (i.castSucc, j) ^ 2
              ≤ (12 / (coneDist m i.1 : ℝ)) ^ 2 * (wBase c).1 (i.castSucc, j) ^ 2 :=
                mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
            _ = 144 * ((wBase c).1 (i.castSucc, j) / (coneDist m i.1 : ℝ)) ^ 2 := by ring
    calc ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
            ∑ i : Fin N, T2 i j ^ 2
        ≤ 144 * ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
            ∑ i : Fin N, ((wBase c).1 (i.castSucc, j) / (coneDist m i.1 : ℝ)) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun i _ ↦ hpt j hj i
      _ ≤ 144 * ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
            ∑ i : Fin (N + 1), ((wBase c).1 (i, j) / (coneDist m i.1 : ℝ)) ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by norm_num)
          rw [Fin.sum_univ_castSucc]
          exact le_add_of_nonneg_right (sq_nonneg _)
      _ ≤ 144 * (8 * Real.pi ^ 2 * traceEnergy c) :=
          mul_le_mul_of_nonneg_left (sum_wBase_x_div_coneDist_sq_le hN c) (by norm_num)
      _ = 1152 * Real.pi ^ 2 * traceEnergy c := by ring
  have hS3 : ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
      ∑ i : Fin N, T3 i j ^ 2 ≤ 54 * Real.pi ^ 2 * traceEnergy c := by
    have hpt : ∀ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
        ∀ i : Fin N, T3 i j ^ 2 ≤
          if 2 ≤ j.1 then
            9 * ((wBase c).2 (⟨i.1 + 1, by omega⟩, ⟨j.1 - 1, by omega⟩) /
              ((j.1 - 1 : ℕ) : ℝ)) ^ 2
          else 0 := by
      intro j hj i
      have hj' := (Finset.mem_filter.mp hj).2
      dsimp only [T3]
      rw [dite_eq_left (by omega : 0 < j.1)]
      by_cases hj2 : 2 ≤ j.1
      · simp only [hj2, ↓reduceIte]
        by_cases him : i.1 + 1 ≤ m - 1
        · have hj1 : 1 ≤ j.1 - 1 := by omega
          have hchi := abs_cutoffChi_sub_y_le_j hm3 (by omega : 1 ≤ i.1 + 1) him hj1
          have hjeq : (j.1 - 1) + 1 = j.1 := by omega
          rw [hjeq] at hchi
          rw [mul_pow, ← sq_abs (cutoffChi m (i.1 + 1) j.1 - cutoffChi m (i.1 + 1) (j.1 - 1))]
          have hsq := pow_le_pow_left₀ (abs_nonneg _) hchi 2
          calc |cutoffChi m (i.1 + 1) j.1 - cutoffChi m (i.1 + 1) (j.1 - 1)| ^ 2 *
                (wBase c).2 (⟨i.1 + 1, by omega⟩, ⟨j.1 - 1, by omega⟩) ^ 2
              ≤ (3 / ((j.1 - 1 : ℕ) : ℝ)) ^ 2 *
                  (wBase c).2 (⟨i.1 + 1, by omega⟩, ⟨j.1 - 1, by omega⟩) ^ 2 :=
                mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
            _ = 9 * ((wBase c).2 (⟨i.1 + 1, by omega⟩, ⟨j.1 - 1, by omega⟩) /
                  ((j.1 - 1 : ℕ) : ℝ)) ^ 2 := by ring
        · have hout : ¬(1 ≤ i.1 + 1 ∧ i.1 + 1 ≤ m - 1) := by omega
          rw [cutoffChi_of_out hout, cutoffChi_of_out hout, sub_self, zero_mul,
            zero_pow two_ne_zero]
          positivity
      · simp only [hj2, ↓reduceIte]
        have hj1 : j.1 = 1 := by omega
        have hrow0 : (⟨j.1 - 1, by omega⟩ : Fin (N + 1)) = 0 := Fin.ext (by simp; omega)
        rw [hrow0, wBase_y_row_zero, mul_zero, zero_pow two_ne_zero]
    calc ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
            ∑ i : Fin N, T3 i j ^ 2
        ≤ ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
            if 2 ≤ j.1 then
              9 * ∑ i : Fin N,
                ((wBase c).2 (⟨i.1 + 1, by omega⟩, ⟨j.1 - 1, by omega⟩) /
                  ((j.1 - 1 : ℕ) : ℝ)) ^ 2
            else 0 := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          by_cases hj2 : 2 ≤ j.1
          · simp only [hj2, ↓reduceIte, Finset.mul_sum]
            exact Finset.sum_le_sum fun i _ ↦ (hpt j hj i).trans (by simp [hj2])
          · simp only [hj2, ↓reduceIte]
            calc ∑ i : Fin N, T3 i j ^ 2
                ≤ ∑ _i : Fin N, (0 : ℝ) :=
                  Finset.sum_le_sum fun i _ ↦ (hpt j hj i).trans (by simp [hj2])
              _ = 0 := Finset.sum_const_zero
      _ = 9 * ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 2 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
            ∑ i : Fin N,
              ((wBase c).2 (⟨i.1 + 1, by omega⟩, ⟨j.1 - 1, by omega⟩) /
                ((j.1 - 1 : ℕ) : ℝ)) ^ 2 := by
          rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases h1 : 1 ≤ j.1 ∧ j.1 ≤ N - 2 <;> by_cases h2 : 2 ≤ j.1 ∧ j.1 ≤ N - 2
          · simp [h1, h2]
          · have : ¬(2 ≤ j.1) := by omega
            simp [h1, this]
          · omega
          · simp [h1, h2]
      _ ≤ 9 * ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
            ∑ i : Fin (N + 1), ((wBase c).2 (i, j) / (j.1 : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (sum_filter_ij_sub2_le hN (fun pt ↦ ((wBase c).2 pt / (pt.2.1 : ℝ)) ^ 2)
              (fun _ ↦ sq_nonneg _)) (by norm_num)
      _ ≤ 9 * (6 * Real.pi ^ 2 * traceEnergy c) :=
          mul_le_mul_of_nonneg_left (sum_wBase_y_div_j_sq_le hN c) (by norm_num)
      _ = 54 * Real.pi ^ 2 * traceEnergy c := by ring
  have hS4 : ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
      ∑ i : Fin N, T4 i j ^ 2 ≤ 34080768 * Real.pi ^ 2 * traceEnergy c := by
    have hpt : ∀ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
        ∀ i : Fin N, T4 i j ^ 2 ≤
          if 2 ≤ j.1 then
            1065024 * (psiBase c (i.castSucc, ⟨j.1 - 1, by omega⟩) /
              (gridStep N * (coneDist m i.1 : ℝ) * ((j.1 - 1 : ℕ) : ℝ))) ^ 2
          else 0 := by
      intro j hj i
      have hj' := (Finset.mem_filter.mp hj).2
      dsimp only [T4]
      rw [dite_eq_left (by omega : 0 < j.1)]
      by_cases hj2 : 2 ≤ j.1
      · simp only [hj2, ↓reduceIte]
        by_cases hi0 : i.1 = 0
        · have hieq : i.castSucc = 0 := Fin.ext hi0
          rw [hieq, psiBase_col_zero, zero_div, mul_zero, zero_pow two_ne_zero,
            zero_div, zero_pow two_ne_zero, mul_zero]
        · by_cases him : i.1 = N - 1
          · have hieq : i.castSucc = ⟨N - 1, by omega⟩ := Fin.ext him
            rw [hieq, psiBase_col_pred hN, zero_div, mul_zero, zero_pow two_ne_zero,
              zero_div, zero_pow two_ne_zero, mul_zero]
          · have hi1 : 1 ≤ i.1 := Nat.pos_of_ne_zero hi0
            have hi2 : i.1 ≤ m - 1 := by have hm_eq : m = N - 1 := rfl; omega
            have hj1 : 1 ≤ j.1 - 1 := by omega
            have hchi := abs_cutoffChi_mixed_diff_le hm3 hi1 hi2 hj1
            have hjeq : (j.1 - 1) + 1 = j.1 := by omega
            rw [hjeq] at hchi
            rw [mul_pow, ← sq_abs ((cutoffChi m (i.1 + 1) j.1 - cutoffChi m (i.1 + 1) (j.1 - 1)) -
              (cutoffChi m i.1 j.1 - cutoffChi m i.1 (j.1 - 1)))]
            have hsq := pow_le_pow_left₀ (abs_nonneg _) hchi 2
            calc |cutoffChi m (i.1 + 1) j.1 - cutoffChi m (i.1 + 1) (j.1 - 1) -
                  (cutoffChi m i.1 j.1 - cutoffChi m i.1 (j.1 - 1))| ^ 2 *
                  (psiBase c (i.castSucc, ⟨j.1 - 1, by omega⟩) / gridStep N) ^ 2
                ≤ (1032 / ((coneDist m i.1 : ℝ) * ((j.1 - 1 : ℕ) : ℝ))) ^ 2 *
                    (psiBase c (i.castSucc, ⟨j.1 - 1, by omega⟩) / gridStep N) ^ 2 :=
                  mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
              _ = 1065024 * (psiBase c (i.castSucc, ⟨j.1 - 1, by omega⟩) /
                    (gridStep N * (coneDist m i.1 : ℝ) * ((j.1 - 1 : ℕ) : ℝ))) ^ 2 := by
                  have hci : (i.castSucc : Fin (N + 1)).1 = i.1 := rfl
                  ring
      · simp only [hj2, ↓reduceIte]
        have hj1 : j.1 = 1 := by omega
        have hrow0 : (⟨j.1 - 1, by omega⟩ : Fin (N + 1)) = 0 := Fin.ext (by simp; omega)
        rw [hrow0, psiBase_row_zero, zero_div, mul_zero, zero_pow two_ne_zero]
    calc ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
            ∑ i : Fin N, T4 i j ^ 2
        ≤ ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
            if 2 ≤ j.1 then
              1065024 * ∑ i : Fin N,
                (psiBase c (i.castSucc, ⟨j.1 - 1, by omega⟩) /
                  (gridStep N * (coneDist m i.1 : ℝ) * ((j.1 - 1 : ℕ) : ℝ))) ^ 2
            else 0 := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          by_cases hj2 : 2 ≤ j.1
          · simp only [hj2, ↓reduceIte, Finset.mul_sum]
            exact Finset.sum_le_sum fun i _ ↦ (hpt j hj i).trans (by simp [hj2])
          · simp only [hj2, ↓reduceIte]
            calc ∑ i : Fin N, T4 i j ^ 2
                ≤ ∑ _i : Fin N, (0 : ℝ) :=
                  Finset.sum_le_sum fun i _ ↦ (hpt j hj i).trans (by simp [hj2])
              _ = 0 := Finset.sum_const_zero
      _ = 1065024 * ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 2 ≤ j.1 ∧ j.1 ≤ N - 2)
            Finset.univ, ∑ i : Fin N,
              (psiBase c (i.castSucc, ⟨j.1 - 1, by omega⟩) /
                (gridStep N * (coneDist m i.1 : ℝ) * ((j.1 - 1 : ℕ) : ℝ))) ^ 2 := by
          rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases h1 : 1 ≤ j.1 ∧ j.1 ≤ N - 2 <;> by_cases h2 : 2 ≤ j.1 ∧ j.1 ≤ N - 2
          · simp [h1, h2]
          · have : ¬(2 ≤ j.1) := by omega
            simp [h1, this]
          · omega
          · simp [h1, h2]
      _ ≤ 1065024 * ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2)
            Finset.univ, ∑ i : Fin (N + 1),
              (psiBase c (i, j) / (gridStep N * (coneDist m i.1 : ℝ) * (j.1 : ℝ))) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (sum_filter_castSucc_sub2_le hN
              (fun pt ↦ (psiBase c pt / (gridStep N * (coneDist m pt.1.1 : ℝ) *
                (pt.2.1 : ℝ))) ^ 2) (fun _ ↦ sq_nonneg _))
            (by norm_num)
      _ ≤ 1065024 * (32 * Real.pi ^ 2 * traceEnergy c) :=
          mul_le_mul_of_nonneg_left (sum_psiBase_div_coneDist_mul_j_sq_le hN c) (by norm_num)
      _ = 34080768 * Real.pi ^ 2 * traceEnergy c := by ring
  calc ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
          (gridStep N) ^ 2 * ∑ i : Fin N, diffXPos N (wCutVh hN c).x.val (i.castSucc, j) ^ 2
      = ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
          ∑ i : Fin N, (gridStep N) ^ 2 * diffXPos N (wCutVh hN c).x.val (i.castSucc, j) ^ 2 :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
    _ ≤ ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
          ∑ i : Fin N, 4 * (T1 i j ^ 2 + T2 i j ^ 2 + T3 i j ^ 2 + T4 i j ^ 2) :=
        Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun i _ ↦
          hid i j (Finset.mem_filter.mp hj).2.1
    _ = 4 * ((∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
              ∑ i : Fin N, T1 i j ^ 2) +
            (∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
              ∑ i : Fin N, T2 i j ^ 2) +
            (∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
              ∑ i : Fin N, T3 i j ^ 2) +
            (∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
              ∑ i : Fin N, T4 i j ^ 2)) := by
        simp only [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ 4 * (Real.pi ^ 2 * traceEnergy c + 1152 * Real.pi ^ 2 * traceEnergy c +
          54 * Real.pi ^ 2 * traceEnergy c + 34080768 * Real.pi ^ 2 * traceEnergy c) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add hS1 hS2) hS3) hS4)
          (by norm_num)
    _ = 136327900 * Real.pi ^ 2 * traceEnergy c := by ring

/-- Mesh-uniform interior $y$-derivative $L^2_h$ stability bound for `(wCutVh hN c).x` over
$1 \le j \le N - 2$. -/
theorem interior_diffYPos_wCut_x_sq_le {N : ℕ} [NeZero N] (hN : 4 ≤ N) (c : Fin (N - 2) → ℝ) :
    (gridStep N) ^ 2 * ∑ i : Fin (N + 1),
      ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
        diffYPos N (wCutVh hN c).x.val (i, j) ^ 2 ≤
      96 * traceEnergy c + 888192 * Real.pi ^ 2 * traceEnergy c := by
  let m := N - 1
  have hm3 : 3 ≤ m := by omega
  have hh : gridStep N ≠ 0 := gridStep_ne_zero N
  let Y1 : Fin (N + 1) → Fin (N + 1) → ℝ := fun i j ↦
    if hj : j.1 < N then
      cutoffChi m i.1 (j.1 + 1) * ((wBase c).1 (i, ⟨j.1 + 1, by omega⟩) - (wBase c).1 (i, j))
    else 0
  let Y2 : Fin (N + 1) → Fin (N + 1) → ℝ := fun i j ↦
    (cutoffChi m i.1 (j.1 + 1) - cutoffChi m i.1 (j.1 - 1)) * (wBase c).1 (i, j)
  let Y3 : Fin (N + 1) → Fin (N + 1) → ℝ := fun i j ↦
    (cutoffChi m i.1 (j.1 + 1) - 2 * cutoffChi m i.1 j.1 + cutoffChi m i.1 (j.1 - 1)) *
      (psiBase c (i, j) / gridStep N)
  have hid : ∀ (i j : Fin (N + 1)), 1 ≤ j.1 → j.1 ≤ N - 2 →
      (gridStep N) ^ 2 * diffYPos N (wCutVh hN c).x.val (i, j) ^ 2 ≤
        3 * (Y1 i j ^ 2 + Y2 i j ^ 2 + Y3 i j ^ 2) := by
    intro i j hj1 hj2
    have hj_lt : (i, j).2.1 < N := by dsimp only; omega
    rw [diffYPos_apply, dite_eq_left hj_lt, div_pow,
      mul_div_cancel₀ _ (sq_pos_of_pos (gridStep_pos N)).ne']
    have h1 := wCutVh_x_eq_prev hN c i ⟨j.1 + 1, by omega⟩ (by dsimp only; omega)
    have h0 := wCutVh_x_eq_curr hN c i j (by omega)
    simp only [Nat.add_sub_cancel] at h1
    have hval : (wCutVh hN c).x.val (i, ⟨j.1 + 1, by omega⟩) - (wCutVh hN c).x.val (i, j) =
        Y1 i j + Y2 i j - Y3 i j := by
      rw [h1, h0]
      dsimp only [Y1, Y2, Y3]
      rw [dite_eq_left hj_lt]
      have hm_eq : m = N - 1 := rfl
      rw [← hm_eq]
      ring
    rw [hval]
    exact sq_sum_three_le _ _ _
  have hS1 : ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
      ∑ i : Fin (N + 1), Y1 i j ^ 2 ≤ 32 * traceEnergy c := by
    have hpt : ∀ (i : Fin (N + 1)),
        ∀ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
        Y1 i j ^ 2 ≤ (gridStep N) ^ 2 * diffYPos N (wBase c).1 (i, j) ^ 2 := by
      intro i j hj
      have hj' := (Finset.mem_filter.mp hj).2
      have hj_lt : (i, j).2.1 < N := by dsimp only; omega
      dsimp only [Y1]
      rw [dite_eq_left hj_lt]
      have hchi0 := cutoffChi_nonneg m i.1 (j.1 + 1)
      have hchi1 := cutoffChi_le_one m i.1 (j.1 + 1)
      have hsq : cutoffChi m i.1 (j.1 + 1) ^ 2 ≤ 1 := by nlinarith
      rw [mul_pow, diffYPos_apply, dite_eq_left hj_lt, div_pow,
        mul_div_cancel₀ _ (sq_pos_of_pos (gridStep_pos N)).ne']
      exact mul_le_of_le_one_left (sq_nonneg _) hsq
    calc ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
            ∑ i : Fin (N + 1), Y1 i j ^ 2
        ≤ ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
            ∑ i : Fin (N + 1), (gridStep N) ^ 2 * diffYPos N (wBase c).1 (i, j) ^ 2 :=
          Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun i _ ↦ hpt i j hj
      _ = (gridStep N) ^ 2 * ∑ i : Fin (N + 1),
            ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
              diffYPos N (wBase c).1 (i, j) ^ 2 := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
      _ ≤ 32 * traceEnergy c := interior_diffYPos_wBase_x_sq_le hN c
  have hS2 : ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
      ∑ i : Fin (N + 1), Y2 i j ^ 2 ≤ 1152 * Real.pi ^ 2 * traceEnergy c := by
    have hpt : ∀ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
        ∀ (i : Fin (N + 1)),
        Y2 i j ^ 2 ≤ 144 * ((wBase c).1 (i, j) / (coneDist m i.1 : ℝ)) ^ 2 := by
      intro j hj i
      have hj' := (Finset.mem_filter.mp hj).2
      dsimp only [Y2]
      by_cases hi0 : i.1 = 0
      · have hieq : i = 0 := Fin.ext hi0
        rw [hieq, wBase_x_col_zero, mul_zero, zero_div, zero_pow two_ne_zero, mul_zero]
      · by_cases him : N - 1 ≤ i.1
        · have hzero : (wBase c).1 (i, j) = 0 := by
            by_cases hip : i.1 = N - 1
            · rw [show i = ⟨N - 1, by omega⟩ from Fin.ext hip, wBase_x_col_pred hN]
            · rw [show i = Fin.last N from Fin.ext (by simp only [Fin.val_last]; omega),
                wBase_x_col_last]
          rw [hzero, mul_zero, zero_div, zero_pow two_ne_zero, mul_zero]
        · have hi1 : 1 ≤ i.1 := Nat.pos_of_ne_zero hi0
          have hi2 : i.1 ≤ m - 1 := by have hm_eq : m = N - 1 := rfl; omega
          have htri : |cutoffChi m i.1 (j.1 + 1) - cutoffChi m i.1 (j.1 - 1)| ≤
              12 / (coneDist m i.1 : ℝ) := by
            have h1 := abs_cutoffChi_sub_y_le_coneDist (j := j.1) hm3 hi1 hi2
            have h2 := abs_cutoffChi_sub_y_le_coneDist (j := j.1 - 1) hm3 hi1 hi2
            have hjeq : (j.1 - 1) + 1 = j.1 := by omega
            rw [hjeq] at h2
            calc |cutoffChi m i.1 (j.1 + 1) - cutoffChi m i.1 (j.1 - 1)|
                ≤ |cutoffChi m i.1 (j.1 + 1) - cutoffChi m i.1 j.1| +
                    |cutoffChi m i.1 j.1 - cutoffChi m i.1 (j.1 - 1)| := abs_sub_le _ _ _
              _ ≤ 6 / (coneDist m i.1 : ℝ) + 6 / (coneDist m i.1 : ℝ) := add_le_add h1 h2
              _ = 12 / (coneDist m i.1 : ℝ) := by ring
          rw [mul_pow, ← sq_abs (cutoffChi m i.1 (j.1 + 1) - cutoffChi m i.1 (j.1 - 1))]
          have hsq := pow_le_pow_left₀ (abs_nonneg _) htri 2
          calc |cutoffChi m i.1 (j.1 + 1) - cutoffChi m i.1 (j.1 - 1)| ^ 2 * (wBase c).1 (i, j) ^ 2
              ≤ (12 / (coneDist m i.1 : ℝ)) ^ 2 * (wBase c).1 (i, j) ^ 2 :=
                mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
            _ = 144 * ((wBase c).1 (i, j) / (coneDist m i.1 : ℝ)) ^ 2 := by ring
    calc ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
            ∑ i : Fin (N + 1), Y2 i j ^ 2
        ≤ 144 * ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
            ∑ i : Fin (N + 1), ((wBase c).1 (i, j) / (coneDist m i.1 : ℝ)) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun i _ ↦ hpt j hj i
      _ ≤ 144 * (8 * Real.pi ^ 2 * traceEnergy c) :=
          mul_le_mul_of_nonneg_left (sum_wBase_x_div_coneDist_sq_le hN c) (by norm_num)
      _ = 1152 * Real.pi ^ 2 * traceEnergy c := by ring
  have hS3 : ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
      ∑ i : Fin (N + 1), Y3 i j ^ 2 ≤ 294912 * Real.pi ^ 2 * traceEnergy c := by
    have hpt : ∀ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
        ∀ (i : Fin (N + 1)),
        Y3 i j ^ 2 ≤
          9216 * (psiBase c (i, j) / (gridStep N * (coneDist m i.1 : ℝ) * (j.1 : ℝ))) ^ 2 := by
      intro j hj i
      have hj' := (Finset.mem_filter.mp hj).2
      dsimp only [Y3]
      by_cases hi0 : i.1 = 0
      · have hieq : i = 0 := Fin.ext hi0
        rw [hieq, psiBase_col_zero, zero_div, mul_zero, zero_pow two_ne_zero, zero_div,
          zero_pow two_ne_zero, mul_zero]
      · by_cases him : N - 1 ≤ i.1
        · have hzero : psiBase c (i, j) = 0 := by
            by_cases hip : i.1 = N - 1
            · rw [show i = ⟨N - 1, by omega⟩ from Fin.ext hip, psiBase_col_pred hN]
            · rw [show i = Fin.last N from Fin.ext (by simp only [Fin.val_last]; omega),
                psiBase_col_last]
          rw [hzero, zero_div, mul_zero, zero_pow two_ne_zero, zero_div,
            zero_pow two_ne_zero, mul_zero]
        · have hi1 : 1 ≤ i.1 := Nat.pos_of_ne_zero hi0
          have hi2 : i.1 ≤ m - 1 := by have hm_eq : m = N - 1 := rfl; omega
          have hchi := abs_cutoffChi_second_diff_y_le hm3 hi1 hi2 hj'.1
          rw [mul_pow, ← sq_abs (cutoffChi m i.1 (j.1 + 1) - 2 * cutoffChi m i.1 j.1 +
            cutoffChi m i.1 (j.1 - 1))]
          have hsq := pow_le_pow_left₀ (abs_nonneg _) hchi 2
          calc |cutoffChi m i.1 (j.1 + 1) - 2 * cutoffChi m i.1 j.1 +
                cutoffChi m i.1 (j.1 - 1)| ^ 2 * (psiBase c (i, j) / gridStep N) ^ 2
              ≤ (96 / ((coneDist m i.1 : ℝ) * (j.1 : ℝ))) ^ 2 *
                  (psiBase c (i, j) / gridStep N) ^ 2 :=
                mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
            _ = 9216 * (psiBase c (i, j) /
                  (gridStep N * (coneDist m i.1 : ℝ) * (j.1 : ℝ))) ^ 2 := by ring
    calc ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
            ∑ i : Fin (N + 1), Y3 i j ^ 2
        ≤ 9216 * ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
            ∑ i : Fin (N + 1),
              (psiBase c (i, j) / (gridStep N * (coneDist m i.1 : ℝ) * (j.1 : ℝ))) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun i _ ↦ hpt j hj i
      _ ≤ 9216 * (32 * Real.pi ^ 2 * traceEnergy c) :=
          mul_le_mul_of_nonneg_left (sum_psiBase_div_coneDist_mul_j_sq_le hN c) (by norm_num)
      _ = 294912 * Real.pi ^ 2 * traceEnergy c := by ring
  rw [Finset.sum_comm, Finset.mul_sum]
  calc ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
          (gridStep N) ^ 2 * ∑ i : Fin (N + 1), diffYPos N (wCutVh hN c).x.val (i, j) ^ 2
      = ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
          ∑ i : Fin (N + 1), (gridStep N) ^ 2 * diffYPos N (wCutVh hN c).x.val (i, j) ^ 2 :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
    _ ≤ ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
          ∑ i : Fin (N + 1), 3 * (Y1 i j ^ 2 + Y2 i j ^ 2 + Y3 i j ^ 2) :=
        Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun i _ ↦
          hid i j (Finset.mem_filter.mp hj).2.1 (Finset.mem_filter.mp hj).2.2
    _ = 3 * ((∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
              ∑ i : Fin (N + 1), Y1 i j ^ 2) +
            (∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
              ∑ i : Fin (N + 1), Y2 i j ^ 2) +
            (∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
              ∑ i : Fin (N + 1), Y3 i j ^ 2)) := by
        simp only [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ 3 * (32 * traceEnergy c + 1152 * Real.pi ^ 2 * traceEnergy c +
          294912 * Real.pi ^ 2 * traceEnergy c) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add hS1 hS2) hS3) (by norm_num)
    _ = 96 * traceEnergy c + 888192 * Real.pi ^ 2 * traceEnergy c := by ring

end Papers.arxiv_2604_15398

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

public import Papers.arxiv_2604_15398.DiscreteBoundaryLayerCut
import Papers.arxiv_2604_15398.DiscreteBoundaryLayerHardyX
import Papers.arxiv_2604_15398.DiscreteBoundaryLayerHardyY

/-!
# Vertical Component $H^1$ Stability Bounds for Corner-Cutoff Curl Field

This module establishes the mesh-uniform $H^1$ derivative bounds for the vertical velocity component
`(wCutVh hN c).y` of the corner-cutoff boundary-layer curl corrector `wCutVh`:

* `Papers.arxiv_2604_15398.norm_diffYPos_wCut_y_sq_le`:
  $\|\nabla_{y+} w_{\mathrm{cut}}^y\|_h^2 \le 136329066 \pi^2 E(c)$ (treating the boundary row
  $j = 0$ via $\psi_{\mathrm{base}}(\cdot, 1)/h = -w_{\mathrm{base}}^x(\cdot, 1)$ and interior
  rows $1 \le j \le N - 2$ via first- and second-order cutoff bounds).
* `Papers.arxiv_2604_15398.norm_diffXPos_wCut_y_sq_le`:
  $\|\nabla_{x+} w_{\mathrm{cut}}^y\|_h^2 \le 12 \pi^4 E(c) + 319400064 \pi^2 E(c)$ (via the
  symmetric shift identity eliminating the $\psi_{\mathrm{base}}$ coefficient difference except
  through the second horizontal difference of $\chi$).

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

private lemma sq_sum_two_le (a b : ℝ) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (a - b)]

private lemma sq_sum_three_add_le (a b c : ℝ) :
    (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]

private lemma sq_sum_four_pm_le (a b c d : ℝ) :
    (a + b - c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a + c), sq_nonneg (a - d),
    sq_nonneg (b + c), sq_nonneg (b - d), sq_nonneg (c + d)]

private lemma sum_filter_i_pred_le {N : ℕ} (hN : 4 ≤ N) (g : Fin (N + 1) → ℝ)
    (hg : ∀ i, 0 ≤ g i) :
    ∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 2 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
        g ⟨i.1 - 1, by omega⟩ ≤
      ∑ i : Fin (N + 1), g i := by
  calc ∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 2 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
          g ⟨i.1 - 1, by omega⟩
      = ∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 1 ≤ i.1 ∧ i.1 ≤ N - 3) Finset.univ, g i := by
        refine Finset.sum_bij (fun (i : Fin (N + 1)) _ ↦ (⟨i.1 - 1, by omega⟩ : Fin (N + 1)))
          (fun i hi ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hi).2; dsimp only; omega⟩)
          (fun i₁ hi₁ i₂ hi₂ h ↦ by
            have h1 := (Finset.mem_filter.mp hi₁).2
            have h2 := (Finset.mem_filter.mp hi₂).2
            exact Fin.ext (by have := Fin.mk.inj h; omega))
          (fun i hi ↦ ⟨⟨i.1 + 1, by have := (Finset.mem_filter.mp hi).2; omega⟩,
            Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hi).2; dsimp only; omega⟩,
            Fin.ext (by dsimp only; omega)⟩)
          (fun _ _ ↦ rfl)
    _ ≤ ∑ i : Fin (N + 1), g i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ hg _

private lemma sum_filter_j_succ_le {N : ℕ} (hN : 4 ≤ N) (g : Fin (N + 1) → ℝ)
    (hg : ∀ j, 0 ≤ g j) :
    ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 3) Finset.univ,
        g ⟨min (j.1 + 1) N, by omega⟩ ≤
      ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ, g j := by
  calc ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 3) Finset.univ,
          g ⟨min (j.1 + 1) N, by omega⟩
      = ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 2 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ, g j := by
        refine Finset.sum_bij
          (fun (j : Fin (N + 1)) hj ↦
            (⟨j.1 + 1, by have := (Finset.mem_filter.mp hj).2; omega⟩ : Fin (N + 1)))
          (fun j hj ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hj).2; dsimp only; omega⟩)
          (fun _ _ _ _ h ↦ Fin.ext (by have := Fin.mk.inj h; omega))
          (fun j hj ↦ ⟨⟨j.1 - 1, by have := (Finset.mem_filter.mp hj).2; omega⟩,
            Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hj).2; dsimp only; omega⟩,
            Fin.ext (by have := (Finset.mem_filter.mp hj).2; dsimp only; omega)⟩)
          (fun j hj ↦ ?_)
        have hj' := (Finset.mem_filter.mp hj).2
        congr 1
        exact Fin.ext (by dsimp only; omega)
    _ ≤ ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ, g j := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) (fun j _ _ ↦ hg j)
        have hj' := (Finset.mem_filter.mp hj).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩

/-- Mesh-uniform $y$-derivative $L^2_h$ stability bound for `(wCutVh hN c).y`. -/
theorem norm_diffYPos_wCut_y_sq_le {N : ℕ} [NeZero N] (hN : 4 ≤ N) (c : Fin (N - 2) → ℝ) :
    ‖diffYPos N (wCutVh hN c).y.val‖ ^ 2 ≤
      136329066 * Real.pi ^ 2 * traceEnergy c := by
  let m := N - 1
  have hm3 : 3 ≤ m := by omega
  have hh : gridStep N ≠ 0 := gridStep_ne_zero N
  rw [← real_inner_self_eq_norm_sq, DiscreteL2Space.inner_eq_sum, Fintype.sum_prod_type]
  have hsplit_j : (gridStep N) ^ 2 * ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
      diffYPos N (wCutVh hN c).y.val (i, j) * diffYPos N (wCutVh hN c).y.val (i, j) =
      (gridStep N) ^ 2 * ∑ i : Fin (N + 1), diffYPos N (wCutVh hN c).y.val (i, 0) ^ 2 +
        ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
          ∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 2 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
            (gridStep N) ^ 2 * diffYPos N (wCutVh hN c).y.val (i, j) ^ 2 := by
    rw [Finset.sum_comm, Fin.sum_univ_succ, mul_add]
    congr 1
    · congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    · have hfilt_j : ∑ j : Fin N, ∑ i : Fin (N + 1),
          diffYPos N (wCutVh hN c).y.val (i, j.succ) *
            diffYPos N (wCutVh hN c).y.val (i, j.succ) =
          ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
            ∑ i : Fin (N + 1), diffYPos N (wCutVh hN c).y.val (i, j) ^ 2 := by
        have htail : ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1) Finset.univ,
            ∑ i : Fin (N + 1), diffYPos N (wCutVh hN c).y.val (i, j) ^ 2 =
            ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
              ∑ i : Fin (N + 1), diffYPos N (wCutVh hN c).y.val (i, j) ^ 2 := by
          rw [Finset.sum_filter, Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hj1 : 1 ≤ j.1 <;> by_cases hj2 : j.1 ≤ N - 2
          · simp [hj1, hj2]
          · simp only [hj1, hj2, and_false, ↓reduceIte]
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            have hdz : diffYPos N (wCutVh hN c).y.val (i, j) = 0 := by
              rw [diffYPos_apply]
              split_ifs with hj_lt
              · rw [wCutVh_y_eq_zero_of hN c i j (Or.inr (Or.inr (Or.inr (by omega)))),
                  wCutVh_y_eq_zero_of hN c i _ (Or.inr (Or.inr (Or.inr (by dsimp only; omega)))),
                  sub_self, zero_div]
              · rfl
            rw [hdz, zero_pow two_ne_zero]
          · simp [hj1]
          · simp [hj1]
        rw [← htail]
        refine Finset.sum_bij (fun (j : Fin N) _ ↦ j.succ)
          (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.succ_pos j.1⟩)
          (fun _ _ _ _ h ↦ Fin.succ_injective _ h)
          (fun j hj ↦ ⟨⟨j.1 - 1, by have := (Finset.mem_filter.mp hj).2; omega⟩,
            Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp hj).2; simp; omega)⟩)
          (fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (sq _).symm)
      rw [hfilt_j, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : 2 ≤ i.1 ∧ i.1 ≤ N - 2
      · simp [hi]
      · simp only [hi, ↓reduceIte]
        have hdz : diffYPos N (wCutVh hN c).y.val (i, j) = 0 := by
          rw [diffYPos_apply]
          split_ifs with hj_lt
          · have hi_out : i.1 ≤ 1 ∨ N - 1 ≤ i.1 := by omega
            rcases hi_out with hi1 | hi2
            · rw [wCutVh_y_eq_zero_of hN c i _ (Or.inl hi1),
                wCutVh_y_eq_zero_of hN c i j (Or.inl hi1), sub_self, zero_div]
            · rw [wCutVh_y_eq_zero_of hN c i _ (Or.inr (Or.inl hi2)),
                wCutVh_y_eq_zero_of hN c i j (Or.inr (Or.inl hi2)), sub_self, zero_div]
          · rfl
        rw [hdz, zero_pow two_ne_zero, mul_zero]
  have hrow0 : (gridStep N) ^ 2 * ∑ i : Fin (N + 1),
      diffYPos N (wCutVh hN c).y.val (i, 0) ^ 2 ≤ 1164 * Real.pi ^ 2 * traceEnergy c := by
    have hid0 : ∀ i : Fin (N + 1),
        (gridStep N) ^ 2 * diffYPos N (wCutVh hN c).y.val (i, 0) ^ 2 =
          (wCutVh hN c).y.val (i, ⟨1, by omega⟩) ^ 2 := by
      intro i
      have h0_lt : (i, (0 : Fin (N + 1))).2.1 < N := by simp; omega
      rw [diffYPos_apply, dite_eq_left h0_lt,
        wCutVh_y_eq_zero_of hN c i 0 (Or.inr (Or.inr (Or.inl rfl))), sub_zero, div_pow,
        mul_div_cancel₀ _ (sq_pos_of_pos (gridStep_pos N)).ne']
      rfl
    have hbd0 : ∀ i : Fin (N + 1), (wCutVh hN c).y.val (i, ⟨1, by omega⟩) ^ 2 ≤
        2 * (wBase c).2 (i, ⟨1, by omega⟩) ^ 2 +
          if 2 ≤ i.1 ∧ i.1 ≤ N - 2 then
            288 * ((wBase c).1 (⟨i.1 - 1, by omega⟩, ⟨1, by omega⟩) /
              (coneDist m (i.1 - 1) : ℝ)) ^ 2
          else 0 := by
      intro i
      by_cases hi : 2 ≤ i.1 ∧ i.1 ≤ N - 2
      · simp only [hi, and_self, ↓reduceIte]
        rw [wCutVh_y_eq_prev hN c i ⟨1, by omega⟩ (by omega)]
        have hpsi := psiBase_diff_y_eq c ⟨i.1 - 1, by omega⟩ ⟨1, by omega⟩ (by dsimp only; omega)
        have h0 : (⟨(⟨1, by omega⟩ : Fin (N + 1)).1 - 1, by omega⟩ : Fin (N + 1)) = 0 :=
          Fin.ext rfl
        rw [h0, psiBase_row_zero, sub_zero] at hpsi
        have hdiv : psiBase c (⟨i.1 - 1, by omega⟩, ⟨1, by omega⟩) / gridStep N =
            -(wBase c).1 (⟨i.1 - 1, by omega⟩, ⟨1, by omega⟩) := by
          rw [div_eq_iff hh]; linarith
        rw [hdiv]
        have hchi0 := cutoffChi_nonneg m i.1 1
        have hchi1 := cutoffChi_le_one m i.1 1
        have hc1 : (cutoffChi m i.1 1 * (wBase c).2 (i, ⟨1, by omega⟩)) ^ 2 ≤
            (wBase c).2 (i, ⟨1, by omega⟩) ^ 2 := by
          rw [mul_pow]
          exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
        have hchi := (abs_cutoffChi_sub_x_le hm3 (by omega : 1 ≤ i.1 - 1)
          (by have hm_eq : m = N - 1 := rfl; omega) (by omega : 1 ≤ 1)).1
        have hieq : i.1 - 1 + 1 = i.1 := by omega
        rw [hieq] at hchi
        have hsq_x : |cutoffChi m i.1 1 - cutoffChi m (i.1 - 1) 1| ^ 2 ≤
            (12 / (coneDist m (i.1 - 1) : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hchi 2
        have hc2 : ((cutoffChi m i.1 1 - cutoffChi m (i.1 - 1) 1) *
            -(wBase c).1 (⟨i.1 - 1, by omega⟩, ⟨1, by omega⟩)) ^ 2 ≤
            144 * ((wBase c).1 (⟨i.1 - 1, by omega⟩, ⟨1, by omega⟩) /
              (coneDist m (i.1 - 1) : ℝ)) ^ 2 := by
          rw [mul_pow, neg_sq, ← sq_abs (cutoffChi m i.1 1 - cutoffChi m (i.1 - 1) 1)]
          calc |cutoffChi m i.1 1 - cutoffChi m (i.1 - 1) 1| ^ 2 *
                (wBase c).1 (⟨i.1 - 1, by omega⟩, ⟨1, by omega⟩) ^ 2
              ≤ (12 / (coneDist m (i.1 - 1) : ℝ)) ^ 2 *
                  (wBase c).1 (⟨i.1 - 1, by omega⟩, ⟨1, by omega⟩) ^ 2 :=
                mul_le_mul_of_nonneg_right hsq_x (sq_nonneg _)
            _ = 144 * ((wBase c).1 (⟨i.1 - 1, by omega⟩, ⟨1, by omega⟩) /
                  (coneDist m (i.1 - 1) : ℝ)) ^ 2 := by ring
        have h2 := sq_sum_two_le (cutoffChi m i.1 1 * (wBase c).2 (i, ⟨1, by omega⟩))
          ((cutoffChi m i.1 1 - cutoffChi m (i.1 - 1) 1) *
            -(wBase c).1 (⟨i.1 - 1, by omega⟩, ⟨1, by omega⟩))
        linarith
      · simp only [hi, ↓reduceIte]
        have hi_out : i.1 ≤ 1 ∨ N - 1 ≤ i.1 := by omega
        have hwy : (wCutVh hN c).y.val (i, ⟨1, by omega⟩) = 0 := by
          rcases hi_out with hi1 | hi2
          · exact wCutVh_y_eq_zero_of hN c i _ (Or.inl hi1)
          · exact wCutVh_y_eq_zero_of hN c i _ (Or.inr (Or.inl hi2))
        rw [hwy, zero_pow two_ne_zero]
        positivity
    have hsum_y1 : ∑ i : Fin (N + 1), (wBase c).2 (i, ⟨1, by omega⟩) ^ 2 ≤
        6 * Real.pi ^ 2 * traceEnergy c := by
      have hmem1 : (⟨1, by omega⟩ : Fin (N + 1)) ∈
          Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
      have hsingle := Finset.single_le_sum (f := fun j : Fin (N + 1) ↦
          ∑ i : Fin (N + 1), ((wBase c).2 (i, j) / (j.1 : ℝ)) ^ 2)
        (fun j _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hmem1
      have hcongr : ∑ i : Fin (N + 1), (wBase c).2 (i, ⟨1, by omega⟩) ^ 2 =
          ∑ i : Fin (N + 1),
            ((wBase c).2 (i, ⟨1, by omega⟩) / ((⟨1, by omega⟩ : Fin (N + 1)).1 : ℝ)) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp
      rw [hcongr]
      exact hsingle.trans (sum_wBase_y_div_j_sq_le hN c)
    have hsum_x1 : ∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 2 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
        ((wBase c).1 (⟨i.1 - 1, by omega⟩, ⟨1, by omega⟩) / (coneDist m (i.1 - 1) : ℝ)) ^ 2 ≤
        4 * Real.pi ^ 2 * traceEnergy c := by
      calc ∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 2 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
              ((wBase c).1 (⟨i.1 - 1, by omega⟩, ⟨1, by omega⟩) /
                (coneDist m (i.1 - 1) : ℝ)) ^ 2
          ≤ ∑ i : Fin (N + 1),
              ((wBase c).1 (i, ⟨1, by omega⟩) / (coneDist m i.1 : ℝ)) ^ 2 :=
            sum_filter_i_pred_le hN
              (fun i ↦ ((wBase c).1 (i, ⟨1, by omega⟩) / (coneDist m i.1 : ℝ)) ^ 2)
              (fun _ ↦ sq_nonneg _)
        _ ≤ 4 * Real.pi ^ 2 * traceEnergy c := sum_wBase_x_row_one_div_coneDist_sq_le hN c
    calc (gridStep N) ^ 2 * ∑ i : Fin (N + 1), diffYPos N (wCutVh hN c).y.val (i, 0) ^ 2
        = ∑ i : Fin (N + 1), (gridStep N) ^ 2 * diffYPos N (wCutVh hN c).y.val (i, 0) ^ 2 :=
          Finset.mul_sum _ _ _
      _ = ∑ i : Fin (N + 1), (wCutVh hN c).y.val (i, ⟨1, by omega⟩) ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ hid0 i
      _ ≤ ∑ i : Fin (N + 1), (2 * (wBase c).2 (i, ⟨1, by omega⟩) ^ 2 +
            if 2 ≤ i.1 ∧ i.1 ≤ N - 2 then
              288 * ((wBase c).1 (⟨i.1 - 1, by omega⟩, ⟨1, by omega⟩) /
                (coneDist m (i.1 - 1) : ℝ)) ^ 2
            else 0) := Finset.sum_le_sum fun i _ ↦ hbd0 i
      _ = 2 * ∑ i : Fin (N + 1), (wBase c).2 (i, ⟨1, by omega⟩) ^ 2 +
            288 * ∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 2 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
              ((wBase c).1 (⟨i.1 - 1, by omega⟩, ⟨1, by omega⟩) /
                (coneDist m (i.1 - 1) : ℝ)) ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter, ← Finset.mul_sum]
      _ ≤ 2 * (6 * Real.pi ^ 2 * traceEnergy c) + 288 * (4 * Real.pi ^ 2 * traceEnergy c) :=
          add_le_add (mul_le_mul_of_nonneg_left hsum_y1 (by norm_num))
            (mul_le_mul_of_nonneg_left hsum_x1 (by norm_num))
      _ = 1164 * Real.pi ^ 2 * traceEnergy c := by ring
  let R1 : Fin (N + 1) → Fin (N + 1) → ℝ := fun i j ↦
    if hj : j.1 < N then
      cutoffChi m i.1 (j.1 + 1) * ((wBase c).2 (i, ⟨j.1 + 1, by omega⟩) - (wBase c).2 (i, j))
    else 0
  let R2 : Fin (N + 1) → Fin (N + 1) → ℝ := fun i j ↦
    (cutoffChi m i.1 (j.1 + 1) - cutoffChi m i.1 j.1) * (wBase c).2 (i, j)
  let R3 : Fin (N + 1) → Fin (N + 1) → ℝ := fun i j ↦
    if hi : 0 < i.1 then
      (cutoffChi m i.1 (j.1 + 1) - cutoffChi m (i.1 - 1) (j.1 + 1)) *
        (if hj : j.1 < N then
          (wBase c).1 (⟨i.1 - 1, by omega⟩, ⟨j.1 + 1, by omega⟩)
         else 0)
    else 0
  let R4 : Fin (N + 1) → Fin (N + 1) → ℝ := fun i j ↦
    if hi : 0 < i.1 then
      ((cutoffChi m i.1 (j.1 + 1) - cutoffChi m i.1 j.1) -
        (cutoffChi m (i.1 - 1) (j.1 + 1) - cutoffChi m (i.1 - 1) j.1)) *
        (psiBase c (⟨i.1 - 1, by omega⟩, j) / gridStep N)
    else 0
  have hid : ∀ i j : Fin (N + 1), 2 ≤ i.1 → i.1 ≤ N - 2 → 1 ≤ j.1 → j.1 ≤ N - 2 →
      (gridStep N) ^ 2 * diffYPos N (wCutVh hN c).y.val (i, j) ^ 2 ≤
        4 * (R1 i j ^ 2 + R2 i j ^ 2 + R3 i j ^ 2 + R4 i j ^ 2) := by
    intro i j hi1 hi2 hj1 hj2
    have hj_lt : (i, j).2.1 < N := by dsimp only; omega
    rw [diffYPos_apply, dite_eq_left hj_lt, div_pow,
      mul_div_cancel₀ _ (sq_pos_of_pos (gridStep_pos N)).ne']
    have h1 := wCutVh_y_eq_prev hN c i ⟨j.1 + 1, by omega⟩ (by omega)
    have h0 := wCutVh_y_eq_prev hN c i j (by omega)
    have hpsi := psiBase_diff_y_eq c ⟨i.1 - 1, by omega⟩ ⟨j.1 + 1, by omega⟩
      (by dsimp only; omega)
    simp only [Nat.add_sub_cancel, Fin.eta] at hpsi
    have hval : (wCutVh hN c).y.val (i, ⟨j.1 + 1, by omega⟩) - (wCutVh hN c).y.val (i, j) =
        R1 i j + R2 i j - R3 i j + R4 i j := by
      dsimp only at h1 ⊢
      rw [h1, h0]
      dsimp only [R1, R2, R3, R4]
      rw [dite_eq_left hj_lt, dite_eq_left (by omega : 0 < i.1),
        dite_eq_left hj_lt, dite_eq_left (by omega : 0 < i.1)]
      have hps : psiBase c (⟨i.1 - 1, by omega⟩, ⟨j.1 + 1, by omega⟩) =
          psiBase c (⟨i.1 - 1, by omega⟩, j) -
            gridStep N * (wBase c).1 (⟨i.1 - 1, by omega⟩, ⟨j.1 + 1, by omega⟩) := by
        linarith
      rw [hps]
      have hm_eq : m = N - 1 := rfl
      field_simp [hh]
      ring
    rw [hval]
    exact sq_sum_four_pm_le _ _ _ _
  have hS1 : ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
      ∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 2 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
        R1 i j ^ 2 ≤ (3 * Real.pi ^ 2 / 2) * traceEnergy c := by
    have hpt : ∀ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
        ∀ i : Fin (N + 1),
        R1 i j ^ 2 ≤ (gridStep N) ^ 2 * diffYPos N (wBase c).2 (i, j) ^ 2 := by
      intro j hj i
      have hj' := (Finset.mem_filter.mp hj).2
      have hj_lt : (i, j).2.1 < N := by dsimp only; omega
      dsimp only [R1]
      rw [dite_eq_left hj_lt]
      have hchi0 := cutoffChi_nonneg m i.1 (j.1 + 1)
      have hchi1 := cutoffChi_le_one m i.1 (j.1 + 1)
      have hsq : cutoffChi m i.1 (j.1 + 1) ^ 2 ≤ 1 := by nlinarith
      rw [mul_pow, diffYPos_apply, dite_eq_left hj_lt, div_pow,
        mul_div_cancel₀ _ (sq_pos_of_pos (gridStep_pos N)).ne']
      exact mul_le_of_le_one_left (sq_nonneg _) hsq
    calc ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
            ∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 2 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
              R1 i j ^ 2
        ≤ ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
            ∑ i : Fin (N + 1), (gridStep N) ^ 2 * diffYPos N (wBase c).2 (i, j) ^ 2 :=
          Finset.sum_le_sum fun j hj ↦
            (Finset.sum_le_sum fun i _ ↦ hpt j hj i).trans
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
                by positivity)
      _ ≤ ∑ j : Fin (N + 1), ∑ i : Fin (N + 1),
            (gridStep N) ^ 2 * diffYPos N (wBase c).2 (i, j) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ by positivity
      _ = ‖diffYPos N (wBase c).2‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, DiscreteL2Space.inner_eq_sum,
            Fintype.sum_prod_type_right, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
      _ ≤ (3 * Real.pi ^ 2 / 2) * traceEnergy c := norm_diffYPos_wBase_y_sq_le hN c
  have hS2 : ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
      ∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 2 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
        R2 i j ^ 2 ≤ 54 * Real.pi ^ 2 * traceEnergy c := by
    have hpt : ∀ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
        ∀ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 2 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
        R2 i j ^ 2 ≤ 9 * ((wBase c).2 (i, j) / (j.1 : ℝ)) ^ 2 := by
      intro j hj i hi
      have hj' := (Finset.mem_filter.mp hj).2
      have hi' := (Finset.mem_filter.mp hi).2
      dsimp only [R2]
      have hchi := abs_cutoffChi_sub_y_le_j hm3 (by omega : 1 ≤ i.1)
        (by have hm_eq : m = N - 1 := rfl; omega) hj'.1
      rw [mul_pow, ← sq_abs (cutoffChi m i.1 (j.1 + 1) - cutoffChi m i.1 j.1)]
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hchi 2
      calc |cutoffChi m i.1 (j.1 + 1) - cutoffChi m i.1 j.1| ^ 2 * (wBase c).2 (i, j) ^ 2
          ≤ (3 / (j.1 : ℝ)) ^ 2 * (wBase c).2 (i, j) ^ 2 :=
            mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
        _ = 9 * ((wBase c).2 (i, j) / (j.1 : ℝ)) ^ 2 := by ring
    calc ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
            ∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 2 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
              R2 i j ^ 2
        ≤ 9 * ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
            ∑ i : Fin (N + 1), ((wBase c).2 (i, j) / (j.1 : ℝ)) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [Finset.mul_sum]
          exact (Finset.sum_le_sum fun i hi ↦ hpt j hj i hi).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ ↦ by positivity)
      _ ≤ 9 * (6 * Real.pi ^ 2 * traceEnergy c) :=
          mul_le_mul_of_nonneg_left (sum_wBase_y_div_j_sq_le hN c) (by norm_num)
      _ = 54 * Real.pi ^ 2 * traceEnergy c := by ring
  have hS3 : ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
      ∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 2 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
        R3 i j ^ 2 ≤ 1152 * Real.pi ^ 2 * traceEnergy c := by
    have hpt : ∀ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
        ∀ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 2 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
        R3 i j ^ 2 ≤
          if j.1 ≤ N - 3 then
            144 * ((wBase c).1 (⟨i.1 - 1, by omega⟩, ⟨min (j.1 + 1) N, by omega⟩) /
              (coneDist m (i.1 - 1) : ℝ)) ^ 2
          else 0 := by
      intro j hj i hi
      have hj' := (Finset.mem_filter.mp hj).2
      have hi' := (Finset.mem_filter.mp hi).2
      dsimp only [R3]
      rw [dite_eq_left (by omega : 0 < i.1), dite_eq_left (by omega : j.1 < N)]
      by_cases hj3 : j.1 ≤ N - 3
      · simp only [hj3, ↓reduceIte]
        have hj_min : (⟨j.1 + 1, by omega⟩ : Fin (N + 1)) =
            ⟨min (j.1 + 1) N, by omega⟩ := Fin.ext (by simp; omega)
        rw [← hj_min]
        have hchi := (abs_cutoffChi_sub_x_le hm3 (by omega : 1 ≤ i.1 - 1)
          (by have hm_eq : m = N - 1 := rfl; omega) (by omega : 1 ≤ j.1 + 1)).1
        have hieq : i.1 - 1 + 1 = i.1 := by omega
        rw [hieq] at hchi
        rw [mul_pow, ← sq_abs (cutoffChi m i.1 (j.1 + 1) - cutoffChi m (i.1 - 1) (j.1 + 1))]
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hchi 2
        calc |cutoffChi m i.1 (j.1 + 1) - cutoffChi m (i.1 - 1) (j.1 + 1)| ^ 2 *
              (wBase c).1 (⟨i.1 - 1, by omega⟩, ⟨j.1 + 1, by omega⟩) ^ 2
            ≤ (12 / (coneDist m (i.1 - 1) : ℝ)) ^ 2 *
                (wBase c).1 (⟨i.1 - 1, by omega⟩, ⟨j.1 + 1, by omega⟩) ^ 2 :=
              mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
          _ = 144 * ((wBase c).1 (⟨i.1 - 1, by omega⟩, ⟨j.1 + 1, by omega⟩) /
                (coneDist m (i.1 - 1) : ℝ)) ^ 2 := by ring
      · simp only [hj3, ↓reduceIte]
        have hge : N - 1 ≤ (⟨j.1 + 1, by omega⟩ : Fin (N + 1)).1 := by simp; omega
        rw [wBase_x_of_ge_pred hN c _ _ hge, mul_zero, zero_pow two_ne_zero]
    calc ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
            ∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 2 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
              R3 i j ^ 2
        ≤ ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
            if j.1 ≤ N - 3 then
              144 * ∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 2 ≤ i.1 ∧ i.1 ≤ N - 2)
                Finset.univ,
                ((wBase c).1 (⟨i.1 - 1, by omega⟩, ⟨min (j.1 + 1) N, by omega⟩) /
                  (coneDist m (i.1 - 1) : ℝ)) ^ 2
            else 0 := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          by_cases hj3 : j.1 ≤ N - 3
          · simp only [hj3, ↓reduceIte, Finset.mul_sum]
            exact Finset.sum_le_sum fun i hi ↦ (hpt j hj i hi).trans (by simp [hj3])
          · simp only [hj3, ↓reduceIte]
            calc ∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 2 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
                    R3 i j ^ 2
                ≤ ∑ _i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 2 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
                    (0 : ℝ) := Finset.sum_le_sum fun i hi ↦ (hpt j hj i hi).trans (by simp [hj3])
              _ = 0 := Finset.sum_const_zero
      _ = 144 * ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 3) Finset.univ,
            ∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 2 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
              ((wBase c).1 (⟨i.1 - 1, by omega⟩, ⟨min (j.1 + 1) N, by omega⟩) /
                (coneDist m (i.1 - 1) : ℝ)) ^ 2 := by
          rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases h1 : 1 ≤ j.1 ∧ j.1 ≤ N - 2 <;> by_cases h2 : 1 ≤ j.1 ∧ j.1 ≤ N - 3
          · simp [h1, h2]
          · have : ¬(j.1 ≤ N - 3) := by omega
            simp [h1, this]
          · omega
          · simp [h1, h2]
      _ ≤ 144 * ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 3) Finset.univ,
            ∑ i : Fin (N + 1),
              ((wBase c).1 (i, ⟨min (j.1 + 1) N, by omega⟩) / (coneDist m i.1 : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ sum_filter_i_pred_le hN
            (fun i ↦ ((wBase c).1 (i, ⟨min (j.1 + 1) N, by omega⟩) / (coneDist m i.1 : ℝ)) ^ 2)
            (fun _ ↦ sq_nonneg _)) (by norm_num)
      _ ≤ 144 * ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
            ∑ i : Fin (N + 1), ((wBase c).1 (i, j) / (coneDist m i.1 : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left (sum_filter_j_succ_le hN
            (fun j ↦ ∑ i : Fin (N + 1), ((wBase c).1 (i, j) / (coneDist m i.1 : ℝ)) ^ 2)
            (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (by norm_num)
      _ ≤ 144 * (8 * Real.pi ^ 2 * traceEnergy c) :=
          mul_le_mul_of_nonneg_left (sum_wBase_x_div_coneDist_sq_le hN c) (by norm_num)
      _ = 1152 * Real.pi ^ 2 * traceEnergy c := by ring
  have hS4 : ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
      ∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 2 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
        R4 i j ^ 2 ≤ 34080768 * Real.pi ^ 2 * traceEnergy c := by
    have hpt : ∀ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
        ∀ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 2 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
        R4 i j ^ 2 ≤ 1065024 * (psiBase c (⟨i.1 - 1, by omega⟩, j) /
          (gridStep N * (coneDist m (i.1 - 1) : ℝ) * (j.1 : ℝ))) ^ 2 := by
      intro j hj i hi
      have hj' := (Finset.mem_filter.mp hj).2
      have hi' := (Finset.mem_filter.mp hi).2
      dsimp only [R4]
      rw [dite_eq_left (by omega : 0 < i.1)]
      have hchi := abs_cutoffChi_mixed_diff_le hm3 (by omega : 1 ≤ i.1 - 1)
        (by have hm_eq : m = N - 1 := rfl; omega) hj'.1
      have hieq : i.1 - 1 + 1 = i.1 := by omega
      rw [hieq] at hchi
      rw [mul_pow, ← sq_abs ((cutoffChi m i.1 (j.1 + 1) - cutoffChi m i.1 j.1) -
        (cutoffChi m (i.1 - 1) (j.1 + 1) - cutoffChi m (i.1 - 1) j.1))]
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hchi 2
      calc |cutoffChi m i.1 (j.1 + 1) - cutoffChi m i.1 j.1 -
            (cutoffChi m (i.1 - 1) (j.1 + 1) - cutoffChi m (i.1 - 1) j.1)| ^ 2 *
            (psiBase c (⟨i.1 - 1, by omega⟩, j) / gridStep N) ^ 2
          ≤ (1032 / ((coneDist m (i.1 - 1) : ℝ) * (j.1 : ℝ))) ^ 2 *
              (psiBase c (⟨i.1 - 1, by omega⟩, j) / gridStep N) ^ 2 :=
            mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
        _ = 1065024 * (psiBase c (⟨i.1 - 1, by omega⟩, j) /
              (gridStep N * (coneDist m (i.1 - 1) : ℝ) * (j.1 : ℝ))) ^ 2 := by ring
    calc ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
            ∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 2 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
              R4 i j ^ 2
        ≤ 1065024 * ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2)
            Finset.univ, ∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 2 ≤ i.1 ∧ i.1 ≤ N - 2)
              Finset.univ, (psiBase c (⟨i.1 - 1, by omega⟩, j) /
                (gridStep N * (coneDist m (i.1 - 1) : ℝ) * (j.1 : ℝ))) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun i hi ↦ hpt j hj i hi
      _ ≤ 1065024 * ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2)
            Finset.univ, ∑ i : Fin (N + 1),
              (psiBase c (i, j) / (gridStep N * (coneDist m i.1 : ℝ) * (j.1 : ℝ))) ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ sum_filter_i_pred_le hN
            (fun i ↦ (psiBase c (i, j) / (gridStep N * (coneDist m i.1 : ℝ) * (j.1 : ℝ))) ^ 2)
            (fun _ ↦ sq_nonneg _)) (by norm_num)
      _ ≤ 1065024 * (32 * Real.pi ^ 2 * traceEnergy c) :=
          mul_le_mul_of_nonneg_left (sum_psiBase_div_coneDist_mul_j_sq_le hN c) (by norm_num)
      _ = 34080768 * Real.pi ^ 2 * traceEnergy c := by ring
  have hrows_pos :
      ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
        ∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 2 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
          (gridStep N) ^ 2 * diffYPos N (wCutVh hN c).y.val (i, j) ^ 2 ≤
      136327902 * Real.pi ^ 2 * traceEnergy c := by
    calc ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
            ∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 2 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
              (gridStep N) ^ 2 * diffYPos N (wCutVh hN c).y.val (i, j) ^ 2
        ≤ ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
            ∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 2 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
              4 * (R1 i j ^ 2 + R2 i j ^ 2 + R3 i j ^ 2 + R4 i j ^ 2) :=
          Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun i hi ↦
            hid i j (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hi).2.2
              (Finset.mem_filter.mp hj).2.1 (Finset.mem_filter.mp hj).2.2
      _ = 4 * ((∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
                ∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 2 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
                  R1 i j ^ 2) +
              (∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
                ∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 2 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
                  R2 i j ^ 2) +
              (∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
                ∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 2 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
                  R3 i j ^ 2) +
              (∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
                ∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 2 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
                  R4 i j ^ 2)) := by
          simp only [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ 4 * ((3 * Real.pi ^ 2 / 2) * traceEnergy c + 54 * Real.pi ^ 2 * traceEnergy c +
            1152 * Real.pi ^ 2 * traceEnergy c + 34080768 * Real.pi ^ 2 * traceEnergy c) :=
          mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add hS1 hS2) hS3) hS4)
            (by norm_num)
      _ = 136327902 * Real.pi ^ 2 * traceEnergy c := by ring
  rw [hsplit_j]
  linarith

/-- Mesh-uniform $x$-derivative $L^2_h$ stability bound for `(wCutVh hN c).y`. -/
theorem norm_diffXPos_wCut_y_sq_le {N : ℕ} [NeZero N] (hN : 4 ≤ N) (c : Fin (N - 2) → ℝ) :
    ‖diffXPos N (wCutVh hN c).y.val‖ ^ 2 ≤
      12 * Real.pi ^ 4 * traceEnergy c + 319400064 * Real.pi ^ 2 * traceEnergy c := by
  let m := N - 1
  have hm3 : 3 ≤ m := by omega
  have hh : gridStep N ≠ 0 := gridStep_ne_zero N
  rw [← real_inner_self_eq_norm_sq, DiscreteL2Space.inner_eq_sum, Fintype.sum_prod_type_right]
  have hfilt : (gridStep N) ^ 2 * ∑ j : Fin (N + 1), ∑ i : Fin (N + 1),
      diffXPos N (wCutVh hN c).y.val (i, j) * diffXPos N (wCutVh hN c).y.val (i, j) =
      ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
        ∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 1 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
          (gridStep N) ^ 2 * diffXPos N (wCutVh hN c).y.val (i, j) ^ 2 := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : 1 ≤ j.1 ∧ j.1 ≤ N - 2
    · simp only [hj, and_self, ↓reduceIte, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : 1 ≤ i.1 ∧ i.1 ≤ N - 2
      · simp only [hi, and_self, ↓reduceIte]
        ring
      · simp only [hi, ↓reduceIte]
        have hdz : diffXPos N (wCutVh hN c).y.val (i, j) = 0 := by
          rw [diffXPos_apply]
          split_ifs with hilt
          · by_cases hi0 : i.1 = 0
            · rw [wCutVh_y_eq_zero_of hN c _ j (Or.inl (by dsimp only; omega)),
                wCutVh_y_eq_zero_of hN c _ j (Or.inl (by omega)), sub_self, zero_div]
            · rw [wCutVh_y_eq_zero_of hN c _ j (Or.inr (Or.inl (by dsimp only; omega))),
                wCutVh_y_eq_zero_of hN c _ j (Or.inr (Or.inl (by omega))), sub_self, zero_div]
          · rfl
        rw [hdz, mul_zero, mul_zero]
    · simp only [hj, ↓reduceIte]
      have hz : ∑ i : Fin (N + 1), diffXPos N (wCutVh hN c).y.val (i, j) *
          diffXPos N (wCutVh hN c).y.val (i, j) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hdz : diffXPos N (wCutVh hN c).y.val (i, j) = 0 := by
          rw [diffXPos_apply]
          split_ifs with hilt
          · by_cases hj0 : j.1 = 0
            · rw [wCutVh_y_eq_zero_of hN c _ j (Or.inr (Or.inr (Or.inl hj0))),
                wCutVh_y_eq_zero_of hN c _ j (Or.inr (Or.inr (Or.inl hj0))), sub_self, zero_div]
            · rw [wCutVh_y_eq_zero_of hN c _ j (Or.inr (Or.inr (Or.inr (by omega)))),
                wCutVh_y_eq_zero_of hN c _ j (Or.inr (Or.inr (Or.inr (by omega)))),
                sub_self, zero_div]
          · rfl
        rw [hdz, mul_zero]
      rw [hz, mul_zero]
  let X1 : Fin (N + 1) → Fin (N + 1) → ℝ := fun i j ↦
    if hi : i.1 < N then
      cutoffChi m (i.1 + 1) j.1 * ((wBase c).2 (⟨i.1 + 1, by omega⟩, j) - (wBase c).2 (i, j))
    else 0
  let X2 : Fin (N + 1) → Fin (N + 1) → ℝ := fun i j ↦
    (cutoffChi m (i.1 + 1) j.1 - cutoffChi m (i.1 - 1) j.1) * (wBase c).2 (i, j)
  let X3 : Fin (N + 1) → Fin (N + 1) → ℝ := fun i j ↦
    (cutoffChi m (i.1 + 1) j.1 - 2 * cutoffChi m i.1 j.1 + cutoffChi m (i.1 - 1) j.1) *
      (psiBase c (i, j) / gridStep N)
  have hid : ∀ i j : Fin (N + 1), 1 ≤ i.1 → i.1 ≤ N - 2 →
      (gridStep N) ^ 2 * diffXPos N (wCutVh hN c).y.val (i, j) ^ 2 ≤
        3 * (X1 i j ^ 2 + X2 i j ^ 2 + X3 i j ^ 2) := by
    intro i j hi1 hi2
    have hi_lt : (i, j).1.1 < N := by dsimp only; omega
    rw [diffXPos_apply, dite_eq_left hi_lt, div_pow,
      mul_div_cancel₀ _ (sq_pos_of_pos (gridStep_pos N)).ne']
    have h1 := wCutVh_y_eq_prev hN c ⟨i.1 + 1, by omega⟩ j (by dsimp only; omega)
    have h0 := wCutVh_y_eq_curr hN c i j hi1
    simp only [Nat.add_sub_cancel] at h1
    have hval : (wCutVh hN c).y.val (⟨i.1 + 1, by omega⟩, j) - (wCutVh hN c).y.val (i, j) =
        X1 i j + X2 i j + X3 i j := by
      rw [h1, h0]
      dsimp only [X1, X2, X3]
      rw [dite_eq_left hi_lt]
      have hm_eq : m = N - 1 := rfl
      ring
    rw [hval]
    exact sq_sum_three_add_le _ _ _
  have hS1 : ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
      ∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 1 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
        X1 i j ^ 2 ≤ 4 * Real.pi ^ 4 * traceEnergy c := by
    have hpt : ∀ j : Fin (N + 1),
        ∀ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 1 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
        X1 i j ^ 2 ≤ (gridStep N) ^ 2 * diffXPos N (wBase c).2 (i, j) ^ 2 := by
      intro j i hi
      have hi' := (Finset.mem_filter.mp hi).2
      have hi_lt : (i, j).1.1 < N := by dsimp only; omega
      dsimp only [X1]
      rw [dite_eq_left hi_lt]
      have hchi0 := cutoffChi_nonneg m (i.1 + 1) j.1
      have hchi1 := cutoffChi_le_one m (i.1 + 1) j.1
      have hsq : cutoffChi m (i.1 + 1) j.1 ^ 2 ≤ 1 := by nlinarith
      rw [mul_pow, diffXPos_apply, dite_eq_left hi_lt, div_pow,
        mul_div_cancel₀ _ (sq_pos_of_pos (gridStep_pos N)).ne']
      exact mul_le_of_le_one_left (sq_nonneg _) hsq
    calc ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
            ∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 1 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
              X1 i j ^ 2
        ≤ ∑ j : Fin (N + 1),
            ∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 1 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
              (gridStep N) ^ 2 * diffXPos N (wBase c).2 (i, j) ^ 2 :=
          (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i hi ↦ hpt j i hi).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
              Finset.sum_nonneg fun _ _ ↦ by positivity)
      _ = (gridStep N) ^ 2 * ∑ j : Fin (N + 1),
            ∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 1 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
              diffXPos N (wBase c).2 (i, j) ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ 4 * Real.pi ^ 4 * traceEnergy c := interior_diffXPos_wBase_y_sq_le hN c
  have hS2 : ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
      ∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 1 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
        X2 i j ^ 2 ≤ 3456 * Real.pi ^ 2 * traceEnergy c := by
    have hpt : ∀ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
        ∀ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 1 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
        X2 i j ^ 2 ≤ 576 * ((wBase c).2 (i, j) / (j.1 : ℝ)) ^ 2 := by
      intro j hj i hi
      have hj' := (Finset.mem_filter.mp hj).2
      have hi' := (Finset.mem_filter.mp hi).2
      dsimp only [X2]
      have hchi := abs_cutoffChi_succ_sub_pred_x_le_j hm3 hi'.1
        (by have hm_eq : m = N - 1 := rfl; omega) hj'.1
      rw [mul_pow, ← sq_abs (cutoffChi m (i.1 + 1) j.1 - cutoffChi m (i.1 - 1) j.1)]
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hchi 2
      calc |cutoffChi m (i.1 + 1) j.1 - cutoffChi m (i.1 - 1) j.1| ^ 2 * (wBase c).2 (i, j) ^ 2
          ≤ (24 / (j.1 : ℝ)) ^ 2 * (wBase c).2 (i, j) ^ 2 :=
            mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
        _ = 576 * ((wBase c).2 (i, j) / (j.1 : ℝ)) ^ 2 := by ring
    calc ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
            ∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 1 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
              X2 i j ^ 2
        ≤ 576 * ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
            ∑ i : Fin (N + 1), ((wBase c).2 (i, j) / (j.1 : ℝ)) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [Finset.mul_sum]
          exact (Finset.sum_le_sum fun i hi ↦ hpt j hj i hi).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
              by positivity)
      _ ≤ 576 * (6 * Real.pi ^ 2 * traceEnergy c) :=
          mul_le_mul_of_nonneg_left (sum_wBase_y_div_j_sq_le hN c) (by norm_num)
      _ = 3456 * Real.pi ^ 2 * traceEnergy c := by ring
  have hS3 : ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
      ∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 1 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
        X3 i j ^ 2 ≤ 106463232 * Real.pi ^ 2 * traceEnergy c := by
    have hpt : ∀ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
        ∀ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 1 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
        X3 i j ^ 2 ≤
          3326976 * (psiBase c (i, j) / (gridStep N * (coneDist m i.1 : ℝ) * (j.1 : ℝ))) ^ 2 := by
      intro j hj i hi
      have hj' := (Finset.mem_filter.mp hj).2
      have hi' := (Finset.mem_filter.mp hi).2
      dsimp only [X3]
      have hchi := abs_cutoffChi_second_diff_x_le hm3 hi'.1
        (by have hm_eq : m = N - 1 := rfl; omega) hj'.1
      rw [mul_pow, ← sq_abs (cutoffChi m (i.1 + 1) j.1 - 2 * cutoffChi m i.1 j.1 +
        cutoffChi m (i.1 - 1) j.1)]
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hchi 2
      calc |cutoffChi m (i.1 + 1) j.1 - 2 * cutoffChi m i.1 j.1 + cutoffChi m (i.1 - 1) j.1| ^ 2 *
            (psiBase c (i, j) / gridStep N) ^ 2
          ≤ (1824 / ((coneDist m i.1 : ℝ) * (j.1 : ℝ))) ^ 2 *
              (psiBase c (i, j) / gridStep N) ^ 2 :=
            mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
        _ = 3326976 * (psiBase c (i, j) /
              (gridStep N * (coneDist m i.1 : ℝ) * (j.1 : ℝ))) ^ 2 := by ring
    calc ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
            ∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 1 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
              X3 i j ^ 2
        ≤ 3326976 * ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2)
            Finset.univ, ∑ i : Fin (N + 1),
              (psiBase c (i, j) / (gridStep N * (coneDist m i.1 : ℝ) * (j.1 : ℝ))) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [Finset.mul_sum]
          exact (Finset.sum_le_sum fun i hi ↦ hpt j hj i hi).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
              by positivity)
      _ ≤ 3326976 * (32 * Real.pi ^ 2 * traceEnergy c) :=
          mul_le_mul_of_nonneg_left (sum_psiBase_div_coneDist_mul_j_sq_le hN c) (by norm_num)
      _ = 106463232 * Real.pi ^ 2 * traceEnergy c := by ring
  rw [hfilt]
  calc ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
          ∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 1 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
            (gridStep N) ^ 2 * diffXPos N (wCutVh hN c).y.val (i, j) ^ 2
      ≤ ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
          ∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 1 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
            3 * (X1 i j ^ 2 + X2 i j ^ 2 + X3 i j ^ 2) :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i hi ↦
          hid i j (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hi).2.2
    _ = 3 * ((∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
              ∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 1 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
                X1 i j ^ 2) +
            (∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
              ∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 1 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
                X2 i j ^ 2) +
            (∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
              ∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 1 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
                X3 i j ^ 2)) := by
        simp only [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ 3 * (4 * Real.pi ^ 4 * traceEnergy c + 3456 * Real.pi ^ 2 * traceEnergy c +
          106463232 * Real.pi ^ 2 * traceEnergy c) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add hS1 hS2) hS3) (by norm_num)
    _ = 12 * Real.pi ^ 4 * traceEnergy c + 319400064 * Real.pi ^ 2 * traceEnergy c := by ring

end Papers.arxiv_2604_15398

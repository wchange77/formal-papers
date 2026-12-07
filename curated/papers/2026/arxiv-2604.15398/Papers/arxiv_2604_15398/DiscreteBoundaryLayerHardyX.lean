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

public import Papers.arxiv_2604_15398.DiscreteBoundaryLayerField

/-!
# Horizontal and Streamfunction Hardy Bounds for Base Boundary Layer

This module establishes the mesh-uniform $H^1$ and two-sided Hardy-weighted bounds for the
horizontal component `(wBase c).1` and streamfunction `psiBase c` of the un-cutoff boundary-layer
curl field.

## Main declarations

* `Papers.arxiv_2604_15398.norm_diffXPos_wBase_x_sq_le`:
  $\|\nabla_{x+} w_{\mathrm{base}}^x\|_h^2 \le \pi^2 E(c)$.
* `Papers.arxiv_2604_15398.sum_wBase_x_div_coneDist_sq_le`:
  two-sided Hardy-weighted bulk $L_2$ estimate on `(wBase c).1`.
* `Papers.arxiv_2604_15398.sum_wBase_x_row_one_div_coneDist_sq_le`:
  two-sided Hardy-weighted estimate along the trace row $j = 1$.
* `Papers.arxiv_2604_15398.interior_diffYPos_wBase_x_sq_le`:
  interior vertical gradient bound for `(wBase c).1` over $1 \le j \le N - 2$.
* `Papers.arxiv_2604_15398.sum_psiBase_div_coneDist_mul_j_sq_le`:
  joint 2D Hardy-weighted $L_2$ estimate for `psiBase c / (h * d_i * j)`.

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

private lemma sum_step_diff_x_row_sq {N : ℕ} (hN : 4 ≤ N) (b : Fin (N - 2) → ℝ) :
    ∑ i : Fin (N - 1),
      ((∑ k : Fin (N - 2), b k * sinMode (N - 1) (k.1 + 1) (i.1 + 1)) -
        (∑ k : Fin (N - 2), b k * sinMode (N - 1) (k.1 + 1) i.1)) ^ 2 =
      (((N - 1 : ℕ) : ℝ) / 2) *
        ∑ k : Fin (N - 2), (b k * sinHalfFreq (N - 1) (k.1 + 1)) ^ 2 := by
  let m := N - 1
  have hm2 : 2 ≤ m := by omega
  have hterm : ∀ i : ℕ,
      (∑ k : Fin (N - 2), b k * sinMode m (k.1 + 1) (i + 1)) -
        (∑ k : Fin (N - 2), b k * sinMode m (k.1 + 1) i) =
      ∑ k : Fin (m - 1), (b ⟨k.1, by omega⟩ * sinHalfFreq m (k.1 + 1)) *
        cosMode m (k.1 + 1) i := by
    intro i
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hdiff := sinMode_succ_sub (by omega : m ≠ 0) (k.1 + 1) i
    calc b k * sinMode m (k.1 + 1) (i + 1) - b k * sinMode m (k.1 + 1) i
        = b k * (sinMode m (k.1 + 1) (i + 1) - sinMode m (k.1 + 1) i) := by ring
      _ = b k * (sinHalfFreq m (k.1 + 1) * cosMode m (k.1 + 1) i) := by rw [hdiff]
      _ = (b k * sinHalfFreq m (k.1 + 1)) * cosMode m (k.1 + 1) i := by ring
  have hcongr_sum :
      ∑ i : Fin (N - 1),
        ((∑ k : Fin (N - 2), b k * sinMode (N - 1) (k.1 + 1) (i.1 + 1)) -
          (∑ k : Fin (N - 2), b k * sinMode (N - 1) (k.1 + 1) i.1)) ^ 2 =
      ∑ i : Fin m,
        (∑ k : Fin (m - 1), (b ⟨k.1, by omega⟩ * sinHalfFreq m (k.1 + 1)) *
          cosMode m (k.1 + 1) i.1) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hterm i.1]
  rw [hcongr_sum]
  exact sum_cosMode_succ_expansion_sq hm2 _

private lemma norm_diffXPos_wBase_x_row_eq {N : ℕ} [NeZero N] (hN : 4 ≤ N) (c : Fin (N - 2) → ℝ)
    (j : Fin (N + 1)) :
    (gridStep N) ^ 2 * ∑ i : Fin (N + 1),
        diffXPos N (wBase c).1 (i, j) * diffXPos N (wBase c).1 (i, j) =
      ∑ i : Fin (N - 1),
        ((wBase c).1 (⟨i.1 + 1, by omega⟩, j) - (wBase c).1 (⟨i.1, by omega⟩, j)) ^ 2 := by
  let m := N - 1
  have hfilt : ∑ i : Fin (N + 1),
      diffXPos N (wBase c).1 (i, j) * diffXPos N (wBase c).1 (i, j) =
      ∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ i.1 < m) Finset.univ,
        diffXPos N (wBase c).1 (i, j) * diffXPos N (wBase c).1 (i, j) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i.1 < m
    · simp [hi]
    · simp only [hi, ↓reduceIte]
      have hdz : diffXPos N (wBase c).1 (i, j) = 0 := by
        rw [diffXPos_apply]
        split_ifs with hilt
        · have hm_eq : m = N - 1 := rfl
          have hilt' : i.1 < N := hilt
          have hi_eq : i.1 = N - 1 := by omega
          have hlo : (wBase c).1 (i, j) = 0 := by
            rw [show i = ⟨N - 1, by omega⟩ from Fin.ext hi_eq, wBase_x_col_pred hN]
          have hhi : (wBase c).1 (⟨i.1 + 1, by omega⟩, j) = 0 := by
            have heq : (⟨i.1 + 1, by omega⟩ : Fin (N + 1)) = Fin.last N :=
              Fin.ext (by simp [hi_eq]; omega)
            rw [heq, wBase_x_col_last]
          rw [hhi, hlo, sub_self, zero_div]
        · rfl
      rw [hdz, mul_zero]
  rw [hfilt, Finset.mul_sum]
  refine Finset.sum_bij (fun (i : Fin (N + 1)) hi ↦
      (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin (N - 1)))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun i _ ↦ ⟨⟨i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩,
      Fin.ext rfl⟩)
    (fun i hi ↦ ?_)
  have hi' := (Finset.mem_filter.mp hi).2
  have hilt : i.1 < N := by dsimp only [m] at hi'; omega
  rw [diffXPos_apply, dite_eq_left hilt, ← sq, div_pow,
    mul_div_cancel₀ _ (sq_pos_of_pos (gridStep_pos N)).ne']

private lemma norm_diffXPos_wBase_x_eq_filter {N : ℕ} [NeZero N] (hN : 4 ≤ N)
    (c : Fin (N - 2) → ℝ) :
    ‖diffXPos N (wBase c).1‖ ^ 2 =
      ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
        ∑ i : Fin (N - 1),
          ((wBase c).1 (⟨i.1 + 1, by omega⟩, j) - (wBase c).1 (⟨i.1, by omega⟩, j)) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, DiscreteL2Space.inner_eq_sum, Fintype.sum_prod_type_right,
    Finset.mul_sum]
  have hfilt : ∑ j : Fin (N + 1), (gridStep N) ^ 2 * ∑ i : Fin (N + 1),
      diffXPos N (wBase c).1 (i, j) * diffXPos N (wBase c).1 (i, j) =
      ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
        (gridStep N) ^ 2 * ∑ i : Fin (N + 1),
          diffXPos N (wBase c).1 (i, j) * diffXPos N (wBase c).1 (i, j) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : 1 ≤ j.1 ∧ j.1 ≤ N - 2
    · simp [hj]
    · simp only [hj, ↓reduceIte]
      suffices hz : ∀ i : Fin (N + 1), diffXPos N (wBase c).1 (i, j) = 0 by simp [hz]
      intro i
      rw [diffXPos_apply]
      split_ifs with hilt
      · have hzero : ∀ i' : Fin (N + 1), (wBase c).1 (i', j) = 0 := by
          intro i'
          by_cases hj0 : j.1 = 0
          · have hjeq : j = 0 := Fin.ext hj0
            rw [hjeq, wBase_x_row_zero]
          · exact wBase_x_of_ge_pred hN c i' j (by omega)
        rw [hzero _, hzero _, sub_self, zero_div]
      · rfl
  rw [hfilt]
  exact Finset.sum_congr rfl fun j _ ↦ norm_diffXPos_wBase_x_row_eq hN c j

private lemma sum_filter_fin_sub2_eq {N : ℕ} (hN : 4 ≤ N) (f : Fin (N + 1) → ℝ) :
    ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ, f j =
      ∑ j : Fin (N - 2), f ⟨j.1 + 1, by omega⟩ := by
  refine Finset.sum_bij (fun (j : Fin (N + 1)) hj ↦
      (⟨j.1 - 1, by have := (Finset.mem_filter.mp hj).2; omega⟩ : Fin (N - 2)))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun j₁ hj₁ j₂ hj₂ h ↦ by
      have h1 := (Finset.mem_filter.mp hj₁).2
      have h2 := (Finset.mem_filter.mp hj₂).2
      have := Fin.mk.inj h
      exact Fin.ext (by omega))
    (fun j _ ↦ ⟨⟨j.1 + 1, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
      Fin.ext (by dsimp only; omega)⟩)
    (fun j hj ↦ by
      have hj' := (Finset.mem_filter.mp hj).2
      congr 1
      exact Fin.ext (by dsimp only; omega))

theorem norm_diffXPos_wBase_x_sq_le {N : ℕ} [NeZero N] (hN : 4 ≤ N) (c : Fin (N - 2) → ℝ) :
    ‖diffXPos N (wBase c).1‖ ^ 2 ≤ Real.pi ^ 2 * traceEnergy c := by
  let m := N - 1
  have hm3 : 3 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  rw [norm_diffXPos_wBase_x_eq_filter hN c, sum_filter_fin_sub2_eq hN]
  have hrow_eq : ∀ j : Fin (N - 2),
      ∑ i : Fin (N - 1),
        ((wBase c).1 (⟨i.1 + 1, by omega⟩, ⟨j.1 + 1, by omega⟩) -
          (wBase c).1 (⟨i.1, by omega⟩, ⟨j.1 + 1, by omega⟩)) ^ 2 =
      ((m : ℝ) / 2) * ∑ k : Fin (N - 2),
        (c k * layerStep (layerDepth m (k.1 + 1)) (j.1 + 1) * sinHalfFreq m (k.1 + 1)) ^ 2 := by
    intro j
    have hcongr : ∀ i : Fin (N - 1),
        ((wBase c).1 (⟨i.1 + 1, by omega⟩, ⟨j.1 + 1, by omega⟩) -
          (wBase c).1 (⟨i.1, by omega⟩, ⟨j.1 + 1, by omega⟩)) ^ 2 =
        ((∑ k : Fin (N - 2), c k * layerStep (layerDepth m (k.1 + 1)) (j.1 + 1) *
            sinMode m (k.1 + 1) (i.1 + 1)) -
          (∑ k : Fin (N - 2), c k * layerStep (layerDepth m (k.1 + 1)) (j.1 + 1) *
            sinMode m (k.1 + 1) i.1)) ^ 2 := by
      intro i
      rw [wBase_x_eq, wBase_x_eq]
      have hc1 : 0 < (⟨j.1 + 1, by omega⟩ : Fin (N + 1)).1 ∧
          (⟨i.1 + 1, by omega⟩ : Fin (N + 1)).1 < N := by dsimp only; omega
      have hc0 : 0 < (⟨j.1 + 1, by omega⟩ : Fin (N + 1)).1 ∧
          (⟨i.1, by omega⟩ : Fin (N + 1)).1 < N := by dsimp only; omega
      simp only [hc1, hc0, and_self, ↓reduceIte]
      rfl
    rw [Finset.sum_congr rfl fun i _ ↦ hcongr i]
    exact sum_step_diff_x_row_sq hN (fun k ↦ c k * layerStep (layerDepth m (k.1 + 1)) (j.1 + 1))
  calc ∑ j : Fin (N - 2), ∑ i : Fin (N - 1),
          ((wBase c).1 (⟨i.1 + 1, by omega⟩, ⟨j.1 + 1, by omega⟩) -
            (wBase c).1 (⟨i.1, by omega⟩, ⟨j.1 + 1, by omega⟩)) ^ 2
      = ∑ j : Fin (N - 2), ((m : ℝ) / 2) * ∑ k : Fin (N - 2),
          (c k * layerStep (layerDepth m (k.1 + 1)) (j.1 + 1) * sinHalfFreq m (k.1 + 1)) ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ hrow_eq j
    _ = ((m : ℝ) / 2) * ∑ k : Fin (N - 2), c k ^ 2 * sinHalfFreq m (k.1 + 1) ^ 2 *
          ∑ j : Fin (N - 2), layerStep (layerDepth m (k.1 + 1)) (j.1 + 1) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
    _ ≤ ((m : ℝ) / 2) * ∑ k : Fin (N - 2), c k ^ 2 *
          (((k.1 + 1 : ℕ) : ℝ) * Real.pi / m) ^ 2 * (2 * (layerDepth m (k.1 + 1) : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
        have hsin_le : sinHalfFreq m (k.1 + 1) ^ 2 ≤
            (((k.1 + 1 : ℕ) : ℝ) * Real.pi / m) ^ 2 := by
          have h0 : 0 ≤ sinHalfFreq m (k.1 + 1) :=
            (sinHalfFreq_pos (by omega) (by have := k.2; dsimp only [m]; omega)).le
          exact pow_le_pow_left₀ h0 (sinHalfFreq_le (by omega)) 2
        have hstep_le : ∑ j : Fin (N - 2), layerStep (layerDepth m (k.1 + 1)) (j.1 + 1) ^ 2 ≤
            2 * (layerDepth m (k.1 + 1) : ℝ) := by
          have hsub : ∑ j : Fin (N - 2), layerStep (layerDepth m (k.1 + 1)) (j.1 + 1) ^ 2 ≤
              ∑ j ∈ Finset.range m, layerStep (layerDepth m (k.1 + 1)) j ^ 2 := by
            rw [← Fin.sum_univ_eq_sum_range (n := m)]
            rw [show m = (N - 2) + 1 by omega, Fin.sum_univ_succ]
            exact le_add_of_nonneg_left (sq_nonneg _)
          exact hsub.trans (sum_layerStep_sq_le_two_mul_layerDepth (layerDepth_pos _ _) m)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hsin_le (sq_nonneg _)) hstep_le
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
    _ ≤ ((m : ℝ) / 2) * ∑ k : Fin (N - 2), c k ^ 2 *
          (((k.1 + 1 : ℕ) : ℝ) * Real.pi / m) ^ 2 * (2 * ((m : ℝ) / ((k.1 + 1 : ℕ) : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
        have hL := layerDepth_le_div (m := m) (by omega : 1 ≤ k.1 + 1)
          (by have := k.2; have hm_eq : m = N - 1 := rfl; omega)
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL (by norm_num)) (by positivity)
    _ = Real.pi ^ 2 * traceEnergy c := by
        rw [traceEnergy_eq, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk_ne : ((k.1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
        field_simp [hm_ne, hk_ne]

private lemma row_wBase_x_div_coneDist_sq_le {N : ℕ} [NeZero N] (hN : 4 ≤ N)
    (c : Fin (N - 2) → ℝ) (j : Fin (N + 1)) :
    ∑ i : Fin (N + 1),
        ((wBase c).1 (i, j) / (coneDist (N - 1) i.1 : ℝ)) ^ 2 ≤
      8 * ∑ i : Fin (N - 1),
        ((wBase c).1 (⟨i.1 + 1, by omega⟩, j) - (wBase c).1 (⟨i.1, by omega⟩, j)) ^ 2 := by
  let m := N - 1
  let f : ℕ → ℝ := fun i ↦ if hi : i < N + 1 then (wBase c).1 (⟨i, hi⟩, j) else 0
  have hf0 : f 0 = 0 := by simp [f, wBase_x_col_zero]
  have hfm : f m = 0 := by
    have hm_lt : m < N + 1 := by dsimp only [m]; omega
    simp only [f, hm_lt, ↓reduceDIte]
    exact wBase_x_col_pred hN c j
  have hsum_i : ∑ i : Fin (N + 1),
      ((wBase c).1 (i, j) / (coneDist m i.1 : ℝ)) ^ 2 =
      ∑ i ∈ Finset.range (m + 1), (f i / (coneDist m i : ℝ)) ^ 2 := by
    rw [Fin.sum_univ_succAbove _ (Fin.last N)]
    have hlast : ((wBase c).1 (Fin.last N, j) /
        (coneDist m (Fin.last N).1 : ℝ)) ^ 2 = 0 := by
      rw [wBase_x_col_last, zero_div, zero_pow two_ne_zero]
    rw [hlast, zero_add]
    have hrng : ∑ i ∈ Finset.range (m + 1), (f i / (coneDist m i : ℝ)) ^ 2 =
        ∑ i : Fin (m + 1), (f i.1 / (coneDist m i.1 : ℝ)) ^ 2 :=
      (Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (f i / (coneDist m i : ℝ)) ^ 2) (m + 1)).symm
    rw [hrng]
    have hm_eq : m = N - 1 := rfl
    refine Finset.sum_bij (fun (i : Fin N) _ ↦ (⟨i.1, by omega⟩ : Fin (m + 1)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun i _ ↦ ⟨⟨i.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun i _ ↦ ?_)
    have hi_lt : i.1 < N + 1 := by omega
    dsimp only [f]
    rw [dite_eq_left hi_lt, Fin.succAbove_last]
    rfl
  have hdiff_i : ∑ i ∈ Finset.range m, (f (i + 1) - f i) ^ 2 =
      ∑ i : Fin (N - 1),
        ((wBase c).1 (⟨i.1 + 1, by omega⟩, j) - (wBase c).1 (⟨i.1, by omega⟩, j)) ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range (n := m) (f := fun i : ℕ ↦ (f (i + 1) - f i) ^ 2)]
    refine Finset.sum_congr rfl fun (i : Fin m) _ ↦ ?_
    have h1 : i.1 + 1 < N + 1 := by dsimp only [m] at *; omega
    have h0 : i.1 < N + 1 := by dsimp only [m] at *; omega
    dsimp only [f]
    rw [dite_eq_left h1, dite_eq_left h0]
  rw [hsum_i, ← hdiff_i]
  exact twoSidedHardy1D_le f hf0 hfm

theorem sum_wBase_x_div_coneDist_sq_le {N : ℕ} [NeZero N] (hN : 4 ≤ N) (c : Fin (N - 2) → ℝ) :
    ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
      ∑ i : Fin (N + 1), ((wBase c).1 (i, j) / (coneDist (N - 1) i.1 : ℝ)) ^ 2 ≤
      8 * Real.pi ^ 2 * traceEnergy c := by
  have h1 : ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
      ∑ i : Fin (N + 1), ((wBase c).1 (i, j) / (coneDist (N - 1) i.1 : ℝ)) ^ 2 ≤
      8 * ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
        ∑ i : Fin (N - 1),
          ((wBase c).1 (⟨i.1 + 1, by omega⟩, j) - (wBase c).1 (⟨i.1, by omega⟩, j)) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ row_wBase_x_div_coneDist_sq_le hN c j
  rw [← norm_diffXPos_wBase_x_eq_filter hN c] at h1
  exact h1.trans (by nlinarith [norm_diffXPos_wBase_x_sq_le hN c])

lemma sum_wBase_x_row_one_diff_sq_le {N : ℕ} [NeZero N] (hN : 4 ≤ N) (c : Fin (N - 2) → ℝ) :
    ∑ i : Fin (N - 1),
      ((wBase c).1 (⟨i.1 + 1, by omega⟩, ⟨1, by omega⟩) -
        (wBase c).1 (⟨i.1, by omega⟩, ⟨1, by omega⟩)) ^ 2 ≤
      (Real.pi ^ 2 / 2) * traceEnergy c := by
  let m := N - 1
  have hm3 : 3 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hcongr : ∀ i : Fin (N - 1),
      ((wBase c).1 (⟨i.1 + 1, by omega⟩, ⟨1, by omega⟩) -
        (wBase c).1 (⟨i.1, by omega⟩, ⟨1, by omega⟩)) ^ 2 =
      ((∑ k : Fin (N - 2), c k * sinMode m (k.1 + 1) (i.1 + 1)) -
        (∑ k : Fin (N - 2), c k * sinMode m (k.1 + 1) i.1)) ^ 2 := by
    intro i
    rw [wBase_x_row_one c _ (by dsimp only; omega), wBase_x_row_one c _ (by dsimp only; omega)]
  rw [Finset.sum_congr rfl fun i _ ↦ hcongr i, sum_step_diff_x_row_sq hN c]
  calc ((m : ℝ) / 2) * ∑ k : Fin (N - 2), (c k * sinHalfFreq m (k.1 + 1)) ^ 2
      ≤ ((m : ℝ) / 2) * ∑ k : Fin (N - 2),
          c k ^ 2 * (((k.1 + 1 : ℕ) : ℝ) * Real.pi / m) ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
        have hsin := sinHalfFreq_le (by omega : 0 < m) (k := k.1 + 1)
        have h0 : 0 ≤ sinHalfFreq m (k.1 + 1) :=
          (sinHalfFreq_pos (by omega) (by have := k.2; dsimp only [m]; omega)).le
        have hsq := pow_le_pow_left₀ h0 hsin 2
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    _ ≤ ((m : ℝ) / 2) * ∑ k : Fin (N - 2),
          c k ^ 2 * (((k.1 + 1 : ℕ) : ℝ) * Real.pi ^ 2 / m) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have hk_le : ((k.1 + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
          exact_mod_cast (by have := k.2; dsimp only [m]; omega : k.1 + 1 ≤ m)
        have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
        rw [div_pow, mul_pow, mul_div_assoc]
        calc ((k.1 + 1 : ℕ) : ℝ) ^ 2 * (Real.pi ^ 2 / (m : ℝ) ^ 2)
            = ((k.1 + 1 : ℕ) : ℝ) * (((k.1 + 1 : ℕ) : ℝ) / (m : ℝ)) * (Real.pi ^ 2 / (m : ℝ)) := by
              field_simp [hm_ne]
          _ ≤ ((k.1 + 1 : ℕ) : ℝ) * 1 * (Real.pi ^ 2 / (m : ℝ)) := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                ((div_le_one hm_pos).mpr hk_le) (by positivity)) (by positivity)
          _ = ((k.1 + 1 : ℕ) : ℝ) * Real.pi ^ 2 / (m : ℝ) := by ring
    _ = (Real.pi ^ 2 / 2) * traceEnergy c := by
        rw [traceEnergy_eq, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
        field_simp [hm_ne]

theorem sum_wBase_x_row_one_div_coneDist_sq_le {N : ℕ} [NeZero N] (hN : 4 ≤ N)
    (c : Fin (N - 2) → ℝ) :
    ∑ i : Fin (N + 1),
      ((wBase c).1 (i, ⟨1, by omega⟩) / (coneDist (N - 1) i.1 : ℝ)) ^ 2 ≤
      4 * Real.pi ^ 2 * traceEnergy c := by
  have h1 := row_wBase_x_div_coneDist_sq_le hN c ⟨1, by omega⟩
  have h2 := sum_wBase_x_row_one_diff_sq_le hN c
  linarith

theorem interior_diffYPos_wBase_x_sq_le {N : ℕ} [NeZero N] (hN : 4 ≤ N) (c : Fin (N - 2) → ℝ) :
    (gridStep N) ^ 2 * ∑ i : Fin (N + 1),
      ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
        diffYPos N (wBase c).1 (i, j) ^ 2 ≤
      32 * traceEnergy c := by
  let m := N - 1
  have hm3 : 3 ≤ m := by omega
  have hm2 : 2 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hrow_filt : ∀ j : Fin (N - 2),
      (gridStep N) ^ 2 * ∑ i : Fin (N + 1), diffYPos N (wBase c).1 (i, ⟨j.1 + 1, by omega⟩) ^ 2 =
      ∑ i : Fin (m - 1),
        ((wBase c).1 (⟨i.1 + 1, by omega⟩, ⟨j.1 + 2, by omega⟩) -
          (wBase c).1 (⟨i.1 + 1, by omega⟩, ⟨j.1 + 1, by omega⟩)) ^ 2 := by
    intro j
    have hfilt : ∑ i : Fin (N + 1), diffYPos N (wBase c).1 (i, ⟨j.1 + 1, by omega⟩) ^ 2 =
        ∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 1 ≤ i.1 ∧ i.1 < m) Finset.univ,
          diffYPos N (wBase c).1 (i, ⟨j.1 + 1, by omega⟩) ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : 1 ≤ i.1 ∧ i.1 < m
      · simp [hi]
      · simp only [hi, ↓reduceIte]
        have hzero : ∀ j' : Fin (N + 1), (wBase c).1 (i, j') = 0 := by
          intro j'
          have hcases : i.1 = 0 ∨ i.1 = N - 1 ∨ i.1 = N := by dsimp only [m] at hi; omega
          rcases hcases with h0 | hm1 | hN1
          · have hieq : i = 0 := Fin.ext h0
            rw [hieq, wBase_x_col_zero]
          · have hieq : i = ⟨N - 1, by omega⟩ := Fin.ext hm1
            rw [hieq, wBase_x_col_pred hN]
          · have hieq : i = Fin.last N := Fin.ext hN1
            rw [hieq, wBase_x_col_last]
        rw [diffYPos_apply, dite_eq_left (by omega : j.1 + 1 < N), hzero _, hzero _,
          sub_self, zero_div, zero_pow two_ne_zero]
    rw [hfilt, Finset.mul_sum]
    refine Finset.sum_bij (fun (i : Fin (N + 1)) hi ↦
        (⟨i.1 - 1, by have := (Finset.mem_filter.mp hi).2; omega⟩ : Fin (m - 1)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i₁ hi₁ i₂ hi₂ h ↦ by
        have h1 := (Finset.mem_filter.mp hi₁).2
        have h2 := (Finset.mem_filter.mp hi₂).2
        exact Fin.ext (by have := Fin.mk.inj h; omega))
      (fun i _ ↦ ⟨⟨i.1 + 1, by have := i.2; dsimp only [m] at *; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := i.2; dsimp only; omega⟩,
        Fin.ext (by dsimp only; omega)⟩)
      (fun i hi ↦ ?_)
    have hi' := (Finset.mem_filter.mp hi).2
    have hieq : i = ⟨(⟨i.1 - 1, by omega⟩ : Fin (m - 1)).1 + 1, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [diffYPos_apply, dite_eq_left (by omega : j.1 + 1 < N), div_pow,
      mul_div_cancel₀ _ (sq_pos_of_pos (gridStep_pos N)).ne', ← hieq]
  rw [Finset.sum_comm, Finset.mul_sum, sum_filter_fin_sub2_eq hN]
  have hcongr_sum : ∑ j : Fin (N - 2),
        (gridStep N) ^ 2 * ∑ i : Fin (N + 1),
          diffYPos N (wBase c).1 (i, ⟨j.1 + 1, by omega⟩) ^ 2 =
      ∑ j : Fin (N - 2), ∑ i : Fin (m - 1),
        ((wBase c).1 (⟨i.1 + 1, by omega⟩, ⟨j.1 + 2, by omega⟩) -
          (wBase c).1 (⟨i.1 + 1, by omega⟩, ⟨j.1 + 1, by omega⟩)) ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ hrow_filt j
  rw [hcongr_sum]
  have hrow : ∀ j : Fin (N - 2),
      ∑ i : Fin (m - 1),
        ((wBase c).1 (⟨i.1 + 1, by omega⟩, ⟨j.1 + 2, by omega⟩) -
          (wBase c).1 (⟨i.1 + 1, by omega⟩, ⟨j.1 + 1, by omega⟩)) ^ 2 =
      ((m : ℝ) / 2) * ∑ k : Fin (N - 2),
        (c k * (layerStep (layerDepth m (k.1 + 1)) (j.1 + 2) -
          layerStep (layerDepth m (k.1 + 1)) (j.1 + 1))) ^ 2 := by
    intro j
    have hcongr : ∀ i : Fin (m - 1),
        ((wBase c).1 (⟨i.1 + 1, by omega⟩, ⟨j.1 + 2, by omega⟩) -
          (wBase c).1 (⟨i.1 + 1, by omega⟩, ⟨j.1 + 1, by omega⟩)) ^ 2 =
        (∑ k : Fin (m - 1),
          (c ⟨k.1, by omega⟩ * (layerStep (layerDepth m (k.1 + 1)) (j.1 + 2) -
            layerStep (layerDepth m (k.1 + 1)) (j.1 + 1))) *
            sinMode m (k.1 + 1) (i.1 + 1)) ^ 2 := by
      intro i
      rw [wBase_x_eq, wBase_x_eq]
      have hm_eq : m = N - 1 := rfl
      have hc1 : 0 < (⟨j.1 + 2, by omega⟩ : Fin (N + 1)).1 ∧
          (⟨i.1 + 1, by omega⟩ : Fin (N + 1)).1 < N := by
        have := i.2; dsimp only; omega
      have hc0 : 0 < (⟨j.1 + 1, by omega⟩ : Fin (N + 1)).1 ∧
          (⟨i.1 + 1, by omega⟩ : Fin (N + 1)).1 < N := by
        have := i.2; dsimp only; omega
      simp only [hc1, hc0, and_self, ↓reduceIte]
      rw [← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    simp_rw [hcongr]
    exact sum_sinMode_expansion_sq hm2 _
  calc ∑ j : Fin (N - 2), ∑ i : Fin (m - 1),
          ((wBase c).1 (⟨i.1 + 1, by omega⟩, ⟨j.1 + 2, by omega⟩) -
            (wBase c).1 (⟨i.1 + 1, by omega⟩, ⟨j.1 + 1, by omega⟩)) ^ 2
      = ∑ j : Fin (N - 2), ((m : ℝ) / 2) * ∑ k : Fin (N - 2),
          (c k * (layerStep (layerDepth m (k.1 + 1)) (j.1 + 2) -
            layerStep (layerDepth m (k.1 + 1)) (j.1 + 1))) ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ hrow j
    _ = ((m : ℝ) / 2) * ∑ k : Fin (N - 2), c k ^ 2 *
          ∑ j : Fin (N - 2),
            (layerStep (layerDepth m (k.1 + 1)) (j.1 + 2) -
              layerStep (layerDepth m (k.1 + 1)) (j.1 + 1)) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
    _ ≤ ((m : ℝ) / 2) * ∑ k : Fin (N - 2), c k ^ 2 *
          (8 / (layerDepth m (k.1 + 1) : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        let L := layerDepth m (k.1 + 1)
        have hL : 1 ≤ L := layerDepth_pos m (k.1 + 1)
        have h2L : 2 * L ≤ m - 1 := two_mul_layerDepth_le hm3 (k.1 + 1)
        have htoIco : ∑ j : Fin (N - 2),
            (layerStep L (j.1 + 2) - layerStep L (j.1 + 1)) ^ 2 =
            ∑ j ∈ Finset.Ico 1 (2 * L + 1), (layerStep L (j + 1) - layerStep L j) ^ 2 := by
          have hfin_Ico : ∑ j : Fin (N - 2),
              (layerStep L (j.1 + 2) - layerStep L (j.1 + 1)) ^ 2 =
              ∑ j ∈ Finset.Ico 1 (N - 1), (layerStep L (j + 1) - layerStep L j) ^ 2 := by
            refine Finset.sum_bij (fun (j : Fin (N - 2)) _ ↦ j.1 + 1)
              (fun j _ ↦ Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
              (fun _ _ _ _ h ↦ Fin.ext (by omega))
              (fun j hj ↦ ⟨⟨j - 1, by have := Finset.mem_Ico.mp hj; omega⟩,
                Finset.mem_univ _, by have := Finset.mem_Ico.mp hj; dsimp only; omega⟩)
              (fun _ _ ↦ rfl)
          rw [hfin_Ico]
          have hsplit : Finset.Ico 1 (N - 1) =
              Finset.Ico 1 (2 * L + 1) ∪ Finset.Ico (2 * L + 1) (N - 1) := by
            ext j; simp only [Finset.mem_Ico, Finset.mem_union]; omega
          have hdisj : Disjoint (Finset.Ico 1 (2 * L + 1)) (Finset.Ico (2 * L + 1) (N - 1)) := by
            rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_Ico] at h1 h2; omega
          rw [hsplit, Finset.sum_union hdisj]
          have htail : ∑ j ∈ Finset.Ico (2 * L + 1) (N - 1),
              (layerStep L (j + 1) - layerStep L j) ^ 2 = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            have hj' := Finset.mem_Ico.mp hj
            rw [layerStep_of_gt hL (by omega), layerStep_of_gt hL (by omega), sub_self,
              zero_pow two_ne_zero]
          rw [htail, add_zero]
        rw [htoIco]
        calc ∑ j ∈ Finset.Ico 1 (2 * L + 1), (layerStep L (j + 1) - layerStep L j) ^ 2
            ≤ ∑ _j ∈ Finset.Ico 1 (2 * L + 1), (2 / (L : ℝ)) ^ 2 := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hj' := Finset.mem_Ico.mp hj
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (abs_layerStep_succ_sub_le hL hj'.1) 2
          _ = 8 / (L : ℝ) := by
              simp only [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel, nsmul_eq_mul]
              have hL_ne : (L : ℝ) ≠ 0 := (Nat.cast_pos.mpr hL).ne'
              push_cast
              field_simp [hL_ne]
              ring
    _ ≤ ((m : ℝ) / 2) * ∑ k : Fin (N - 2), c k ^ 2 *
          (64 * ((k.1 + 1 : ℕ) : ℝ) / (m : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have hinv := inv_layerDepth_le hm3 (by omega : 1 ≤ k.1 + 1)
        calc 8 / (layerDepth m (k.1 + 1) : ℝ) = 8 * (1 / (layerDepth m (k.1 + 1) : ℝ)) := by ring
          _ ≤ 8 * (8 * ((k.1 + 1 : ℕ) : ℝ) / (m : ℝ)) := by linarith
          _ = 64 * ((k.1 + 1 : ℕ) : ℝ) / (m : ℝ) := by ring
    _ = 32 * traceEnergy c := by
        rw [traceEnergy_eq, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
        field_simp [hm_ne]
        ring

theorem sum_psiBase_div_coneDist_mul_j_sq_le {N : ℕ} [NeZero N] (hN : 4 ≤ N)
    (c : Fin (N - 2) → ℝ) :
    ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
      ∑ i : Fin (N + 1),
        (psiBase c (i, j) / (gridStep N * (coneDist (N - 1) i.1 : ℝ) * (j.1 : ℝ))) ^ 2 ≤
      32 * Real.pi ^ 2 * traceEnergy c := by
  let m := N - 1
  have hcol : ∀ i : Fin (N + 1),
      ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
        (psiBase c (i, j) / (gridStep N * (coneDist m i.1 : ℝ) * (j.1 : ℝ))) ^ 2 ≤
        4 * ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
          ((wBase c).1 (i, j) / (coneDist m i.1 : ℝ)) ^ 2 := by
    intro i
    let f : ℕ → ℝ := fun j ↦
      if hj : j < N + 1 then psiBase c (i, ⟨j, hj⟩) / (gridStep N * (coneDist m i.1 : ℝ))
      else 0
    have hf0 : f 0 = 0 := by simp [f, psiBase_row_zero]
    have hhardy := hardy1D_le f hf0 (m - 1)
    have hcongr_lhs :
        ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
          (psiBase c (i, j) / (gridStep N * (coneDist m i.1 : ℝ) * (j.1 : ℝ))) ^ 2 =
        ∑ r ∈ Finset.range (m - 1), (f (r + 1) / ((r + 1 : ℕ) : ℝ)) ^ 2 := by
      have hm_eq : m = N - 1 := rfl
      refine Finset.sum_bij (fun (j : Fin (N + 1)) _ ↦ j.1 - 1)
        (fun j hj ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; omega))
        (fun j₁ hj₁ j₂ hj₂ h ↦ by
          have h1 := (Finset.mem_filter.mp hj₁).2
          have h2 := (Finset.mem_filter.mp hj₂).2
          exact Fin.ext (by omega))
        (fun r hr ↦ ⟨⟨r + 1, by have := Finset.mem_range.mp hr; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by have := Finset.mem_range.mp hr; dsimp only; omega⟩,
          Nat.add_sub_cancel r 1⟩)
        (fun j hj ↦ ?_)
      have hj' := (Finset.mem_filter.mp hj).2
      have hj1 : j.1 - 1 + 1 = j.1 := by omega
      have hjeq : (⟨j.1, j.isLt⟩ : Fin (N + 1)) = j := Fin.ext rfl
      dsimp only [f]
      rw [hj1, dite_eq_left j.isLt, hjeq, div_div]
    have hcongr_rhs : ∑ r ∈ Finset.range (m - 1), (f (r + 1) - f r) ^ 2 ≤
        ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
          ((wBase c).1 (i, j) / (coneDist m i.1 : ℝ)) ^ 2 := by
      rw [← Fin.sum_univ_eq_sum_range (n := m - 1) (f := fun r : ℕ ↦ (f (r + 1) - f r) ^ 2),
        sum_filter_fin_sub2_eq hN]
      refine le_of_eq (Finset.sum_congr rfl fun r _ ↦ ?_)
      have h1_lt : r.1 + 1 < N + 1 := by omega
      have h0_lt : r.1 < N + 1 := by omega
      dsimp only [f]
      rw [dite_eq_left h1_lt, dite_eq_left h0_lt]
      have hdiff_psi := psiBase_diff_y_eq c i ⟨r.1 + 1, h1_lt⟩ (by dsimp only; omega)
      simp only [Nat.add_sub_cancel] at hdiff_psi
      have hsub : psiBase c (i, ⟨r.1 + 1, h1_lt⟩) / (gridStep N * (coneDist m i.1 : ℝ)) -
          psiBase c (i, ⟨r.1, h0_lt⟩) / (gridStep N * (coneDist m i.1 : ℝ)) =
          -((wBase c).1 (i, ⟨r.1 + 1, h1_lt⟩) / (coneDist m i.1 : ℝ)) := by
        rw [← sub_div, hdiff_psi]
        field_simp [gridStep_ne_zero N, (Nat.cast_pos.mpr (coneDist_pos m i.1)).ne']
      rw [hsub, neg_sq]
    linarith
  rw [Finset.sum_comm]
  calc ∑ i : Fin (N + 1),
          ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
            (psiBase c (i, j) / (gridStep N * (coneDist m i.1 : ℝ) * (j.1 : ℝ))) ^ 2
      ≤ ∑ i : Fin (N + 1),
          4 * ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
            ((wBase c).1 (i, j) / (coneDist m i.1 : ℝ)) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hcol i
    _ = 4 * ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
          ∑ i : Fin (N + 1), ((wBase c).1 (i, j) / (coneDist m i.1 : ℝ)) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ 4 * (8 * Real.pi ^ 2 * traceEnergy c) :=
        mul_le_mul_of_nonneg_left (sum_wBase_x_div_coneDist_sq_le hN c) (by norm_num)
    _ = 32 * Real.pi ^ 2 * traceEnergy c := by ring

end Papers.arxiv_2604_15398

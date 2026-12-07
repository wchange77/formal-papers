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
# Vertical Hardy Bounds for Base Boundary Layer

This module establishes the mesh-uniform $H^1$ and vertical Hardy-weighted bounds for the vertical
component `(wBase c).2` of the un-cutoff boundary-layer curl field.

## Main declarations

* `Papers.arxiv_2604_15398.norm_diffYPos_wBase_y_sq_le`:
  $\|\nabla_{y+} w_{\mathrm{base}}^y\|_h^2 \le \frac{3\pi^2}{2} E(c)$.
* `Papers.arxiv_2604_15398.sum_wBase_y_div_j_sq_le`:
  vertical 1D Hardy bound $\sum_{j=1}^{N-2} \sum_i (w_{\mathrm{base}}^y(i, j)/j)^2 \le 6\pi^2 E(c)$.
* `Papers.arxiv_2604_15398.interior_diffXPos_wBase_y_sq_le`:
  interior horizontal gradient bound for `(wBase c).2` over $1 \le i \le N - 2$.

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

private lemma sum_filter_sub2_eq {N : ℕ} (hN : 4 ≤ N) (f : Fin (N + 1) → ℝ) :
    ∑ x ∈ Finset.filter (fun x : Fin (N + 1) ↦ 1 ≤ x.1 ∧ x.1 ≤ N - 2) Finset.univ, f x =
      ∑ r : Fin (N - 2), f ⟨r.1 + 1, by omega⟩ := by
  refine Finset.sum_bij (fun (x : Fin (N + 1)) hx ↦
      (⟨x.1 - 1, by have := (Finset.mem_filter.mp hx).2; omega⟩ : Fin (N - 2)))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun x₁ hx₁ x₂ hx₂ h ↦ by
      have h1 := (Finset.mem_filter.mp hx₁).2
      have h2 := (Finset.mem_filter.mp hx₂).2
      have := Fin.mk.inj h
      exact Fin.ext (by omega))
    (fun r _ ↦ ⟨⟨r.1 + 1, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
      Fin.ext (by dsimp only; omega)⟩)
    (fun x hx ↦ by
      have hx' := (Finset.mem_filter.mp hx).2
      congr 1
      exact Fin.ext (by dsimp only; omega))

theorem norm_diffYPos_wBase_y_sq_le {N : ℕ} [NeZero N] (hN : 4 ≤ N) (c : Fin (N - 2) → ℝ) :
    ‖diffYPos N (wBase c).2‖ ^ 2 ≤ (3 * Real.pi ^ 2 / 2) * traceEnergy c := by
  let m := N - 1
  have hm3 : 3 ≤ m := by omega
  have hm2 : 2 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  rw [← real_inner_self_eq_norm_sq, DiscreteL2Space.inner_eq_sum, Fintype.sum_prod_type_right]
  have hsum_eq : (gridStep N) ^ 2 * ∑ j : Fin (N + 1), ∑ i : Fin (N + 1),
      diffYPos N (wBase c).2 (i, j) * diffYPos N (wBase c).2 (i, j) =
      ∑ j : Fin (N - 2), ∑ i : Fin m,
        ((wBase c).2 (⟨i.1 + 1, by omega⟩, ⟨j.1 + 1, by omega⟩) -
          (wBase c).2 (⟨i.1 + 1, by omega⟩, ⟨j.1, by omega⟩)) ^ 2 := by
    rw [Finset.mul_sum]
    have hfilt_j : ∑ j : Fin (N + 1), (gridStep N) ^ 2 * ∑ i : Fin (N + 1),
        diffYPos N (wBase c).2 (i, j) * diffYPos N (wBase c).2 (i, j) =
        ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ j.1 < N - 2) Finset.univ,
          (gridStep N) ^ 2 * ∑ i : Fin (N + 1),
            diffYPos N (wBase c).2 (i, j) * diffYPos N (wBase c).2 (i, j) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j.1 < N - 2
      · simp [hj]
      · simp only [hj, ↓reduceIte]
        suffices hz : ∀ i : Fin (N + 1), diffYPos N (wBase c).2 (i, j) = 0 by simp [hz]
        intro i
        rw [diffYPos_apply]
        split_ifs with hj_lt
        · rw [wBase_y_of_ge_sub2 hN c i j (by omega),
            wBase_y_of_ge_sub2 hN c i _ (by dsimp only; omega), sub_self, zero_div]
        · rfl
    rw [hfilt_j]
    refine Finset.sum_bij (fun (j : Fin (N + 1)) hj ↦
        (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin (N - 2)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun j _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩)
      (fun j hj ↦ ?_)
    have hj' := (Finset.mem_filter.mp hj).2
    have hfilt_i : ∑ i : Fin (N + 1),
        diffYPos N (wBase c).2 (i, j) * diffYPos N (wBase c).2 (i, j) =
        ∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 1 ≤ i.1 ∧ i.1 ≤ m) Finset.univ,
          diffYPos N (wBase c).2 (i, j) * diffYPos N (wBase c).2 (i, j) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : 1 ≤ i.1 ∧ i.1 ≤ m
      · simp [hi]
      · simp only [hi, ↓reduceIte]
        have hdz : diffYPos N (wBase c).2 (i, j) = 0 := by
          rw [diffYPos_apply]
          split_ifs with hj_lt
          · have hedge : i.1 = 0 ∨ i.1 = N := by dsimp only [m] at hi; omega
            rcases hedge with h0 | hN1
            · have hieq : i = 0 := Fin.ext h0
              rw [hieq, wBase_y_col_zero, wBase_y_col_zero, sub_self, zero_div]
            · have hieq : i = Fin.last N := Fin.ext hN1
              rw [hieq, wBase_y_col_last hN, wBase_y_col_last hN, sub_self, zero_div]
          · rfl
        rw [hdz, mul_zero]
    rw [hfilt_i, Finset.mul_sum]
    refine Finset.sum_bij (fun (i : Fin (N + 1)) hi ↦
        (⟨i.1 - 1, by have := (Finset.mem_filter.mp hi).2; omega⟩ : Fin m))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i₁ hi₁ i₂ hi₂ h ↦ by
        have h1 := (Finset.mem_filter.mp hi₁).2
        have h2 := (Finset.mem_filter.mp hi₂).2
        exact Fin.ext (by have := Fin.mk.inj h; omega))
      (fun i _ ↦ ⟨⟨i.1 + 1, by have hm_eq : m = N - 1 := rfl; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
        Fin.ext (by dsimp only; omega)⟩)
      (fun i hi ↦ ?_)
    have hi' := (Finset.mem_filter.mp hi).2
    have hj_lt : j.1 < N := by omega
    rw [diffYPos_apply, dite_eq_left hj_lt, ← sq, div_pow,
      mul_div_cancel₀ _ (sq_pos_of_pos (gridStep_pos N)).ne']
    have hieq : (⟨(⟨i.1 - 1, by omega⟩ : Fin m).1 + 1, by omega⟩ : Fin (N + 1)) = i :=
      Fin.ext (by dsimp only; omega)
    have hjeq : (⟨j.1, by omega⟩ : Fin (N + 1)) = j := Fin.ext rfl
    rw [hieq, hjeq]
  rw [hsum_eq]
  have hrow : ∀ j : Fin (N - 2),
      ∑ i : Fin m,
        ((wBase c).2 (⟨i.1 + 1, by omega⟩, ⟨j.1 + 1, by omega⟩) -
          (wBase c).2 (⟨i.1 + 1, by omega⟩, ⟨j.1, by omega⟩)) ^ 2 =
      ((m : ℝ) / 2) * ∑ k : Fin (N - 2),
        (c k * layerStep (layerDepth m (k.1 + 1)) (j.1 + 1) * sinHalfFreq m (k.1 + 1)) ^ 2 := by
    intro j
    have hbij : ∑ i : Fin m,
        ((wBase c).2 (⟨i.1 + 1, by omega⟩, ⟨j.1 + 1, by omega⟩) -
          (wBase c).2 (⟨i.1 + 1, by omega⟩, ⟨j.1, by omega⟩)) ^ 2 =
        ∑ a : Fin m, (∑ k : Fin (m - 1),
          (-(c ⟨k.1, by omega⟩ * layerStep (layerDepth m (k.1 + 1)) (j.1 + 1) *
            sinHalfFreq m (k.1 + 1))) * cosMode m (k.1 + 1) a.1) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi_cond : 1 ≤ (⟨i.1 + 1, by omega⟩ : Fin (N + 1)).1 ∧
          (⟨i.1 + 1, by omega⟩ : Fin (N + 1)).1 ≤ N - 1 := by
        have := i.2; have hm_eq : m = N - 1 := rfl; dsimp only; omega
      rw [wBase_y_eq hN, wBase_y_eq hN]
      simp only [hi_cond, and_self, ↓reduceIte]
      rw [neg_sub_neg, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_bij (fun (k : Fin (N - 2)) _ ↦ (⟨k.1, by omega⟩ : Fin (m - 1)))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun k _ ↦ ⟨⟨k.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun k _ ↦ ?_)
      dsimp only
      have hsub := layerProf_succ (layerDepth m (k.1 + 1)) j.1
      simp only [Nat.add_sub_cancel]
      have hk_eq : (⟨k.1, by omega⟩ : Fin (N - 2)) = k := Fin.ext rfl
      rw [hk_eq]
      calc c k * layerProf (layerDepth (N - 1) (k.1 + 1)) j.1 *
              sinHalfFreq (N - 1) (k.1 + 1) * cosMode (N - 1) (k.1 + 1) i.1 -
            c k * layerProf (layerDepth (N - 1) (k.1 + 1)) (j.1 + 1) *
              sinHalfFreq (N - 1) (k.1 + 1) * cosMode (N - 1) (k.1 + 1) i.1
          = -(c k * (layerProf (layerDepth m (k.1 + 1)) (j.1 + 1) -
              layerProf (layerDepth m (k.1 + 1)) j.1) *
              sinHalfFreq m (k.1 + 1) * cosMode m (k.1 + 1) i.1) := by ring
        _ = -(c k * layerStep (layerDepth m (k.1 + 1)) (j.1 + 1) *
              sinHalfFreq m (k.1 + 1)) * cosMode m (k.1 + 1) i.1 := by
            rw [hsub]; ring
    rw [hbij, sum_cosMode_succ_expansion_sq hm2]
    congr 1
    refine Finset.sum_bij (fun (k : Fin (m - 1)) _ ↦ (⟨k.1, by omega⟩ : Fin (N - 2)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun k _ ↦ ⟨⟨k.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun k _ ↦ ?_)
    ring
  rw [Finset.sum_congr rfl fun j _ ↦ hrow j]
  have hj_split : ∑ j : Fin (N - 2), ((m : ℝ) / 2) * ∑ k : Fin (N - 2),
      (c k * layerStep (layerDepth m (k.1 + 1)) (j.1 + 1) * sinHalfFreq m (k.1 + 1)) ^ 2 =
      ((m : ℝ) / 2) * ∑ k : Fin (N - 2), c k ^ 2 * sinHalfFreq m (k.1 + 1) ^ 2 *
        ∑ j : Fin (N - 2), layerStep (layerDepth m (k.1 + 1)) (j.1 + 1) ^ 2 := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hj_split]
  calc ((m : ℝ) / 2) * ∑ k : Fin (N - 2), c k ^ 2 * sinHalfFreq m (k.1 + 1) ^ 2 *
          ∑ j : Fin (N - 2), layerStep (layerDepth m (k.1 + 1)) (j.1 + 1) ^ 2
      ≤ ((m : ℝ) / 2) * ∑ k : Fin (N - 2), c k ^ 2 *
          (((k.1 + 1 : ℕ) : ℝ) * Real.pi / m) ^ 2 * (2 * (layerDepth m (k.1 + 1) : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
        have hsin : sinHalfFreq m (k.1 + 1) ^ 2 ≤
            (((k.1 + 1 : ℕ) : ℝ) * Real.pi / m) ^ 2 := by
          have h0 : 0 ≤ sinHalfFreq m (k.1 + 1) :=
            (sinHalfFreq_pos (by omega) (by have := k.2; dsimp only [m]; omega)).le
          exact pow_le_pow_left₀ h0 (sinHalfFreq_le (by omega)) 2
        have hsum_s : ∑ j : Fin (N - 2), layerStep (layerDepth m (k.1 + 1)) (j.1 + 1) ^ 2 ≤
            2 * (layerDepth m (k.1 + 1) : ℝ) := by
          have hshift : ∑ j : Fin (N - 2), layerStep (layerDepth m (k.1 + 1)) (j.1 + 1) ^ 2 ≤
              ∑ j ∈ Finset.range m, layerStep (layerDepth m (k.1 + 1)) j ^ 2 := by
            rw [← Fin.sum_univ_eq_sum_range (n := m), show m = (N - 2) + 1 by omega,
              Fin.sum_univ_succ]
            exact le_add_of_nonneg_left (sq_nonneg _)
          exact hshift.trans (sum_layerStep_sq_le_two_mul_layerDepth (layerDepth_pos _ _) m)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hsin (sq_nonneg _)) hsum_s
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
    _ ≤ (3 * Real.pi ^ 2 / 2) * traceEnergy c := by
        have htr := traceEnergy_nonneg c
        nlinarith [sq_nonneg Real.pi]

theorem sum_wBase_y_div_j_sq_le {N : ℕ} [NeZero N] (hN : 4 ≤ N) (c : Fin (N - 2) → ℝ) :
    ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
      ∑ i : Fin (N + 1), ((wBase c).2 (i, j) / (j.1 : ℝ)) ^ 2 ≤
      6 * Real.pi ^ 2 * traceEnergy c := by
  have hcol : ∀ i : Fin (N + 1),
      ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
        ((wBase c).2 (i, j) / (j.1 : ℝ)) ^ 2 ≤
        4 * ∑ j : Fin (N - 2),
          ((wBase c).2 (i, ⟨j.1 + 1, by omega⟩) - (wBase c).2 (i, ⟨j.1, by omega⟩)) ^ 2 := by
    intro i
    let f : ℕ → ℝ := fun j ↦ if hj : j < N + 1 then (wBase c).2 (i, ⟨j, hj⟩) else 0
    have hf0 : f 0 = 0 := by simp [f, wBase_y_row_zero]
    have hhardy := hardy1D_le f hf0 (N - 2)
    have hcongr_l :
        ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
          ((wBase c).2 (i, j) / (j.1 : ℝ)) ^ 2 =
        ∑ r ∈ Finset.range (N - 2), (f (r + 1) / ((r + 1 : ℕ) : ℝ)) ^ 2 := by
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
      rw [hj1, dite_eq_left j.isLt, hjeq]
    have hcongr_r : ∑ j ∈ Finset.range (N - 2), (f (j + 1) - f j) ^ 2 =
        ∑ j : Fin (N - 2),
          ((wBase c).2 (i, ⟨j.1 + 1, by omega⟩) - (wBase c).2 (i, ⟨j.1, by omega⟩)) ^ 2 := by
      rw [← Fin.sum_univ_eq_sum_range (n := N - 2) (f := fun j : ℕ ↦ (f (j + 1) - f j) ^ 2)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [f]
      rw [dite_eq_left (by omega : j.1 + 1 < N + 1), dite_eq_left (by omega : j.1 < N + 1)]
    rw [hcongr_l, ← hcongr_r]
    exact hhardy
  have hsum_rhs : ∑ i : Fin (N + 1), ∑ j : Fin (N - 2),
      ((wBase c).2 (i, ⟨j.1 + 1, by omega⟩) - (wBase c).2 (i, ⟨j.1, by omega⟩)) ^ 2 ≤
      ‖diffYPos N (wBase c).2‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, DiscreteL2Space.inner_eq_sum, Fintype.sum_prod_type]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hsub : ∑ j : Fin (N - 2),
        ((wBase c).2 (i, ⟨j.1 + 1, by omega⟩) - (wBase c).2 (i, ⟨j.1, by omega⟩)) ^ 2 =
        ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ j.1 < N - 2) Finset.univ,
          (gridStep N) ^ 2 * (diffYPos N (wBase c).2 (i, j) * diffYPos N (wBase c).2 (i, j)) := by
      symm
      refine Finset.sum_bij (fun (j : Fin (N + 1)) hj ↦
          (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin (N - 2)))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun j _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩,
          Fin.ext rfl⟩)
        (fun j hj ↦ ?_)
      have hj' := (Finset.mem_filter.mp hj).2
      rw [diffYPos_apply, dite_eq_left (by omega : j.1 < N), ← sq, div_pow,
        mul_div_cancel₀ _ (sq_pos_of_pos (gridStep_pos N)).ne']
    rw [hsub, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
      mul_self_nonneg _
  rw [Finset.sum_comm]
  calc ∑ i : Fin (N + 1),
          ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
            ((wBase c).2 (i, j) / (j.1 : ℝ)) ^ 2
      ≤ ∑ i : Fin (N + 1), 4 * ∑ j : Fin (N - 2),
          ((wBase c).2 (i, ⟨j.1 + 1, by omega⟩) - (wBase c).2 (i, ⟨j.1, by omega⟩)) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hcol i
    _ = 4 * ∑ i : Fin (N + 1), ∑ j : Fin (N - 2),
          ((wBase c).2 (i, ⟨j.1 + 1, by omega⟩) - (wBase c).2 (i, ⟨j.1, by omega⟩)) ^ 2 :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 4 * ‖diffYPos N (wBase c).2‖ ^ 2 := mul_le_mul_of_nonneg_left hsum_rhs (by norm_num)
    _ ≤ 4 * ((3 * Real.pi ^ 2 / 2) * traceEnergy c) :=
        mul_le_mul_of_nonneg_left (norm_diffYPos_wBase_y_sq_le hN c) (by norm_num)
    _ = 6 * Real.pi ^ 2 * traceEnergy c := by ring

theorem interior_diffXPos_wBase_y_sq_le {N : ℕ} [NeZero N] (hN : 4 ≤ N) (c : Fin (N - 2) → ℝ) :
    (gridStep N) ^ 2 * ∑ j : Fin (N + 1),
      ∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 1 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
        diffXPos N (wBase c).2 (i, j) ^ 2 ≤
      4 * Real.pi ^ 4 * traceEnergy c := by
  let m := N - 1
  have hm3 : 3 ≤ m := by omega
  have hm2 : 2 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hcongr_sum : (gridStep N) ^ 2 * ∑ j : Fin (N + 1),
        ∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 1 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
          diffXPos N (wBase c).2 (i, j) ^ 2 =
      ∑ j : Fin (N - 2), ∑ i : Fin (m - 1),
        ((wBase c).2 (⟨i.1 + 2, by omega⟩, ⟨j.1 + 1, by omega⟩) -
          (wBase c).2 (⟨i.1 + 1, by omega⟩, ⟨j.1 + 1, by omega⟩)) ^ 2 := by
    rw [Finset.mul_sum]
    have hfilt_j : ∑ j : Fin (N + 1), (gridStep N) ^ 2 *
          ∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 1 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
            diffXPos N (wBase c).2 (i, j) ^ 2 =
        ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
          (gridStep N) ^ 2 *
            ∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 1 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
              diffXPos N (wBase c).2 (i, j) ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : 1 ≤ j.1 ∧ j.1 ≤ N - 2
      · simp [hj]
      · simp only [hj, ↓reduceIte]
        suffices hz : ∀ i ∈ Finset.filter
            (fun i : Fin (N + 1) ↦ 1 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
            diffXPos N (wBase c).2 (i, j) = 0 by
          have hs : ∑ i ∈ Finset.filter
              (fun i : Fin (N + 1) ↦ 1 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
              diffXPos N (wBase c).2 (i, j) ^ 2 = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by rw [hz i hi, zero_pow two_ne_zero]
          rw [hs, mul_zero]
        intro i hi
        have hi' := (Finset.mem_filter.mp hi).2
        rw [diffXPos_apply, dite_eq_left (by omega : i.1 < N)]
        by_cases hj0 : j.1 = 0
        · have hjeq : j = 0 := Fin.ext hj0
          rw [hjeq, wBase_y_row_zero, wBase_y_row_zero, sub_self, zero_div]
        · rw [wBase_y_of_ge_sub2 hN c _ j (by omega), wBase_y_of_ge_sub2 hN c _ j (by omega),
            sub_self, zero_div]
    rw [hfilt_j, sum_filter_sub2_eq hN]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sum_filter_sub2_eq hN, Finset.mul_sum]
    refine Finset.sum_bij (fun i _ ↦ (⟨i.1, by have := i.2; dsimp only [m]; omega⟩ : Fin (m - 1)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun i _ ↦ ⟨⟨i.1, by have := i.2; dsimp only [m] at *; omega⟩,
        Finset.mem_univ _, Fin.ext rfl⟩)
      (fun i _ ↦ ?_)
    rw [diffXPos_apply, dite_eq_left (by omega : i.1 + 1 < N), div_pow,
      mul_div_cancel₀ _ (sq_pos_of_pos (gridStep_pos N)).ne']
  rw [hcongr_sum]
  have hrow : ∀ j : Fin (N - 2),
      ∑ i : Fin (m - 1),
        ((wBase c).2 (⟨i.1 + 2, by omega⟩, ⟨j.1 + 1, by omega⟩) -
          (wBase c).2 (⟨i.1 + 1, by omega⟩, ⟨j.1 + 1, by omega⟩)) ^ 2 =
      ((m : ℝ) / 2) * ∑ k : Fin (N - 2),
        (c k * layerProf (layerDepth m (k.1 + 1)) (j.1 + 1) *
          sinHalfFreq m (k.1 + 1) ^ 2) ^ 2 := by
    intro j
    have hcongr : ∀ i : Fin (m - 1),
        ((wBase c).2 (⟨i.1 + 2, by omega⟩, ⟨j.1 + 1, by omega⟩) -
          (wBase c).2 (⟨i.1 + 1, by omega⟩, ⟨j.1 + 1, by omega⟩)) ^ 2 =
        (∑ k : Fin (m - 1),
          (c ⟨k.1, by omega⟩ * layerProf (layerDepth m (k.1 + 1)) (j.1 + 1) *
            sinHalfFreq m (k.1 + 1) ^ 2) * sinMode m (k.1 + 1) (i.1 + 1)) ^ 2 := by
      intro i
      have hi' := i.2
      have hc1 : 1 ≤ (⟨i.1 + 2, by dsimp only [m] at hi'; omega⟩ : Fin (N + 1)).1 ∧
          (⟨i.1 + 2, by dsimp only [m] at hi'; omega⟩ : Fin (N + 1)).1 ≤ N - 1 := by
        dsimp only; dsimp only [m] at hi'; omega
      have hc0 : 1 ≤ (⟨i.1 + 1, by dsimp only [m] at hi'; omega⟩ : Fin (N + 1)).1 ∧
          (⟨i.1 + 1, by dsimp only [m] at hi'; omega⟩ : Fin (N + 1)).1 ≤ N - 1 := by
        dsimp only; dsimp only [m] at hi'; omega
      rw [wBase_y_eq hN, wBase_y_eq hN]
      simp only [hc1, hc0, and_self, ↓reduceIte]
      rw [neg_sub_neg, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_bij (fun (k : Fin (N - 2)) _ ↦ (⟨k.1, by omega⟩ : Fin (m - 1)))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun k _ ↦ ⟨⟨k.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun k _ ↦ ?_)
      have hk_eq : (⟨k.1, by omega⟩ : Fin (N - 2)) = k := Fin.ext rfl
      rw [hk_eq]
      have h1 : i.1 + 2 - 1 = i.1 + 1 := by omega
      have h0 : i.1 + 1 - 1 = i.1 := by omega
      rw [h1, h0]
      have hdiff := cosMode_succ_sub (by omega : m ≠ 0) (k.1 + 1) i.1
      calc c k * layerProf (layerDepth m (k.1 + 1)) (j.1 + 1) * sinHalfFreq m (k.1 + 1) *
              cosMode m (k.1 + 1) i.1 -
            c k * layerProf (layerDepth m (k.1 + 1)) (j.1 + 1) * sinHalfFreq m (k.1 + 1) *
              cosMode m (k.1 + 1) (i.1 + 1)
          = -c k * layerProf (layerDepth m (k.1 + 1)) (j.1 + 1) * sinHalfFreq m (k.1 + 1) *
              (cosMode m (k.1 + 1) (i.1 + 1) - cosMode m (k.1 + 1) i.1) := by ring
        _ = c k * layerProf (layerDepth m (k.1 + 1)) (j.1 + 1) * sinHalfFreq m (k.1 + 1) ^ 2 *
              sinMode m (k.1 + 1) (i.1 + 1) := by rw [hdiff]; ring
    simp_rw [hcongr]
    exact sum_sinMode_expansion_sq hm2 _
  rw [Finset.sum_congr rfl fun j _ ↦ hrow j]
  have hj_split : ∑ j : Fin (N - 2), ((m : ℝ) / 2) * ∑ k : Fin (N - 2),
      (c k * layerProf (layerDepth m (k.1 + 1)) (j.1 + 1) *
        sinHalfFreq m (k.1 + 1) ^ 2) ^ 2 =
      ((m : ℝ) / 2) * ∑ k : Fin (N - 2), c k ^ 2 * sinHalfFreq m (k.1 + 1) ^ 4 *
        ∑ j : Fin (N - 2), layerProf (layerDepth m (k.1 + 1)) (j.1 + 1) ^ 2 := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hj_split]
  have hprof_sum : ∀ k : Fin (N - 2),
      ∑ j : Fin (N - 2), layerProf (layerDepth m (k.1 + 1)) (j.1 + 1) ^ 2 ≤
        8 * (layerDepth m (k.1 + 1) : ℝ) ^ 3 := by
    intro k
    let L := layerDepth m (k.1 + 1)
    have hL : 1 ≤ L := layerDepth_pos m (k.1 + 1)
    have h2L : 2 * L ≤ N - 2 := two_mul_layerDepth_le hm3 (k.1 + 1)
    have htoIco : ∑ j : Fin (N - 2), layerProf L (j.1 + 1) ^ 2 =
        ∑ j ∈ Finset.Ico 1 (2 * L), layerProf L j ^ 2 := by
      have hfin_Ico : ∑ j : Fin (N - 2), layerProf L (j.1 + 1) ^ 2 =
          ∑ j ∈ Finset.Ico 1 (N - 1), layerProf L j ^ 2 := by
        refine Finset.sum_bij (fun (j : Fin (N - 2)) _ ↦ j.1 + 1)
          (fun j _ ↦ Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
          (fun _ _ _ _ h ↦ Fin.ext (by omega))
          (fun j hj ↦ ⟨⟨j - 1, by have := Finset.mem_Ico.mp hj; omega⟩,
            Finset.mem_univ _, by have := Finset.mem_Ico.mp hj; dsimp only; omega⟩)
          (fun _ _ ↦ rfl)
      rw [hfin_Ico]
      have hsplit : Finset.Ico 1 (N - 1) =
          Finset.Ico 1 (2 * L) ∪ Finset.Ico (2 * L) (N - 1) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Ico 1 (2 * L)) (Finset.Ico (2 * L) (N - 1)) := by
        rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_Ico] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj]
      have htail : ∑ j ∈ Finset.Ico (2 * L) (N - 1), layerProf L j ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [layerProf_of_ge hL (Finset.mem_Ico.mp hj).1, zero_pow two_ne_zero]
      rw [htail, add_zero]
    rw [htoIco]
    calc ∑ j ∈ Finset.Ico 1 (2 * L), layerProf L j ^ 2
        ≤ ∑ _j ∈ Finset.Ico 1 (2 * L), (2 * (L : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_layerProf_le hL j) 2
      _ ≤ (2 * (L : ℝ)) * (2 * (L : ℝ)) ^ 2 := by
          simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact_mod_cast (by omega : 2 * L - 1 ≤ 2 * L)
      _ = 8 * (L : ℝ) ^ 3 := by ring
  calc ((m : ℝ) / 2) * ∑ k : Fin (N - 2), c k ^ 2 * sinHalfFreq m (k.1 + 1) ^ 4 *
          ∑ j : Fin (N - 2), layerProf (layerDepth m (k.1 + 1)) (j.1 + 1) ^ 2
      ≤ ((m : ℝ) / 2) * ∑ k : Fin (N - 2), c k ^ 2 *
          (((k.1 + 1 : ℕ) : ℝ) * Real.pi / m) ^ 4 *
          (8 * ((m : ℝ) / ((k.1 + 1 : ℕ) : ℝ)) ^ 3) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
        have hsin : sinHalfFreq m (k.1 + 1) ^ 4 ≤
            (((k.1 + 1 : ℕ) : ℝ) * Real.pi / m) ^ 4 := by
          have h0 : 0 ≤ sinHalfFreq m (k.1 + 1) :=
            (sinHalfFreq_pos (by omega) (by have := k.2; dsimp only [m]; omega)).le
          exact pow_le_pow_left₀ h0 (sinHalfFreq_le (by omega)) 4
        have hL := layerDepth_le_div (m := m) (by omega : 1 ≤ k.1 + 1)
          (by have := k.2; have hm_eq : m = N - 1 := rfl; omega)
        have hL3 : 8 * (layerDepth m (k.1 + 1) : ℝ) ^ 3 ≤
            8 * ((m : ℝ) / ((k.1 + 1 : ℕ) : ℝ)) ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hL 3) (by norm_num)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hsin (sq_nonneg _))
          ((hprof_sum k).trans hL3) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
    _ = 4 * Real.pi ^ 4 * traceEnergy c := by
        rw [traceEnergy_eq, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk_ne : ((k.1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
        field_simp [hm_ne, hk_ne]
        ring

end Papers.arxiv_2604_15398

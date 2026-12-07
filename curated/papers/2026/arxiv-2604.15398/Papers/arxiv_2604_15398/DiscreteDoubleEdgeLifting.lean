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

public import Papers.arxiv_2604_15398.DiscreteDivImage

/-!
# Two-Layer Outer Pressure Elimination for $N \ge 4$

This module constructs the two-layer boundary velocity lifting `doubleEdgeLift` for $N \ge 4$,
eliminating outer pressure values along $i \in \{N - 1, N\}$ and $j \in \{N - 1, N\}$ so that
$p - \mathrm{div}_h(\mathrm{doubleEdgeLift}\; p) \in P_h$ is supported strictly inside the
interior block $\{1, \dots, N - 2\}^2$ with mesh-uniform $H^1_0$ and $L_2^h$ bounds
(`norm_doubleEdgeLift_le`, `sub_divH_doubleEdgeLift_props`).

## Main declarations

* `Papers.arxiv_2604_15398.doubleEdgeLift`: two-layer boundary lifting in $V_h$ for $N \ge 4$.
* `Papers.arxiv_2604_15398.norm_doubleEdgeLift_le`: mesh-uniform stability bound
  $\|\mathrm{doubleEdgeLift}\; p\|_{V_h} \le 8 \|p\|_h$.
* `Papers.arxiv_2604_15398.sub_divH_doubleEdgeLift_props`: outer-layer vanishing and
  $L_2^h$ stability $\|p - \mathrm{div}_h(\mathrm{doubleEdgeLift}\; p)\|_h^2 \le 10 \|p\|_h^2$.

## Source correspondence

Supports Section 3 (`lem:babuska-aziz`, `lem:div-bound`, `paper.tex`,
`arXiv:2604.15398v1`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators RealInnerProductSpace
open NumericalAnalysis

namespace Papers.arxiv_2604_15398

/-! ### Two-Layer Boundary Elimination for $N \ge 4$ -/

/-- Horizontal velocity field eliminating outer pressure layers $i = N$ and $i = N - 1$ when
$N \ge 4$. -/
def doubleEdgeUxVal (N : ℕ) (f : Dh N) (pt : GridPoint N) : ℝ :=
  if pt.1.1 = N - 1 ∧ 1 ≤ pt.2.1 ∧ pt.2.1 ≤ N - 1 then
    -gridStep N * f (Fin.last N, pt.2)
  else if pt.1.1 = N - 2 ∧ 1 ≤ pt.2.1 ∧ pt.2.1 ≤ N - 2 then
    -gridStep N * (f (Fin.last N, pt.2) + f (⟨N - 1, by omega⟩, pt.2))
  else if h : pt.1.1 = N - 2 ∧ pt.2.1 = N - 1 then
    -gridStep N * (f (Fin.last N, ⟨N - 1, by omega⟩) +
      f (⟨N - 1, by omega⟩, ⟨N - 1, by omega⟩) + f (⟨N - 1, by omega⟩, Fin.last N))
  else 0

/-- Vertical velocity field eliminating outer pressure layers $j = N$ and $j = N - 1$ when
$N \ge 4$. -/
def doubleEdgeUyVal (N : ℕ) (f : Dh N) (pt : GridPoint N) : ℝ :=
  if pt.2.1 = N - 1 ∧ 1 ≤ pt.1.1 ∧ pt.1.1 ≤ N - 1 then
    -gridStep N * f (pt.1, Fin.last N)
  else if pt.2.1 = N - 2 ∧ 1 ≤ pt.1.1 ∧ pt.1.1 ≤ N - 2 then
    -gridStep N * (f (pt.1, Fin.last N) + f (pt.1, ⟨N - 1, by omega⟩))
  else 0

lemma doubleEdgeUxVal_mem_D0h {N : ℕ} (hN : 4 ≤ N) (f : Dh N) :
    (⟨doubleEdgeUxVal N f⟩ : Dh N) ∈ D0hSubmodule N := by
  intro pt hp
  simp only [doubleEdgeUxVal, DiscreteL2Space.mk_apply, isBoundaryPoint_iff] at hp ⊢
  split_ifs <;> first | omega | rfl

lemma doubleEdgeUyVal_mem_D0h {N : ℕ} (hN : 4 ≤ N) (f : Dh N) :
    (⟨doubleEdgeUyVal N f⟩ : Dh N) ∈ D0hSubmodule N := by
  intro pt hp
  simp only [doubleEdgeUyVal, DiscreteL2Space.mk_apply, isBoundaryPoint_iff] at hp ⊢
  split_ifs <;> first | omega | rfl

/-- Velocity field in $V_h$ eliminating the two outer pressure layers $i \in \{N - 1, N\}$ and
$j \in \{N - 1, N\}$ when $N \ge 4$. -/
def doubleEdgeLift {N : ℕ} [NeZero N] (hN : 4 ≤ N) (p : Ph N) : Vh N :=
  ⟨⟨⟨doubleEdgeUxVal N p.val⟩, doubleEdgeUxVal_mem_D0h hN p.val⟩,
   ⟨⟨doubleEdgeUyVal N p.val⟩, doubleEdgeUyVal_mem_D0h hN p.val⟩⟩

private lemma doubleEdgeUxVal_of_ne {N : ℕ} (f : Dh N) {i j : Fin (N + 1)}
    (h1 : i.1 ≠ N - 1) (h2 : i.1 ≠ N - 2) : doubleEdgeUxVal N f (i, j) = 0 := by
  simp [doubleEdgeUxVal, h1, h2]

private lemma doubleEdgeUyVal_of_ne {N : ℕ} (f : Dh N) {i j : Fin (N + 1)}
    (h1 : j.1 ≠ N - 1) (h2 : j.1 ≠ N - 2) : doubleEdgeUyVal N f (i, j) = 0 := by
  simp [doubleEdgeUyVal, h1, h2]

private lemma doubleEdgeUxVal_pen {N : ℕ} (f : Dh N)
    {i j : Fin (N + 1)} (hi : i.1 = N - 1) (hj1 : 1 ≤ j.1) (hj2 : j.1 ≤ N - 1) :
    doubleEdgeUxVal N f (i, j) = -gridStep N * f (Fin.last N, j) := by
  simp [doubleEdgeUxVal, hi, hj1, hj2]

private lemma doubleEdgeUxVal_pen2 {N : ℕ} (hN : 4 ≤ N) (f : Dh N)
    {i j : Fin (N + 1)} (hi : i.1 = N - 2) (hj1 : 1 ≤ j.1) (hj2 : j.1 ≤ N - 2) :
    doubleEdgeUxVal N f (i, j) =
      -gridStep N * (f (Fin.last N, j) + f (⟨N - 1, by omega⟩, j)) := by
  have hne : N - 2 ≠ N - 1 := by omega
  simp [doubleEdgeUxVal, hi, hj1, hj2, hne]

private lemma doubleEdgeUxVal_corner {N : ℕ} (hN : 4 ≤ N) (f : Dh N)
    {i j : Fin (N + 1)} (hi : i.1 = N - 2) (hj : j.1 = N - 1) :
    doubleEdgeUxVal N f (i, j) =
      -gridStep N * (f (Fin.last N, ⟨N - 1, by omega⟩) +
        f (⟨N - 1, by omega⟩, ⟨N - 1, by omega⟩) + f (⟨N - 1, by omega⟩, Fin.last N)) := by
  have hne1 : N - 2 ≠ N - 1 := by omega
  have hne2 : ¬(N - 1 ≤ N - 2) := by omega
  simp [doubleEdgeUxVal, hi, hj, hne1, hne2]

private lemma doubleEdgeUyVal_pen {N : ℕ} (f : Dh N)
    {i j : Fin (N + 1)} (hj : j.1 = N - 1) (hi1 : 1 ≤ i.1) (hi2 : i.1 ≤ N - 1) :
    doubleEdgeUyVal N f (i, j) = -gridStep N * f (i, Fin.last N) := by
  simp [doubleEdgeUyVal, hj, hi1, hi2]

private lemma doubleEdgeUyVal_pen2 {N : ℕ} (hN : 4 ≤ N) (f : Dh N)
    {i j : Fin (N + 1)} (hj : j.1 = N - 2) (hi1 : 1 ≤ i.1) (hi2 : i.1 ≤ N - 2) :
    doubleEdgeUyVal N f (i, j) =
      -gridStep N * (f (i, Fin.last N) + f (i, ⟨N - 1, by omega⟩)) := by
  have hne : N - 2 ≠ N - 1 := by omega
  simp [doubleEdgeUyVal, hj, hi1, hi2, hne]

lemma divH_doubleEdgeLift_outer {N : ℕ} [NeZero N] (hN : 4 ≤ N) (p : Ph N)
    {pt : GridPoint N}
    (hout : pt.1.1 = 0 ∨ pt.1.1 = N - 1 ∨ pt.1.1 = N ∨
      pt.2.1 = 0 ∨ pt.2.1 = N - 1 ∨ pt.2.1 = N)
    (hcorner : ¬(pt.1.1 = N - 2 ∧ pt.2.1 = N - 1)) :
    divH N (doubleEdgeLift hN p) pt = p.val pt := by
  have hh : gridStep N ≠ 0 := gridStep_ne_zero N
  rcases pt with ⟨i, j⟩
  have hi_lt := i.isLt
  have hj_lt := j.isLt
  by_cases hpbd : isPressureBoundaryPoint (i, j)
  · rw [(divH_mem_PhSubmodule (doubleEdgeLift hN p)).1 (i, j) hpbd, p.mem.1 (i, j) hpbd]
  · simp only [isPressureBoundaryPoint_iff, not_or, not_and] at hpbd
    simp only [divH_apply, DiscreteL2Space.add_apply, diffXNeg_apply, diffYNeg_apply,
      doubleEdgeLift, DiscreteL2Space.mk_apply]
    by_cases hiN : i.1 = N
    · have hi_last : i = Fin.last N := Fin.ext hiN
      rw [hi_last]
      have hj1 : 1 ≤ j.1 ∧ j.1 ≤ N - 1 := by omega
      have hpos : 0 < (Fin.last N : Fin (N + 1)).1 := by simp; omega
      have hux1 : doubleEdgeUxVal N p.val (Fin.last N, j) = 0 :=
        doubleEdgeUxVal_of_ne p.val (by simp; omega) (by simp; omega)
      have hux0 : doubleEdgeUxVal N p.val (⟨(Fin.last N : Fin (N + 1)).1 - 1, by omega⟩, j) =
          -gridStep N * p.val (Fin.last N, j) :=
        doubleEdgeUxVal_pen p.val (by simp) hj1.1 hj1.2
      simp only [hpos, ↓reduceDIte, hux1, hux0]
      split_ifs with hjpos
      · have huy1 : doubleEdgeUyVal N p.val (Fin.last N, j) = 0 := by
          dsimp only [doubleEdgeUyVal]; split_ifs with h1 <;> simp at h1 ⊢ <;> omega
        have huy0 : doubleEdgeUyVal N p.val (Fin.last N, ⟨j.1 - 1, by omega⟩) = 0 := by
          dsimp only [doubleEdgeUyVal]; split_ifs with h1 <;> simp at h1 ⊢ <;> omega
        rw [huy1, huy0]; field_simp [hh]; ring
      · field_simp [hh]; ring
    · by_cases hjN : j.1 = N
      · have hj_last : j = Fin.last N := Fin.ext hjN
        rw [hj_last]
        have hi1 : 1 ≤ i.1 ∧ i.1 ≤ N - 1 := by omega
        have hpos : 0 < (Fin.last N : Fin (N + 1)).1 := by simp; omega
        have huy1 : doubleEdgeUyVal N p.val (i, Fin.last N) = 0 :=
          doubleEdgeUyVal_of_ne p.val (by simp; omega) (by simp; omega)
        have huy0 : doubleEdgeUyVal N p.val (i, ⟨(Fin.last N : Fin (N + 1)).1 - 1, by omega⟩) =
            -gridStep N * p.val (i, Fin.last N) :=
          doubleEdgeUyVal_pen p.val (by simp) hi1.1 hi1.2
        simp only [hpos, ↓reduceDIte, huy1, huy0]
        split_ifs with hipos
        · have hux1 : doubleEdgeUxVal N p.val (i, Fin.last N) = 0 := by
            dsimp only [doubleEdgeUxVal]; split_ifs with h1 h2 h3 <;> simp_all <;> omega
          have hux0 : doubleEdgeUxVal N p.val (⟨i.1 - 1, by omega⟩, Fin.last N) = 0 := by
            dsimp only [doubleEdgeUxVal]; split_ifs with h1 h2 h3 <;> simp_all <;> omega
          rw [hux1, hux0]; field_simp [hh]; ring
        · field_simp [hh]; ring
      · by_cases hi_pen : i.1 = N - 1
        · have hi_p : i = ⟨N - 1, by omega⟩ := Fin.ext hi_pen
          rw [hi_p]
          by_cases hj_pen : j.1 = N - 1
          · have hj_p : j = ⟨N - 1, by omega⟩ := Fin.ext hj_pen
            rw [hj_p]
            have hpos : 0 < (⟨N - 1, by omega⟩ : Fin (N + 1)).1 := by simp; omega
            have hux1 : doubleEdgeUxVal N p.val (⟨N - 1, by omega⟩, ⟨N - 1, by omega⟩) =
                -gridStep N * p.val (Fin.last N, ⟨N - 1, by omega⟩) :=
              doubleEdgeUxVal_pen p.val (by simp) (by simp; omega) (by simp)
            have hux0 : doubleEdgeUxVal N p.val
                (⟨(⟨N - 1, by omega⟩ : Fin (N + 1)).1 - 1, by omega⟩, ⟨N - 1, by omega⟩) =
                -gridStep N * (p.val (Fin.last N, ⟨N - 1, by omega⟩) +
                  p.val (⟨N - 1, by omega⟩, ⟨N - 1, by omega⟩) +
                  p.val (⟨N - 1, by omega⟩, Fin.last N)) :=
              doubleEdgeUxVal_corner hN p.val (by simp; omega) (by simp)
            have huy1 : doubleEdgeUyVal N p.val (⟨N - 1, by omega⟩, ⟨N - 1, by omega⟩) =
                -gridStep N * p.val (⟨N - 1, by omega⟩, Fin.last N) :=
              doubleEdgeUyVal_pen p.val (by simp) (by simp; omega) (by simp)
            have huy0 : doubleEdgeUyVal N p.val
                (⟨N - 1, by omega⟩, ⟨(⟨N - 1, by omega⟩ : Fin (N + 1)).1 - 1, by omega⟩) = 0 := by
              dsimp only [doubleEdgeUyVal]
              split_ifs with h1 <;> simp at h1 ⊢ <;> omega
            simp only [hpos, ↓reduceDIte, hux1, hux0, huy1, huy0]
            field_simp [hh]; ring
          · have hj1 : 1 ≤ j.1 ∧ j.1 ≤ N - 2 := by omega
            have hpos1 : 0 < (⟨N - 1, by omega⟩ : Fin (N + 1)).1 := by simp; omega
            have hux1 : doubleEdgeUxVal N p.val (⟨N - 1, by omega⟩, j) =
                -gridStep N * p.val (Fin.last N, j) :=
              doubleEdgeUxVal_pen p.val (by simp) hj1.1 (by omega)
            have hux0 : doubleEdgeUxVal N p.val
                (⟨(⟨N - 1, by omega⟩ : Fin (N + 1)).1 - 1, by omega⟩, j) =
                -gridStep N * (p.val (Fin.last N, j) + p.val (⟨N - 1, by omega⟩, j)) :=
              doubleEdgeUxVal_pen2 hN p.val (by simp; omega) hj1.1 hj1.2
            have huy1 : doubleEdgeUyVal N p.val (⟨N - 1, by omega⟩, j) = 0 := by
              dsimp only [doubleEdgeUyVal]
              split_ifs with h1 h2 <;> first | omega | rfl
            simp only [hpos1, ↓reduceDIte, hux1, hux0, huy1]
            split_ifs with hjpos
            · have huy0 : doubleEdgeUyVal N p.val (⟨N - 1, by omega⟩, ⟨j.1 - 1, by omega⟩) = 0 :=
                doubleEdgeUyVal_of_ne p.val (by have := hN; dsimp only; omega)
                  (by have := hN; dsimp only; omega)
              rw [huy0]; field_simp [hh]; ring
            · field_simp [hh]; ring
        · have hj_pen : j.1 = N - 1 := by
            dsimp only at hout; rcases hout with h | h | h | h | h | h <;> omega
          have hj_p : j = ⟨N - 1, by omega⟩ := Fin.ext hj_pen
          rw [hj_p]
          have hi1 : 1 ≤ i.1 ∧ i.1 ≤ N - 2 := by omega
          have hi_ne2 : i.1 ≠ N - 2 := fun h ↦ hcorner ⟨h, hj_pen⟩
          have hpos1 : 0 < (⟨N - 1, by omega⟩ : Fin (N + 1)).1 := by simp; omega
          have huy1 : doubleEdgeUyVal N p.val (i, ⟨N - 1, by omega⟩) =
              -gridStep N * p.val (i, Fin.last N) :=
            doubleEdgeUyVal_pen p.val (by simp) hi1.1 (by omega)
          have huy0 : doubleEdgeUyVal N p.val
              (i, ⟨(⟨N - 1, by omega⟩ : Fin (N + 1)).1 - 1, by omega⟩) =
              -gridStep N * (p.val (i, Fin.last N) + p.val (i, ⟨N - 1, by omega⟩)) :=
            doubleEdgeUyVal_pen2 hN p.val (by simp; omega) hi1.1 hi1.2
          have hux1 : doubleEdgeUxVal N p.val (i, ⟨N - 1, by omega⟩) = 0 :=
            doubleEdgeUxVal_of_ne p.val hi_pen hi_ne2
          simp only [hpos1, ↓reduceDIte, huy1, huy0, hux1]
          split_ifs with hipos
          · have hux0 : doubleEdgeUxVal N p.val (⟨i.1 - 1, by omega⟩, ⟨N - 1, by omega⟩) = 0 :=
              doubleEdgeUxVal_of_ne p.val (by have := hN; dsimp only; omega)
                (by have := hN; dsimp only; omega)
            rw [hux0]; field_simp [hh]; ring
          · field_simp [hh]; ring

private lemma norm_diffYPos_sq_le_four {N : ℕ} [NeZero N] (f : Dh N) :
    ‖diffYPos N f‖ ^ 2 ≤ 4 * (gridStep N)⁻¹ ^ 2 * ‖f‖ ^ 2 := by
  have hh : gridStep N ≠ 0 := gridStep_ne_zero N
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    DiscreteL2Space.inner_eq_sum, DiscreteL2Space.inner_eq_sum,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hcan : 4 * (gridStep N)⁻¹ ^ 2 * ((gridStep N) ^ 2 * ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
      f (i, j) * f (i, j)) =
      (gridStep N) ^ 2 * ∑ i : Fin (N + 1), (4 * (gridStep N)⁻¹ ^ 2 *
        ∑ j : Fin (N + 1), f (i, j) * f (i, j)) := by
    rw [← Finset.mul_sum]; field_simp [hh]
  rw [hcan]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (sq_nonneg _)
  simp only [diffYPos_apply]
  have hsplit : ∑ j : Fin (N + 1),
      (if hlt : j.1 < N then (f (i, ⟨j.1 + 1, by omega⟩) - f (i, j)) / gridStep N else 0) *
      (if hlt : j.1 < N then (f (i, ⟨j.1 + 1, by omega⟩) - f (i, j)) / gridStep N else 0) ≤
      2 * (gridStep N)⁻¹ ^ 2 *
        ((∑ j : Fin (N + 1),
            if hlt : j.1 < N then
              f (i, ⟨j.1 + 1, by omega⟩) * f (i, ⟨j.1 + 1, by omega⟩)
            else 0) +
         ∑ j : Fin (N + 1), f (i, j) * f (i, j)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    split_ifs with hlt
    · rw [div_eq_mul_inv]
      nlinarith [sq_nonneg ((f (i, ⟨j.1 + 1, by omega⟩) + f (i, j)) * (gridStep N)⁻¹)]
    · simp only [mul_zero, zero_add]; exact mul_nonneg (by positivity) (mul_self_nonneg _)
  have hshift : (∑ j : Fin (N + 1),
      if hlt : j.1 < N then f (i, ⟨j.1 + 1, by omega⟩) * f (i, ⟨j.1 + 1, by omega⟩) else 0) ≤
      ∑ j : Fin (N + 1), f (i, j) * f (i, j) := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    simp only [Fin.val_castSucc, Fin.isLt, ↓reduceDIte, Fin.val_last, lt_irrefl]
    have h0 : 0 ≤ f (i, 0) * f (i, 0) := mul_self_nonneg _
    have heq : (∑ x : Fin N, f (i, ⟨x.1 + 1, by omega⟩) * f (i, ⟨x.1 + 1, by omega⟩)) =
        ∑ x : Fin N, f (i, x.succ) * f (i, x.succ) := rfl
    linarith
  nlinarith [sq_nonneg (gridStep N)⁻¹]

private lemma norm_diffXPos_sq_le_four {N : ℕ} [NeZero N] (f : Dh N) :
    ‖diffXPos N f‖ ^ 2 ≤ 4 * (gridStep N)⁻¹ ^ 2 * ‖f‖ ^ 2 := by
  let fswap : Dh N := ⟨fun pt ↦ f (pt.2, pt.1)⟩
  have hnorm_eq : ‖fswap‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      DiscreteL2Space.inner_eq_sum, DiscreteL2Space.inner_eq_sum]
    simp only [fswap, DiscreteL2Space.mk_apply]
    congr 1; rw [Fintype.sum_prod_type, Fintype.sum_prod_type_right]
  have hdx_eq : ‖diffXPos N f‖ ^ 2 = ‖diffYPos N fswap‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      DiscreteL2Space.inner_eq_sum, DiscreteL2Space.inner_eq_sum]
    congr 1; rw [Fintype.sum_prod_type, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [diffXPos_apply, diffYPos_apply, fswap, DiscreteL2Space.mk_apply]
  rw [hdx_eq, ← hnorm_eq]
  exact norm_diffYPos_sq_le_four fswap

/-- Mesh-uniform $H^1_0$ stability of the two-layer boundary lifting:
$\|\mathrm{doubleEdgeLift}\; p\|_{V_h} \le 8 \|p\|_h$. -/
theorem norm_doubleEdgeLift_le {N : ℕ} [NeZero N] (hN : 4 ≤ N) (p : Ph N) :
    ‖doubleEdgeLift hN p‖ ≤ 8 * ‖p‖ := by
  have hh : gridStep N ≠ 0 := gridStep_ne_zero N
  let S1 := ∑ j : Fin (N + 1), p.val (Fin.last N, j) ^ 2
  let S2 := ∑ j : Fin (N + 1), p.val (⟨N - 1, by omega⟩, j) ^ 2
  let T1 := ∑ i : Fin (N + 1), p.val (i, Fin.last N) ^ 2
  let T2 := ∑ i : Fin (N + 1), p.val (i, ⟨N - 1, by omega⟩) ^ 2
  have hS_sum : (gridStep N) ^ 2 * (S1 + S2) ≤ ‖p‖ ^ 2 := by
    rw [Ph.norm_eq, ← real_inner_self_eq_norm_sq, DiscreteL2Space.inner_eq_sum,
      Fintype.sum_prod_type]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg (gridStep N))
    have hne : (Fin.last N : Fin (N + 1)) ≠ ⟨N - 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simpa only [S1, S2, sq] using Finset.add_le_sum
      (f := fun i : Fin (N + 1) ↦ ∑ j : Fin (N + 1), p.val (i, j) * p.val (i, j))
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
      (Finset.mem_univ (Fin.last N)) (Finset.mem_univ ⟨N - 1, by omega⟩) hne
  have hT_sum : (gridStep N) ^ 2 * (T1 + T2) ≤ ‖p‖ ^ 2 := by
    rw [Ph.norm_eq, ← real_inner_self_eq_norm_sq, DiscreteL2Space.inner_eq_sum,
      Fintype.sum_prod_type_right]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg (gridStep N))
    have hne : (Fin.last N : Fin (N + 1)) ≠ ⟨N - 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simpa only [T1, T2, sq] using Finset.add_le_sum
      (f := fun j : Fin (N + 1) ↦ ∑ i : Fin (N + 1), p.val (i, j) * p.val (i, j))
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
      (Finset.mem_univ (Fin.last N)) (Finset.mem_univ ⟨N - 1, by omega⟩) hne
  have hT1_le : (gridStep N) ^ 2 * T1 ≤ ‖p‖ ^ 2 := by
    have hT2 : 0 ≤ T2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    nlinarith [sq_nonneg (gridStep N)]
  have hS1_le : (gridStep N) ^ 2 * S1 ≤ ‖p‖ ^ 2 := by
    have hS2 : 0 ≤ S2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    nlinarith [sq_nonneg (gridStep N)]
  have hcol_bound : ∀ (f : Dh N) (c1 c2 c3 : ℝ),
      (∀ i : Fin (N + 1),
        (∑ j : Fin (N + 1), f (i, j) * f (i, j)) ≤
          if i.1 = N - 1 then c1
          else if i.1 = N - 2 then c2
          else if i.1 = N - 3 then c3 else 0) →
      ‖f‖ ^ 2 ≤ (gridStep N) ^ 2 * (c1 + c2 + c3) := by
    intro f c1 c2 c3 hcol
    rw [← real_inner_self_eq_norm_sq, DiscreteL2Space.inner_eq_sum, Fintype.sum_prod_type]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have h12 : (⟨N - 1, by omega⟩ : Fin (N + 1)) ≠ ⟨N - 2, by omega⟩ := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    have h13 : (⟨N - 1, by omega⟩ : Fin (N + 1)) ≠ ⟨N - 3, by omega⟩ := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    have h23 : (⟨N - 2, by omega⟩ : Fin (N + 1)) ≠ ⟨N - 3, by omega⟩ := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    calc ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), f (i, j) * f (i, j)
        ≤ ∑ i : Fin (N + 1),
            (if i.1 = N - 1 then c1 else if i.1 = N - 2 then c2
             else if i.1 = N - 3 then c3 else 0) := Finset.sum_le_sum fun i _ ↦ hcol i
      _ = c1 + c2 + c3 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨N - 1, by omega⟩ : Fin (N + 1))),
            ← Finset.add_sum_erase _ _
              (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ (⟨N - 2, by omega⟩ : Fin (N + 1))⟩),
            ← Finset.add_sum_erase _ _
              (Finset.mem_erase.mpr ⟨h23.symm, Finset.mem_erase.mpr
                ⟨h13.symm, Finset.mem_univ (⟨N - 3, by omega⟩ : Fin (N + 1))⟩⟩)]
          simp only [↓reduceIte, show ¬(N - 2 = N - 1) by omega,
            show ¬(N - 3 = N - 1) by omega, show ¬(N - 3 = N - 2) by omega]
          have h0 : ∑ x ∈ ((Finset.univ.erase (⟨N - 1, by omega⟩ : Fin (N + 1))).erase
              ⟨N - 2, by omega⟩).erase ⟨N - 3, by omega⟩,
              (if x.1 = N - 1 then c1 else if x.1 = N - 2 then c2
               else if x.1 = N - 3 then c3 else 0) = 0 := by
            refine Finset.sum_eq_zero fun x hx ↦ ?_
            simp only [Finset.mem_erase] at hx
            have hx1 : x.1 ≠ N - 1 := fun h ↦ hx.2.2.1 (Fin.ext h)
            have hx2 : x.1 ≠ N - 2 := fun h ↦ hx.2.1 (Fin.ext h)
            have hx3 : x.1 ≠ N - 3 := fun h ↦ hx.1 (Fin.ext h)
            simp only [hx1, hx2, hx3, ↓reduceIte]
          rw [h0]; ring
  have hrow_bound : ∀ (f : Dh N) (c1 c2 c3 : ℝ),
      (∀ j : Fin (N + 1),
        (∑ i : Fin (N + 1), f (i, j) * f (i, j)) ≤
          if j.1 = N - 1 then c1
          else if j.1 = N - 2 then c2
          else if j.1 = N - 3 then c3 else 0) →
      ‖f‖ ^ 2 ≤ (gridStep N) ^ 2 * (c1 + c2 + c3) := by
    intro f c1 c2 c3 hrow
    have hswap : ‖f‖ ^ 2 = ‖(⟨fun pt ↦ f (pt.2, pt.1)⟩ : Dh N)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        DiscreteL2Space.inner_eq_sum, DiscreteL2Space.inner_eq_sum]
      simp only [DiscreteL2Space.mk_apply]
      congr 1; rw [Fintype.sum_prod_type, Fintype.sum_prod_type_right]
    rw [hswap]
    exact hcol_bound _ c1 c2 c3 hrow
  have hcol_ux_le : ∀ i : Fin (N + 1),
      (∑ j : Fin (N + 1),
        (doubleEdgeLift hN p).x.val (i, j) * (doubleEdgeLift hN p).x.val (i, j)) ≤
      (gridStep N) ^ 2 *
        (if i.1 = N - 1 then S1 else if i.1 = N - 2 then 4 * S1 + 4 * S2 + 3 * T1 else 0) := by
    intro i
    simp only [doubleEdgeLift, DiscreteL2Space.mk_apply]
    by_cases hi1 : i.1 = N - 1
    · simp only [hi1, ↓reduceIte, S1, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hj : 1 ≤ j.1 ∧ j.1 ≤ N - 1
      · rw [doubleEdgeUxVal_pen p.val hi1 hj.1 hj.2]; ring_nf; exact le_rfl
      · have h0 : doubleEdgeUxVal N p.val (i, j) = 0 := by
          simp only [doubleEdgeUxVal, hi1, hj, and_false, show N - 1 ≠ N - 2 by omega,
            false_and, ↓reduceIte, ↓reduceDIte]
        rw [h0, mul_zero]; positivity
    · by_cases hi2 : i.1 = N - 2
      · simp only [hi1, ↓reduceIte]
        simp only [hi2, ↓reduceIte, S1, S2, T1]
        calc ∑ j : Fin (N + 1), doubleEdgeUxVal N p.val (i, j) * doubleEdgeUxVal N p.val (i, j)
            ≤ ∑ j : Fin (N + 1), (gridStep N) ^ 2 *
                (2 * p.val (Fin.last N, j) ^ 2 + 2 * p.val (⟨N - 1, by omega⟩, j) ^ 2 +
                  if j = ⟨N - 1, by omega⟩ then
                    2 * p.val (Fin.last N, ⟨N - 1, by omega⟩) ^ 2 +
                    2 * p.val (⟨N - 1, by omega⟩, ⟨N - 1, by omega⟩) ^ 2 +
                    3 * p.val (⟨N - 1, by omega⟩, Fin.last N) ^ 2
                  else 0) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              by_cases hj_pen : j = ⟨N - 1, by omega⟩
              · subst hj_pen; rw [doubleEdgeUxVal_corner hN p.val hi2 (by simp)]
                simp only [↓reduceIte]
                have h3 : (p.val (Fin.last N, ⟨N - 1, by omega⟩) +
                    p.val (⟨N - 1, by omega⟩, ⟨N - 1, by omega⟩) +
                    p.val (⟨N - 1, by omega⟩, Fin.last N)) ^ 2 ≤
                    2 * p.val (Fin.last N, ⟨N - 1, by omega⟩) ^ 2 +
                    2 * p.val (⟨N - 1, by omega⟩, ⟨N - 1, by omega⟩) ^ 2 +
                    (2 * p.val (Fin.last N, ⟨N - 1, by omega⟩) ^ 2 +
                     2 * p.val (⟨N - 1, by omega⟩, ⟨N - 1, by omega⟩) ^ 2 +
                     3 * p.val (⟨N - 1, by omega⟩, Fin.last N) ^ 2) := by
                  set a := p.val (Fin.last N, ⟨N - 1, by omega⟩)
                  set b := p.val (⟨N - 1, by omega⟩, ⟨N - 1, by omega⟩)
                  set c := p.val (⟨N - 1, by omega⟩, Fin.last N)
                  have h1 := sq_nonneg (a - b)
                  have h2 := sq_nonneg (a - c)
                  have h3' := sq_nonneg (b - c)
                  have h4 := sq_nonneg a
                  have h5 := sq_nonneg b
                  ring_nf at h1 h2 h3' h4 h5 ⊢
                  linarith
                have hm := mul_le_mul_of_nonneg_left h3 (sq_nonneg (gridStep N))
                have hprod : (-gridStep N * (p.val (Fin.last N, ⟨N - 1, by omega⟩) +
                    p.val (⟨N - 1, by omega⟩, ⟨N - 1, by omega⟩) +
                    p.val (⟨N - 1, by omega⟩, Fin.last N))) *
                  (-gridStep N * (p.val (Fin.last N, ⟨N - 1, by omega⟩) +
                    p.val (⟨N - 1, by omega⟩, ⟨N - 1, by omega⟩) +
                    p.val (⟨N - 1, by omega⟩, Fin.last N))) =
                  (gridStep N) ^ 2 * (p.val (Fin.last N, ⟨N - 1, by omega⟩) +
                    p.val (⟨N - 1, by omega⟩, ⟨N - 1, by omega⟩) +
                    p.val (⟨N - 1, by omega⟩, Fin.last N)) ^ 2 := by ring
                rw [hprod]; exact hm
              · have hj_ne : j.1 ≠ N - 1 := fun h ↦ hj_pen (Fin.ext h)
                simp only [hj_pen, ↓reduceIte, add_zero]
                by_cases hj12 : 1 ≤ j.1 ∧ j.1 ≤ N - 2
                · rw [doubleEdgeUxVal_pen2 hN p.val hi2 hj12.1 hj12.2]
                  have h2 : (p.val (Fin.last N, j) + p.val (⟨N - 1, by omega⟩, j)) ^ 2 ≤
                      2 * p.val (Fin.last N, j) ^ 2 + 2 * p.val (⟨N - 1, by omega⟩, j) ^ 2 := by
                    nlinarith [sq_nonneg (p.val (Fin.last N, j) - p.val (⟨N - 1, by omega⟩, j))]
                  have hm := mul_le_mul_of_nonneg_left h2 (sq_nonneg (gridStep N))
                  have hprod : (-gridStep N * (p.val (Fin.last N, j) +
                      p.val (⟨N - 1, by omega⟩, j))) *
                    (-gridStep N * (p.val (Fin.last N, j) + p.val (⟨N - 1, by omega⟩, j))) =
                    (gridStep N) ^ 2 * (p.val (Fin.last N, j) +
                      p.val (⟨N - 1, by omega⟩, j)) ^ 2 := by ring
                  rw [hprod]; exact hm
                · have hz : doubleEdgeUxVal N p.val (i, j) = 0 := by
                    simp only [doubleEdgeUxVal, hi2, hj12, hj_ne, show N - 2 ≠ N - 1 by omega,
                      false_and, and_false, ↓reduceIte, ↓reduceDIte]
                  rw [hz, mul_zero]; positivity
          _ ≤ (gridStep N) ^ 2 * (4 * S1 + 4 * S2 + 3 * T1) := by
              simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq',
                Finset.mem_univ, ↓reduceIte, S1, S2, T1]
              have hle1 := Finset.single_le_sum
                (f := fun j' : Fin (N + 1) ↦ p.val (Fin.last N, j') ^ 2)
                (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (⟨N - 1, by omega⟩ : Fin (N + 1)))
              have hle2 := Finset.single_le_sum
                (f := fun j' : Fin (N + 1) ↦ p.val (⟨N - 1, by omega⟩, j') ^ 2)
                (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (⟨N - 1, by omega⟩ : Fin (N + 1)))
              have hle3 := Finset.single_le_sum
                (f := fun i' : Fin (N + 1) ↦ p.val (i', Fin.last N) ^ 2)
                (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (⟨N - 1, by omega⟩ : Fin (N + 1)))
              nlinarith [sq_nonneg (gridStep N)]
      · simp only [hi1, hi2, ↓reduceIte, mul_zero]
        refine le_of_eq (Finset.sum_eq_zero fun j _ ↦ ?_)
        rw [doubleEdgeUxVal_of_ne p.val hi1 hi2, mul_zero]
  have hrow_uy_le : ∀ j : Fin (N + 1),
      (∑ i : Fin (N + 1),
        (doubleEdgeLift hN p).y.val (i, j) * (doubleEdgeLift hN p).y.val (i, j)) ≤
      (gridStep N) ^ 2 *
        (if j.1 = N - 1 then T1 else if j.1 = N - 2 then 2 * T1 + 2 * T2 else 0) := by
    intro j
    simp only [doubleEdgeLift, DiscreteL2Space.mk_apply]
    by_cases hj1 : j.1 = N - 1
    · simp only [hj1, ↓reduceIte, T1, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hi : 1 ≤ i.1 ∧ i.1 ≤ N - 1
      · rw [doubleEdgeUyVal_pen p.val hj1 hi.1 hi.2]; ring_nf; exact le_rfl
      · have h0 : doubleEdgeUyVal N p.val (i, j) = 0 := by
          simp only [doubleEdgeUyVal, hj1, hi, and_false, show N - 1 ≠ N - 2 by omega,
            false_and, ↓reduceIte]
        rw [h0, mul_zero]; positivity
    · by_cases hj2 : j.1 = N - 2
      · simp only [hj1, ↓reduceIte]
        simp only [hj2, ↓reduceIte, T1, T2]
        calc ∑ i : Fin (N + 1), doubleEdgeUyVal N p.val (i, j) * doubleEdgeUyVal N p.val (i, j)
            ≤ ∑ i : Fin (N + 1), (gridStep N) ^ 2 *
                (2 * p.val (i, Fin.last N) ^ 2 + 2 * p.val (i, ⟨N - 1, by omega⟩) ^ 2) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              by_cases hi12 : 1 ≤ i.1 ∧ i.1 ≤ N - 2
              · rw [doubleEdgeUyVal_pen2 hN p.val hj2 hi12.1 hi12.2]
                have h2 : (p.val (i, Fin.last N) + p.val (i, ⟨N - 1, by omega⟩)) ^ 2 ≤
                    2 * p.val (i, Fin.last N) ^ 2 + 2 * p.val (i, ⟨N - 1, by omega⟩) ^ 2 := by
                  nlinarith [sq_nonneg (p.val (i, Fin.last N) - p.val (i, ⟨N - 1, by omega⟩))]
                have hm := mul_le_mul_of_nonneg_left h2 (sq_nonneg (gridStep N))
                have hprod : (-gridStep N * (p.val (i, Fin.last N) +
                    p.val (i, ⟨N - 1, by omega⟩))) *
                  (-gridStep N * (p.val (i, Fin.last N) + p.val (i, ⟨N - 1, by omega⟩))) =
                  (gridStep N) ^ 2 * (p.val (i, Fin.last N) +
                    p.val (i, ⟨N - 1, by omega⟩)) ^ 2 := by ring
                rw [hprod]; exact hm
              · have hz : doubleEdgeUyVal N p.val (i, j) = 0 := by
                  simp only [doubleEdgeUyVal, hj2, hi12, show N - 2 ≠ N - 1 by omega,
                    false_and, and_false, ↓reduceIte]
                rw [hz, mul_zero]; positivity
          _ = (gridStep N) ^ 2 * (2 * T1 + 2 * T2) := by
              simp only [← Finset.mul_sum, Finset.sum_add_distrib, T1, T2]
      · simp only [hj1, hj2, ↓reduceIte, mul_zero]
        refine le_of_eq (Finset.sum_eq_zero fun i _ ↦ ?_)
        rw [doubleEdgeUyVal_of_ne p.val hj1 hj2, mul_zero]
  have hdx_ux : ‖diffXPos N (doubleEdgeLift hN p).x.val‖ ^ 2 ≤ 15 * ‖p‖ ^ 2 := by
    have h := hcol_bound (diffXPos N (doubleEdgeLift hN p).x.val)
      S1 (2 * S2 + 2 * T1) (4 * S1 + 4 * S2 + 3 * T1) (by
        intro i; simp only [diffXPos_apply]
        by_cases hi1 : i.1 = N - 1
        · simp only [hi1, show N - 1 < N by omega, ↓reduceDIte, ↓reduceIte, S1]
          calc ∑ j : Fin (N + 1), ((doubleEdgeLift hN p).x.val (⟨N - 1 + 1, by omega⟩, j) -
                (doubleEdgeLift hN p).x.val (i, j)) / gridStep N *
                (((doubleEdgeLift hN p).x.val (⟨N - 1 + 1, by omega⟩, j) -
                  (doubleEdgeLift hN p).x.val (i, j)) / gridStep N)
              ≤ ∑ j : Fin (N + 1), p.val (Fin.last N, j) ^ 2 := by
                refine Finset.sum_le_sum fun j _ ↦ ?_
                have hz : (doubleEdgeLift hN p).x.val (⟨N - 1 + 1, by omega⟩, j) = 0 :=
                  (doubleEdgeLift hN p).x.mem _ (Or.inr (Or.inl (by simp; omega)))
                rw [hz, zero_sub]
                by_cases hj : 1 ≤ j.1 ∧ j.1 ≤ N - 1
                · simp only [doubleEdgeLift, DiscreteL2Space.mk_apply,
                    doubleEdgeUxVal_pen p.val hi1 hj.1 hj.2]
                  have hcan : (-(-gridStep N * p.val (Fin.last N, j))) / gridStep N =
                      p.val (Fin.last N, j) := by field_simp [hh]
                  rw [hcan]; ring_nf; exact le_rfl
                · have hux0 : (doubleEdgeLift hN p).x.val (i, j) = 0 := by
                    simp only [doubleEdgeLift, DiscreteL2Space.mk_apply, doubleEdgeUxVal, hi1, hj,
                      and_false, show N - 1 ≠ N - 2 by omega, false_and, ↓reduceIte, ↓reduceDIte]
                  rw [hux0]; simp [sq_nonneg]
            _ = _ := rfl
        · by_cases hi2 : i.1 = N - 2
          · simp only [hi1, ↓reduceIte]
            simp only [hi2, show N - 2 < N by omega, ↓reduceDIte, ↓reduceIte, S2, T1]
            calc ∑ j : Fin (N + 1), ((doubleEdgeLift hN p).x.val (⟨N - 2 + 1, by omega⟩, j) -
                  (doubleEdgeLift hN p).x.val (i, j)) / gridStep N *
                  (((doubleEdgeLift hN p).x.val (⟨N - 2 + 1, by omega⟩, j) -
                    (doubleEdgeLift hN p).x.val (i, j)) / gridStep N)
                ≤ ∑ j : Fin (N + 1), (2 * p.val (⟨N - 1, by omega⟩, j) ^ 2 +
                    if j = ⟨N - 1, by omega⟩ then 2 * p.val (⟨N - 1, by omega⟩, Fin.last N) ^ 2
                    else 0) := by
                  refine Finset.sum_le_sum fun j _ ↦ ?_
                  simp only [doubleEdgeLift, DiscreteL2Space.mk_apply]
                  by_cases hj_pen : j = ⟨N - 1, by omega⟩
                  · subst hj_pen
                    have hz1 : doubleEdgeUxVal N p.val (⟨N - 2 + 1, by omega⟩, ⟨N - 1, by omega⟩) =
                        -gridStep N * p.val (Fin.last N, ⟨N - 1, by omega⟩) :=
                      doubleEdgeUxVal_pen p.val (by simp; omega) (by simp; omega) (by simp)
                    rw [hz1, doubleEdgeUxVal_corner hN p.val hi2 (by simp)]
                    simp only [↓reduceIte]
                    have hcan : (-gridStep N * p.val (Fin.last N, ⟨N - 1, by omega⟩) -
                        -gridStep N * (p.val (Fin.last N, ⟨N - 1, by omega⟩) +
                          p.val (⟨N - 1, by omega⟩, ⟨N - 1, by omega⟩) +
                          p.val (⟨N - 1, by omega⟩, Fin.last N))) / gridStep N =
                        p.val (⟨N - 1, by omega⟩, ⟨N - 1, by omega⟩) +
                          p.val (⟨N - 1, by omega⟩, Fin.last N) := by field_simp [hh]; ring
                    rw [hcan]; ring_nf
                    nlinarith [sq_nonneg (p.val (⟨N - 1, by omega⟩, ⟨N - 1, by omega⟩) -
                        p.val (⟨N - 1, by omega⟩, Fin.last N))]
                  · have hj_ne : j.1 ≠ N - 1 := fun h ↦ hj_pen (Fin.ext h)
                    simp only [hj_pen, ↓reduceIte, add_zero]
                    by_cases hj12 : 1 ≤ j.1 ∧ j.1 ≤ N - 2
                    · rw [doubleEdgeUxVal_pen p.val (by simp; omega) hj12.1 (by omega),
                        doubleEdgeUxVal_pen2 hN p.val hi2 hj12.1 hj12.2]
                      have hcan : (-gridStep N * p.val (Fin.last N, j) -
                          -gridStep N * (p.val (Fin.last N, j) +
                            p.val (⟨N - 1, by omega⟩, j))) / gridStep N =
                          p.val (⟨N - 1, by omega⟩, j) := by field_simp [hh]; ring
                      rw [hcan]
                      nlinarith [sq_nonneg (p.val (⟨N - 1, by omega⟩, j))]
                    · have hj_not : ¬(1 ≤ j.1 ∧ j.1 ≤ N - 1) := by omega
                      have hz1 : doubleEdgeUxVal N p.val (⟨N - 2 + 1, by omega⟩, j) = 0 := by
                        simp only [doubleEdgeUxVal, hj_not, hj12, hj_ne,
                          show N - 2 + 1 = N - 1 by omega, show N - 1 ≠ N - 2 by omega,
                          and_false, ↓reduceIte, ↓reduceDIte]
                      have hz2 : doubleEdgeUxVal N p.val (i, j) = 0 := by
                        simp only [doubleEdgeUxVal, hi2, hj_not, hj12, hj_ne,
                          show N - 2 ≠ N - 1 by omega, and_false, ↓reduceIte, ↓reduceDIte]
                      rw [hz1, hz2]; simp [sq_nonneg]
              _ ≤ 2 * (∑ j : Fin (N + 1), p.val (⟨N - 1, by omega⟩, j) ^ 2) +
                    2 * ∑ i' : Fin (N + 1), p.val (i', Fin.last N) ^ 2 := by
                  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
                    Finset.mem_univ, ↓reduceIte]
                  have hle := Finset.single_le_sum
                    (f := fun i' : Fin (N + 1) ↦ p.val (i', Fin.last N) ^ 2)
                    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (⟨N - 1, by omega⟩ : Fin (N + 1)))
                  linarith
          · by_cases hi3 : i.1 = N - 3
            · simp only [hi1, hi2, ↓reduceIte]
              simp only [hi3, show N - 3 < N by omega, ↓reduceDIte, ↓reduceIte]
              calc ∑ j : Fin (N + 1), ((doubleEdgeLift hN p).x.val (⟨N - 3 + 1, by omega⟩, j) -
                    (doubleEdgeLift hN p).x.val (i, j)) / gridStep N *
                    (((doubleEdgeLift hN p).x.val (⟨N - 3 + 1, by omega⟩, j) -
                      (doubleEdgeLift hN p).x.val (i, j)) / gridStep N)
                  ≤ (gridStep N)⁻¹ ^ 2 *
                      ∑ j : Fin (N + 1), (doubleEdgeLift hN p).x.val (⟨N - 3 + 1, by omega⟩, j) *
                        (doubleEdgeLift hN p).x.val (⟨N - 3 + 1, by omega⟩, j) := by
                    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
                    have hz : (doubleEdgeLift hN p).x.val (i, j) = 0 :=
                      doubleEdgeUxVal_of_ne p.val hi1 hi2
                    rw [hz, sub_zero, div_eq_mul_inv]; ring_nf; exact le_rfl
                _ ≤ 4 * S1 + 4 * S2 + 3 * T1 := by
                    have hidx : (⟨N - 3 + 1, by omega⟩ : Fin (N + 1)) = ⟨N - 2, by omega⟩ :=
                      Fin.ext (by simp; omega)
                    have hc := hcol_ux_le ⟨N - 2, by omega⟩
                    rw [hidx]
                    simp only [show ¬(N - 2 = N - 1) by omega, ↓reduceIte] at hc
                    have hm := mul_le_mul_of_nonneg_left hc (sq_nonneg (gridStep N)⁻¹)
                    have hcan : (gridStep N)⁻¹ ^ 2 *
                        ((gridStep N) ^ 2 * (4 * S1 + 4 * S2 + 3 * T1)) =
                        4 * S1 + 4 * S2 + 3 * T1 := by field_simp [hh]
                    linarith
            · simp only [hi1, hi2, hi3, ↓reduceIte]
              refine le_of_eq (Finset.sum_eq_zero fun j _ ↦ ?_)
              split_ifs with hlt
              · have hz1 : (doubleEdgeLift hN p).x.val (⟨i.1 + 1, by omega⟩, j) = 0 :=
                  doubleEdgeUxVal_of_ne p.val (by simp; omega) (by simp; omega)
                have hz2 : (doubleEdgeLift hN p).x.val (i, j) = 0 :=
                  doubleEdgeUxVal_of_ne p.val hi1 hi2
                rw [hz1, hz2]; simp
              · simp)
    have hS1 : 0 ≤ S1 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hS2_le : (gridStep N) ^ 2 * S2 ≤ ‖p‖ ^ 2 := by
      nlinarith [sq_nonneg (gridStep N)]
    have hdist : (gridStep N) ^ 2 * (S1 + (2 * S2 + 2 * T1) + (4 * S1 + 4 * S2 + 3 * T1)) =
        5 * ((gridStep N) ^ 2 * (S1 + S2)) + (gridStep N) ^ 2 * S2 +
          5 * ((gridStep N) ^ 2 * T1) := by ring
    rw [hdist] at h
    linarith
  have hdy_ux : ‖diffYPos N (doubleEdgeLift hN p).x.val‖ ^ 2 ≤ 32 * ‖p‖ ^ 2 := by
    have hux_norm :
        ‖(doubleEdgeLift hN p).x.val‖ ^ 2 ≤ (gridStep N) ^ 4 * (5 * S1 + 4 * S2 + 3 * T1) := by
      have h := hcol_bound (doubleEdgeLift hN p).x.val
        ((gridStep N) ^ 2 * S1) ((gridStep N) ^ 2 * (4 * S1 + 4 * S2 + 3 * T1)) 0 (by
        intro i
        by_cases hi1 : i.1 = N - 1
        · simp only [hi1, ↓reduceIte]
          have hc := hcol_ux_le i; simp only [hi1, ↓reduceIte] at hc; exact hc
        · by_cases hi2 : i.1 = N - 2
          · simp only [hi1, ↓reduceIte]; simp only [hi2, ↓reduceIte]
            have hc := hcol_ux_le i; simp only [hi1, ↓reduceIte] at hc
            simp only [hi2, ↓reduceIte] at hc; exact hc
          · simp only [hi1, hi2, ↓reduceIte]
            have hc := hcol_ux_le i; simp only [hi1, hi2, ↓reduceIte, mul_zero] at hc
            split_ifs <;> exact hc)
      linarith
    have hstep := norm_diffYPos_sq_le_four (doubleEdgeLift hN p).x.val
    have hm := mul_le_mul_of_nonneg_left hux_norm (by positivity : 0 ≤ 4 * (gridStep N)⁻¹ ^ 2)
    have hcan : 4 * (gridStep N)⁻¹ ^ 2 * ((gridStep N) ^ 4 * (5 * S1 + 4 * S2 + 3 * T1)) =
        (gridStep N) ^ 2 * (20 * S1 + 16 * S2 + 12 * T1) := by field_simp [hh]; ring
    have hS1 : 0 ≤ S1 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    nlinarith [sq_nonneg (gridStep N)]
  have hdy_uy : ‖diffYPos N (doubleEdgeLift hN p).y.val‖ ^ 2 ≤ 4 * ‖p‖ ^ 2 := by
    have h := hrow_bound (diffYPos N (doubleEdgeLift hN p).y.val)
      T1 (T1 + T2) (2 * T1 + 2 * T2) (by
        intro j; simp only [diffYPos_apply]
        by_cases hj1 : j.1 = N - 1
        · simp only [hj1, show N - 1 < N by omega, ↓reduceDIte, ↓reduceIte, T1]
          calc ∑ i : Fin (N + 1), ((doubleEdgeLift hN p).y.val (i, ⟨N - 1 + 1, by omega⟩) -
                (doubleEdgeLift hN p).y.val (i, j)) / gridStep N *
                (((doubleEdgeLift hN p).y.val (i, ⟨N - 1 + 1, by omega⟩) -
                  (doubleEdgeLift hN p).y.val (i, j)) / gridStep N)
              ≤ ∑ i : Fin (N + 1), p.val (i, Fin.last N) ^ 2 := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                have hz : (doubleEdgeLift hN p).y.val (i, ⟨N - 1 + 1, by omega⟩) = 0 :=
                  (doubleEdgeLift hN p).y.mem _ (Or.inr (Or.inr (Or.inr (by simp; omega))))
                rw [hz, zero_sub]
                by_cases hi : 1 ≤ i.1 ∧ i.1 ≤ N - 1
                · simp only [doubleEdgeLift, DiscreteL2Space.mk_apply,
                    doubleEdgeUyVal_pen p.val hj1 hi.1 hi.2]
                  have hcan : (-(-gridStep N * p.val (i, Fin.last N))) / gridStep N =
                      p.val (i, Fin.last N) := by field_simp [hh]
                  rw [hcan]; ring_nf; exact le_rfl
                · have huy0 : (doubleEdgeLift hN p).y.val (i, j) = 0 := by
                    simp only [doubleEdgeLift, DiscreteL2Space.mk_apply, doubleEdgeUyVal, hj1, hi,
                      and_false, show N - 1 ≠ N - 2 by omega, false_and, ↓reduceIte]
                  rw [huy0]; simp [sq_nonneg]
            _ = _ := rfl
        · by_cases hj2 : j.1 = N - 2
          · simp only [hj1, ↓reduceIte]
            simp only [hj2, show N - 2 < N by omega, ↓reduceDIte, ↓reduceIte, T1, T2]
            calc ∑ i : Fin (N + 1), ((doubleEdgeLift hN p).y.val (i, ⟨N - 2 + 1, by omega⟩) -
                  (doubleEdgeLift hN p).y.val (i, j)) / gridStep N *
                  (((doubleEdgeLift hN p).y.val (i, ⟨N - 2 + 1, by omega⟩) -
                    (doubleEdgeLift hN p).y.val (i, j)) / gridStep N)
                ≤ ∑ i : Fin (N + 1),
                    (p.val (i, Fin.last N) ^ 2 + p.val (i, ⟨N - 1, by omega⟩) ^ 2) := by
                  refine Finset.sum_le_sum fun i _ ↦ ?_
                  simp only [doubleEdgeLift, DiscreteL2Space.mk_apply]
                  by_cases hi12 : 1 ≤ i.1 ∧ i.1 ≤ N - 2
                  · rw [doubleEdgeUyVal_pen p.val (by simp; omega) hi12.1 (by omega),
                      doubleEdgeUyVal_pen2 hN p.val hj2 hi12.1 hi12.2]
                    have hcan : (-gridStep N * p.val (i, Fin.last N) -
                        -gridStep N * (p.val (i, Fin.last N) +
                          p.val (i, ⟨N - 1, by omega⟩))) / gridStep N =
                        p.val (i, ⟨N - 1, by omega⟩) := by field_simp [hh]; ring
                    rw [hcan]; linarith [sq_nonneg (p.val (i, Fin.last N)),
                      show p.val (i, ⟨N - 1, by omega⟩) * p.val (i, ⟨N - 1, by omega⟩) =
                        p.val (i, ⟨N - 1, by omega⟩) ^ 2 by ring]
                  · have hz2 : doubleEdgeUyVal N p.val (i, j) = 0 := by
                      simp only [doubleEdgeUyVal, hj2, hi12, show N - 2 ≠ N - 1 by omega,
                        false_and, and_false, ↓reduceIte]
                    rw [hz2, sub_zero]
                    by_cases hi_pen : i.1 = N - 1
                    · rw [doubleEdgeUyVal_pen p.val (by simp; omega) (by omega) (by omega)]
                      have hcan : (-gridStep N * p.val (i, Fin.last N)) / gridStep N =
                          -p.val (i, Fin.last N) := by field_simp [hh]
                      rw [hcan]; linarith [sq_nonneg (p.val (i, ⟨N - 1, by omega⟩)),
                        show -p.val (i, Fin.last N) * -p.val (i, Fin.last N) =
                          p.val (i, Fin.last N) ^ 2 by ring]
                    · have hi_not : ¬(1 ≤ i.1 ∧ i.1 ≤ N - 1) := by omega
                      have hz1 : doubleEdgeUyVal N p.val (i, ⟨N - 2 + 1, by omega⟩) = 0 := by
                        simp only [doubleEdgeUyVal, show N - 2 + 1 = N - 1 by omega, hi_not, hi12,
                          show N - 1 ≠ N - 2 by omega, and_false, ↓reduceIte]
                      rw [hz1]; simp only [zero_div, mul_zero]; positivity
              _ = _ := by rw [Finset.sum_add_distrib]
          · by_cases hj3 : j.1 = N - 3
            · simp only [hj1, hj2, ↓reduceIte]
              simp only [hj3, show N - 3 < N by omega, ↓reduceDIte, ↓reduceIte]
              calc ∑ i : Fin (N + 1), ((doubleEdgeLift hN p).y.val (i, ⟨N - 3 + 1, by omega⟩) -
                    (doubleEdgeLift hN p).y.val (i, j)) / gridStep N *
                    (((doubleEdgeLift hN p).y.val (i, ⟨N - 3 + 1, by omega⟩) -
                      (doubleEdgeLift hN p).y.val (i, j)) / gridStep N)
                  ≤ (gridStep N)⁻¹ ^ 2 *
                      ∑ i : Fin (N + 1), (doubleEdgeLift hN p).y.val (i, ⟨N - 3 + 1, by omega⟩) *
                        (doubleEdgeLift hN p).y.val (i, ⟨N - 3 + 1, by omega⟩) := by
                    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
                    have hz : (doubleEdgeLift hN p).y.val (i, j) = 0 :=
                      doubleEdgeUyVal_of_ne p.val hj1 hj2
                    rw [hz, sub_zero, div_eq_mul_inv]; ring_nf; exact le_rfl
                _ ≤ 2 * T1 + 2 * T2 := by
                    have hidx : (⟨N - 3 + 1, by omega⟩ : Fin (N + 1)) = ⟨N - 2, by omega⟩ :=
                      Fin.ext (by simp; omega)
                    have hc := hrow_uy_le ⟨N - 2, by omega⟩
                    rw [hidx]
                    simp only [show ¬(N - 2 = N - 1) by omega, ↓reduceIte] at hc
                    have hm := mul_le_mul_of_nonneg_left hc (sq_nonneg (gridStep N)⁻¹)
                    have hcan : (gridStep N)⁻¹ ^ 2 *
                        ((gridStep N) ^ 2 * (2 * T1 + 2 * T2)) = 2 * T1 + 2 * T2 := by
                      field_simp [hh]
                    linarith
            · simp only [hj1, hj2, hj3, ↓reduceIte]
              refine le_of_eq (Finset.sum_eq_zero fun i _ ↦ ?_)
              split_ifs with hlt
              · have hz1 : (doubleEdgeLift hN p).y.val (i, ⟨j.1 + 1, by omega⟩) = 0 :=
                  doubleEdgeUyVal_of_ne p.val (by simp; omega) (by simp; omega)
                have hz2 : (doubleEdgeLift hN p).y.val (i, j) = 0 :=
                  doubleEdgeUyVal_of_ne p.val hj1 hj2
                rw [hz1, hz2]; simp
              · simp)
    nlinarith [sq_nonneg (gridStep N)]
  have hdx_uy : ‖diffXPos N (doubleEdgeLift hN p).y.val‖ ^ 2 ≤ 12 * ‖p‖ ^ 2 := by
    have huy_norm : ‖(doubleEdgeLift hN p).y.val‖ ^ 2 ≤ (gridStep N) ^ 4 * (3 * T1 + 2 * T2) := by
      have h := hrow_bound (doubleEdgeLift hN p).y.val
        ((gridStep N) ^ 2 * T1) ((gridStep N) ^ 2 * (2 * T1 + 2 * T2)) 0 (by
        intro j
        by_cases hj1 : j.1 = N - 1
        · simp only [hj1, ↓reduceIte]
          have hc := hrow_uy_le j; simp only [hj1, ↓reduceIte] at hc; exact hc
        · by_cases hj2 : j.1 = N - 2
          · simp only [hj1, ↓reduceIte]; simp only [hj2, ↓reduceIte]
            have hc := hrow_uy_le j; simp only [hj1, ↓reduceIte] at hc
            simp only [hj2, ↓reduceIte] at hc; exact hc
          · simp only [hj1, hj2, ↓reduceIte]
            have hc := hrow_uy_le j; simp only [hj1, hj2, ↓reduceIte, mul_zero] at hc
            split_ifs <;> exact hc)
      linarith
    have hstep := norm_diffXPos_sq_le_four (doubleEdgeLift hN p).y.val
    have hm := mul_le_mul_of_nonneg_left huy_norm (by positivity : 0 ≤ 4 * (gridStep N)⁻¹ ^ 2)
    have hcan : 4 * (gridStep N)⁻¹ ^ 2 * ((gridStep N) ^ 4 * (3 * T1 + 2 * T2)) =
        (gridStep N) ^ 2 * (12 * T1 + 8 * T2) := by field_simp [hh]; ring
    have hT1 : 0 ≤ T1 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    nlinarith [sq_nonneg (gridStep N)]
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), Vh.norm_sq_eq,
    norm_D0h_eq_gradNorm, norm_D0h_eq_gradNorm, gradNorm_sq, gradNorm_sq,
    gradInner_self_eq_norm_sq, gradInner_self_eq_norm_sq]
  nlinarith [sq_nonneg ‖p‖]

/-- Outer-layer vanishing (away from the corner $(N - 2, N - 1)$) and $L_2^h$ norm bound for
$p - \mathrm{div}_h(\mathrm{doubleEdgeLift}\; p)$ when $N \ge 4$. -/
theorem sub_divH_doubleEdgeLift_props {N : ℕ} [NeZero N] (hN : 4 ≤ N) (p : Ph N) :
    (∀ pt : GridPoint N,
      (pt.1.1 = 0 ∨ pt.1.1 = N - 1 ∨ pt.1.1 = N ∨
        pt.2.1 = 0 ∨ pt.2.1 = N - 1 ∨ pt.2.1 = N) →
      ¬(pt.1.1 = N - 2 ∧ pt.2.1 = N - 1) →
      (p.val - divH N (doubleEdgeLift hN p)) pt = 0) ∧
    ‖p.val - divH N (doubleEdgeLift hN p)‖ ^ 2 ≤ 10 * ‖p‖ ^ 2 := by
  have hh : gridStep N ≠ 0 := gridStep_ne_zero N
  have hout : ∀ pt : GridPoint N,
      (pt.1.1 = 0 ∨ pt.1.1 = N - 1 ∨ pt.1.1 = N ∨
        pt.2.1 = 0 ∨ pt.2.1 = N - 1 ∨ pt.2.1 = N) →
      ¬(pt.1.1 = N - 2 ∧ pt.2.1 = N - 1) →
      (p.val - divH N (doubleEdgeLift hN p)) pt = 0 := by
    intro pt hp hc
    simp only [DiscreteL2Space.sub_apply, divH_doubleEdgeLift_outer hN p hp hc, sub_self]
  refine ⟨hout, ?_⟩
  rw [← real_inner_self_eq_norm_sq, DiscreteL2Space.inner_eq_sum,
    Ph.norm_eq, ← real_inner_self_eq_norm_sq, DiscreteL2Space.inner_eq_sum]
  let rhs : GridPoint N → ℝ := fun pt ↦
    if pt.1.1 = N - 2 ∧ pt.2.1 = N - 1 then
      3 * (p.val (Fin.last N, ⟨N - 1, by omega⟩) * p.val (Fin.last N, ⟨N - 1, by omega⟩) +
           p.val (⟨N - 1, by omega⟩, ⟨N - 1, by omega⟩) *
             p.val (⟨N - 1, by omega⟩, ⟨N - 1, by omega⟩) +
           p.val (⟨N - 1, by omega⟩, Fin.last N) * p.val (⟨N - 1, by omega⟩, Fin.last N))
    else if pt.1.1 = 0 ∨ pt.1.1 = N - 1 ∨ pt.1.1 = N ∨
        pt.2.1 = 0 ∨ pt.2.1 = N - 1 ∨ pt.2.1 = N then 0
    else if pt.1.1 = N - 2 ∧ pt.2.1 = N - 2 then
      5 * (p.val pt * p.val pt +
           p.val (⟨N - 1, by omega⟩, pt.2) * p.val (⟨N - 1, by omega⟩, pt.2) +
           p.val (Fin.last N, pt.2) * p.val (Fin.last N, pt.2) +
           p.val (pt.1, ⟨N - 1, by omega⟩) * p.val (pt.1, ⟨N - 1, by omega⟩) +
           p.val (pt.1, Fin.last N) * p.val (pt.1, Fin.last N))
    else if pt.1.1 = N - 2 then
      3 * (p.val pt * p.val pt +
           p.val (⟨N - 1, by omega⟩, pt.2) * p.val (⟨N - 1, by omega⟩, pt.2) +
           p.val (Fin.last N, pt.2) * p.val (Fin.last N, pt.2))
    else if pt.2.1 = N - 2 then
      3 * (p.val pt * p.val pt +
           p.val (pt.1, ⟨N - 1, by omega⟩) * p.val (pt.1, ⟨N - 1, by omega⟩) +
           p.val (pt.1, Fin.last N) * p.val (pt.1, Fin.last N))
    else p.val pt * p.val pt
  have hpoint : ∀ pt : GridPoint N,
      (p.val - divH N (doubleEdgeLift hN p)) pt *
        (p.val - divH N (doubleEdgeLift hN p)) pt ≤ rhs pt := by
    intro pt
    dsimp only [rhs]
    by_cases hcor : pt.1.1 = N - 2 ∧ pt.2.1 = N - 1
    · simp only [hcor, and_self, ↓reduceIte, DiscreteL2Space.sub_apply]
      have hpos1 : 0 < pt.1.1 := by omega
      have hpos2 : 0 < pt.2.1 := by omega
      have hdiv : divH N (doubleEdgeLift hN p) pt =
          (doubleEdgeUxVal N p.val pt - doubleEdgeUxVal N p.val (⟨pt.1.1 - 1, by omega⟩, pt.2)) /
            gridStep N +
          (doubleEdgeUyVal N p.val pt - doubleEdgeUyVal N p.val (pt.1, ⟨pt.2.1 - 1, by omega⟩)) /
            gridStep N := by
        simp only [divH_apply, DiscreteL2Space.add_apply, diffXNeg_apply, diffYNeg_apply,
          doubleEdgeLift, DiscreteL2Space.mk_apply, hpos1, hpos2, ↓reduceDIte]
      have hux1 : doubleEdgeUxVal N p.val pt =
          -gridStep N * (p.val (Fin.last N, ⟨N - 1, by omega⟩) +
            p.val (⟨N - 1, by omega⟩, ⟨N - 1, by omega⟩) +
            p.val (⟨N - 1, by omega⟩, Fin.last N)) :=
        doubleEdgeUxVal_corner hN p.val hcor.1 hcor.2
      have hux0 : doubleEdgeUxVal N p.val (⟨pt.1.1 - 1, by omega⟩, pt.2) = 0 :=
        doubleEdgeUxVal_of_ne p.val (by simp; omega) (by simp; omega)
      have huy1 : doubleEdgeUyVal N p.val pt = -gridStep N * p.val (pt.1, Fin.last N) :=
        doubleEdgeUyVal_pen p.val hcor.2 (by omega) (by omega)
      have huy0 : doubleEdgeUyVal N p.val (pt.1, ⟨pt.2.1 - 1, by omega⟩) =
          -gridStep N * (p.val (pt.1, Fin.last N) + p.val (pt.1, ⟨N - 1, by omega⟩)) :=
        doubleEdgeUyVal_pen2 hN p.val (by simp; omega) (by omega) (by omega)
      have hp_eq : p.val (pt.1, ⟨N - 1, by omega⟩) = p.val pt := by
        congr 1; exact Prod.ext rfl (Fin.ext hcor.2.symm)
      rw [hdiv, hux1, hux0, huy1, huy0, hp_eq]
      have hval : p.val pt - ((-gridStep N * (p.val (Fin.last N, ⟨N - 1, by omega⟩) +
          p.val (⟨N - 1, by omega⟩, ⟨N - 1, by omega⟩) +
          p.val (⟨N - 1, by omega⟩, Fin.last N)) - 0) / gridStep N +
          (-gridStep N * p.val (pt.1, Fin.last N) -
            -gridStep N * (p.val (pt.1, Fin.last N) + p.val pt)) / gridStep N) =
          p.val (Fin.last N, ⟨N - 1, by omega⟩) +
            p.val (⟨N - 1, by omega⟩, ⟨N - 1, by omega⟩) +
            p.val (⟨N - 1, by omega⟩, Fin.last N) := by
        field_simp [hh]; ring
      rw [hval]
      set a := p.val (Fin.last N, ⟨N - 1, by omega⟩)
      set b := p.val (⟨N - 1, by omega⟩, ⟨N - 1, by omega⟩)
      set c := p.val (⟨N - 1, by omega⟩, Fin.last N)
      nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]
    · simp only [hcor, ↓reduceIte]
      by_cases hp : pt.1.1 = 0 ∨ pt.1.1 = N - 1 ∨ pt.1.1 = N ∨
          pt.2.1 = 0 ∨ pt.2.1 = N - 1 ∨ pt.2.1 = N
      · simp only [hp, ↓reduceIte, hout pt hp hcor, mul_zero, le_rfl]
      · simp only [hp, ↓reduceIte]
        have hbounds : 1 ≤ pt.1.1 ∧ pt.1.1 ≤ N - 2 ∧ 1 ≤ pt.2.1 ∧ pt.2.1 ≤ N - 2 := by
          have := pt.1.isLt; have := pt.2.isLt; omega
        have hpos1 : 0 < pt.1.1 := by omega
        have hpos2 : 0 < pt.2.1 := by omega
        have hdiv : divH N (doubleEdgeLift hN p) pt =
            (doubleEdgeUxVal N p.val pt - doubleEdgeUxVal N p.val (⟨pt.1.1 - 1, by omega⟩, pt.2)) /
              gridStep N +
            (doubleEdgeUyVal N p.val pt - doubleEdgeUyVal N p.val (pt.1, ⟨pt.2.1 - 1, by omega⟩)) /
              gridStep N := by
          simp only [divH_apply, DiscreteL2Space.add_apply, diffXNeg_apply, diffYNeg_apply,
            doubleEdgeLift, DiscreteL2Space.mk_apply, hpos1, hpos2, ↓reduceDIte]
        have hux_prev : doubleEdgeUxVal N p.val (⟨pt.1.1 - 1, by omega⟩, pt.2) = 0 :=
          doubleEdgeUxVal_of_ne p.val (by simp; omega) (by simp; omega)
        have huy_prev : doubleEdgeUyVal N p.val (pt.1, ⟨pt.2.1 - 1, by omega⟩) = 0 :=
          doubleEdgeUyVal_of_ne p.val (by simp; omega) (by simp; omega)
        by_cases hc : pt.1.1 = N - 2 ∧ pt.2.1 = N - 2
        · simp only [hc, and_self, ↓reduceIte, DiscreteL2Space.sub_apply]
          rw [hdiv, hux_prev, huy_prev,
            doubleEdgeUxVal_pen2 hN p.val hc.1 (by omega) (by omega),
            doubleEdgeUyVal_pen2 hN p.val hc.2 (by omega) (by omega)]
          have hval : p.val pt - ((-gridStep N * (p.val (Fin.last N, pt.2) +
              p.val (⟨N - 1, by omega⟩, pt.2)) - 0) / gridStep N +
              (-gridStep N * (p.val (pt.1, Fin.last N) +
                p.val (pt.1, ⟨N - 1, by omega⟩)) - 0) / gridStep N) =
              p.val pt + p.val (⟨N - 1, by omega⟩, pt.2) + p.val (Fin.last N, pt.2) +
                p.val (pt.1, ⟨N - 1, by omega⟩) + p.val (pt.1, Fin.last N) := by
            field_simp [hh]; ring
          rw [hval]
          set a := p.val pt
          set b := p.val (⟨N - 1, by omega⟩, pt.2)
          set c := p.val (Fin.last N, pt.2)
          set d := p.val (pt.1, ⟨N - 1, by omega⟩)
          set e := p.val (pt.1, Fin.last N)
          nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (a - e),
            sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (b - e), sq_nonneg (c - d),
            sq_nonneg (c - e), sq_nonneg (d - e)]
        · simp only [hc, ↓reduceIte, DiscreteL2Space.sub_apply]
          by_cases hi2 : pt.1.1 = N - 2
          · simp only [hi2, ↓reduceIte]
            have hj_ne : pt.2.1 ≠ N - 2 := fun h ↦ hc ⟨hi2, h⟩
            rw [hdiv, hux_prev, huy_prev,
              doubleEdgeUxVal_pen2 hN p.val hi2 (by omega) (by omega),
              doubleEdgeUyVal_of_ne p.val (by omega) hj_ne]
            have hval : p.val pt - ((-gridStep N * (p.val (Fin.last N, pt.2) +
                p.val (⟨N - 1, by omega⟩, pt.2)) - 0) / gridStep N + (0 - 0) / gridStep N) =
                p.val pt + p.val (⟨N - 1, by omega⟩, pt.2) + p.val (Fin.last N, pt.2) := by
              field_simp [hh]; ring
            rw [hval]
            set a := p.val pt
            set b := p.val (⟨N - 1, by omega⟩, pt.2)
            set c := p.val (Fin.last N, pt.2)
            nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]
          · simp only [hi2, ↓reduceIte]
            by_cases hj2 : pt.2.1 = N - 2
            · simp only [hj2, ↓reduceIte]
              rw [hdiv, hux_prev, huy_prev,
                doubleEdgeUxVal_of_ne p.val (by omega) hi2,
                doubleEdgeUyVal_pen2 hN p.val hj2 (by omega) (by omega)]
              have hval : p.val pt - ((0 - 0) / gridStep N +
                  (-gridStep N * (p.val (pt.1, Fin.last N) +
                    p.val (pt.1, ⟨N - 1, by omega⟩)) - 0) / gridStep N) =
                  p.val pt + p.val (pt.1, ⟨N - 1, by omega⟩) + p.val (pt.1, Fin.last N) := by
                field_simp [hh]; ring
              rw [hval]
              set a := p.val pt
              set b := p.val (pt.1, ⟨N - 1, by omega⟩)
              set c := p.val (pt.1, Fin.last N)
              nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]
            · simp only [hj2, ↓reduceIte]
              rw [hdiv, hux_prev, huy_prev,
                doubleEdgeUxVal_of_ne p.val (by omega) hi2,
                doubleEdgeUyVal_of_ne p.val (by omega) hj2]
              have hval : p.val pt - ((0 - 0) / gridStep N + (0 - 0) / gridStep N) = p.val pt := by
                field_simp [hh]; ring
              rw [hval]
  rw [← mul_assoc, mul_comm 10 (gridStep N ^ 2), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg (gridStep N))
  calc ∑ pt : GridPoint N,
        (p.val - divH N (doubleEdgeLift hN p)) pt *
          (p.val - divH N (doubleEdgeLift hN p)) pt
      ≤ ∑ pt : GridPoint N, rhs pt := Finset.sum_le_sum fun pt _ ↦ hpoint pt
    _ ≤ 10 * ∑ pt : GridPoint N, p.val pt * p.val pt := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
        let colSq : Fin (N + 1) → ℝ := fun i ↦ ∑ j : Fin (N + 1), p.val (i, j) * p.val (i, j)
        have hcol_nonneg : ∀ i, 0 ≤ colSq i := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
        have hcol_rhs : ∀ i : Fin (N + 1),
            (∑ j : Fin (N + 1), rhs (i, j)) ≤
              if i.1 = 0 ∨ i.1 = N - 1 ∨ i.1 = N then 0
              else if i.1 = N - 2 then
                10 * colSq i + 8 * colSq ⟨N - 1, by omega⟩ + 8 * colSq (Fin.last N)
              else 6 * colSq i := by
          intro i
          by_cases hi0 : i.1 = 0 ∨ i.1 = N - 1 ∨ i.1 = N
          · simp only [hi0, ↓reduceIte]
            refine le_of_eq (Finset.sum_eq_zero fun j _ ↦ ?_)
            dsimp only [rhs]
            have hncor : ¬(i.1 = N - 2 ∧ j.1 = N - 1) := by omega
            have hor : i.1 = 0 ∨ i.1 = N - 1 ∨ i.1 = N ∨
                j.1 = 0 ∨ j.1 = N - 1 ∨ j.1 = N := by tauto
            simp only [hncor, hor, ↓reduceIte]
          · simp only [hi0, ↓reduceIte]
            by_cases hi2 : i.1 = N - 2
            · simp only [hi2, ↓reduceIte]
              calc ∑ j : Fin (N + 1), rhs (i, j)
                  ≤ ∑ j : Fin (N + 1),
                      (5 * (p.val (i, j) * p.val (i, j)) +
                       5 * (p.val (⟨N - 1, by omega⟩, j) * p.val (⟨N - 1, by omega⟩, j)) +
                       5 * (p.val (Fin.last N, j) * p.val (Fin.last N, j)) +
                       (if j = ⟨N - 2, by omega⟩ then
                          5 * (p.val (i, ⟨N - 1, by omega⟩) * p.val (i, ⟨N - 1, by omega⟩) +
                               p.val (i, Fin.last N) * p.val (i, Fin.last N))
                        else 0) +
                       if j = ⟨N - 1, by omega⟩ then
                         3 * (p.val (Fin.last N, ⟨N - 1, by omega⟩) *
                                p.val (Fin.last N, ⟨N - 1, by omega⟩) +
                              p.val (⟨N - 1, by omega⟩, ⟨N - 1, by omega⟩) *
                                p.val (⟨N - 1, by omega⟩, ⟨N - 1, by omega⟩) +
                              p.val (⟨N - 1, by omega⟩, Fin.last N) *
                                p.val (⟨N - 1, by omega⟩, Fin.last N))
                       else 0) := by
                    refine Finset.sum_le_sum fun j _ ↦ ?_
                    dsimp only [rhs]
                    by_cases hj0 : j.1 = 0 ∨ j.1 = N - 1 ∨ j.1 = N
                    · by_cases hj_pen : j = ⟨N - 1, by omega⟩
                      · subst hj_pen; simp only [hi2, and_self, ↓reduceIte]
                        have h1 := mul_self_nonneg (p.val (i, ⟨N - 1, by omega⟩))
                        have h2 := mul_self_nonneg (p.val (⟨N - 1, by omega⟩, ⟨N - 1, by omega⟩))
                        have h3 := mul_self_nonneg (p.val (Fin.last N, ⟨N - 1, by omega⟩))
                        have h4 := mul_self_nonneg (p.val (i, Fin.last N))
                        split_ifs <;> linarith
                      · have hncor : ¬(i.1 = N - 2 ∧ j.1 = N - 1) := fun h ↦ hj_pen (Fin.ext h.2)
                        have hor : i.1 = 0 ∨ i.1 = N - 1 ∨ i.1 = N ∨
                            j.1 = 0 ∨ j.1 = N - 1 ∨ j.1 = N := by tauto
                        simp only [hncor, hj_pen, hor, ↓reduceIte]
                        split_ifs
                        · linarith [mul_self_nonneg (p.val (i, j)),
                            mul_self_nonneg (p.val (⟨N - 1, by omega⟩, j)),
                            mul_self_nonneg (p.val (Fin.last N, j)),
                            mul_self_nonneg (p.val (i, ⟨N - 1, by omega⟩)),
                            mul_self_nonneg (p.val (i, Fin.last N))]
                        · linarith [mul_self_nonneg (p.val (i, j)),
                            mul_self_nonneg (p.val (⟨N - 1, by omega⟩, j)),
                            mul_self_nonneg (p.val (Fin.last N, j))]
                    · have hncor : ¬(i.1 = N - 2 ∧ j.1 = N - 1) := by omega
                      have hj_ne1 : j ≠ ⟨N - 1, by omega⟩ :=
                        fun h ↦ hj0 (Or.inr (Or.inl (congrArg Fin.val h)))
                      have hor : ¬(i.1 = 0 ∨ i.1 = N - 1 ∨ i.1 = N ∨
                            j.1 = 0 ∨ j.1 = N - 1 ∨ j.1 = N) := by tauto
                      simp only [hncor, hj_ne1, hor, ↓reduceIte]
                      by_cases hj2 : j = ⟨N - 2, by omega⟩
                      · subst hj2; simp only [hi2, and_self, ↓reduceIte]; linarith
                      · have hj2' : ¬(j.1 = N - 2) := fun h ↦ hj2 (Fin.ext h)
                        simp only [hi2, hj2, hj2', and_false, ↓reduceIte]
                        have h1 := mul_self_nonneg (p.val (i, j))
                        have h2 := mul_self_nonneg (p.val (⟨N - 1, by omega⟩, j))
                        have h3 := mul_self_nonneg (p.val (Fin.last N, j))
                        linarith
                _ = 5 * colSq i + 5 * colSq ⟨N - 1, by omega⟩ + 5 * colSq (Fin.last N) +
                      5 * (p.val (i, ⟨N - 1, by omega⟩) * p.val (i, ⟨N - 1, by omega⟩) +
                           p.val (i, Fin.last N) * p.val (i, Fin.last N)) +
                      3 * (p.val (Fin.last N, ⟨N - 1, by omega⟩) *
                             p.val (Fin.last N, ⟨N - 1, by omega⟩) +
                           p.val (⟨N - 1, by omega⟩, ⟨N - 1, by omega⟩) *
                             p.val (⟨N - 1, by omega⟩, ⟨N - 1, by omega⟩) +
                           p.val (⟨N - 1, by omega⟩, Fin.last N) *
                             p.val (⟨N - 1, by omega⟩, Fin.last N)) := by
                    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
                      Finset.mem_univ, ↓reduceIte, colSq]
                _ ≤ 10 * colSq i + 8 * colSq ⟨N - 1, by omega⟩ + 8 * colSq (Fin.last N) := by
                    have hne : (⟨N - 1, by omega⟩ : Fin (N + 1)) ≠ Fin.last N := by
                      intro h; have := congrArg Fin.val h; simp at this; omega
                    have hadd1 := Finset.add_le_sum
                      (f := fun j : Fin (N + 1) ↦ p.val (i, j) * p.val (i, j))
                      (fun _ _ ↦ mul_self_nonneg _)
                      (Finset.mem_univ (⟨N - 1, by omega⟩ : Fin (N + 1)))
                      (Finset.mem_univ (Fin.last N)) hne
                    have hadd2 := Finset.add_le_sum
                      (f := fun j : Fin (N + 1) ↦
                        p.val (⟨N - 1, by omega⟩, j) * p.val (⟨N - 1, by omega⟩, j))
                      (fun _ _ ↦ mul_self_nonneg _)
                      (Finset.mem_univ (⟨N - 1, by omega⟩ : Fin (N + 1)))
                      (Finset.mem_univ (Fin.last N)) hne
                    have hle3 := Finset.single_le_sum
                      (f := fun j : Fin (N + 1) ↦ p.val (Fin.last N, j) * p.val (Fin.last N, j))
                      (fun _ _ ↦ mul_self_nonneg _)
                      (Finset.mem_univ (⟨N - 1, by omega⟩ : Fin (N + 1)))
                    dsimp only [colSq] at hadd1 hadd2 hle3 ⊢
                    linarith
            · simp only [hi2, ↓reduceIte]
              calc ∑ j : Fin (N + 1), rhs (i, j)
                  ≤ ∑ j : Fin (N + 1),
                      (3 * (p.val (i, j) * p.val (i, j)) +
                       if j = ⟨N - 2, by omega⟩ then
                         3 * (p.val (i, ⟨N - 1, by omega⟩) * p.val (i, ⟨N - 1, by omega⟩) +
                              p.val (i, Fin.last N) * p.val (i, Fin.last N))
                       else 0) := by
                    refine Finset.sum_le_sum fun j _ ↦ ?_
                    dsimp only [rhs]
                    have hncor : ¬(i.1 = N - 2 ∧ j.1 = N - 1) := fun h ↦ hi2 h.1
                    simp only [hncor, ↓reduceIte]
                    by_cases hj0 : j.1 = 0 ∨ j.1 = N - 1 ∨ j.1 = N
                    · have hor : i.1 = 0 ∨ i.1 = N - 1 ∨ i.1 = N ∨
                          j.1 = 0 ∨ j.1 = N - 1 ∨ j.1 = N := by tauto
                      simp only [hor, ↓reduceIte]
                      split_ifs
                      · linarith [mul_self_nonneg (p.val (i, j)),
                          mul_self_nonneg (p.val (i, ⟨N - 1, by omega⟩)),
                          mul_self_nonneg (p.val (i, Fin.last N))]
                      · linarith [mul_self_nonneg (p.val (i, j))]
                    · have hor : ¬(i.1 = 0 ∨ i.1 = N - 1 ∨ i.1 = N ∨
                          j.1 = 0 ∨ j.1 = N - 1 ∨ j.1 = N) := by tauto
                      simp only [hor, ↓reduceIte]
                      by_cases hj2 : j = ⟨N - 2, by omega⟩
                      · subst hj2; simp only [hi2, false_and, ↓reduceIte]
                        linarith [mul_self_nonneg (p.val (i, ⟨N - 2, by omega⟩))]
                      · have hj2' : ¬(j.1 = N - 2) := fun h ↦ hj2 (Fin.ext h)
                        simp only [hi2, hj2, hj2', false_and, ↓reduceIte]
                        linarith [mul_self_nonneg (p.val (i, j))]
                _ = 3 * colSq i +
                      3 * (p.val (i, ⟨N - 1, by omega⟩) * p.val (i, ⟨N - 1, by omega⟩) +
                           p.val (i, Fin.last N) * p.val (i, Fin.last N)) := by
                    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
                      Finset.mem_univ, ↓reduceIte, colSq]
                _ ≤ 6 * colSq i := by
                    have hne : (⟨N - 1, by omega⟩ : Fin (N + 1)) ≠ Fin.last N := by
                      intro h; have := congrArg Fin.val h; simp at this; omega
                    have hadd := Finset.add_le_sum
                      (f := fun j : Fin (N + 1) ↦ p.val (i, j) * p.val (i, j))
                      (fun _ _ ↦ mul_self_nonneg _)
                      (Finset.mem_univ (⟨N - 1, by omega⟩ : Fin (N + 1)))
                      (Finset.mem_univ (Fin.last N)) hne
                    dsimp only [colSq] at hadd ⊢
                    linarith
        have h12 : (⟨N - 1, by omega⟩ : Fin (N + 1)) ≠ ⟨N - 2, by omega⟩ := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        have h13 : (⟨N - 1, by omega⟩ : Fin (N + 1)) ≠ Fin.last N := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        have h23 : (⟨N - 2, by omega⟩ : Fin (N + 1)) ≠ Fin.last N := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        calc ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), rhs (i, j)
            ≤ ∑ i : Fin (N + 1),
                (if i.1 = 0 ∨ i.1 = N - 1 ∨ i.1 = N then 0
                 else if i.1 = N - 2 then
                   10 * colSq i + 8 * colSq ⟨N - 1, by omega⟩ + 8 * colSq (Fin.last N)
                 else 6 * colSq i) := Finset.sum_le_sum fun i _ ↦ hcol_rhs i
          _ ≤ ∑ i : Fin (N + 1), 10 * colSq i := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨N - 2, by omega⟩ : Fin (N + 1))),
                ← Finset.add_sum_erase _ _
                  (Finset.mem_erase.mpr ⟨h12, Finset.mem_univ (⟨N - 1, by omega⟩ : Fin (N + 1))⟩),
                ← Finset.add_sum_erase _ _
                  (Finset.mem_erase.mpr ⟨h13.symm,
                    Finset.mem_erase.mpr ⟨h23.symm, Finset.mem_univ (Fin.last N)⟩⟩)]
              rw [← Finset.add_sum_erase (f := fun i ↦ 10 * colSq i) _
                  (Finset.mem_univ (⟨N - 2, by omega⟩ : Fin (N + 1))),
                ← Finset.add_sum_erase (f := fun i ↦ 10 * colSq i) _
                  (Finset.mem_erase.mpr ⟨h12, Finset.mem_univ (⟨N - 1, by omega⟩ : Fin (N + 1))⟩),
                ← Finset.add_sum_erase (f := fun i ↦ 10 * colSq i) _
                  (Finset.mem_erase.mpr ⟨h13.symm,
                    Finset.mem_erase.mpr ⟨h23.symm, Finset.mem_univ (Fin.last N)⟩⟩)]
              simp only [show ¬(N - 2 = 0 ∨ N - 2 = N - 1 ∨ N - 2 = N) by omega,
                show (Fin.last N : Fin (N + 1)).1 = 0 ∨ (Fin.last N : Fin (N + 1)).1 = N - 1 ∨
                  (Fin.last N : Fin (N + 1)).1 = N by simp,
                or_true, true_or, ite_true, ite_false]
              have hrest : ∑ i ∈ ((Finset.univ.erase (⟨N - 2, by omega⟩ : Fin (N + 1))).erase
                  ⟨N - 1, by omega⟩).erase (Fin.last N),
                  (if i.1 = 0 ∨ i.1 = N - 1 ∨ i.1 = N then 0
                   else if i.1 = N - 2 then
                     10 * colSq i + 8 * colSq ⟨N - 1, by omega⟩ + 8 * colSq (Fin.last N)
                   else 6 * colSq i) ≤
                  ∑ i ∈ ((Finset.univ.erase (⟨N - 2, by omega⟩ : Fin (N + 1))).erase
                    ⟨N - 1, by omega⟩).erase (Fin.last N), 10 * colSq i := by
                refine Finset.sum_le_sum fun i hi ↦ ?_
                simp only [Finset.mem_erase] at hi
                have hi2 : i.1 ≠ N - 2 := fun h ↦ hi.2.2.1 (Fin.ext h)
                split_ifs
                · exact mul_nonneg (by norm_num) (hcol_nonneg i)
                · linarith [hcol_nonneg i]
              have hc1 := hcol_nonneg ⟨N - 2, by omega⟩
              have hc2 := hcol_nonneg ⟨N - 1, by omega⟩
              have hc3 := hcol_nonneg (Fin.last N)
              linarith

end Papers.arxiv_2604_15398

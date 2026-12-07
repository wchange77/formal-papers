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
# Boundary-Edge Divergence Lifting and Low-Mesh Right Inverses ($N \le 3$)

This module constructs the single-layer boundary-edge velocity lifting `edgeLift` on the
$2\mathrm{D}$ uniform collocation grid $\Omega_h$, proves mesh-uniform $H^1_0$ and $L_2^h$
divergence bounds (`norm_edgeLift_sq_le`, `norm_divH_edgeLift_sq_le`), and establishes the exact
bounded divergence right inverses for $N = 2$ (`divH_edgeLift_eq_of_N_eq_two`) and $N = 3$
(`exists_divH_eq_of_N_eq_three`).

## Main declarations

* `Papers.arxiv_2604_15398.edgeLift`: velocity field in $V_h$ eliminating right- and top-edge
  pressure values $p(N, j)$ and $p(i, N)$ for $N \ge 2$.
* `Papers.arxiv_2604_15398.norm_edgeLift_sq_le`,
  `Papers.arxiv_2604_15398.norm_divH_edgeLift_sq_le`: mesh-uniform stability estimates for
  `edgeLift`.
* `Papers.arxiv_2604_15398.divH_edgeLift_eq_of_N_eq_two`: exact right inverse at $N = 2$.
* `Papers.arxiv_2604_15398.exists_divH_eq_of_N_eq_three`: explicit bounded right inverse at
  $N = 3$ with constant $14$.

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

/-! ### 1. Right- and Top-Edge Divergence Lifting -/

/-- Horizontal velocity field supported on $i = N - 1$ lifting the right-edge pressure values
$p(N, j)$ for $N \ge 2$. -/
def rightEdgeUxVal (N : ℕ) (f : Dh N) (pt : GridPoint N) : ℝ :=
  if pt.1.1 = N - 1 ∧ 1 ≤ pt.2.1 ∧ pt.2.1 ≤ N - 1 then -gridStep N * f (Fin.last N, pt.2) else 0

lemma rightEdgeUxVal_mem_D0h {N : ℕ} (hN : 2 ≤ N) (f : Dh N) :
    (⟨rightEdgeUxVal N f⟩ : Dh N) ∈ D0hSubmodule N := by
  intro pt hp
  rw [isBoundaryPoint_iff] at hp
  simp only [rightEdgeUxVal, DiscreteL2Space.mk_apply]
  split_ifs with h
  · omega
  · rfl

/-- Top-edge vertical velocity field supported on $j = N - 1$ lifting the top-edge pressure
values $p(i, N)$ for $N \ge 2$. -/
def topEdgeUyVal (N : ℕ) (f : Dh N) (pt : GridPoint N) : ℝ :=
  if 1 ≤ pt.1.1 ∧ pt.1.1 ≤ N - 1 ∧ pt.2.1 = N - 1 then -gridStep N * f (pt.1, Fin.last N) else 0

lemma topEdgeUyVal_mem_D0h {N : ℕ} (hN : 2 ≤ N) (f : Dh N) :
    (⟨topEdgeUyVal N f⟩ : Dh N) ∈ D0hSubmodule N := by
  intro pt hp
  rw [isBoundaryPoint_iff] at hp
  simp only [topEdgeUyVal, DiscreteL2Space.mk_apply]
  split_ifs with h
  · omega
  · rfl

/-- Velocity field $u_{\mathrm{edge}} \in V_h$ eliminating the right- and top-edge values of
$p \in P_h$. -/
def edgeLift {N : ℕ} [NeZero N] (hN : 2 ≤ N) (p : Ph N) : Vh N :=
  ⟨⟨⟨rightEdgeUxVal N p.val⟩, rightEdgeUxVal_mem_D0h hN p.val⟩,
   ⟨⟨topEdgeUyVal N p.val⟩, topEdgeUyVal_mem_D0h hN p.val⟩⟩

lemma divH_edgeLift_boundary {N : ℕ} [NeZero N] (hN : 2 ≤ N) (p : Ph N)
    {pt : GridPoint N} (hp : isBoundaryPoint pt) :
    divH N (edgeLift hN p) pt = p.val pt := by
  have hh : gridStep N ≠ 0 := gridStep_ne_zero N
  rcases pt with ⟨i, j⟩
  rw [isBoundaryPoint_iff] at hp
  rw [divH_apply, DiscreteL2Space.add_apply, diffXNeg_apply, diffYNeg_apply]
  simp only [edgeLift, DiscreteL2Space.mk_apply, rightEdgeUxVal, topEdgeUyVal]
  by_cases hi0 : i.1 = 0
  · rw [p.mem.1 (i, j) (Or.inl hi0)]
    split_ifs <;> first | omega | simp
  · by_cases hj0 : j.1 = 0
    · rw [p.mem.1 (i, j) (Or.inr (Or.inl hj0))]
      split_ifs <;> first | omega | simp
    · by_cases hiN : i.1 = N
      · by_cases hjN : j.1 = N
        · rw [p.mem.1 (i, j) (Or.inr (Or.inr ⟨hiN, hjN⟩))]
          split_ifs <;> first | omega | simp
        · have hi_last : i = Fin.last N := Fin.ext hiN
          rw [hi_last]
          split_ifs
          all_goals
            first
            | omega
            | (field_simp [hh]; ring)
      · have hjN : j.1 = N := by dsimp only at hp; rcases hp with h | h | h | h <;> omega
        have hj_last : j = Fin.last N := Fin.ext hjN
        rw [hj_last]
        split_ifs
        all_goals
          first
          | omega
          | (field_simp [hh]; ring)

private lemma sum_last_col_add_sum_last_row_le {N : ℕ} [NeZero N] (p : Ph N) :
    (∑ j : Fin (N + 1), p.val (Fin.last N, j) * p.val (Fin.last N, j)) +
      (∑ i : Fin (N + 1), p.val (i, Fin.last N) * p.val (i, Fin.last N)) ≤
      ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), p.val (i, j) * p.val (i, j) := by
  have hp_corner : p.val (Fin.last N, Fin.last N) = 0 :=
    p.mem.1 (Fin.last N, Fin.last N) (Or.inr (Or.inr ⟨rfl, rfl⟩))
  have hrow_le :
      (∑ i : Fin (N + 1), p.val (i, Fin.last N) * p.val (i, Fin.last N)) ≤
        ∑ i : Fin (N + 1),
          if i = Fin.last N then 0 else p.val (i, Fin.last N) * p.val (i, Fin.last N) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    split_ifs with hi
    · subst hi; simp [hp_corner]
    · exact le_rfl
  have hcol_split :
      (∑ i : Fin (N + 1), ∑ j : Fin (N + 1), p.val (i, j) * p.val (i, j)) =
        (∑ j : Fin (N + 1), p.val (Fin.last N, j) * p.val (Fin.last N, j)) +
          ∑ i : Fin (N + 1),
            if i = Fin.last N then 0
            else ∑ j : Fin (N + 1), p.val (i, j) * p.val (i, j) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last N))]
    congr 1
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (Fin.last N)),
      ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, add_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [ite_eq_right_iff.mpr fun h ↦ ((Finset.mem_erase.mp hi).1 h).elim]
  have hrest :
      (∑ i : Fin (N + 1),
        if i = Fin.last N then 0 else p.val (i, Fin.last N) * p.val (i, Fin.last N)) ≤
        ∑ i : Fin (N + 1),
          if i = Fin.last N then 0
          else ∑ j : Fin (N + 1), p.val (i, j) * p.val (i, j) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    split_ifs with hi
    · exact le_rfl
    · exact Finset.single_le_sum (f := fun j : Fin (N + 1) ↦ p.val (i, j) * p.val (i, j))
        (fun _ _ ↦ mul_self_nonneg _) (Finset.mem_univ (Fin.last N))
  linarith

private lemma norm_diffXPos_edgeLift_sq_le {N : ℕ} [NeZero N] (hN : 2 ≤ N) (p : Ph N) :
    ‖diffXPos N (edgeLift hN p).x.val‖ ^ 2 ≤
      2 * ((gridStep N) ^ 2 *
        ∑ j : Fin (N + 1), p.val (Fin.last N, j) * p.val (Fin.last N, j)) := by
  have hh : gridStep N ≠ 0 := gridStep_ne_zero N
  rw [← real_inner_self_eq_norm_sq, DiscreteL2Space.inner_eq_sum,
    ← mul_assoc, mul_comm 2 (gridStep N ^ 2), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg (gridStep N))
  rw [Fintype.sum_prod_type_right]
  have hrow : ∀ j : Fin (N + 1),
      ∑ i : Fin (N + 1), diffXPos N (edgeLift hN p).x.val (i, j) *
          diffXPos N (edgeLift hN p).x.val (i, j) ≤
        2 * (p.val (Fin.last N, j) * p.val (Fin.last N, j)) := by
    intro j
    have hterm : ∀ i : Fin (N + 1),
        diffXPos N (edgeLift hN p).x.val (i, j) *
            diffXPos N (edgeLift hN p).x.val (i, j) ≤
          if i.1 = N - 1 ∨ i.1 = N - 2 then p.val (Fin.last N, j) * p.val (Fin.last N, j)
          else 0 := by
      intro i
      have hi_lt := i.isLt
      simp only [diffXPos_apply, edgeLift, DiscreteL2Space.mk_apply, rightEdgeUxVal]
      split_ifs
      all_goals
        first
        | omega
        | (ring_nf
           first
           | positivity
           | (have h1 : (gridStep N * (gridStep N)⁻¹) ^ 2 = 1 := by
                rw [mul_inv_cancel₀ hh, one_pow]
              exact le_of_eq (by
                calc gridStep N ^ 2 * p.val (Fin.last N, j) ^ 2 * (gridStep N)⁻¹ ^ 2
                    = (gridStep N * (gridStep N)⁻¹) ^ 2 * p.val (Fin.last N, j) ^ 2 := by ring
                  _ = p.val (Fin.last N, j) ^ 2 := by rw [h1, one_mul])))
    calc ∑ i : Fin (N + 1), diffXPos N (edgeLift hN p).x.val (i, j) *
            diffXPos N (edgeLift hN p).x.val (i, j)
        ≤ ∑ i : Fin (N + 1),
            if i.1 = N - 1 ∨ i.1 = N - 2 then p.val (Fin.last N, j) * p.val (Fin.last N, j)
            else 0 := Finset.sum_le_sum fun i _ ↦ hterm i
      _ ≤ (∑ i : Fin (N + 1), if i.1 = N - 1 then p.val (Fin.last N, j) * p.val (Fin.last N, j)
            else 0) +
          ∑ i : Fin (N + 1), if i.1 = N - 2 then p.val (Fin.last N, j) * p.val (Fin.last N, j)
            else 0 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          split_ifs
          all_goals
            first
            | omega
            | linarith [mul_self_nonneg (p.val (Fin.last N, j))]
      _ = 2 * (p.val (Fin.last N, j) * p.val (Fin.last N, j)) := by
          have ha : (∑ i : Fin (N + 1),
              if i.1 = N - 1 then p.val (Fin.last N, j) * p.val (Fin.last N, j) else 0) =
              p.val (Fin.last N, j) * p.val (Fin.last N, j) := by
            rw [Finset.sum_eq_single ⟨N - 1, by omega⟩]
            · simp
            · intro i _ hne; have : i.1 ≠ N - 1 := fun h ↦ hne (Fin.ext h); simp [this]
            · simp
          have hb : (∑ i : Fin (N + 1),
              if i.1 = N - 2 then p.val (Fin.last N, j) * p.val (Fin.last N, j) else 0) =
              p.val (Fin.last N, j) * p.val (Fin.last N, j) := by
            rw [Finset.sum_eq_single ⟨N - 2, by omega⟩]
            · simp
            · intro i _ hne; have : i.1 ≠ N - 2 := fun h ↦ hne (Fin.ext h); simp [this]
            · simp
          rw [ha, hb]; ring
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ hrow j

private lemma norm_diffYPos_edgeLift_x_sq_le {N : ℕ} [NeZero N] (hN : 2 ≤ N) (p : Ph N) :
    ‖diffYPos N (edgeLift hN p).x.val‖ ^ 2 ≤
      4 * ((gridStep N) ^ 2 *
        ∑ j : Fin (N + 1), p.val (Fin.last N, j) * p.val (Fin.last N, j)) := by
  have hh : gridStep N ≠ 0 := gridStep_ne_zero N
  rw [← real_inner_self_eq_norm_sq, DiscreteL2Space.inner_eq_sum,
    ← mul_assoc, mul_comm 4 (gridStep N ^ 2), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg (gridStep N))
  rw [Fintype.sum_prod_type]
  have hcol : ∀ i : Fin (N + 1),
      ∑ j : Fin (N + 1), diffYPos N (edgeLift hN p).x.val (i, j) *
          diffYPos N (edgeLift hN p).x.val (i, j) ≤
        if i.1 = N - 1 then 4 * ∑ j : Fin (N + 1), p.val (Fin.last N, j) * p.val (Fin.last N, j)
        else 0 := by
    intro i
    split_ifs with hi
    · calc ∑ j : Fin (N + 1), diffYPos N (edgeLift hN p).x.val (i, j) *
              diffYPos N (edgeLift hN p).x.val (i, j)
          ≤ ∑ j : Fin (N + 1),
              (2 * (p.val (Fin.last N, j) * p.val (Fin.last N, j)) +
                if hj : j.1 < N then
                  2 * (p.val (Fin.last N, ⟨j.1 + 1, by omega⟩) *
                    p.val (Fin.last N, ⟨j.1 + 1, by omega⟩))
                else 0) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            simp only [diffYPos_apply, edgeLift, DiscreteL2Space.mk_apply, rightEdgeUxVal]
            split_ifs with hj1 hj2 hj3
            · have hval : (-gridStep N * p.val (Fin.last N, ⟨j.1 + 1, by omega⟩) -
                  -gridStep N * p.val (Fin.last N, j)) / gridStep N =
                  p.val (Fin.last N, j) - p.val (Fin.last N, ⟨j.1 + 1, by omega⟩) := by
                field_simp [hh]
                ring
              rw [hval]
              nlinarith [sq_nonneg (p.val (Fin.last N, j) +
                p.val (Fin.last N, ⟨j.1 + 1, by omega⟩))]
            · have hval : (-gridStep N * p.val (Fin.last N, ⟨j.1 + 1, by omega⟩) - 0) /
                  gridStep N = -p.val (Fin.last N, ⟨j.1 + 1, by omega⟩) := by
                field_simp [hh]
                ring
              rw [hval]
              nlinarith [mul_self_nonneg (p.val (Fin.last N, ⟨j.1 + 1, by omega⟩))]
            · have hval : (0 - -gridStep N * p.val (Fin.last N, j)) / gridStep N =
                  p.val (Fin.last N, j) := by
                field_simp [hh]
                ring
              rw [hval]
              nlinarith [mul_self_nonneg (p.val (Fin.last N, j))]
            · simp only [sub_self, zero_div, mul_zero]
              have ha := mul_self_nonneg (p.val (Fin.last N, j))
              have hb := mul_self_nonneg (p.val (Fin.last N, ⟨j.1 + 1, by omega⟩))
              linarith
            · simp only [mul_zero]
              have ha := mul_self_nonneg (p.val (Fin.last N, j))
              linarith
        _ ≤ 4 * ∑ j : Fin (N + 1), p.val (Fin.last N, j) * p.val (Fin.last N, j) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            have hs2 : (∑ j : Fin (N + 1),
                if hj : j.1 < N then
                  2 * (p.val (Fin.last N, ⟨j.1 + 1, by omega⟩) *
                    p.val (Fin.last N, ⟨j.1 + 1, by omega⟩))
                else 0) ≤
                2 * ∑ j : Fin (N + 1), p.val (Fin.last N, j) * p.val (Fin.last N, j) := by
              rw [Fin.sum_univ_castSucc]
              simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, add_zero,
                Fin.val_castSucc, Fin.is_lt, ← Finset.mul_sum]
              refine mul_le_mul_of_nonneg_left ?_ zero_le_two
              rw [Fin.sum_univ_succ]
              have hshift :
                  (∑ j : Fin N, p.val (Fin.last N, ⟨j.1 + 1, by omega⟩) *
                    p.val (Fin.last N, ⟨j.1 + 1, by omega⟩)) =
                  ∑ j : Fin N, p.val (Fin.last N, j.succ) * p.val (Fin.last N, j.succ) := rfl
              rw [hshift]
              linarith [mul_self_nonneg (p.val (Fin.last N, 0))]
            linarith
    · calc ∑ j : Fin (N + 1), diffYPos N (edgeLift hN p).x.val (i, j) *
              diffYPos N (edgeLift hN p).x.val (i, j)
          = 0 := by
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            simp only [diffYPos_apply, edgeLift, DiscreteL2Space.mk_apply, rightEdgeUxVal]
            split_ifs <;> first | omega | simp only [sub_self, zero_div, mul_zero]
        _ ≤ 0 := le_rfl
  calc ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
          diffYPos N (edgeLift hN p).x.val (i, j) *
            diffYPos N (edgeLift hN p).x.val (i, j)
      ≤ ∑ i : Fin (N + 1),
          if i.1 = N - 1 then
            4 * ∑ j : Fin (N + 1), p.val (Fin.last N, j) * p.val (Fin.last N, j)
          else 0 := Finset.sum_le_sum fun i _ ↦ hcol i
    _ = 4 * ∑ j : Fin (N + 1), p.val (Fin.last N, j) * p.val (Fin.last N, j) := by
        rw [Finset.sum_eq_single ⟨N - 1, by omega⟩]
        · simp
        · intro i _ hne; have : i.1 ≠ N - 1 := fun h ↦ hne (Fin.ext h); simp [this]
        · simp

private def swapPh {N : ℕ} [NeZero N] (p : Ph N) : Ph N where
  val := ⟨fun pt ↦ p.val (pt.2, pt.1)⟩
  mem := by
    rw [mem_PhSubmodule_iff]
    refine ⟨fun pt hpt ↦ p.mem.1 (pt.2, pt.1) ?_, ?_⟩
    · simp only [isPressureBoundaryPoint_iff] at hpt ⊢
      tauto
    · have h0 := p.mem.2
      rw [DiscreteL2Space.inner_eq_sum, Fintype.sum_prod_type] at h0
      rw [DiscreteL2Space.inner_eq_sum, Fintype.sum_prod_type_right]
      convert h0 using 3
      simp [oneDh_apply]

private lemma edgeLift_y_eq_swap_x {N : ℕ} [NeZero N] (hN : 2 ≤ N) (p : Ph N)
    (i j : Fin (N + 1)) :
    (edgeLift hN p).y.val (i, j) = (edgeLift hN (swapPh p)).x.val (j, i) := by
  simp only [edgeLift, DiscreteL2Space.mk_apply, topEdgeUyVal, rightEdgeUxVal, swapPh]
  split_ifs <;> first | rfl | omega

private lemma norm_diffYPos_edgeLift_sq_le {N : ℕ} [NeZero N] (hN : 2 ≤ N) (p : Ph N) :
    ‖diffYPos N (edgeLift hN p).y.val‖ ^ 2 ≤
      2 * ((gridStep N) ^ 2 *
        ∑ i : Fin (N + 1), p.val (i, Fin.last N) * p.val (i, Fin.last N)) := by
  have h1 : ‖diffYPos N (edgeLift hN p).y.val‖ ^ 2 =
      ‖diffXPos N (edgeLift hN (swapPh p)).x.val‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      DiscreteL2Space.inner_eq_sum, DiscreteL2Space.inner_eq_sum]
    congr 1
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [diffYPos_apply, diffXPos_apply, edgeLift_y_eq_swap_x]
  rw [h1]
  exact norm_diffXPos_edgeLift_sq_le hN (swapPh p)

private lemma norm_diffXPos_edgeLift_y_sq_le {N : ℕ} [NeZero N] (hN : 2 ≤ N) (p : Ph N) :
    ‖diffXPos N (edgeLift hN p).y.val‖ ^ 2 ≤
      4 * ((gridStep N) ^ 2 *
        ∑ i : Fin (N + 1), p.val (i, Fin.last N) * p.val (i, Fin.last N)) := by
  have h1 : ‖diffXPos N (edgeLift hN p).y.val‖ ^ 2 =
      ‖diffYPos N (edgeLift hN (swapPh p)).x.val‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      DiscreteL2Space.inner_eq_sum, DiscreteL2Space.inner_eq_sum]
    congr 1
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [diffXPos_apply, diffYPos_apply, edgeLift_y_eq_swap_x]
  rw [h1]
  exact norm_diffYPos_edgeLift_x_sq_le hN (swapPh p)

private lemma norm_edgeLift_axial_sq_le {N : ℕ} [NeZero N] (hN : 2 ≤ N) (p : Ph N) :
    ‖diffXPos N (edgeLift hN p).x.val‖ ^ 2 + ‖diffYPos N (edgeLift hN p).y.val‖ ^ 2 ≤
      2 * ‖p‖ ^ 2 := by
  have hx := norm_diffXPos_edgeLift_sq_le hN p
  have hy := norm_diffYPos_edgeLift_sq_le hN p
  have hsum := sum_last_col_add_sum_last_row_le p
  have hmul : (gridStep N) ^ 2 *
      ((∑ j : Fin (N + 1), p.val (Fin.last N, j) * p.val (Fin.last N, j)) +
       (∑ i : Fin (N + 1), p.val (i, Fin.last N) * p.val (i, Fin.last N))) ≤ ‖p‖ ^ 2 := by
    rw [Ph.norm_eq, ← real_inner_self_eq_norm_sq, DiscreteL2Space.inner_eq_sum,
      Fintype.sum_prod_type]
    exact mul_le_mul_of_nonneg_left hsum (sq_nonneg (gridStep N))
  linarith

lemma norm_edgeLift_sq_le {N : ℕ} [NeZero N] (hN : 2 ≤ N) (p : Ph N) :
    ‖edgeLift hN p‖ ^ 2 ≤ 6 * ‖p‖ ^ 2 := by
  have h1 := norm_diffXPos_edgeLift_sq_le hN p
  have h2 := norm_diffYPos_edgeLift_x_sq_le hN p
  have h3 := norm_diffYPos_edgeLift_sq_le hN p
  have h4 := norm_diffXPos_edgeLift_y_sq_le hN p
  have hsum := sum_last_col_add_sum_last_row_le p
  have hmul : (gridStep N) ^ 2 *
      ((∑ j : Fin (N + 1), p.val (Fin.last N, j) * p.val (Fin.last N, j)) +
       (∑ i : Fin (N + 1), p.val (i, Fin.last N) * p.val (i, Fin.last N))) ≤ ‖p‖ ^ 2 := by
    rw [Ph.norm_eq, ← real_inner_self_eq_norm_sq, DiscreteL2Space.inner_eq_sum,
      Fintype.sum_prod_type]
    exact mul_le_mul_of_nonneg_left hsum (sq_nonneg (gridStep N))
  rw [Vh.norm_sq_eq, norm_D0h_eq_gradNorm, norm_D0h_eq_gradNorm, gradNorm_sq, gradNorm_sq,
    gradInner_self_eq_norm_sq, gradInner_self_eq_norm_sq]
  linarith

lemma norm_divH_edgeLift_sq_le {N : ℕ} [NeZero N] (hN : 2 ≤ N) (p : Ph N) :
    ‖divH N (edgeLift hN p)‖ ^ 2 ≤ 4 * ‖p‖ ^ 2 := by
  rw [divH_apply]
  have htri : ‖diffXNeg N (edgeLift hN p).x.val + diffYNeg N (edgeLift hN p).y.val‖ ≤
      ‖diffXNeg N (edgeLift hN p).x.val‖ + ‖diffYNeg N (edgeLift hN p).y.val‖ := norm_add_le _ _
  have hsq : ‖diffXNeg N (edgeLift hN p).x.val + diffYNeg N (edgeLift hN p).y.val‖ ^ 2 ≤
      2 * (‖diffXPos N (edgeLift hN p).x.val‖ ^ 2 + ‖diffYPos N (edgeLift hN p).y.val‖ ^ 2) := by
    rw [norm_diffXPos_eq_norm_diffXNeg, norm_diffYPos_eq_norm_diffYNeg]
    nlinarith [norm_nonneg (diffXNeg N (edgeLift hN p).x.val),
      norm_nonneg (diffYNeg N (edgeLift hN p).y.val),
      norm_nonneg (diffXNeg N (edgeLift hN p).x.val + diffYNeg N (edgeLift hN p).y.val),
      sq_nonneg (‖diffXNeg N (edgeLift hN p).x.val‖ - ‖diffYNeg N (edgeLift hN p).y.val‖)]
  have haxial := norm_edgeLift_axial_sq_le hN p
  linarith

/-- At $N = 2$, the edge lifting alone already satisfies $\mathrm{div}_h(u_{\mathrm{edge}}) = p$
since $P_h$ has only one non-boundary node $(1, 1)$ besides $(2, 1)$ and $(1, 2)$. -/
theorem divH_edgeLift_eq_of_N_eq_two (p : Ph 2) :
    divH 2 (edgeLift (by omega : 2 ≤ 2) p) = p.val := by
  let q : Ph 2 := ⟨p.val - divH 2 (edgeLift (by omega : 2 ≤ 2) p),
    Submodule.sub_mem _ p.mem (divH_mem_PhSubmodule (N := 2) _)⟩
  have hq0 : q = 0 := by
    ext ⟨i, j⟩
    by_cases hpt : isPressureBoundaryPoint (i, j)
    · exact q.mem.1 (i, j) hpt
    · have h21 : q.val (2, 1) = 0 := by
        dsimp only [q]
        rw [DiscreteL2Space.sub_apply,
          divH_edgeLift_boundary (by omega : 2 ≤ 2) p (pt := (2, 1))
            (by rw [isBoundaryPoint_iff]; decide),
          sub_self]
      have h12 : q.val (1, 2) = 0 := by
        dsimp only [q]
        rw [DiscreteL2Space.sub_apply,
          divH_edgeLift_boundary (by omega : 2 ≤ 2) p (pt := (1, 2))
            (by rw [isBoundaryPoint_iff]; decide),
          sub_self]
      have hmean := q.mem.2
      rw [DiscreteL2Space.inner_eq_sum] at hmean
      have hh2 : (gridStep 2) ^ 2 ≠ 0 := (gridStep_sq_pos 2).ne'
      have hsum0 : ∑ pt : GridPoint 2, q.val pt * oneDh 2 pt = 0 :=
        (mul_eq_zero.mp hmean).resolve_left hh2
      rw [Fintype.sum_prod_type] at hsum0
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, oneDh_apply, mul_one,
        Fin.succ_zero_eq_one, Fin.succ_one_eq_two, add_zero] at hsum0
      have hb00 : q.val (0, 0) = 0 := q.mem.1 (0, 0) (by rw [isPressureBoundaryPoint_iff]; decide)
      have hb01 : q.val (0, 1) = 0 := q.mem.1 (0, 1) (by rw [isPressureBoundaryPoint_iff]; decide)
      have hb02 : q.val (0, 2) = 0 := q.mem.1 (0, 2) (by rw [isPressureBoundaryPoint_iff]; decide)
      have hb10 : q.val (1, 0) = 0 := q.mem.1 (1, 0) (by rw [isPressureBoundaryPoint_iff]; decide)
      have hb20 : q.val (2, 0) = 0 := q.mem.1 (2, 0) (by rw [isPressureBoundaryPoint_iff]; decide)
      have hb22 : q.val (2, 2) = 0 := q.mem.1 (2, 2) (by rw [isPressureBoundaryPoint_iff]; decide)
      have h11 : q.val (1, 1) = 0 := by linarith
      fin_cases i <;> fin_cases j
      all_goals
        simp [Ph.val_zero, DiscreteL2Space.zero_apply, hb00, hb01, hb02, hb10, h11, h12,
          hb20, h21, hb22]
  have hval := congrArg Ph.val hq0
  dsimp only [q] at hval
  rw [Ph.val_zero, sub_eq_zero] at hval
  exact hval.symm

/-! ### 2. Explicit Symmetric Right Inverse at $N = 3$ -/

/-- Explicit bounded velocity right inverse at $N = 3$ with constant $14$. -/
theorem exists_divH_eq_of_N_eq_three (p : Ph 3) :
    ∃ v : Vh 3, divH 3 v = p.val ∧ ‖v‖ ≤ 14 * ‖p‖ := by
  let u_edge := edgeLift (by omega : 2 ≤ 3) p
  let q : Ph 3 := ⟨p.val - divH 3 u_edge,
    Submodule.sub_mem _ p.mem (divH_mem_PhSubmodule (N := 3) _)⟩
  have hq_bd : ∀ pt : GridPoint 3, isBoundaryPoint pt → q.val pt = 0 := by
    intro pt hpt
    dsimp only [q]
    rw [DiscreteL2Space.sub_apply]
    have hpt' := hpt
    rw [isBoundaryPoint_iff] at hpt'
    rcases hpt' with hi0 | hi3 | hj0 | hj3
    · rw [p.mem.1 pt (Or.inl hi0), (divH_mem_PhSubmodule u_edge).1 pt (Or.inl hi0), sub_self]
    · by_cases hj0' : pt.2.1 = 0
      · rw [p.mem.1 pt (Or.inr (Or.inl hj0')),
          (divH_mem_PhSubmodule u_edge).1 pt (Or.inr (Or.inl hj0')), sub_self]
      · by_cases hj3' : pt.2.1 = 3
        · rw [p.mem.1 pt (Or.inr (Or.inr ⟨hi3, hj3'⟩)),
            (divH_mem_PhSubmodule u_edge).1 pt (Or.inr (Or.inr ⟨hi3, hj3'⟩)), sub_self]
        · rw [divH_edgeLift_boundary (by omega : 2 ≤ 3) p hpt, sub_self]
    · rw [p.mem.1 pt (Or.inr (Or.inl hj0)),
        (divH_mem_PhSubmodule u_edge).1 pt (Or.inr (Or.inl hj0)), sub_self]
    · by_cases hi0' : pt.1.1 = 0
      · rw [p.mem.1 pt (Or.inl hi0'),
          (divH_mem_PhSubmodule u_edge).1 pt (Or.inl hi0'), sub_self]
      · by_cases hi3' : pt.1.1 = 3
        · rw [p.mem.1 pt (Or.inr (Or.inr ⟨hi3', hj3⟩)),
            (divH_mem_PhSubmodule u_edge).1 pt (Or.inr (Or.inr ⟨hi3', hj3⟩)), sub_self]
        · rw [divH_edgeLift_boundary (by omega : 2 ≤ 3) p hpt, sub_self]
  let p11 := q.val (1, 1)
  let p12 := q.val (1, 2)
  let p21 := q.val (2, 1)
  let p22 := q.val (2, 2)
  have hsum_q : p11 + p12 + p21 + p22 = 0 := by
    have hmean := q.mem.2
    rw [DiscreteL2Space.inner_eq_sum] at hmean
    have hh2 : (gridStep 3) ^ 2 ≠ 0 := (gridStep_sq_pos 3).ne'
    have hsum0 : ∑ pt : GridPoint 3, q.val pt * oneDh 3 pt = 0 :=
      (mul_eq_zero.mp hmean).resolve_left hh2
    rw [Fintype.sum_prod_type] at hsum0
    simp only [Nat.reduceAdd, oneDh_apply, mul_one, Fin.sum_univ_four, Fin.isValue] at hsum0
    rw [hq_bd (0, 0) (by rw [isBoundaryPoint_iff]; decide),
      hq_bd (0, 1) (by rw [isBoundaryPoint_iff]; decide),
      hq_bd (0, 2) (by rw [isBoundaryPoint_iff]; decide),
      hq_bd (0, 3) (by rw [isBoundaryPoint_iff]; decide),
      hq_bd (1, 0) (by rw [isBoundaryPoint_iff]; decide),
      hq_bd (1, 3) (by rw [isBoundaryPoint_iff]; decide),
      hq_bd (2, 0) (by rw [isBoundaryPoint_iff]; decide),
      hq_bd (2, 3) (by rw [isBoundaryPoint_iff]; decide),
      hq_bd (3, 0) (by rw [isBoundaryPoint_iff]; decide),
      hq_bd (3, 1) (by rw [isBoundaryPoint_iff]; decide),
      hq_bd (3, 2) (by rw [isBoundaryPoint_iff]; decide),
      hq_bd (3, 3) (by rw [isBoundaryPoint_iff]; decide)] at hsum0
    dsimp only [p11, p12, p21, p22]
    linarith
  let h := gridStep 3
  let x11 := (h / 4) * (2 * p11 + p12 - p21)
  let x12 := (h / 4) * (p11 + 2 * p12 - p22)
  let y11 := (h / 4) * (2 * p11 - p12 + p21)
  let y21 := (h / 4) * (p11 + 2 * p21 - p22)
  let uxVal : GridPoint 3 → ℝ := fun pt ↦
    if pt = (1, 1) then x11 else if pt = (1, 2) then x12 else 0
  let uyVal : GridPoint 3 → ℝ := fun pt ↦
    if pt = (1, 1) then y11 else if pt = (2, 1) then y21 else 0
  have hux_mem : (⟨uxVal⟩ : Dh 3) ∈ D0hSubmodule 3 := by
    intro ⟨i, j⟩ hp
    fin_cases i <;> fin_cases j <;> simp_all [isBoundaryPoint_iff, uxVal]
  have huy_mem : (⟨uyVal⟩ : Dh 3) ∈ D0hSubmodule 3 := by
    intro ⟨i, j⟩ hp
    fin_cases i <;> fin_cases j <;> simp_all [isBoundaryPoint_iff, uyVal]
  let u3 : Vh 3 := ⟨⟨⟨uxVal⟩, hux_mem⟩, ⟨⟨uyVal⟩, huy_mem⟩⟩
  have hh : gridStep 3 ≠ 0 := gridStep_ne_zero 3
  have hdiv_u3 : divH 3 u3 = q.val := by
    have hsum_q' : q.val (1, 1) + q.val (1, 2) + q.val (2, 1) + q.val (2, 2) = 0 := hsum_q
    have h11 : divH 3 u3 (1, 1) = q.val (1, 1) := by
      have heq : divH 3 u3 (1, 1) = x11 / gridStep 3 + y11 / gridStep 3 := by
        simp [divH_apply, DiscreteL2Space.add_apply, diffXNeg_apply, diffYNeg_apply, u3,
          uxVal, uyVal]
      rw [heq]
      simp only [x11, y11, p11, p12, p21, h]
      field_simp [hh]
      linarith [hsum_q']
    have h12 : divH 3 u3 (1, 2) = q.val (1, 2) := by
      have heq : divH 3 u3 (1, 2) = x12 / gridStep 3 + -y11 / gridStep 3 := by
        simp [divH_apply, DiscreteL2Space.add_apply, diffXNeg_apply, diffYNeg_apply, u3,
          uxVal, uyVal]
      rw [heq]
      simp only [x12, y11, p11, p12, p21, p22, h]
      field_simp [hh]
      linarith [hsum_q']
    have h21 : divH 3 u3 (2, 1) = q.val (2, 1) := by
      have heq : divH 3 u3 (2, 1) = -x11 / gridStep 3 + y21 / gridStep 3 := by
        simp [divH_apply, DiscreteL2Space.add_apply, diffXNeg_apply, diffYNeg_apply, u3,
          uxVal, uyVal]
      rw [heq]
      simp only [x11, y21, p11, p12, p21, p22, h]
      field_simp [hh]
      linarith [hsum_q']
    have h22 : divH 3 u3 (2, 2) = q.val (2, 2) := by
      have heq : divH 3 u3 (2, 2) = -x12 / gridStep 3 + -y21 / gridStep 3 := by
        simp [divH_apply, DiscreteL2Space.add_apply, diffXNeg_apply, diffYNeg_apply, u3,
          uxVal, uyVal]
      rw [heq]
      simp only [x12, y21, p11, p12, p21, p22, h]
      field_simp [hh]
      linarith [hsum_q']
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j
    all_goals
      first
      | exact h11
      | exact h12
      | exact h21
      | exact h22
      | (rw [hq_bd _ (by rw [isBoundaryPoint_iff]; decide)]
         simp [divH_apply, DiscreteL2Space.add_apply, diffXNeg_apply, diffYNeg_apply, u3,
           uxVal, uyVal])
  have hq_norm_sq : ‖q.val‖ ^ 2 = h ^ 2 * (p11 ^ 2 + p12 ^ 2 + p21 ^ 2 + p22 ^ 2) := by
    rw [← real_inner_self_eq_norm_sq, DiscreteL2Space.inner_eq_sum, Fintype.sum_prod_type]
    simp only [Nat.reduceAdd, Fin.sum_univ_four, Fin.isValue]
    rw [hq_bd (0, 0) (by rw [isBoundaryPoint_iff]; decide),
      hq_bd (0, 1) (by rw [isBoundaryPoint_iff]; decide),
      hq_bd (0, 2) (by rw [isBoundaryPoint_iff]; decide),
      hq_bd (0, 3) (by rw [isBoundaryPoint_iff]; decide),
      hq_bd (1, 0) (by rw [isBoundaryPoint_iff]; decide),
      hq_bd (1, 3) (by rw [isBoundaryPoint_iff]; decide),
      hq_bd (2, 0) (by rw [isBoundaryPoint_iff]; decide),
      hq_bd (2, 3) (by rw [isBoundaryPoint_iff]; decide),
      hq_bd (3, 0) (by rw [isBoundaryPoint_iff]; decide),
      hq_bd (3, 1) (by rw [isBoundaryPoint_iff]; decide),
      hq_bd (3, 2) (by rw [isBoundaryPoint_iff]; decide),
      hq_bd (3, 3) (by rw [isBoundaryPoint_iff]; decide)]
    dsimp only [h, p11, p12, p21, p22]
    ring
  have hu3_norm_sq : ‖u3‖ ^ 2 ≤ 8 * ‖q.val‖ ^ 2 := by
    rw [Vh.norm_sq_eq, norm_D0h_eq_gradNorm, norm_D0h_eq_gradNorm, gradNorm_sq, gradNorm_sq,
      gradInner_self_eq_norm_sq, gradInner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      DiscreteL2Space.inner_eq_sum, DiscreteL2Space.inner_eq_sum,
      DiscreteL2Space.inner_eq_sum, DiscreteL2Space.inner_eq_sum,
      Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Nat.reduceAdd, Fin.isValue, diffXPos_apply, DiscreteL2Space.mk_apply,
      Prod.mk.injEq, Fin.mk_eq_one, Nat.add_eq_right, Fin.val_eq_zero_iff, dite_eq_ite,
      mul_ite, ite_mul, zero_mul, mul_zero, Finset.sum_ite_irrel, Fin.sum_univ_four,
      zero_ne_one, and_false, ↓reduceIte, Fin.reduceEq, sub_self, zero_div, and_true,
      zero_add, add_zero, Finset.sum_const_zero, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
      Nat.ofNat_pos, sub_zero, Nat.one_mod, Nat.one_lt_ofNat, one_ne_zero, zero_sub,
      Nat.reduceMod, Nat.lt_add_one, Nat.mod_succ, lt_self_iff_false, diffYPos_apply,
      mul_dite, dite_mul, ↓reduceDIte, Fin.mk_one, Fin.reduceFinMk, neg_zero,
      Finset.sum_dite_irrel, uxVal, uyVal, u3]
    have h4_raw :
        4 * ((2 * p11 + p12 - p21) ^ 2 + (p11 + 2 * p12 - p22) ^ 2 +
             (2 * p11 - p12 + p21) ^ 2 + (p11 + 2 * p21 - p22) ^ 2) ≤
        96 * (p11 ^ 2 + p12 ^ 2 + p21 ^ 2 + p22 ^ 2) := by
      have s1 := sq_nonneg (p11 - p12)
      have s2 := sq_nonneg (p11 - p21)
      have s3 := sq_nonneg (p12 + p22)
      have s4 := sq_nonneg (p21 + p22)
      have s5 := sq_nonneg (p11 + p22)
      have s6 := sq_nonneg (p12 + p21)
      have s7 := sq_nonneg p11
      have s8 := sq_nonneg p12
      have s9 := sq_nonneg p21
      have s10 := sq_nonneg p22
      ring_nf at s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 ⊢
      linarith
    have h4 : 4 * (x11 ^ 2 + x12 ^ 2 + y11 ^ 2 + y21 ^ 2) ≤
        6 * (h ^ 2 * (p11 ^ 2 + p12 ^ 2 + p21 ^ 2 + p22 ^ 2)) := by
      dsimp only [x11, x12, y11, y21]
      have hm := mul_le_mul_of_nonneg_left h4_raw (sq_nonneg (h / 4))
      linarith
    have hcross1 : 0 ≤ (x11 + x12) ^ 2 := sq_nonneg _
    have hcross2 : 0 ≤ (y11 + y21) ^ 2 := sq_nonneg _
    have h1 : gridStep 3 * (gridStep 3)⁻¹ = 1 := mul_inv_cancel₀ hh
    rw [hq_norm_sq]
    dsimp only [h] at h4 ⊢
    field_simp [hh]
    ring_nf
    calc _ = (-(x11 * x12 * 2) + x11 ^ 2 * 4 + x12 ^ 2 * 4 -
            y11 * y21 * 2 + y11 ^ 2 * 4 + y21 ^ 2 * 4) * (gridStep 3 * (gridStep 3)⁻¹) := by ring
      _ = -(x11 * x12 * 2) + x11 ^ 2 * 4 + x12 ^ 2 * 4 -
            y11 * y21 * 2 + y11 ^ 2 * 4 + y21 ^ 2 * 4 := by rw [h1, mul_one]
      _ ≤ gridStep 3 ^ 2 * p11 ^ 2 * 8 + gridStep 3 ^ 2 * p12 ^ 2 * 8 +
            gridStep 3 ^ 2 * p21 ^ 2 * 8 + gridStep 3 ^ 2 * p22 ^ 2 * 8 := by
          ring_nf at h4 hcross1 hcross2 ⊢
          linarith [sq_nonneg (gridStep 3 * p11), sq_nonneg (gridStep 3 * p12),
            sq_nonneg (gridStep 3 * p21), sq_nonneg (gridStep 3 * p22)]
  have hq_le : ‖q.val‖ ≤ 3 * ‖p‖ := by
    have hdiv_e : ‖divH 3 u_edge‖ ≤ 2 * ‖p‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]
      have h4 := norm_divH_edgeLift_sq_le (by omega : 2 ≤ 3) p
      nlinarith [sq_nonneg ‖p‖]
    have htri : ‖q.val‖ ≤ ‖p.val‖ + ‖divH 3 u_edge‖ := norm_sub_le _ _
    rw [← Ph.norm_eq p] at htri
    linarith
  have hedge_le : ‖u_edge‖ ≤ (5 / 2 : ℝ) * ‖p‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]
    have h6 := norm_edgeLift_sq_le (by omega : 2 ≤ 3) p
    nlinarith [sq_nonneg ‖p‖]
  have hu3_le : ‖u3‖ ≤ 3 * ‖q.val‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]
    nlinarith [sq_nonneg ‖q.val‖]
  refine ⟨u_edge + u3, ?_, ?_⟩
  · rw [map_add, hdiv_u3]
    dsimp only [q]
    exact add_sub_cancel _ _
  · calc ‖u_edge + u3‖ ≤ ‖u_edge‖ + ‖u3‖ := norm_add_le _ _
      _ ≤ (5 / 2 : ℝ) * ‖p‖ + 3 * (3 * ‖p‖) := by linarith [norm_nonneg p]
      _ ≤ 14 * ‖p‖ := by linarith [norm_nonneg p]

end Papers.arxiv_2604_15398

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

public import Papers.arxiv_2604_15398.DiscretePoissonPotential
public import Papers.arxiv_2604_15398.DiscreteBoundaryLayerCut
public import Papers.arxiv_2604_15398.DiscreteBoundaryLayerCutY

/-!
# Assembly of Spectral Poisson Potential and Four-Edge Boundary-Layer Correctors

This module assembles the Neumann discrete Poisson velocity potential `poissonPotentialVel`
with the four non-interfering divergence-free corner-cutoff boundary-layer curl correctors
(`wCutVh` on the bottom edge, its vertical reflection `wTopVh` on the top edge, and coordinate
swaps via `swapVh` on the left and right edges) for $N \ge 4$:

* `Papers.arxiv_2604_15398.swapVh`: isometric velocity transposition `(u.y ∘ swap, u.x ∘ swap)`.
* `Papers.arxiv_2604_15398.interiorSpectralLift`: bounded right inverse in $V_h$ for any
  zero-mean interior pressure $q \in P_h$ vanishing on $\partial \Omega_h$.
* `Papers.arxiv_2604_15398.divH_interiorSpectralLift`: exact divergence identity
  $\mathrm{div}_h(\mathrm{interiorSpectralLift}\; q) = q$.
* `Papers.arxiv_2604_15398.norm_interiorSpectralLift_le`: mesh-uniform $H^1_0$ bound
  $\|\mathrm{interiorSpectralLift}\; q\|_{V_h} \le 1300000 \|q\|_h$.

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

/-! ### 1. Coordinate-Swap Isometry and Vertical Reflection -/

/-- Velocity transposition `(u.y ∘ swap, u.x ∘ swap)` on $V_h$. -/
def swapVh (N : ℕ) : Vh N →ₗ[ℝ] Vh N where
  toFun u :=
    ⟨⟨⟨fun pt ↦ u.y.val (pt.2, pt.1)⟩, fun ⟨i, j⟩ hbd ↦
      u.y.mem (j, i) (by rw [isBoundaryPoint_iff] at hbd ⊢; dsimp only at hbd ⊢; tauto)⟩,
     ⟨⟨fun pt ↦ u.x.val (pt.2, pt.1)⟩, fun ⟨i, j⟩ hbd ↦
      u.x.mem (j, i) (by rw [isBoundaryPoint_iff] at hbd ⊢; dsimp only at hbd ⊢; tauto)⟩⟩
  map_add' u v := by
    ext ⟨i, j⟩ <;> simp
  map_smul' r u := by
    ext ⟨i, j⟩ <;> simp

lemma swapVh_x_apply {N : ℕ} (u : Vh N) (pt : GridPoint N) :
    (swapVh N u).x.val pt = u.y.val (pt.2, pt.1) := by
  simp only [swapVh, LinearMap.coe_mk, AddHom.coe_mk, DiscreteL2Space.mk_apply]

lemma swapVh_y_apply {N : ℕ} (u : Vh N) (pt : GridPoint N) :
    (swapVh N u).y.val pt = u.x.val (pt.2, pt.1) := by
  simp only [swapVh, LinearMap.coe_mk, AddHom.coe_mk, DiscreteL2Space.mk_apply]

lemma divH_swapVh_apply {N : ℕ} (u : Vh N) (pt : GridPoint N) :
    divH N (swapVh N u) pt = divH N u (pt.2, pt.1) := by
  simp only [divH_apply, DiscreteL2Space.add_apply, diffXNeg_apply, diffYNeg_apply,
    swapVh_x_apply, swapVh_y_apply]
  ring

lemma divH_swapVh_eq_zero {N : ℕ} {u : Vh N} (hu : divH N u = 0) :
    divH N (swapVh N u) = 0 := by
  ext pt
  rw [divH_swapVh_apply, hu]
  rfl

private lemma norm_diffXPos_swapVh_x_sq {N : ℕ} [NeZero N] (u : Vh N) :
    ‖diffXPos N (swapVh N u).x.val‖ ^ 2 = ‖diffYPos N u.y.val‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    DiscreteL2Space.inner_eq_sum, DiscreteL2Space.inner_eq_sum]
  congr 1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [diffXPos_apply, diffYPos_apply, swapVh_x_apply]

private lemma norm_diffYPos_swapVh_x_sq {N : ℕ} [NeZero N] (u : Vh N) :
    ‖diffYPos N (swapVh N u).x.val‖ ^ 2 = ‖diffXPos N u.y.val‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    DiscreteL2Space.inner_eq_sum, DiscreteL2Space.inner_eq_sum]
  congr 1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [diffYPos_apply, diffXPos_apply, swapVh_x_apply]

private lemma norm_diffXPos_swapVh_y_sq {N : ℕ} [NeZero N] (u : Vh N) :
    ‖diffXPos N (swapVh N u).y.val‖ ^ 2 = ‖diffYPos N u.x.val‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    DiscreteL2Space.inner_eq_sum, DiscreteL2Space.inner_eq_sum]
  congr 1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [diffXPos_apply, diffYPos_apply, swapVh_y_apply]

private lemma norm_diffYPos_swapVh_y_sq {N : ℕ} [NeZero N] (u : Vh N) :
    ‖diffYPos N (swapVh N u).y.val‖ ^ 2 = ‖diffXPos N u.x.val‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    DiscreteL2Space.inner_eq_sum, DiscreteL2Space.inner_eq_sum]
  congr 1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [diffYPos_apply, diffXPos_apply, swapVh_y_apply]

private lemma interior_diffXPos_swapVh_y_sq {N : ℕ} (u : Vh N) :
    (gridStep N) ^ 2 * ∑ j : Fin (N + 1),
      ∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 1 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
        diffXPos N (swapVh N u).y.val (i, j) ^ 2 =
    (gridStep N) ^ 2 * ∑ j : Fin (N + 1),
      ∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 1 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
        diffYPos N u.x.val (j, i) ^ 2 := by
  congr 1

private def psiTopVal {N : ℕ} (c : Fin (N - 2) → ℝ) (pt : GridPoint N) : ℝ :=
  if h : pt.2.1 ≤ N - 1 then
    -psiCutVal c (pt.1, ⟨N - 1 - pt.2.1, by omega⟩)
  else 0

private def wTopDhPair {N : ℕ} (c : Fin (N - 2) → ℝ) : Dh N × Dh N :=
  curlVel (⟨psiTopVal c⟩ : Dh N)

private lemma wTopDhPair_fst_eq {N : ℕ} (hN : 4 ≤ N) (c : Fin (N - 2) → ℝ)
    (i j : Fin (N + 1)) :
    (wTopDhPair c).1 (i, j) = (wCutVh hN c).x.val (i, ⟨N - j.1, by omega⟩) := by
  dsimp only [wTopDhPair]
  rw [curlVel_fst, DiscreteL2Space.neg_apply, diffYNeg_apply, wCutVh_x_apply, diffYNeg_apply]
  dsimp only [DiscreteL2Space.mk_apply]
  by_cases hj0 : j.1 = 0
  · simp only [hj0, lt_self_iff_false, ↓reduceDIte, Nat.sub_zero, neg_zero]
    have hx := wCutVh_x_eq_zero_of hN c i ⟨N, by omega⟩
      (Or.inr (Or.inr (Or.inr (by dsimp only; omega))))
    rw [wCutVh_x_apply, diffYNeg_apply] at hx
    exact hx.symm
  · by_cases hjN : j.1 = N
    · have hj_pos : 0 < j.1 := by omega
      rw [dite_eq_left hj_pos, dite_eq_right (by omega)]
      dsimp only [psiTopVal]
      have hF : ¬ j.1 ≤ N - 1 := by omega
      have hT : j.1 - 1 ≤ N - 1 := by omega
      rw [dite_eq_right hF, dite_eq_left hT,
        psiCutVal_eq_zero_of hN c i _ (Or.inr (Or.inr (Or.inl (by dsimp only; omega))))]
      norm_num
    · have hj_pos : 0 < j.1 := by omega
      have hj_pos' : 0 < (⟨N - j.1, by omega⟩ : Fin (N + 1)).1 := by dsimp only; omega
      rw [dite_eq_left hj_pos, dite_eq_left hj_pos']
      dsimp only [psiTopVal]
      have h1 : j.1 ≤ N - 1 := by have := j.2; omega
      have h2 : j.1 - 1 ≤ N - 1 := by omega
      rw [dite_eq_left h1, dite_eq_left h2]
      have heq1 : (⟨N - 1 - j.1, by omega⟩ : Fin (N + 1)) =
          ⟨(⟨N - j.1, by omega⟩ : Fin (N + 1)).1 - 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have heq2 : (⟨N - 1 - (j.1 - 1), by omega⟩ : Fin (N + 1)) = ⟨N - j.1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [heq1, heq2]
      ring

private lemma wTopDhPair_snd_eq {N : ℕ} (hN : 4 ≤ N) (c : Fin (N - 2) → ℝ)
    (i j : Fin (N + 1)) :
    (wTopDhPair c).2 (i, j) =
      if hj : j.1 < N then -(wCutVh hN c).y.val (i, ⟨N - 1 - j.1, by omega⟩) else 0 := by
  dsimp only [wTopDhPair]
  rw [curlVel_snd, diffXNeg_apply]
  by_cases hj : j.1 < N
  · rw [dite_eq_left hj, wCutVh_y_apply, diffXNeg_apply]
    dsimp only [DiscreteL2Space.mk_apply]
    by_cases hi : 0 < i.1
    · rw [dite_eq_left hi, dite_eq_left hi]
      dsimp only [psiTopVal]
      have hj1 : j.1 ≤ N - 1 := by omega
      rw [dite_eq_left hj1, dite_eq_left hj1]
      ring
    · rw [dite_eq_right hi, dite_eq_right hi, neg_zero]
  · rw [dite_eq_right hj]
    split_ifs with hi
    · dsimp only [DiscreteL2Space.mk_apply, psiTopVal]
      have hF : ¬ j.1 ≤ N - 1 := by omega
      rw [dite_eq_right hF, dite_eq_right hF, sub_self, zero_div]
    · rfl

private lemma wTopDhPair_fst_mem_D0h {N : ℕ} (hN : 4 ≤ N) (c : Fin (N - 2) → ℝ) :
    (wTopDhPair c).1 ∈ D0hSubmodule N := by
  intro ⟨i, j⟩ hp
  rw [wTopDhPair_fst_eq hN c i j]
  rw [isBoundaryPoint_iff] at hp
  apply wCutVh_x_eq_zero_of hN c i ⟨N - j.1, by omega⟩
  dsimp only at hp ⊢
  omega

private lemma wTopDhPair_snd_mem_D0h {N : ℕ} (hN : 4 ≤ N) (c : Fin (N - 2) → ℝ) :
    (wTopDhPair c).2 ∈ D0hSubmodule N := by
  intro ⟨i, j⟩ hp
  rw [wTopDhPair_snd_eq hN c i j]
  split_ifs with hj
  · rw [isBoundaryPoint_iff] at hp
    rw [wCutVh_y_eq_zero_of hN c i ⟨N - 1 - j.1, by omega⟩ (by dsimp only at hp ⊢; omega),
      neg_zero]
  · rfl

private def wTopVh {N : ℕ} (hN : 4 ≤ N) (c : Fin (N - 2) → ℝ) : Vh N :=
  ⟨⟨(wTopDhPair c).1, wTopDhPair_fst_mem_D0h hN c⟩,
   ⟨(wTopDhPair c).2, wTopDhPair_snd_mem_D0h hN c⟩⟩

private lemma divH_wTopVh {N : ℕ} (hN : 4 ≤ N) (c : Fin (N - 2) → ℝ) :
    divH N (wTopVh hN c) = 0 := by
  rw [divH_apply]
  exact divH_curlVel_eq_zero (⟨psiTopVal c⟩ : Dh N)

private lemma wTopVh_x_eq {N : ℕ} (hN : 4 ≤ N) (c : Fin (N - 2) → ℝ)
    (i j : Fin (N + 1)) :
    (wTopVh hN c).x.val (i, j) = (wCutVh hN c).x.val (i, ⟨N - j.1, by omega⟩) :=
  wTopDhPair_fst_eq hN c i j

private lemma wTopVh_y_eq {N : ℕ} (hN : 4 ≤ N) (c : Fin (N - 2) → ℝ)
    (i j : Fin (N + 1)) :
    (wTopVh hN c).y.val (i, j) =
      if hj : j.1 < N then -(wCutVh hN c).y.val (i, ⟨N - 1 - j.1, by omega⟩) else 0 :=
  wTopDhPair_snd_eq hN c i j

private lemma wTopVh_x_row_one {N : ℕ} (hN : 4 ≤ N) (c : Fin (N - 2) → ℝ)
    (i : Fin (N + 1)) : (wTopVh hN c).x.val (i, ⟨1, by omega⟩) = 0 := by
  rw [wTopVh_x_eq hN c i ⟨1, by omega⟩]
  exact wCutVh_x_eq_zero_of hN c i _ (Or.inr (Or.inr (Or.inr (by dsimp only; omega))))

private lemma wTopVh_x_row_top {N : ℕ} (hN : 4 ≤ N) (c : Fin (N - 2) → ℝ)
    (i : Fin (N + 1)) :
    (wTopVh hN c).x.val (i, ⟨N - 1, by omega⟩) = (wCutVh hN c).x.val (i, ⟨1, by omega⟩) := by
  rw [wTopVh_x_eq hN c i ⟨N - 1, by omega⟩]
  congr 2
  exact Fin.ext (by dsimp only; omega)

private lemma wTopVh_y_col_one {N : ℕ} (hN : 4 ≤ N) (c : Fin (N - 2) → ℝ)
    (j : Fin (N + 1)) : (wTopVh hN c).y.val (⟨1, by omega⟩, j) = 0 := by
  rw [wTopVh_y_eq hN c ⟨1, by omega⟩ j]
  split_ifs with hj
  · rw [wCutVh_y_eq_zero_of hN c _ _ (Or.inl (by dsimp only; omega)), neg_zero]
  · rfl

private lemma wTopVh_y_col_right {N : ℕ} (hN : 4 ≤ N) (c : Fin (N - 2) → ℝ)
    (j : Fin (N + 1)) : (wTopVh hN c).y.val (⟨N - 1, by omega⟩, j) = 0 := by
  rw [wTopVh_y_eq hN c ⟨N - 1, by omega⟩ j]
  split_ifs with hj
  · rw [wCutVh_y_eq_zero_of hN c _ _ (Or.inr (Or.inl (by dsimp only; omega))), neg_zero]
  · rfl

private lemma norm_diffXPos_wTop_x_sq {N : ℕ} [NeZero N] (hN : 4 ≤ N) (c : Fin (N - 2) → ℝ) :
    ‖diffXPos N (wTopVh hN c).x.val‖ ^ 2 = ‖diffXPos N (wCutVh hN c).x.val‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    DiscreteL2Space.inner_eq_sum, DiscreteL2Space.inner_eq_sum]
  congr 1
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  refine Finset.sum_bij (fun (j : Fin (N + 1)) _ ↦ (⟨N - j.1, by omega⟩ : Fin (N + 1)))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (by have := Fin.mk.inj h; omega))
    (fun j _ ↦ ⟨⟨N - j.1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩)
    (fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_)
  simp only [diffXPos_apply, wTopVh_x_eq]

private lemma sum_filter_rev_range {N a b : ℕ} (hb : b ≤ N)
    (f g : Fin (N + 1) → ℝ)
    (hfg : ∀ (j : Fin (N + 1)) (hj : a ≤ j.1 ∧ j.1 ≤ b),
      f j = g ⟨a + b - j.1, by omega⟩) :
    ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ a ≤ j.1 ∧ j.1 ≤ b) Finset.univ, f j =
      ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ a ≤ j.1 ∧ j.1 ≤ b) Finset.univ, g j := by
  refine Finset.sum_bij
    (fun (j : Fin (N + 1)) hj ↦
      (⟨a + b - j.1, by have := (Finset.mem_filter.mp hj).2; omega⟩ : Fin (N + 1)))
    (fun j hj ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hj).2; dsimp only; omega⟩)
    (fun j₁ hj₁ j₂ hj₂ h ↦ by
      have h1 := (Finset.mem_filter.mp hj₁).2
      have h2 := (Finset.mem_filter.mp hj₂).2
      exact Fin.ext (by have := Fin.mk.inj h; omega))
    (fun j hj ↦ ⟨⟨a + b - j.1, by have := (Finset.mem_filter.mp hj).2; omega⟩,
      Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hj).2; dsimp only; omega⟩,
      Fin.ext (by have := (Finset.mem_filter.mp hj).2; dsimp only; omega)⟩)
    (fun j hj ↦ hfg j (Finset.mem_filter.mp hj).2)

private lemma norm_diffYPos_wTop_y_sq {N : ℕ} [NeZero N] (hN : 4 ≤ N) (c : Fin (N - 2) → ℝ) :
    ‖diffYPos N (wTopVh hN c).y.val‖ ^ 2 = ‖diffYPos N (wCutVh hN c).y.val‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    DiscreteL2Space.inner_eq_sum, DiscreteL2Space.inner_eq_sum]
  congr 1
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  have hfilt1 : ∑ j : Fin (N + 1), ∑ i : Fin (N + 1),
      diffYPos N (wTopVh hN c).y.val (i, j) * diffYPos N (wTopVh hN c).y.val (i, j) =
      ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 0 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
        ∑ i : Fin (N + 1), diffYPos N (wTopVh hN c).y.val (i, j) ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : 0 ≤ j.1 ∧ j.1 ≤ N - 2
    · simp only [hj]
      exact Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
    · simp only [hj]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hdz : diffYPos N (wTopVh hN c).y.val (i, j) = 0 := by
        rw [diffYPos_apply]
        split_ifs with hjn
        · dsimp only at hjn
          rw [wTopVh_y_eq, dite_eq_right (by dsimp only; omega),
            wTopVh_y_eq, dite_eq_left hjn,
            wCutVh_y_eq_zero_of hN c i _ (Or.inr (Or.inr (Or.inl (by dsimp only; omega)))),
            neg_zero, sub_self, zero_div]
        · rfl
      rw [hdz, mul_zero]
  have hfilt2 : ∑ j : Fin (N + 1), ∑ i : Fin (N + 1),
      diffYPos N (wCutVh hN c).y.val (i, j) * diffYPos N (wCutVh hN c).y.val (i, j) =
      ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 0 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
        ∑ i : Fin (N + 1), diffYPos N (wCutVh hN c).y.val (i, j) ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : 0 ≤ j.1 ∧ j.1 ≤ N - 2
    · simp only [hj]
      exact Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
    · simp only [hj]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hdz : diffYPos N (wCutVh hN c).y.val (i, j) = 0 := by
        rw [diffYPos_apply]
        split_ifs with hjn
        · rw [wCutVh_y_eq_zero_of hN c i _ (Or.inr (Or.inr (Or.inr (by dsimp only; omega)))),
            wCutVh_y_eq_zero_of hN c i j (Or.inr (Or.inr (Or.inr (by omega)))), sub_self, zero_div]
        · rfl
      rw [hdz, mul_zero]
  rw [hfilt1, hfilt2]
  refine sum_filter_rev_range (a := 0) (b := N - 2) (by omega) _ _ fun j hj' ↦ ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [diffYPos_apply, dite_eq_left (by dsimp only; omega),
    diffYPos_apply, dite_eq_left (by dsimp only; omega),
    wTopVh_y_eq, dite_eq_left (by dsimp only; omega),
    wTopVh_y_eq, dite_eq_left (by omega)]
  have heq1 : (⟨N - 1 - (j.1 + 1), by omega⟩ : Fin (N + 1)) = ⟨0 + (N - 2) - j.1, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  have heq2 : (⟨N - 1 - j.1, by omega⟩ : Fin (N + 1)) = ⟨0 + (N - 2) - j.1 + 1, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  rw [heq1, heq2]
  ring

private lemma norm_diffXPos_wTop_y_sq {N : ℕ} [NeZero N] (hN : 4 ≤ N) (c : Fin (N - 2) → ℝ) :
    ‖diffXPos N (wTopVh hN c).y.val‖ ^ 2 = ‖diffXPos N (wCutVh hN c).y.val‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    DiscreteL2Space.inner_eq_sum, DiscreteL2Space.inner_eq_sum]
  congr 1
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  have hfilt1 : ∑ j : Fin (N + 1), ∑ i : Fin (N + 1),
      diffXPos N (wTopVh hN c).y.val (i, j) * diffXPos N (wTopVh hN c).y.val (i, j) =
      ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 0 ≤ j.1 ∧ j.1 ≤ N - 1) Finset.univ,
        ∑ i : Fin (N + 1), diffXPos N (wTopVh hN c).y.val (i, j) ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : 0 ≤ j.1 ∧ j.1 ≤ N - 1
    · simp only [hj]
      exact Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
    · simp only [hj]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hdz : diffXPos N (wTopVh hN c).y.val (i, j) = 0 := by
        rw [diffXPos_apply]
        split_ifs with hilt
        · rw [wTopVh_y_eq, dite_eq_right (by dsimp only; omega),
            wTopVh_y_eq, dite_eq_right (by omega), sub_self, zero_div]
        · rfl
      rw [hdz, mul_zero]
  have hfilt2 : ∑ j : Fin (N + 1), ∑ i : Fin (N + 1),
      diffXPos N (wCutVh hN c).y.val (i, j) * diffXPos N (wCutVh hN c).y.val (i, j) =
      ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 0 ≤ j.1 ∧ j.1 ≤ N - 1) Finset.univ,
        ∑ i : Fin (N + 1), diffXPos N (wCutVh hN c).y.val (i, j) ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : 0 ≤ j.1 ∧ j.1 ≤ N - 1
    · simp only [hj]
      exact Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
    · simp only [hj]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hdz : diffXPos N (wCutVh hN c).y.val (i, j) = 0 := by
        rw [diffXPos_apply]
        split_ifs with hilt
        · rw [wCutVh_y_eq_zero_of hN c _ j (Or.inr (Or.inr (Or.inr (by omega)))),
            wCutVh_y_eq_zero_of hN c i j (Or.inr (Or.inr (Or.inr (by omega)))), sub_self, zero_div]
        · rfl
      rw [hdz, mul_zero]
  rw [hfilt1, hfilt2]
  refine sum_filter_rev_range (a := 0) (b := N - 1) (by omega) _ _ fun j hj' ↦ ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hj_lt : j.1 < N := by omega
  simp only [diffXPos_apply, wTopVh_y_eq, dite_eq_left hj_lt, Nat.zero_add]
  split_ifs <;> ring

private lemma interior_diffYPos_wTop_x_sq {N : ℕ} (hN : 4 ≤ N) (c : Fin (N - 2) → ℝ) :
    ∑ i : Fin (N + 1),
      ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
        diffYPos N (wTopVh hN c).x.val (i, j) ^ 2 =
    ∑ i : Fin (N + 1),
      ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
        diffYPos N (wCutVh hN c).x.val (i, j) ^ 2 := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine sum_filter_rev_range (a := 1) (b := N - 2) (by omega) _ _ fun j hj' ↦ ?_
  rw [diffYPos_apply, dite_eq_left (by dsimp only; omega),
    diffYPos_apply, dite_eq_left (by dsimp only; omega),
    wTopVh_x_eq, wTopVh_x_eq]
  have heq1 : (⟨N - (j.1 + 1), by omega⟩ : Fin (N + 1)) = ⟨1 + (N - 2) - j.1, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  have heq2 : (⟨N - j.1, by omega⟩ : Fin (N + 1)) = ⟨1 + (N - 2) - j.1 + 1, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  rw [heq1, heq2]
  ring

/-! ### 2. Four-Edge Assembly and Mesh-Uniform $H^1_0$ Bound -/

/-- Spectral Poisson potential plus four corner-cutoff boundary-layer curl correctors for
zero-mean interior pressures $q \in P_h$ vanishing on $\partial\Omega_h$ ($N \ge 4$). -/
def interiorSpectralLift {N : ℕ} [NeZero N] (hN : 4 ≤ N) (q : Ph N) : Vh N :=
  poissonPotentialVel q - wCutVh hN (traceBot q) - wTopVh hN (traceTop q) -
    swapVh N (wCutVh hN (traceLeft q)) - swapVh N (wTopVh hN (traceRight q))

/-- Exact discrete divergence recovery for `interiorSpectralLift`. -/
theorem divH_interiorSpectralLift {N : ℕ} [NeZero N] (hN : 4 ≤ N) (q : Ph N)
    (hq_bd : ∀ pt : GridPoint N, isBoundaryPoint pt → q.val pt = 0) :
    divH N (interiorSpectralLift hN q) = q.val := by
  dsimp only [interiorSpectralLift]
  rw [map_sub, map_sub, map_sub, map_sub,
    divH_poissonPotentialVel (by omega : 3 ≤ N) q hq_bd,
    divH_wCutVh hN, divH_wTopVh hN,
    divH_swapVh_eq_zero (divH_wCutVh hN _),
    divH_swapVh_eq_zero (divH_wTopVh hN _)]
  simp

private lemma sq_sub_five_le (a b c d e : ℝ) :
    (a - b - c - d - e) ^ 2 ≤ 5 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2) := by
  nlinarith [sq_nonneg (a + b), sq_nonneg (a + c), sq_nonneg (a + d), sq_nonneg (a + e),
    sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (b - e),
    sq_nonneg (c - d), sq_nonneg (c - e), sq_nonneg (d - e)]

private lemma sum_fin_split_edges {N : ℕ} (hN : 4 ≤ N) (g : Fin (N + 1) → ℝ) :
    ∑ k : Fin (N + 1), g k =
      g 0 + (∑ k ∈ Finset.filter (fun k : Fin (N + 1) ↦ 1 ≤ k.1 ∧ k.1 ≤ N - 2) Finset.univ,
        g k) + g ⟨N - 1, by omega⟩ + g (Fin.last N) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  have hmid : ∑ x : Fin m, g x.succ.castSucc.castSucc =
      ∑ k ∈ Finset.filter (fun k : Fin (m + 2 + 1) ↦ 1 ≤ k.1 ∧ k.1 ≤ m + 2 - 2) Finset.univ,
        g k := by
    refine Finset.sum_bij (fun (x : Fin m) _ ↦ x.succ.castSucc.castSucc)
      (fun x _ ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simp only [Fin.val_castSucc, Fin.val_succ]; omega⟩)
      (fun x₁ _ x₂ _ h ↦ Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
      (fun k hk ↦ ⟨⟨k.1 - 1, by have := (Finset.mem_filter.mp hk).2; omega⟩,
        Finset.mem_univ _,
        Fin.ext (by have := (Finset.mem_filter.mp hk).2; simp; omega)⟩)
      (fun _ _ ↦ rfl)
  have hpred : ((Fin.last (m + 1)).castSucc : Fin (m + 2 + 1)) = ⟨m + 2 - 1, by omega⟩ :=
    Fin.ext (by simp)
  have hzero : ((0 : Fin (m + 1)).castSucc.castSucc : Fin (m + 2 + 1)) = 0 := Fin.ext rfl
  rw [hmid, hpred, hzero]

private lemma poissonUx_row_one_eq_wBase {N : ℕ} [NeZero N] (hN : 4 ≤ N) (q : Ph N)
    (i : Fin (N + 1)) :
    (poissonPotentialVel q).x.val (i, ⟨1, by omega⟩) =
      (wBase (traceBot q)).1 (i, ⟨1, by omega⟩) := by
  rw [poissonPotentialVel_x_apply]
  by_cases hi : i.1 < N
  · rw [poissonPotentialUxVal_row_one hN q i hi, wBase_x_row_one (traceBot q) i hi]
  · have hi_last : i = Fin.last N := Fin.ext (by have := i.2; simp only [Fin.val_last]; omega)
    rw [hi_last, poissonPotentialUxVal_eq_zero_of (by omega : 3 ≤ N) q _
        (Or.inr (Or.inl (by simp))),
      wBase_x_col_last]

private lemma poissonUx_row_top_eq_wBase {N : ℕ} [NeZero N] (hN : 4 ≤ N) (q : Ph N)
    (i : Fin (N + 1)) :
    (poissonPotentialVel q).x.val (i, ⟨N - 1, by omega⟩) =
      (wBase (traceTop q)).1 (i, ⟨1, by omega⟩) := by
  rw [poissonPotentialVel_x_apply]
  by_cases hi : i.1 < N
  · rw [poissonPotentialUxVal_row_top hN q i hi, wBase_x_row_one (traceTop q) i hi]
  · have hi_last : i = Fin.last N := Fin.ext (by have := i.2; simp only [Fin.val_last]; omega)
    rw [hi_last, poissonPotentialUxVal_eq_zero_of (by omega : 3 ≤ N) q _
        (Or.inr (Or.inl (by simp))),
      wBase_x_col_last]

private lemma poissonUy_col_one_eq_wBase {N : ℕ} [NeZero N] (hN : 4 ≤ N) (q : Ph N)
    (j : Fin (N + 1)) :
    (poissonPotentialVel q).y.val (⟨1, by omega⟩, j) =
      (wBase (traceLeft q)).1 (j, ⟨1, by omega⟩) := by
  rw [poissonPotentialVel_y_apply]
  by_cases hj : j.1 < N
  · rw [poissonPotentialUyVal_col_one hN q j hj, wBase_x_row_one (traceLeft q) j hj]
  · have hj_last : j = Fin.last N := Fin.ext (by have := j.2; simp only [Fin.val_last]; omega)
    rw [hj_last, poissonPotentialUyVal_eq_zero_of (by omega : 3 ≤ N) q _
        (Or.inr (Or.inr (Or.inr (by simp)))),
      wBase_x_col_last]

private lemma poissonUy_col_right_eq_wBase {N : ℕ} [NeZero N] (hN : 4 ≤ N) (q : Ph N)
    (j : Fin (N + 1)) :
    (poissonPotentialVel q).y.val (⟨N - 1, by omega⟩, j) =
      (wBase (traceRight q)).1 (j, ⟨1, by omega⟩) := by
  rw [poissonPotentialVel_y_apply]
  by_cases hj : j.1 < N
  · rw [poissonPotentialUyVal_col_right hN q j hj, wBase_x_row_one (traceRight q) j hj]
  · have hj_last : j = Fin.last N := Fin.ext (by have := j.2; simp only [Fin.val_last]; omega)
    rw [hj_last, poissonPotentialUyVal_eq_zero_of (by omega : 3 ≤ N) q _
        (Or.inr (Or.inr (Or.inr (by simp)))),
      wBase_x_col_last]

private lemma norm_diffXPos_interiorSpectralLift_x_sq_le {N : ℕ} [NeZero N] (hN : 4 ≤ N)
    (q : Ph N) (hq_bd : ∀ pt : GridPoint N, isBoundaryPoint pt → q.val pt = 0) :
    ‖diffXPos N (interiorSpectralLift hN q).x.val‖ ^ 2 ≤
      5 * ‖q‖ ^ 2 + 5 * (136327900 * Real.pi ^ 2) * (traceEnergy (traceBot q) +
        traceEnergy (traceTop q)) + 5 * (136329066 * Real.pi ^ 2) *
        (traceEnergy (traceLeft q) + traceEnergy (traceRight q)) := by
  let u := interiorSpectralLift hN q
  have hu_pt : ∀ pt : GridPoint N, diffXPos N u.x.val pt =
      diffXPos N (poissonPotentialVel q).x.val pt -
        diffXPos N (wCutVh hN (traceBot q)).x.val pt -
        diffXPos N (wTopVh hN (traceTop q)).x.val pt -
        diffXPos N (swapVh N (wCutVh hN (traceLeft q))).x.val pt -
        diffXPos N (swapVh N (wTopVh hN (traceRight q))).x.val pt := by
    intro pt
    simp only [u, interiorSpectralLift, Vh.sub_x, D0h.val_sub, map_sub,
      DiscreteL2Space.sub_apply]
  have hsum : ‖diffXPos N u.x.val‖ ^ 2 ≤ 5 * (
      ‖diffXPos N (poissonPotentialVel q).x.val‖ ^ 2 +
      ‖diffXPos N (wCutVh hN (traceBot q)).x.val‖ ^ 2 +
      ‖diffXPos N (wTopVh hN (traceTop q)).x.val‖ ^ 2 +
      ‖diffXPos N (swapVh N (wCutVh hN (traceLeft q))).x.val‖ ^ 2 +
      ‖diffXPos N (swapVh N (wTopVh hN (traceRight q))).x.val‖ ^ 2) := by
    simp only [← real_inner_self_eq_norm_sq, DiscreteL2Space.inner_eq_sum]
    have hl : (gridStep N) ^ 2 * ∑ pt : GridPoint N,
        diffXPos N u.x.val pt * diffXPos N u.x.val pt ≤
        (gridStep N) ^ 2 * ∑ pt : GridPoint N, 5 * (
          diffXPos N (poissonPotentialVel q).x.val pt ^ 2 +
          diffXPos N (wCutVh hN (traceBot q)).x.val pt ^ 2 +
          diffXPos N (wTopVh hN (traceTop q)).x.val pt ^ 2 +
          diffXPos N (swapVh N (wCutVh hN (traceLeft q))).x.val pt ^ 2 +
          diffXPos N (swapVh N (wTopVh hN (traceRight q))).x.val pt ^ 2) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun pt _ ↦ ?_) (sq_nonneg _)
      rw [← sq, hu_pt pt]
      exact sq_sub_five_le _ _ _ _ _
    refine hl.trans_eq ?_
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, sq]
    ring
  have h0 := norm_diffXPos_poissonPotentialUx_sq_le (by omega : 3 ≤ N) q hq_bd
  have h1 := norm_diffXPos_wCut_x_sq_le hN (traceBot q)
  have h2 := (norm_diffXPos_wTop_x_sq hN (traceTop q)).le.trans
    (norm_diffXPos_wCut_x_sq_le hN (traceTop q))
  have h3 := (norm_diffXPos_swapVh_x_sq (wCutVh hN (traceLeft q))).le.trans
    (norm_diffYPos_wCut_y_sq_le hN (traceLeft q))
  have h4 : ‖diffXPos N (swapVh N (wTopVh hN (traceRight q))).x.val‖ ^ 2 ≤
      136329066 * Real.pi ^ 2 * traceEnergy (traceRight q) := by
    rw [norm_diffXPos_swapVh_x_sq, norm_diffYPos_wTop_y_sq hN]
    exact norm_diffYPos_wCut_y_sq_le hN (traceRight q)
  linarith

private lemma norm_diffYPos_interiorSpectralLift_y_sq_le {N : ℕ} [NeZero N] (hN : 4 ≤ N)
    (q : Ph N) (hq_bd : ∀ pt : GridPoint N, isBoundaryPoint pt → q.val pt = 0) :
    ‖diffYPos N (interiorSpectralLift hN q).y.val‖ ^ 2 ≤
      5 * ‖q‖ ^ 2 + 5 * (136329066 * Real.pi ^ 2) * (traceEnergy (traceBot q) +
        traceEnergy (traceTop q)) + 5 * (136327900 * Real.pi ^ 2) *
        (traceEnergy (traceLeft q) + traceEnergy (traceRight q)) := by
  let u := interiorSpectralLift hN q
  have hu_pt : ∀ pt : GridPoint N, diffYPos N u.y.val pt =
      diffYPos N (poissonPotentialVel q).y.val pt -
        diffYPos N (wCutVh hN (traceBot q)).y.val pt -
        diffYPos N (wTopVh hN (traceTop q)).y.val pt -
        diffYPos N (swapVh N (wCutVh hN (traceLeft q))).y.val pt -
        diffYPos N (swapVh N (wTopVh hN (traceRight q))).y.val pt := by
    intro pt
    simp only [u, interiorSpectralLift, Vh.sub_y, D0h.val_sub, map_sub,
      DiscreteL2Space.sub_apply]
  have hsum : ‖diffYPos N u.y.val‖ ^ 2 ≤ 5 * (
      ‖diffYPos N (poissonPotentialVel q).y.val‖ ^ 2 +
      ‖diffYPos N (wCutVh hN (traceBot q)).y.val‖ ^ 2 +
      ‖diffYPos N (wTopVh hN (traceTop q)).y.val‖ ^ 2 +
      ‖diffYPos N (swapVh N (wCutVh hN (traceLeft q))).y.val‖ ^ 2 +
      ‖diffYPos N (swapVh N (wTopVh hN (traceRight q))).y.val‖ ^ 2) := by
    simp only [← real_inner_self_eq_norm_sq, DiscreteL2Space.inner_eq_sum]
    have hl : (gridStep N) ^ 2 * ∑ pt : GridPoint N,
        diffYPos N u.y.val pt * diffYPos N u.y.val pt ≤
        (gridStep N) ^ 2 * ∑ pt : GridPoint N, 5 * (
          diffYPos N (poissonPotentialVel q).y.val pt ^ 2 +
          diffYPos N (wCutVh hN (traceBot q)).y.val pt ^ 2 +
          diffYPos N (wTopVh hN (traceTop q)).y.val pt ^ 2 +
          diffYPos N (swapVh N (wCutVh hN (traceLeft q))).y.val pt ^ 2 +
          diffYPos N (swapVh N (wTopVh hN (traceRight q))).y.val pt ^ 2) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun pt _ ↦ ?_) (sq_nonneg _)
      rw [← sq, hu_pt pt]
      exact sq_sub_five_le _ _ _ _ _
    refine hl.trans_eq ?_
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, sq]
    ring
  have h0 := norm_diffYPos_poissonPotentialUy_sq_le (by omega : 3 ≤ N) q hq_bd
  have h1 := norm_diffYPos_wCut_y_sq_le hN (traceBot q)
  have h2 := (norm_diffYPos_wTop_y_sq hN (traceTop q)).le.trans
    (norm_diffYPos_wCut_y_sq_le hN (traceTop q))
  have h3 := (norm_diffYPos_swapVh_y_sq (wCutVh hN (traceLeft q))).le.trans
    (norm_diffXPos_wCut_x_sq_le hN (traceLeft q))
  have h4 : ‖diffYPos N (swapVh N (wTopVh hN (traceRight q))).y.val‖ ^ 2 ≤
      136327900 * Real.pi ^ 2 * traceEnergy (traceRight q) := by
    rw [norm_diffYPos_swapVh_y_sq, norm_diffXPos_wTop_x_sq hN]
    exact norm_diffXPos_wCut_x_sq_le hN (traceRight q)
  linarith

private lemma norm_diffYPos_interiorSpectralLift_x_sq_le {N : ℕ} [NeZero N] (hN : 4 ≤ N)
    (q : Ph N) (hq_bd : ∀ pt : GridPoint N, isBoundaryPoint pt → q.val pt = 0) :
    ‖diffYPos N (interiorSpectralLift hN q).x.val‖ ^ 2 ≤
      (5 / 4 : ℝ) * ‖q‖ ^ 2 +
        (36 * Real.pi ^ 2 + 5 * (96 + 888192 * Real.pi ^ 2)) *
          (traceEnergy (traceBot q) + traceEnergy (traceTop q)) +
        5 * (12 * Real.pi ^ 4 + 319400064 * Real.pi ^ 2) *
          (traceEnergy (traceLeft q) + traceEnergy (traceRight q)) := by
  let u := interiorSpectralLift hN q
  have hh : gridStep N ≠ 0 := gridStep_ne_zero N
  have hsplit : ‖diffYPos N u.x.val‖ ^ 2 =
      (gridStep N) ^ 2 * ∑ i : Fin (N + 1), diffYPos N u.x.val (i, 0) ^ 2 +
      (gridStep N) ^ 2 * ∑ i : Fin (N + 1),
        ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
          diffYPos N u.x.val (i, j) ^ 2 +
      (gridStep N) ^ 2 * ∑ i : Fin (N + 1),
        diffYPos N u.x.val (i, ⟨N - 1, by omega⟩) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, DiscreteL2Space.inner_eq_sum, Fintype.sum_prod_type]
    have hrow : ∀ i : Fin (N + 1),
        ∑ j : Fin (N + 1), diffYPos N u.x.val (i, j) * diffYPos N u.x.val (i, j) =
          diffYPos N u.x.val (i, 0) ^ 2 +
          (∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
            diffYPos N u.x.val (i, j) ^ 2) +
          diffYPos N u.x.val (i, ⟨N - 1, by omega⟩) ^ 2 := by
      intro i
      have hsq : ∀ j : Fin (N + 1), diffYPos N u.x.val (i, j) * diffYPos N u.x.val (i, j) =
          diffYPos N u.x.val (i, j) ^ 2 := fun _ ↦ (sq _).symm
      simp_rw [hsq]
      rw [sum_fin_split_edges hN]
      have hlast : diffYPos N u.x.val (i, Fin.last N) ^ 2 = 0 := by
        simp [diffYPos_apply]
      rw [hlast, add_zero]
    simp_rw [hrow, Finset.sum_add_distrib, mul_add]
  have hrow0 : (gridStep N) ^ 2 * ∑ i : Fin (N + 1), diffYPos N u.x.val (i, 0) ^ 2 ≤
      36 * Real.pi ^ 2 * traceEnergy (traceBot q) := by
    have hpt : ∀ i : Fin (N + 1),
        (gridStep N) ^ 2 * diffYPos N u.x.val (i, 0) ^ 2 =
          ((wBase (traceBot q)).1 (i, ⟨1, by omega⟩) -
            (wCutVh hN (traceBot q)).x.val (i, ⟨1, by omega⟩)) ^ 2 := by
      intro i
      rw [diffYPos_apply, dite_eq_left (by simp; omega),
        u.x.mem (i, 0) (Or.inr (Or.inr (Or.inl rfl))), sub_zero, div_pow,
        mul_div_cancel₀ _ (sq_pos_of_pos (gridStep_pos N)).ne']
      congr 1
      change u.x.val (i, ⟨1, by omega⟩) = _
      simp only [u, interiorSpectralLift, Vh.sub_x, D0h.val_sub, DiscreteL2Space.sub_apply,
        poissonUx_row_one_eq_wBase hN, wTopVh_x_row_one hN, sub_zero]
      rw [swapVh_x_apply, wCutVh_y_eq_zero_of hN _ ⟨1, by omega⟩ i (Or.inl (by dsimp only; omega)),
        swapVh_x_apply, wTopVh_y_col_one hN, sub_zero, sub_zero]
    rw [Finset.mul_sum]
    simp_rw [hpt]
    exact sum_row_one_sub_wCut_x_sq_le hN (traceBot q)
  have hrowTop : (gridStep N) ^ 2 *
      ∑ i : Fin (N + 1), diffYPos N u.x.val (i, ⟨N - 1, by omega⟩) ^ 2 ≤
      36 * Real.pi ^ 2 * traceEnergy (traceTop q) := by
    have hpt : ∀ i : Fin (N + 1),
        (gridStep N) ^ 2 * diffYPos N u.x.val (i, ⟨N - 1, by omega⟩) ^ 2 =
          ((wBase (traceTop q)).1 (i, ⟨1, by omega⟩) -
            (wCutVh hN (traceTop q)).x.val (i, ⟨1, by omega⟩)) ^ 2 := by
      intro i
      rw [diffYPos_apply, dite_eq_left (by dsimp only; omega)]
      have hlast :
          (⟨(⟨N - 1, by omega⟩ : Fin (N + 1)).1 + 1, by dsimp only; omega⟩ : Fin (N + 1)) =
            Fin.last N :=
        Fin.ext (by dsimp only; simp only [Fin.val_last]; omega)
      rw [hlast, u.x.mem (i, Fin.last N) (Or.inr (Or.inr (Or.inr (by simp)))), zero_sub,
        neg_div, neg_sq, div_pow, mul_div_cancel₀ _ (sq_pos_of_pos (gridStep_pos N)).ne']
      congr 1
      simp only [u, interiorSpectralLift, Vh.sub_x, D0h.val_sub, DiscreteL2Space.sub_apply,
        poissonUx_row_top_eq_wBase hN, wTopVh_x_row_top hN]
      rw [wCutVh_x_eq_zero_of hN _ i ⟨N - 1, by omega⟩
          (Or.inr (Or.inr (Or.inr (by dsimp only; omega)))),
        swapVh_x_apply, wCutVh_y_eq_zero_of hN _ ⟨N - 1, by omega⟩ i
          (Or.inr (Or.inl (by dsimp only; omega))),
        swapVh_x_apply, wTopVh_y_col_right hN, sub_zero, sub_zero, sub_zero]
    rw [Finset.mul_sum]
    simp_rw [hpt]
    exact sum_row_one_sub_wCut_x_sq_le hN (traceTop q)
  have hint : (gridStep N) ^ 2 * ∑ i : Fin (N + 1),
      ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
        diffYPos N u.x.val (i, j) ^ 2 ≤
      5 * ((1 / 4 : ℝ) * ‖q‖ ^ 2 +
        (96 * traceEnergy (traceBot q) + 888192 * Real.pi ^ 2 * traceEnergy (traceBot q)) +
        (96 * traceEnergy (traceTop q) + 888192 * Real.pi ^ 2 * traceEnergy (traceTop q)) +
        (12 * Real.pi ^ 4 * traceEnergy (traceLeft q) +
          319400064 * Real.pi ^ 2 * traceEnergy (traceLeft q)) +
        (12 * Real.pi ^ 4 * traceEnergy (traceRight q) +
          319400064 * Real.pi ^ 2 * traceEnergy (traceRight q))) := by
    have hu_pt : ∀ pt : GridPoint N, diffYPos N u.x.val pt =
        diffYPos N (poissonPotentialVel q).x.val pt -
          diffYPos N (wCutVh hN (traceBot q)).x.val pt -
          diffYPos N (wTopVh hN (traceTop q)).x.val pt -
          diffYPos N (swapVh N (wCutVh hN (traceLeft q))).x.val pt -
          diffYPos N (swapVh N (wTopVh hN (traceRight q))).x.val pt := by
      intro pt
      simp only [u, interiorSpectralLift, Vh.sub_x, D0h.val_sub, map_sub,
        DiscreteL2Space.sub_apply]
    have hsplit_sum : (gridStep N) ^ 2 * ∑ i : Fin (N + 1),
        ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
          diffYPos N u.x.val (i, j) ^ 2 ≤
        5 * (
          ((gridStep N) ^ 2 * ∑ i : Fin (N + 1),
            ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
              diffYPos N (poissonPotentialVel q).x.val (i, j) ^ 2) +
          ((gridStep N) ^ 2 * ∑ i : Fin (N + 1),
            ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
              diffYPos N (wCutVh hN (traceBot q)).x.val (i, j) ^ 2) +
          ((gridStep N) ^ 2 * ∑ i : Fin (N + 1),
            ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
              diffYPos N (wTopVh hN (traceTop q)).x.val (i, j) ^ 2) +
          ((gridStep N) ^ 2 * ∑ i : Fin (N + 1),
            ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
              diffYPos N (swapVh N (wCutVh hN (traceLeft q))).x.val (i, j) ^ 2) +
          ((gridStep N) ^ 2 * ∑ i : Fin (N + 1),
            ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
              diffYPos N (swapVh N (wTopVh hN (traceRight q))).x.val (i, j) ^ 2)) := by
      have hl : (gridStep N) ^ 2 * ∑ i : Fin (N + 1),
          ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
            diffYPos N u.x.val (i, j) ^ 2 ≤
          (gridStep N) ^ 2 * ∑ i : Fin (N + 1),
            ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
              5 * (diffYPos N (poissonPotentialVel q).x.val (i, j) ^ 2 +
                diffYPos N (wCutVh hN (traceBot q)).x.val (i, j) ^ 2 +
                diffYPos N (wTopVh hN (traceTop q)).x.val (i, j) ^ 2 +
                diffYPos N (swapVh N (wCutVh hN (traceLeft q))).x.val (i, j) ^ 2 +
                diffYPos N (swapVh N (wTopVh hN (traceRight q))).x.val (i, j) ^ 2) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
          Finset.sum_le_sum fun j _ ↦ ?_) (sq_nonneg _)
        rw [hu_pt]
        exact sq_sub_five_le _ _ _ _ _
      refine hl.trans_eq ?_
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    have hb0 := interior_diffYPos_poissonPotentialUx_sq_le hN q hq_bd
    have hb1 := interior_diffYPos_wCut_x_sq_le hN (traceBot q)
    have hb2 : (gridStep N) ^ 2 * ∑ i : Fin (N + 1),
        ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
          diffYPos N (wTopVh hN (traceTop q)).x.val (i, j) ^ 2 ≤
        96 * traceEnergy (traceTop q) + 888192 * Real.pi ^ 2 * traceEnergy (traceTop q) := by
      rw [interior_diffYPos_wTop_x_sq hN]
      exact interior_diffYPos_wCut_x_sq_le hN (traceTop q)
    have hfilt_le : ∀ f : GridPoint N → ℝ,
        (gridStep N) ^ 2 * ∑ i : Fin (N + 1),
          ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
            f (i, j) ^ 2 ≤
        (gridStep N) ^ 2 * ∑ pt : GridPoint N, f pt * f pt := by
      intro f
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      rw [Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
        sq_nonneg _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ sq _)
    have hb3 : (gridStep N) ^ 2 * ∑ i : Fin (N + 1),
        ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
          diffYPos N (swapVh N (wCutVh hN (traceLeft q))).x.val (i, j) ^ 2 ≤
        12 * Real.pi ^ 4 * traceEnergy (traceLeft q) +
          319400064 * Real.pi ^ 2 * traceEnergy (traceLeft q) := by
      refine (hfilt_le _).trans ?_
      rw [← DiscreteL2Space.inner_eq_sum, real_inner_self_eq_norm_sq, norm_diffYPos_swapVh_x_sq]
      exact norm_diffXPos_wCut_y_sq_le hN (traceLeft q)
    have hb4 : (gridStep N) ^ 2 * ∑ i : Fin (N + 1),
        ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ N - 2) Finset.univ,
          diffYPos N (swapVh N (wTopVh hN (traceRight q))).x.val (i, j) ^ 2 ≤
        12 * Real.pi ^ 4 * traceEnergy (traceRight q) +
          319400064 * Real.pi ^ 2 * traceEnergy (traceRight q) := by
      refine (hfilt_le _).trans ?_
      rw [← DiscreteL2Space.inner_eq_sum, real_inner_self_eq_norm_sq,
        norm_diffYPos_swapVh_x_sq, norm_diffXPos_wTop_y_sq hN]
      exact norm_diffXPos_wCut_y_sq_le hN (traceRight q)
    linarith
  linarith

private lemma norm_diffXPos_interiorSpectralLift_y_sq_le {N : ℕ} [NeZero N] (hN : 4 ≤ N)
    (q : Ph N) (hq_bd : ∀ pt : GridPoint N, isBoundaryPoint pt → q.val pt = 0) :
    ‖diffXPos N (interiorSpectralLift hN q).y.val‖ ^ 2 ≤
      (5 / 4 : ℝ) * ‖q‖ ^ 2 +
        5 * (12 * Real.pi ^ 4 + 319400064 * Real.pi ^ 2) *
          (traceEnergy (traceBot q) + traceEnergy (traceTop q)) +
        (36 * Real.pi ^ 2 + 5 * (96 + 888192 * Real.pi ^ 2)) *
          (traceEnergy (traceLeft q) + traceEnergy (traceRight q)) := by
  let u := interiorSpectralLift hN q
  have hsplit : ‖diffXPos N u.y.val‖ ^ 2 =
      (gridStep N) ^ 2 * ∑ j : Fin (N + 1), diffXPos N u.y.val (0, j) ^ 2 +
      (gridStep N) ^ 2 * ∑ j : Fin (N + 1),
        ∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 1 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
          diffXPos N u.y.val (i, j) ^ 2 +
      (gridStep N) ^ 2 * ∑ j : Fin (N + 1),
        diffXPos N u.y.val (⟨N - 1, by omega⟩, j) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, DiscreteL2Space.inner_eq_sum, Fintype.sum_prod_type_right]
    have hcol : ∀ j : Fin (N + 1),
        ∑ i : Fin (N + 1), diffXPos N u.y.val (i, j) * diffXPos N u.y.val (i, j) =
          diffXPos N u.y.val (0, j) ^ 2 +
          (∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 1 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
            diffXPos N u.y.val (i, j) ^ 2) +
          diffXPos N u.y.val (⟨N - 1, by omega⟩, j) ^ 2 := by
      intro j
      have hsq : ∀ i : Fin (N + 1), diffXPos N u.y.val (i, j) * diffXPos N u.y.val (i, j) =
          diffXPos N u.y.val (i, j) ^ 2 := fun _ ↦ (sq _).symm
      simp_rw [hsq]
      rw [sum_fin_split_edges hN]
      have hlast : diffXPos N u.y.val (Fin.last N, j) ^ 2 = 0 := by
        simp [diffXPos_apply]
      rw [hlast, add_zero]
    simp_rw [hcol, Finset.sum_add_distrib, mul_add]
  have hcol0 : (gridStep N) ^ 2 * ∑ j : Fin (N + 1), diffXPos N u.y.val (0, j) ^ 2 ≤
      36 * Real.pi ^ 2 * traceEnergy (traceLeft q) := by
    have hpt : ∀ j : Fin (N + 1),
        (gridStep N) ^ 2 * diffXPos N u.y.val (0, j) ^ 2 =
          ((wBase (traceLeft q)).1 (j, ⟨1, by omega⟩) -
            (wCutVh hN (traceLeft q)).x.val (j, ⟨1, by omega⟩)) ^ 2 := by
      intro j
      rw [diffXPos_apply, dite_eq_left (by simp; omega),
        u.y.mem (0, j) (Or.inl rfl), sub_zero, div_pow,
        mul_div_cancel₀ _ (sq_pos_of_pos (gridStep_pos N)).ne']
      congr 1
      change u.y.val (⟨1, by omega⟩, j) = _
      simp only [u, interiorSpectralLift, Vh.sub_y, D0h.val_sub, DiscreteL2Space.sub_apply,
        poissonUy_col_one_eq_wBase hN,
        wCutVh_y_eq_zero_of hN _ ⟨1, by omega⟩ j (Or.inl (by dsimp only; omega)),
        wTopVh_y_col_one hN, sub_zero, swapVh_y_apply, wTopVh_x_row_one hN]
    rw [Finset.mul_sum]
    simp_rw [hpt]
    exact sum_row_one_sub_wCut_x_sq_le hN (traceLeft q)
  have hcolRight : (gridStep N) ^ 2 *
      ∑ j : Fin (N + 1), diffXPos N u.y.val (⟨N - 1, by omega⟩, j) ^ 2 ≤
      36 * Real.pi ^ 2 * traceEnergy (traceRight q) := by
    have hpt : ∀ j : Fin (N + 1),
        (gridStep N) ^ 2 * diffXPos N u.y.val (⟨N - 1, by omega⟩, j) ^ 2 =
          ((wBase (traceRight q)).1 (j, ⟨1, by omega⟩) -
            (wCutVh hN (traceRight q)).x.val (j, ⟨1, by omega⟩)) ^ 2 := by
      intro j
      rw [diffXPos_apply, dite_eq_left (by dsimp only; omega)]
      have hlast :
          (⟨(⟨N - 1, by omega⟩ : Fin (N + 1)).1 + 1, by dsimp only; omega⟩ : Fin (N + 1)) =
            Fin.last N :=
        Fin.ext (by dsimp only; simp only [Fin.val_last]; omega)
      rw [hlast, u.y.mem (Fin.last N, j) (Or.inr (Or.inl (by simp))), zero_sub,
        neg_div, neg_sq, div_pow, mul_div_cancel₀ _ (sq_pos_of_pos (gridStep_pos N)).ne']
      congr 1
      simp only [u, interiorSpectralLift, Vh.sub_y, D0h.val_sub, DiscreteL2Space.sub_apply,
        poissonUy_col_right_eq_wBase hN,
        wCutVh_y_eq_zero_of hN _ ⟨N - 1, by omega⟩ j (Or.inr (Or.inl (by dsimp only; omega))),
        wTopVh_y_col_right hN, sub_zero, swapVh_y_apply,
        wCutVh_x_eq_zero_of hN _ j ⟨N - 1, by omega⟩
          (Or.inr (Or.inr (Or.inr (by dsimp only; omega)))),
        wTopVh_x_row_top hN]
    rw [Finset.mul_sum]
    simp_rw [hpt]
    exact sum_row_one_sub_wCut_x_sq_le hN (traceRight q)
  have hint : (gridStep N) ^ 2 * ∑ j : Fin (N + 1),
      ∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 1 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
        diffXPos N u.y.val (i, j) ^ 2 ≤
      5 * ((1 / 4 : ℝ) * ‖q‖ ^ 2 +
        (12 * Real.pi ^ 4 * traceEnergy (traceBot q) +
          319400064 * Real.pi ^ 2 * traceEnergy (traceBot q)) +
        (12 * Real.pi ^ 4 * traceEnergy (traceTop q) +
          319400064 * Real.pi ^ 2 * traceEnergy (traceTop q)) +
        (96 * traceEnergy (traceLeft q) + 888192 * Real.pi ^ 2 * traceEnergy (traceLeft q)) +
        (96 * traceEnergy (traceRight q) +
          888192 * Real.pi ^ 2 * traceEnergy (traceRight q))) := by
    have hu_pt : ∀ pt : GridPoint N, diffXPos N u.y.val pt =
        diffXPos N (poissonPotentialVel q).y.val pt -
          diffXPos N (wCutVh hN (traceBot q)).y.val pt -
          diffXPos N (wTopVh hN (traceTop q)).y.val pt -
          diffXPos N (swapVh N (wCutVh hN (traceLeft q))).y.val pt -
          diffXPos N (swapVh N (wTopVh hN (traceRight q))).y.val pt := by
      intro pt
      simp only [u, interiorSpectralLift, Vh.sub_y, D0h.val_sub, map_sub,
        DiscreteL2Space.sub_apply]
    have hsplit_sum : (gridStep N) ^ 2 * ∑ j : Fin (N + 1),
        ∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 1 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
          diffXPos N u.y.val (i, j) ^ 2 ≤
        5 * (
          ((gridStep N) ^ 2 * ∑ j : Fin (N + 1),
            ∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 1 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
              diffXPos N (poissonPotentialVel q).y.val (i, j) ^ 2) +
          ((gridStep N) ^ 2 * ∑ j : Fin (N + 1),
            ∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 1 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
              diffXPos N (wCutVh hN (traceBot q)).y.val (i, j) ^ 2) +
          ((gridStep N) ^ 2 * ∑ j : Fin (N + 1),
            ∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 1 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
              diffXPos N (wTopVh hN (traceTop q)).y.val (i, j) ^ 2) +
          ((gridStep N) ^ 2 * ∑ j : Fin (N + 1),
            ∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 1 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
              diffXPos N (swapVh N (wCutVh hN (traceLeft q))).y.val (i, j) ^ 2) +
          ((gridStep N) ^ 2 * ∑ j : Fin (N + 1),
            ∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 1 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
              diffXPos N (swapVh N (wTopVh hN (traceRight q))).y.val (i, j) ^ 2)) := by
      have hl : (gridStep N) ^ 2 * ∑ j : Fin (N + 1),
          ∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 1 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
            diffXPos N u.y.val (i, j) ^ 2 ≤
          (gridStep N) ^ 2 * ∑ j : Fin (N + 1),
            ∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 1 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
              5 * (diffXPos N (poissonPotentialVel q).y.val (i, j) ^ 2 +
                diffXPos N (wCutVh hN (traceBot q)).y.val (i, j) ^ 2 +
                diffXPos N (wTopVh hN (traceTop q)).y.val (i, j) ^ 2 +
                diffXPos N (swapVh N (wCutVh hN (traceLeft q))).y.val (i, j) ^ 2 +
                diffXPos N (swapVh N (wTopVh hN (traceRight q))).y.val (i, j) ^ 2) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
          Finset.sum_le_sum fun i _ ↦ ?_) (sq_nonneg _)
        rw [hu_pt]
        exact sq_sub_five_le _ _ _ _ _
      refine hl.trans_eq ?_
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    have hb0 : (gridStep N) ^ 2 * ∑ j : Fin (N + 1),
        ∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 1 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
          diffXPos N (poissonPotentialVel q).y.val (i, j) ^ 2 ≤ (1 / 4 : ℝ) * ‖q‖ ^ 2 := by
      rw [Finset.sum_comm]
      exact interior_diffXPos_poissonPotentialUy_sq_le hN q hq_bd
    have hfilt_le : ∀ f : GridPoint N → ℝ,
        (gridStep N) ^ 2 * ∑ j : Fin (N + 1),
          ∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 1 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
            f (i, j) ^ 2 ≤
        (gridStep N) ^ 2 * ∑ pt : GridPoint N, f pt * f pt := by
      intro f
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
        sq_nonneg _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ sq _)
    have hb1 : (gridStep N) ^ 2 * ∑ j : Fin (N + 1),
        ∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 1 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
          diffXPos N (wCutVh hN (traceBot q)).y.val (i, j) ^ 2 ≤
        12 * Real.pi ^ 4 * traceEnergy (traceBot q) +
          319400064 * Real.pi ^ 2 * traceEnergy (traceBot q) := by
      refine (hfilt_le _).trans ?_
      rw [← DiscreteL2Space.inner_eq_sum, real_inner_self_eq_norm_sq]
      exact norm_diffXPos_wCut_y_sq_le hN (traceBot q)
    have hb2 : (gridStep N) ^ 2 * ∑ j : Fin (N + 1),
        ∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 1 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
          diffXPos N (wTopVh hN (traceTop q)).y.val (i, j) ^ 2 ≤
        12 * Real.pi ^ 4 * traceEnergy (traceTop q) +
          319400064 * Real.pi ^ 2 * traceEnergy (traceTop q) := by
      refine (hfilt_le _).trans ?_
      rw [← DiscreteL2Space.inner_eq_sum, real_inner_self_eq_norm_sq, norm_diffXPos_wTop_y_sq hN]
      exact norm_diffXPos_wCut_y_sq_le hN (traceTop q)
    have hb3 : (gridStep N) ^ 2 * ∑ j : Fin (N + 1),
        ∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 1 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
          diffXPos N (swapVh N (wCutVh hN (traceLeft q))).y.val (i, j) ^ 2 ≤
        96 * traceEnergy (traceLeft q) + 888192 * Real.pi ^ 2 * traceEnergy (traceLeft q) := by
      rw [interior_diffXPos_swapVh_y_sq]
      exact interior_diffYPos_wCut_x_sq_le hN (traceLeft q)
    have hb4 : (gridStep N) ^ 2 * ∑ j : Fin (N + 1),
        ∑ i ∈ Finset.filter (fun i : Fin (N + 1) ↦ 1 ≤ i.1 ∧ i.1 ≤ N - 2) Finset.univ,
          diffXPos N (swapVh N (wTopVh hN (traceRight q))).y.val (i, j) ^ 2 ≤
        96 * traceEnergy (traceRight q) +
          888192 * Real.pi ^ 2 * traceEnergy (traceRight q) := by
      rw [interior_diffXPos_swapVh_y_sq, interior_diffYPos_wTop_x_sq hN]
      exact interior_diffYPos_wCut_x_sq_le hN (traceRight q)
    linarith
  linarith

/-- Mesh-uniform $H^1_0$ stability bound for `interiorSpectralLift`:
$\|\mathrm{interiorSpectralLift}\; q\|_{V_h} \le 1300000 \|q\|_h$ for all $N \ge 4$ and all
$q \in P_h$ vanishing on $\partial\Omega_h$. -/
theorem norm_interiorSpectralLift_le {N : ℕ} [NeZero N] (hN : 4 ≤ N) (q : Ph N)
    (hq_bd : ∀ pt : GridPoint N, isBoundaryPoint pt → q.val pt = 0) :
    ‖interiorSpectralLift hN q‖ ≤ 1300000 * ‖q‖ := by
  have h1 := norm_diffXPos_interiorSpectralLift_x_sq_le hN q hq_bd
  have h2 := norm_diffYPos_interiorSpectralLift_x_sq_le hN q hq_bd
  have h3 := norm_diffXPos_interiorSpectralLift_y_sq_le hN q hq_bd
  have h4 := norm_diffYPos_interiorSpectralLift_y_sq_le hN q hq_bd
  have hnorm_sq : ‖interiorSpectralLift hN q‖ ^ 2 ≤
      (25 / 2 : ℝ) * ‖q‖ ^ 2 +
        (480 + 2964726146 * Real.pi ^ 2 + 60 * Real.pi ^ 4) *
          (traceEnergy (traceBot q) + traceEnergy (traceTop q) +
            traceEnergy (traceLeft q) + traceEnergy (traceRight q)) := by
    rw [Vh.norm_sq_eq, norm_D0h_eq_gradNorm, norm_D0h_eq_gradNorm, gradNorm_sq, gradNorm_sq,
      gradInner_self_eq_norm_sq, gradInner_self_eq_norm_sq]
    linarith
  have htb : traceEnergy (traceBot q) ≤ (Real.pi ^ 2 / 2) * ‖q‖ ^ 2 := by
    rw [traceEnergy_eq]
    exact traceBot_weighted_sum_le hN q hq_bd
  have htt : traceEnergy (traceTop q) ≤ (Real.pi ^ 2 / 2) * ‖q‖ ^ 2 := by
    rw [traceEnergy_eq]
    exact traceTop_weighted_sum_le hN q hq_bd
  have htl : traceEnergy (traceLeft q) ≤ (Real.pi ^ 2 / 2) * ‖q‖ ^ 2 := by
    rw [traceEnergy_eq]
    exact traceLeft_weighted_sum_le hN q hq_bd
  have htr : traceEnergy (traceRight q) ≤ (Real.pi ^ 2 / 2) * ‖q‖ ^ 2 := by
    rw [traceEnergy_eq]
    exact traceRight_weighted_sum_le hN q hq_bd
  have hpi0 : 0 ≤ Real.pi := Real.pi_pos.le
  have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
  have hpi2 : Real.pi ^ 2 ≤ 16 := by nlinarith
  have hpi4_pow : Real.pi ^ 4 ≤ 256 := by nlinarith
  have htrace_sum : traceEnergy (traceBot q) + traceEnergy (traceTop q) +
      traceEnergy (traceLeft q) + traceEnergy (traceRight q) ≤ 32 * ‖q‖ ^ 2 := by
    have hpi_sum : traceEnergy (traceBot q) + traceEnergy (traceTop q) +
        traceEnergy (traceLeft q) + traceEnergy (traceRight q) ≤
        2 * Real.pi ^ 2 * ‖q‖ ^ 2 := by linarith
    have hq2 : 0 ≤ ‖q‖ ^ 2 := sq_nonneg _
    nlinarith
  have htrace_nonneg : 0 ≤ traceEnergy (traceBot q) + traceEnergy (traceTop q) +
      traceEnergy (traceLeft q) + traceEnergy (traceRight q) :=
    add_nonneg (add_nonneg (add_nonneg (traceEnergy_nonneg _) (traceEnergy_nonneg _))
      (traceEnergy_nonneg _)) (traceEnergy_nonneg _)
  have hcoeff : 480 + 2964726146 * Real.pi ^ 2 + 60 * Real.pi ^ 4 ≤ 47435634176 := by linarith
  have hprod : (480 + 2964726146 * Real.pi ^ 2 + 60 * Real.pi ^ 4) *
      (traceEnergy (traceBot q) + traceEnergy (traceTop q) +
        traceEnergy (traceLeft q) + traceEnergy (traceRight q)) ≤
      47435634176 * (32 * ‖q‖ ^ 2) :=
    mul_le_mul hcoeff htrace_sum htrace_nonneg (by norm_num)
  have hsq_final : ‖interiorSpectralLift hN q‖ ^ 2 ≤ (1300000 * ‖q‖) ^ 2 := by
    have hq2 : 0 ≤ ‖q‖ ^ 2 := sq_nonneg _
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_final

end Papers.arxiv_2604_15398

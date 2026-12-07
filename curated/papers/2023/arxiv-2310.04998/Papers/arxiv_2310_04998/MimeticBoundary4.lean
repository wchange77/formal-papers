module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anand Srinivasan, Jose E. Castillo, "High
   Order Mimetic Symplectic Methods For Hamiltonian Systems", arXiv:2310.04998 (v1),
   https://arxiv.org/abs/2310.04998. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04998.MimeticOperators4

/-!
# Fourth-Order Mimetic Boundary Operator, Interior Duality, and $\mathcal{O}(h^2)$ Convergence

This module formalizes the boundary-operator and interior-duality properties of the fourth-order
Castillo–Grone / Corbino–Castillo staggered mimetic operators `corbinoDiv4`, `corbinoGrad4`,
`corbinoQuadQ4`, and `corbinoQuadP4` from Section 2 ("Mimetic Discretization Methods", lines
137–142, Eq. 7) of Srinivasan and Castillo, *High Order Mimetic Symplectic Methods For
Hamiltonian Systems* (`arXiv:2310.04998v1`), under standard Lean axioms:

1. **Interior vanishing of $\hat{\mathbf{B}}_4$ (`mimeticBoundaryOp_corbino4_interior`)**:
   $\hat{\mathbf{B}}_4 = Q_4 \hat{\mathbf{D}}_4 + \mathbf{G}_4^T P_4$ vanishes identically on
   all interior cell rows $6 \le k \le N - 5$.
2. **Interior skew-adjointness (`quadInner_corbinoDiv4_eq_neg_of_interior_support`)**:
   $\langle \hat{\mathbf{D}}_4 \mathbf{v}, \hat{\mathbf{f}} \rangle_{Q_4} =
   -\langle \mathbf{v}, \mathbf{G}_4 \hat{\mathbf{f}} \rangle_{P_4}$ whenever $\hat{\mathbf{f}}$
   vanishes on the left and right 6-cell boundary layers.
3. **Non-exactness and balanced boundary defect**:
   $(\hat{\mathbf{B}}_4)_{0,0} = -2993/2520 \ne -1$ (`mimeticBoundaryOp_corbino4_entry_zero_zero`),
   so $\hat{\mathbf{B}}_4 \ne \mathbf{B}$ (`mimeticBoundaryOp_corbino4_ne_exact`), while
   $\hat{\mathbf{B}}_4 - \mathbf{B}$ has zero row sums and zero column sums
   (`mimeticBoundaryOp_corbino4_sub_exact_row_sum`, `mimeticBoundaryOp_corbino4_sub_exact_col_sum`).
4. **Second-order $\mathcal{O}(h^2)$ boundary pairing convergence
   (`dotProduct_mimeticBoundaryOp_corbino4_sub_exact_le`)**:
   $|\langle \hat{\mathbf{B}}_4 \mathbf{v}, \hat{\mathbf{f}} \rangle -
   \langle \mathbf{B} \mathbf{v}, \hat{\mathbf{f}} \rangle| \le 40000 L_v L_f h^2$
   for Lipschitz grid fields $(\mathbf{v}, \hat{\mathbf{f}})$.

## Main declarations

- `Papers.«arxiv-2310.04998».mimeticBoundaryOp_corbino4_interior`
- `Papers.«arxiv-2310.04998».quadInner_corbinoDiv4_eq_neg_of_interior_support`
- `Papers.«arxiv-2310.04998».mimeticBoundaryOp_corbino4_entry_zero_zero`
- `Papers.«arxiv-2310.04998».mimeticBoundaryOp_corbino4_ne_exact`
- `Papers.«arxiv-2310.04998».mimeticBoundaryOp_corbino4_sub_exact_row_sum`
- `Papers.«arxiv-2310.04998».mimeticBoundaryOp_corbino4_sub_exact_col_sum`
- `Papers.«arxiv-2310.04998».dotProduct_mimeticBoundaryOp_corbino4_sub_exact_le`

## Source correspondence

- `SymplecticMethods_Report.tex`, Section 2 ("Mimetic Discretization Methods", lines 137–142,
  Eq. 7).
-/

public section

namespace Papers.arxiv_2310_04998

open scoped Matrix

/-- Vanishing of the fourth-order mimetic boundary operator
$\hat{\mathbf{B}}_4 = Q_4 \hat{\mathbf{D}}_4 + \mathbf{G}_4^T P_4$ on all interior cell rows
$6 \le k \le N - 5$ (Section 2, lines 137–142). -/
theorem mimeticBoundaryOp_corbino4_interior {N : ℕ} (hN : 8 ≤ N)
    (k : Fin (N + 2)) (hkL : 6 ≤ k.1) (hkR : k.1 ≤ N - 5) (j : Fin (N + 1)) :
    mimeticBoundaryOp (corbinoQuadQ4 N) (corbinoQuadP4 N)
      (corbinoDiv4 N) (corbinoGrad4 N) k j = 0 := by
  have hmul : gridStep N * (N : ℝ) = 1 := gridStep_mul_cancel (by omega)
  have hk_lt : k.1 < N + 2 := k.isLt
  have hj_lt : j.1 < N + 1 := j.isLt
  let i : Fin N := ⟨k.1 - 1, by omega⟩
  have hk_eq : k = i.castSucc.succ := by
    ext; simp only [Fin.val_succ, Fin.val_castSucc, i]; omega
  rw [mimeticBoundaryOp_apply, hk_eq, augmentDiv_castSucc_succ_row, corbinoQuadQ4_apply,
    corbinoDiv4_apply, corbinoGrad4_apply, corbinoQuadP4_apply]
  have hi1 : i.1 = k.1 - 1 := by rfl
  have hk_le : k.1 ≤ N := by omega
  have hj_le : j.1 ≤ N := by omega
  have hi_val : i.castSucc.succ.1 = k.1 := by simp only [Fin.val_succ, Fin.val_castSucc]; omega
  rw [hi_val]
  have hq_cond1 : ¬(k.1 = 0 ∨ k.1 = N + 1) := by omega
  have hq_cond2 : ¬(k.1 - 1 < 4) := by omega
  have hq_cond3 : ¬(N - k.1 < 4) := by omega
  have hd_cond1 : ¬(i.1 = 0) := by omega
  have hd_cond2 : ¬(i.1 = N - 1) := by omega
  by_cases hj0 : j.1 = 0
  · have h0 := corbinoGrad4Row0_eq_zero_of_ge (c := k.1) (by omega)
    have hd0 := staggeredInterior4_eq_zero_of_lt (i := i.1) (j := j.1) (by omega)
    rw [hd0]
    simp only [hq_cond1, hq_cond2, hq_cond3, hd_cond1, hd_cond2, hj0, h0, ↓reduceIte]
    ring
  · by_cases hj1 : j.1 = 1
    · have h1 := corbinoGrad4Row1_eq_zero_of_ge (c := k.1) (by omega)
      have hd0 := staggeredInterior4_eq_zero_of_lt (i := i.1) (j := j.1) (by omega)
      rw [hd0]
      simp only [hq_cond1, hq_cond2, hq_cond3, hd_cond1, hd_cond2, hj1, h1, Nat.one_ne_zero,
        ↓reduceIte]
      ring
    · by_cases hjN1 : j.1 = N - 1
      · have h1 := corbinoGrad4Row1_eq_zero_of_ge (c := N + 1 - k.1) (by omega)
        have hd0 := staggeredInterior4_eq_zero_of_gt (i := i.1) (j := j.1) (by omega)
        have hN1_0 : N - 1 ≠ 0 := by omega
        have hN1_1 : N - 1 ≠ 1 := by omega
        rw [hd0]
        simp only [hq_cond1, hq_cond2, hq_cond3, hd_cond1, hd_cond2, hjN1, h1, hN1_0, hN1_1,
          ↓reduceIte]
        ring
      · by_cases hjN : j.1 = N
        · have h0 := corbinoGrad4Row0_eq_zero_of_ge (c := N + 1 - k.1) (by omega)
          have hd0 := staggeredInterior4_eq_zero_of_gt (i := i.1) (j := j.1) (by omega)
          have hN0 : N ≠ 0 := by omega
          have hN1 : N ≠ 1 := by omega
          have hNN1 : N ≠ N - 1 := by omega
          rw [hd0]
          simp only [hq_cond1, hq_cond2, hq_cond3, hd_cond1, hd_cond2, hjN, h0, hN0, hN1, hNN1,
            ↓reduceIte]
          ring
        · simp only [hq_cond1, hq_cond2, hq_cond3, hd_cond1, hd_cond2, hj0, hj1, hjN1, hjN,
            ↓reduceIte, mul_one]
          have hi1' : i.1 + 1 = k.1 := by simp [i]; omega
          clear hq_cond3 hd_cond2
          by_cases hp1 : j.1 < 4
          · have hd0 : staggeredInterior4 i.1 j.1 = 0 := staggeredInterior4_eq_zero_of_lt (by omega)
            have hg0 : staggeredInterior4 j.1 k.1 = 0 := staggeredInterior4_eq_zero_of_gt (by omega)
            simp only [hp1, ↓reduceIte, hd0, hg0]; ring
          · by_cases hp2 : N - j.1 < 4
            · have hd0 : staggeredInterior4 i.1 j.1 = 0 :=
                staggeredInterior4_eq_zero_of_gt (by omega)
              have hg0 : staggeredInterior4 j.1 k.1 = 0 :=
                staggeredInterior4_eq_zero_of_lt (by omega)
              simp only [hp1, hp2, ↓reduceIte, hd0, hg0]; ring
            · simp only [hp1, hp2, ↓reduceIte, mul_one]
              have hsucc : k.1 = i.1 + 1 := by omega
              rw [hsucc]
              calc gridStep N * ((N : ℝ) * staggeredInterior4 i.1 j.1) +
                    (N : ℝ) * staggeredInterior4 j.1 (i.1 + 1) * gridStep N
                _ = (gridStep N * (N : ℝ)) *
                      (staggeredInterior4 i.1 j.1 + staggeredInterior4 j.1 (i.1 + 1)) := by ring
                _ = 0 := by rw [hmul, one_mul, staggeredInterior4_antisymm]

/-- Skew-adjointness $\langle \hat{\mathbf{D}}_4 \mathbf{v}, \hat{\mathbf{f}} \rangle_{Q_4} =
-\langle \mathbf{v}, \mathbf{G}_4 \hat{\mathbf{f}} \rangle_{P_4}$ for fourth-order
Corbino–Castillo operators on fields $\hat{\mathbf{f}}$ supported away from the 6-cell boundary
layers (Section 2, Eq. 7, line 142). -/
theorem quadInner_corbinoDiv4_eq_neg_of_interior_support {N : ℕ} (hN : 8 ≤ N)
    (v : Fin (N + 1) → ℝ) {fHat : Fin (N + 2) → ℝ}
    (hfL : ∀ k : Fin (N + 2), k.1 < 6 → fHat k = 0)
    (hfR : ∀ k : Fin (N + 2), N - 5 < k.1 → fHat k = 0) :
    quadInner (corbinoQuadQ4 N) (augmentDiv (corbinoDiv4 N) *ᵥ v) fHat =
      -quadInner (corbinoQuadP4 N) v (corbinoGrad4 N *ᵥ fHat) := by
  have hdiv := discrete_gauss_divergence_mimetic
    (corbinoQuadQ4 N) (corbinoQuadP4 N) (corbinoDiv4 N) (corbinoGrad4 N) v fHat
  have hdot : dotProduct (mimeticBoundaryOp (corbinoQuadQ4 N) (corbinoQuadP4 N)
      (corbinoDiv4 N) (corbinoGrad4 N) *ᵥ v) fHat = 0 := by
    rw [dotProduct]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hkL : k.1 < 6
    · rw [hfL k hkL, mul_zero]
    · by_cases hkR : N - 5 < k.1
      · rw [hfR k hkR, mul_zero]
      · have hrow : (mimeticBoundaryOp (corbinoQuadQ4 N) (corbinoQuadP4 N)
            (corbinoDiv4 N) (corbinoGrad4 N) *ᵥ v) k = 0 := by
          rw [Matrix.mulVec, dotProduct]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [mimeticBoundaryOp_corbino4_interior hN k (by omega) (by omega) j, zero_mul]
        rw [hrow, zero_mul]
  linarith

/-- Exact `(0, 0)` corner entry `-2993 / 2520` of the fourth-order mimetic boundary operator
$\hat{\mathbf{B}}_4 = Q_4 \hat{\mathbf{D}}_4 + \mathbf{G}_4^T P_4$ for all $N \ge 8$. -/
theorem mimeticBoundaryOp_corbino4_entry_zero_zero {N : ℕ} (hN : 8 ≤ N) :
    mimeticBoundaryOp (corbinoQuadQ4 N) (corbinoQuadP4 N)
      (corbinoDiv4 N) (corbinoGrad4 N) 0 0 = -2993 / 2520 := by
  have hmul : (N : ℝ) * gridStep N = 1 := mul_gridStep_cancel (by omega)
  rw [mimeticBoundaryOp_apply, augmentDiv_zero_row, mul_zero, zero_add,
    corbinoGrad4_apply, corbinoQuadP4_apply]
  simp only [Fin.val_zero, ↓reduceIte, Nat.zero_lt_succ]
  calc (N : ℝ) * corbinoGrad4Row0 0 * (gridStep N * corbinoWeightP 0)
    _ = ((N : ℝ) * gridStep N) * (corbinoGrad4Row0 0 * corbinoWeightP 0) := by ring
    _ = -2993 / 2520 := by rw [hmul, one_mul, corbinoGrad4Row0_zero_mul_weightP_zero]

/-- Non-exactness of the fourth-order mimetic boundary operator:
$\hat{\mathbf{B}}_4 = Q_4 \hat{\mathbf{D}}_4 + \mathbf{G}_4^T P_4 \ne \mathbf{B}$ for every
$N \ge 8$ (Section 2, lines 137–139). -/
theorem mimeticBoundaryOp_corbino4_ne_exact {N : ℕ} (hN : 8 ≤ N) :
    mimeticBoundaryOp (corbinoQuadQ4 N) (corbinoQuadP4 N)
      (corbinoDiv4 N) (corbinoGrad4 N) ≠ exactBoundaryMatrix N := by
  intro hEq
  have h00 := congr_fun (congr_fun hEq 0) 0
  rw [mimeticBoundaryOp_corbino4_entry_zero_zero hN, exactBoundaryMatrix_apply] at h00
  simp only [and_self, ↓reduceIte] at h00
  norm_num at h00

private lemma sum_corbinoDiv4_row_zero {N : ℕ} (hN : 8 ≤ N) (i : Fin N) :
    (∑ j : Fin (N + 1), corbinoDiv4 N i j) = 0 := by
  have hrow0 : (∑ j : Fin (N + 1), corbinoDiv4Row0 j.1) = 0 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (N + 1) ↦ j.1 < 6)]
    have htail : (∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦ ¬(j.1 < 6)),
        corbinoDiv4Row0 j.1) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ corbinoDiv4Row0_eq_zero_of_ge
        (by simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj; exact hj)
    have hhead : (∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦ j.1 < 6),
        corbinoDiv4Row0 j.1) = ∑ m ∈ Finset.range 6, corbinoDiv4Row0 m := by
      refine Finset.sum_bij (fun j _ ↦ j.1) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_range.mpr hj
      · intro j1 _ j2 _ h; exact Fin.ext h
      · intro m hm; rw [Finset.mem_range] at hm
        exact ⟨⟨m, by omega⟩, by simp [hm], rfl⟩
      · intro _ _; rfl
    rw [hhead, htail, add_zero, sum_range_corbinoDiv4Row0]
  simp_rw [corbinoDiv4_apply]; rw [← Finset.mul_sum]
  suffices h : (∑ j : Fin (N + 1), if i.1 = 0 then corbinoDiv4Row0 j.1
      else if i.1 = N - 1 then -corbinoDiv4Row0 (N - j.1)
      else staggeredInterior4 i.1 j.1) = 0 by rw [h, mul_zero]
  by_cases hi0 : i.1 = 0
  · simp [hi0, hrow0]
  · by_cases hiN : i.1 = N - 1
    · have hN1 : N - 1 ≠ 0 := by omega
      simp only [hiN, hN1, ↓reduceIte, Finset.sum_neg_distrib, neg_eq_zero]
      have hbij : (∑ j : Fin (N + 1), corbinoDiv4Row0 (N - j.1)) =
          ∑ j : Fin (N + 1), corbinoDiv4Row0 j.1 := by
        refine Finset.sum_bij (fun j _ ↦ (⟨N - j.1, by omega⟩ : Fin (N + 1))) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro j1 _ j2 _ h; have hv := congrArg Fin.val h; simp at hv; ext; omega
        · intro j _; exact ⟨⟨N - j.1, by omega⟩, Finset.mem_univ _, by ext; simp; omega⟩
        · intro _ _; rfl
      rw [hbij, hrow0]
    · simp only [hi0, hiN, ↓reduceIte]
      have hi1 : 1 ≤ i.1 := Nat.pos_of_ne_zero hi0
      have hi2 : i.1 + 2 ≤ N := by have := i.isLt; omega
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : Fin (N + 1) ↦ i.1 - 1 ≤ j.1 ∧ j.1 ≤ i.1 + 2)]
      have hout : (∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦
          ¬(i.1 - 1 ≤ j.1 ∧ j.1 ≤ i.1 + 2)), staggeredInterior4 i.1 j.1) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le] at hj
        rcases hj with hlt | hgt
        · exact staggeredInterior4_eq_zero_of_lt (by omega)
        · exact staggeredInterior4_eq_zero_of_gt (by omega)
      have hin : (∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦
          i.1 - 1 ≤ j.1 ∧ j.1 ≤ i.1 + 2), staggeredInterior4 i.1 j.1) =
          ∑ r ∈ Finset.range 4, staggeredInterior4 i.1 (i.1 - 1 + r) := by
        refine Finset.sum_bij (fun j _ ↦ j.1 - (i.1 - 1)) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          rw [Finset.mem_range]; omega
        · intro j1 hj1 j2 hj2 h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2; ext; omega
        · intro r hr; rw [Finset.mem_range] at hr
          exact ⟨⟨i.1 - 1 + r, by omega⟩, by simp; omega, by simp⟩
        · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          congr 1; omega
      rw [hin, hout, add_zero, sum_range_staggeredInterior4 hi1]

private lemma sum_corbinoGrad4_row_zero {N : ℕ} (hN : 8 ≤ N) (j : Fin (N + 1)) :
    (∑ k : Fin (N + 2), corbinoGrad4 N j k) = 0 := by
  have hrow0 : (∑ k : Fin (N + 2), corbinoGrad4Row0 k.1) = 0 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin (N + 2) ↦ k.1 < 6)]
    have htail : (∑ k ∈ Finset.univ.filter (fun k : Fin (N + 2) ↦ ¬(k.1 < 6)),
        corbinoGrad4Row0 k.1) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ corbinoGrad4Row0_eq_zero_of_ge
        (by simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk; exact hk)
    have hhead : (∑ k ∈ Finset.univ.filter (fun k : Fin (N + 2) ↦ k.1 < 6),
        corbinoGrad4Row0 k.1) = ∑ m ∈ Finset.range 6, corbinoGrad4Row0 m := by
      refine Finset.sum_bij (fun k _ ↦ k.1) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact Finset.mem_range.mpr hk
      · intro k1 _ k2 _ h; exact Fin.ext h
      · intro m hm; rw [Finset.mem_range] at hm
        exact ⟨⟨m, by omega⟩, by simp [hm], rfl⟩
      · intro _ _; rfl
    rw [hhead, htail, add_zero, sum_range_corbinoGrad4Row0]
  have hrow1 : (∑ k : Fin (N + 2), corbinoGrad4Row1 k.1) = 0 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin (N + 2) ↦ k.1 < 5)]
    have htail : (∑ k ∈ Finset.univ.filter (fun k : Fin (N + 2) ↦ ¬(k.1 < 5)),
        corbinoGrad4Row1 k.1) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ corbinoGrad4Row1_eq_zero_of_ge
        (by simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk; exact hk)
    have hhead : (∑ k ∈ Finset.univ.filter (fun k : Fin (N + 2) ↦ k.1 < 5),
        corbinoGrad4Row1 k.1) = ∑ m ∈ Finset.range 5, corbinoGrad4Row1 m := by
      refine Finset.sum_bij (fun k _ ↦ k.1) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact Finset.mem_range.mpr hk
      · intro k1 _ k2 _ h; exact Fin.ext h
      · intro m hm; rw [Finset.mem_range] at hm
        exact ⟨⟨m, by omega⟩, by simp [hm], rfl⟩
      · intro _ _; rfl
    rw [hhead, htail, add_zero, sum_range_corbinoGrad4Row1]
  have hrev_bij : ∀ f : ℕ → ℝ, (∑ k : Fin (N + 2), f (N + 1 - k.1)) =
      ∑ k : Fin (N + 2), f k.1 := by
    intro f
    refine Finset.sum_bij (fun k _ ↦ (⟨N + 1 - k.1, by omega⟩ : Fin (N + 2))) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro k1 _ k2 _ h; have hv := congrArg Fin.val h; simp at hv; ext; omega
    · intro k _; exact ⟨⟨N + 1 - k.1, by omega⟩, Finset.mem_univ _, by ext; simp; omega⟩
    · intro _ _; rfl
  simp_rw [corbinoGrad4_apply]; rw [← Finset.mul_sum]
  suffices h : (∑ k : Fin (N + 2), if j.1 = 0 then corbinoGrad4Row0 k.1
      else if j.1 = 1 then corbinoGrad4Row1 k.1
      else if j.1 = N - 1 then -corbinoGrad4Row1 (N + 1 - k.1)
      else if j.1 = N then -corbinoGrad4Row0 (N + 1 - k.1)
      else staggeredInterior4 j.1 k.1) = 0 by rw [h, mul_zero]
  by_cases hj0 : j.1 = 0
  · simp [hj0, hrow0]
  · by_cases hj1 : j.1 = 1
    · simp [hj1, hrow1]
    · by_cases hjN1 : j.1 = N - 1
      · have hN1_0 : N - 1 ≠ 0 := by omega
        have hN1_1 : N - 1 ≠ 1 := by omega
        simp [hjN1, hN1_0, hN1_1, Finset.sum_neg_distrib, hrev_bij, hrow1]
      · by_cases hjN : j.1 = N
        · have hN0 : N ≠ 0 := by omega
          have hN1 : N ≠ 1 := by omega
          have hNN1 : N ≠ N - 1 := by omega
          simp [hjN, hN0, hN1, hNN1, Finset.sum_neg_distrib, hrev_bij, hrow0]
        · simp only [hj0, hj1, hjN1, hjN, ↓reduceIte]
          have hj2 : 2 ≤ j.1 := by omega
          have hjN2 : j.1 + 2 ≤ N + 1 := by have := j.isLt; omega
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun k : Fin (N + 2) ↦ j.1 - 1 ≤ k.1 ∧ k.1 ≤ j.1 + 2)]
          have hout : (∑ k ∈ Finset.univ.filter (fun k : Fin (N + 2) ↦
              ¬(j.1 - 1 ≤ k.1 ∧ k.1 ≤ j.1 + 2)), staggeredInterior4 j.1 k.1) = 0 := by
            refine Finset.sum_eq_zero fun k hk ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le] at hk
            rcases hk with hlt | hgt
            · exact staggeredInterior4_eq_zero_of_lt (by omega)
            · exact staggeredInterior4_eq_zero_of_gt (by omega)
          have hin : (∑ k ∈ Finset.univ.filter (fun k : Fin (N + 2) ↦
              j.1 - 1 ≤ k.1 ∧ k.1 ≤ j.1 + 2), staggeredInterior4 j.1 k.1) =
              ∑ r ∈ Finset.range 4, staggeredInterior4 j.1 (j.1 - 1 + r) := by
            refine Finset.sum_bij (fun k _ ↦ k.1 - (j.1 - 1)) ?_ ?_ ?_ ?_
            · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
              rw [Finset.mem_range]; omega
            · intro k1 hk1 k2 hk2 h
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2; ext; omega
            · intro r hr; rw [Finset.mem_range] at hr
              exact ⟨⟨j.1 - 1 + r, by omega⟩, by simp; omega, by simp⟩
            · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
              congr 1; omega
          rw [hin, hout, add_zero, sum_range_staggeredInterior4 (by omega)]

/-- Zero row sums of the fourth-order boundary defect $\hat{\mathbf{B}}_4 - \mathbf{B}$ for
every row $k \in \{0, \dots, N + 1\}$ and all $N \ge 8$. -/
theorem mimeticBoundaryOp_corbino4_sub_exact_row_sum {N : ℕ} (hN : 8 ≤ N) (k : Fin (N + 2)) :
    (∑ j : Fin (N + 1),
      (mimeticBoundaryOp (corbinoQuadQ4 N) (corbinoQuadP4 N)
        (corbinoDiv4 N) (corbinoGrad4 N) - exactBoundaryMatrix N) k j) = 0 := by
  simp only [Matrix.sub_apply, Finset.sum_sub_distrib, mimeticBoundaryOp_apply,
    Finset.sum_add_distrib]
  have hdiv1 : (∑ j : Fin (N + 1), corbinoQuadQ4 N k * augmentDiv (corbinoDiv4 N) k j) = 0 := by
    rw [← Finset.mul_sum]
    have hrow1 : (∑ j : Fin (N + 1), augmentDiv (corbinoDiv4 N) k j) = 0 := by
      refine fin_add_two_cases
        (P := fun k ↦ (∑ j : Fin (N + 1), augmentDiv (corbinoDiv4 N) k j) = 0)
        (by simp)
        (fun i ↦ by simp_rw [augmentDiv_castSucc_succ_row]; exact sum_corbinoDiv4_row_zero hN i)
        (by simp) k
    rw [hrow1, mul_zero]
  have hgrad_col : (∑ j : Fin (N + 1), corbinoGrad4 N j k * corbinoQuadP4 N j) =
      (if k = Fin.last (N + 1) then (1 : ℝ) else 0) - (if k = 0 then (1 : ℝ) else 0) := by
    have hcomm : (∑ j : Fin (N + 1), corbinoGrad4 N j k * corbinoQuadP4 N j) =
        ∑ j : Fin (N + 1), corbinoQuadP4 N j * corbinoGrad4 N j k :=
      Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hcomm, sum_corbinoGrad4_col hN k]
  have hexact_row : (∑ j : Fin (N + 1), exactBoundaryMatrix N k j) =
      (if k = Fin.last (N + 1) then (1 : ℝ) else 0) - (if k = 0 then (1 : ℝ) else 0) := by
    have hvec : (exactBoundaryMatrix N *ᵥ (1 : Fin (N + 1) → ℝ)) k =
        (if k = Fin.last (N + 1) then (1 : ℝ) else 0) - (if k = 0 then (1 : ℝ) else 0) := by
      refine fin_add_two_cases
        (P := fun k ↦ (exactBoundaryMatrix N *ᵥ (1 : Fin (N + 1) → ℝ)) k =
          (if k = Fin.last (N + 1) then (1 : ℝ) else 0) - (if k = 0 then (1 : ℝ) else 0))
        ?_ ?_ ?_ k
      · have h0last : (0 : Fin (N + 2)) ≠ Fin.last (N + 1) := by
          intro h; have hv := congrArg Fin.val h; simp at hv
        rw [exactBoundaryMatrix_zero_row_mulVec]; simp [h0last]
      · intro i
        have hi0 : i.castSucc.succ ≠ 0 := Fin.succ_ne_zero _
        have hiN : i.castSucc.succ ≠ Fin.last (N + 1) := by
          intro h; have hv := congrArg Fin.val h; simp [Fin.val_castSucc] at hv; omega
        rw [exactBoundaryMatrix_castSucc_succ_mulVec]; simp [hi0, hiN]
      · have hlast0 : (Fin.last (N + 1) : Fin (N + 2)) ≠ 0 := by
          intro h; have hv := congrArg Fin.val h; simp at hv
        rw [exactBoundaryMatrix_last_row_mulVec]; simp [hlast0]
    simpa [Matrix.mulVec, dotProduct] using hvec
  rw [hdiv1, zero_add, hgrad_col, hexact_row, sub_self]

/-- Zero column sums of the fourth-order boundary defect $\hat{\mathbf{B}}_4 - \mathbf{B}$ for
every column $j \in \{0, \dots, N\}$ and all $N \ge 8$. -/
theorem mimeticBoundaryOp_corbino4_sub_exact_col_sum {N : ℕ} (hN : 8 ≤ N) (j : Fin (N + 1)) :
    (∑ k : Fin (N + 2),
      (mimeticBoundaryOp (corbinoQuadQ4 N) (corbinoQuadP4 N)
        (corbinoDiv4 N) (corbinoGrad4 N) - exactBoundaryMatrix N) k j) = 0 := by
  simp only [Matrix.sub_apply, Finset.sum_sub_distrib, mimeticBoundaryOp_apply,
    Finset.sum_add_distrib]
  have hdiv_col : (∑ k : Fin (N + 2), corbinoQuadQ4 N k * augmentDiv (corbinoDiv4 N) k j) =
      (if j = Fin.last N then (1 : ℝ) else 0) - (if j = 0 then (1 : ℝ) else 0) := by
    rw [sum_fin_add_two, augmentDiv_zero_row, augmentDiv_last_row, mul_zero, mul_zero,
      zero_add, add_zero]
    simp_rw [augmentDiv_castSucc_succ_row]
    exact sum_corbinoDiv4_col hN j
  have hgrad1 : (∑ k : Fin (N + 2), corbinoGrad4 N j k * corbinoQuadP4 N j) = 0 := by
    rw [← Finset.sum_mul, sum_corbinoGrad4_row_zero hN j, zero_mul]
  have hexact_col : (∑ k : Fin (N + 2), exactBoundaryMatrix N k j) =
      (if j = Fin.last N then (1 : ℝ) else 0) - (if j = 0 then (1 : ℝ) else 0) := by
    have hmid : (∑ i : Fin N, exactBoundaryMatrix N i.castSucc.succ j) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ exactBoundaryMatrix_castSucc_succ_row N i j
    have h0last : (Fin.last (N + 1) : Fin (N + 2)) ≠ 0 := by
      intro h; have hv := congrArg Fin.val h; simp at hv
    rw [sum_fin_add_two, hmid, add_zero]
    simp only [exactBoundaryMatrix_apply, true_and, h0last, h0last.symm, false_and, ↓reduceIte]
    split_ifs <;> ring
  rw [hdiv_col, hgrad1, add_zero, hexact_col, sub_self]

private lemma mimeticBoundaryOp_corbino4_sub_exact_left_zero {N : ℕ} (hN : 14 ≤ N)
    {k : Fin (N + 2)} (hk : k.1 < 6) {j : Fin (N + 1)} (hj : 7 ≤ j.1) :
    (mimeticBoundaryOp (corbinoQuadQ4 N) (corbinoQuadP4 N)
      (corbinoDiv4 N) (corbinoGrad4 N) - exactBoundaryMatrix N) k j = 0 := by
  simp only [Matrix.sub_apply, mimeticBoundaryOp_apply]
  have hj0 : j ≠ 0 := fun h ↦ by subst h; simp at hj
  have hkL : k ≠ Fin.last (N + 1) := by
    intro h; have hv := congrArg Fin.val h; simp at hv; omega
  have hdiv0 : augmentDiv (corbinoDiv4 N) k j = 0 := by
    rcases k with ⟨_ | k', hk'⟩
    · simp
    · simp at hk
      let i : Fin N := ⟨k', by omega⟩
      have hk_eq : (⟨k' + 1, hk'⟩ : Fin (N + 2)) = i.castSucc.succ := by ext; simp [i]
      rw [hk_eq, augmentDiv_castSucc_succ_row, corbinoDiv4_apply]
      by_cases hi0 : i.1 = 0
      · simp [hi0, corbinoDiv4Row0_eq_zero_of_ge (by omega : 6 ≤ j.1)]
      · have hiN : i.1 ≠ N - 1 := by simp [i]; omega
        have hst : staggeredInterior4 i.1 j.1 = 0 :=
          staggeredInterior4_eq_zero_of_gt (by simp [i]; omega)
        simp [hi0, hiN, hst]
  have hgrad0 : corbinoGrad4 N j k = 0 := by
    rw [corbinoGrad4_apply]
    have hj0' : j.1 ≠ 0 := by omega
    have hj1' : j.1 ≠ 1 := by omega
    by_cases hjN1 : j.1 = N - 1
    · have hN1_0 : N - 1 ≠ 0 := by omega
      have hN1_1 : N - 1 ≠ 1 := by omega
      simp [hjN1, hN1_0, hN1_1, corbinoGrad4Row1_eq_zero_of_ge (by omega : 5 ≤ N + 1 - k.1)]
    · by_cases hjN : j.1 = N
      · have hN0 : N ≠ 0 := by omega
        have hN1 : N ≠ 1 := by omega
        have hNN1 : N ≠ N - 1 := by omega
        simp [hjN, hN0, hN1, hNN1, corbinoGrad4Row0_eq_zero_of_ge (by omega : 6 ≤ N + 1 - k.1)]
      · have hst : staggeredInterior4 j.1 k.1 = 0 := staggeredInterior4_eq_zero_of_lt (by omega)
        simp [hj0', hj1', hjN1, hjN, hst]
  rw [hdiv0, hgrad0, exactBoundaryMatrix_apply]
  simp [hj0, hkL]

private lemma mimeticBoundaryOp_corbino4_sub_exact_right_zero {N : ℕ} (hN : 14 ≤ N)
    {k : Fin (N + 2)} (hk : N - 5 < k.1) {j : Fin (N + 1)} (hj : j.1 < N - 6) :
    (mimeticBoundaryOp (corbinoQuadQ4 N) (corbinoQuadP4 N)
      (corbinoDiv4 N) (corbinoGrad4 N) - exactBoundaryMatrix N) k j = 0 := by
  simp only [Matrix.sub_apply, mimeticBoundaryOp_apply]
  have hk0 : k ≠ 0 := fun h ↦ by subst h; simp at hk
  have hjL : j ≠ Fin.last N := by
    intro h; have hv := congrArg Fin.val h; simp at hv; omega
  have hdiv0 : augmentDiv (corbinoDiv4 N) k j = 0 := by
    by_cases hkL : k = Fin.last (N + 1)
    · subst hkL; simp
    · let i : Fin N := ⟨k.1 - 1, by
        have := k.isLt; have := Fin.val_ne_of_ne hkL; simp at this; omega⟩
      have hk_eq : k = i.castSucc.succ := by
        ext; simp only [Fin.val_succ, Fin.val_castSucc, i]; omega
      rw [hk_eq, augmentDiv_castSucc_succ_row, corbinoDiv4_apply]
      have hi0 : i.1 ≠ 0 := by simp [i]; omega
      by_cases hiN : i.1 = N - 1
      · have hN1 : N - 1 ≠ 0 := by omega
        simp [hiN, hN1, corbinoDiv4Row0_eq_zero_of_ge (by omega : 6 ≤ N - j.1)]
      · have hst : staggeredInterior4 i.1 j.1 = 0 :=
          staggeredInterior4_eq_zero_of_lt (by simp [i]; omega)
        simp [hi0, hiN, hst]
  have hgrad0 : corbinoGrad4 N j k = 0 := by
    rw [corbinoGrad4_apply]
    by_cases hj0' : j.1 = 0
    · simp [hj0', corbinoGrad4Row0_eq_zero_of_ge (by omega : 6 ≤ k.1)]
    · by_cases hj1' : j.1 = 1
      · simp [hj1', corbinoGrad4Row1_eq_zero_of_ge (by omega : 5 ≤ k.1)]
      · have hjN1 : j.1 ≠ N - 1 := by omega
        have hjN : j.1 ≠ N := by omega
        have hst : staggeredInterior4 j.1 k.1 = 0 := staggeredInterior4_eq_zero_of_gt (by omega)
        simp [hj0', hj1', hjN1, hjN, hst]
  rw [hdiv0, hgrad0, exactBoundaryMatrix_apply]
  simp [hk0, hjL]

private lemma abs_mimeticBoundaryOp_corbino4_sub_exact_le {N : ℕ} (hN : 8 ≤ N)
    (k : Fin (N + 2)) (j : Fin (N + 1)) :
    |(mimeticBoundaryOp (corbinoQuadQ4 N) (corbinoQuadP4 N)
      (corbinoDiv4 N) (corbinoGrad4 N) - exactBoundaryMatrix N) k j| ≤ 13 := by
  have hh0 : 0 ≤ gridStep N := gridStep_nonneg N
  have hmul : gridStep N * (N : ℝ) = 1 := gridStep_mul_cancel (by omega)
  have hq_le : |corbinoQuadQ4 N k| ≤ (4 / 3) * gridStep N := by
    rw [corbinoQuadQ4_apply, abs_mul, abs_of_nonneg hh0, mul_comm (4 / 3)]
    refine mul_le_mul_of_nonneg_left ?_ hh0
    split_ifs <;> first | exact corbinoWeightQ_le _ | norm_num
  have hp_le : |corbinoQuadP4 N j| ≤ 2 * gridStep N := by
    rw [corbinoQuadP4_apply, abs_mul, abs_of_nonneg hh0, mul_comm 2]
    refine mul_le_mul_of_nonneg_left ?_ hh0
    split_ifs <;> first | exact corbinoWeightP_le _ | norm_num
  have hd_le : |augmentDiv (corbinoDiv4 N) k j| ≤ (N : ℝ) * (9 / 8) := by
    by_cases hk0 : k = 0
    · subst hk0; simp
    · by_cases hkL : k = Fin.last (N + 1)
      · subst hkL; simp
      · have hk0' : k.1 ≠ 0 := Fin.val_ne_of_ne hk0
        have hkL' : k.1 ≠ N + 1 := by have := Fin.val_ne_of_ne hkL; simpa using this
        let i : Fin N := ⟨k.1 - 1, by have := k.isLt; omega⟩
        have hk_eq : k = i.castSucc.succ := by
          ext; simp only [Fin.val_succ, Fin.val_castSucc, i]; omega
        rw [hk_eq, augmentDiv_castSucc_succ_row, corbinoDiv4_apply, abs_mul,
          abs_of_nonneg (Nat.cast_nonneg N)]
        have h1 : |(if i.1 = 0 then corbinoDiv4Row0 j.1
            else if i.1 = N - 1 then -corbinoDiv4Row0 (N - j.1)
            else staggeredInterior4 i.1 j.1)| ≤ 9 / 8 := by
          split_ifs
          · exact abs_corbinoDiv4Row0_le _
          · rw [abs_neg]; exact abs_corbinoDiv4Row0_le _
          · exact abs_staggeredInterior4_le _ _
        nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hg_le : |corbinoGrad4 N j k| ≤ (N : ℝ) * 5 := by
    rw [corbinoGrad4_apply, abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]
    have h1 : |(if j.1 = 0 then corbinoGrad4Row0 k.1
        else if j.1 = 1 then corbinoGrad4Row1 k.1
        else if j.1 = N - 1 then -corbinoGrad4Row1 (N + 1 - k.1)
        else if j.1 = N then -corbinoGrad4Row0 (N + 1 - k.1)
        else staggeredInterior4 j.1 k.1)| ≤ 5 := by
      split_ifs
      · exact abs_corbinoGrad4Row0_le _
      · exact abs_corbinoGrad4Row1_le _
      · rw [abs_neg]; exact abs_corbinoGrad4Row1_le _
      · rw [abs_neg]; exact abs_corbinoGrad4Row0_le _
      · linarith [abs_staggeredInterior4_le j.1 k.1]
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hb_le : |exactBoundaryMatrix N k j| ≤ 1 := by
    rw [exactBoundaryMatrix_apply]; split_ifs <;> norm_num
  simp only [Matrix.sub_apply, mimeticBoundaryOp_apply, sub_eq_add_neg]
  have h1 : |corbinoQuadQ4 N k * augmentDiv (corbinoDiv4 N) k j| ≤ 2 := by
    rw [abs_mul]
    calc |corbinoQuadQ4 N k| * |augmentDiv (corbinoDiv4 N) k j|
      _ ≤ ((4 / 3) * gridStep N) * ((N : ℝ) * (9 / 8)) :=
        mul_le_mul hq_le hd_le (abs_nonneg _) (by positivity)
      _ = 3 / 2 * (gridStep N * (N : ℝ)) := by ring
      _ ≤ 2 := by rw [hmul]; norm_num
  have h2 : |corbinoGrad4 N j k * corbinoQuadP4 N j| ≤ 10 := by
    rw [abs_mul]
    calc |corbinoGrad4 N j k| * |corbinoQuadP4 N j|
      _ ≤ ((N : ℝ) * 5) * (2 * gridStep N) := mul_le_mul hg_le hp_le (abs_nonneg _) (by positivity)
      _ = 10 := by linear_combination 10 * hmul
  have htri1 := abs_add_le
    (corbinoQuadQ4 N k * augmentDiv (corbinoDiv4 N) k j + corbinoGrad4 N j k * corbinoQuadP4 N j)
    (-exactBoundaryMatrix N k j)
  have htri2 := abs_add_le
    (corbinoQuadQ4 N k * augmentDiv (corbinoDiv4 N) k j) (corbinoGrad4 N j k * corbinoQuadP4 N j)
  rw [abs_neg] at htri1
  linarith

/-- Second-order $\mathcal{O}(h^2)$ convergence of the fourth-order mimetic boundary pairing
$\langle \hat{\mathbf{B}}_4 v, \hat{f} \rangle$ to the exact boundary flux
$\langle \mathbf{B} v, \hat{f} \rangle = v_N \hat{f}_{N+1} - v_0 \hat{f}_0$ for Lipschitz
grid fields $(v, \hat{f})$ as $h = 1 / N \to 0$ (Section 2, lines 139–141). -/
theorem dotProduct_mimeticBoundaryOp_corbino4_sub_exact_le {N : ℕ} (hN : 14 ≤ N)
    {v : Fin (N + 1) → ℝ} {fHat : Fin (N + 2) → ℝ} {Lv Lf : ℝ}
    (hLv0 : 0 ≤ Lv) (hLf0 : 0 ≤ Lf)
    (hvL : ∀ j : Fin (N + 1), j.1 < 7 → |v j - v 0| ≤ Lv * |gridNode N j - gridNode N 0|)
    (hvR : ∀ j : Fin (N + 1), N - 6 ≤ j.1 →
      |v j - v (Fin.last N)| ≤ Lv * |gridNode N j - gridNode N (Fin.last N)|)
    (hfL : ∀ k : Fin (N + 2), k.1 < 6 →
      |fHat k - fHat 0| ≤ Lf * |extCellNode N k - extCellNode N 0|)
    (hfR : ∀ k : Fin (N + 2), N - 5 < k.1 →
      |fHat k - fHat (Fin.last (N + 1))| ≤
        Lf * |extCellNode N k - extCellNode N (Fin.last (N + 1))|) :
    |dotProduct ((mimeticBoundaryOp (corbinoQuadQ4 N) (corbinoQuadP4 N)
        (corbinoDiv4 N) (corbinoGrad4 N) - exactBoundaryMatrix N) *ᵥ v) fHat| ≤
      40000 * Lv * Lf * (gridStep N) ^ 2 := by
  have hh0 : 0 ≤ gridStep N := gridStep_nonneg N
  have hmulN : (N : ℝ) * gridStep N = 1 := mul_gridStep_cancel (by omega)
  let Δ : Matrix (Fin (N + 2)) (Fin (N + 1)) ℝ :=
    mimeticBoundaryOp (corbinoQuadQ4 N) (corbinoQuadP4 N)
      (corbinoDiv4 N) (corbinoGrad4 N) - exactBoundaryMatrix N
  have hΔ_int : ∀ (k : Fin (N + 2)) (j : Fin (N + 1)),
      6 ≤ k.1 → k.1 ≤ N - 5 → Δ k j = 0 := by
    intro k j hk1 hk2
    have hk0 : k ≠ 0 := fun h ↦ by subst h; simp at hk1
    have hkL : k ≠ Fin.last (N + 1) := by
      intro h; have hv := congrArg Fin.val h; simp at hv; omega
    dsimp only [Δ]
    rw [Matrix.sub_apply, mimeticBoundaryOp_corbino4_interior (by omega) k hk1 hk2 j,
      exactBoundaryMatrix_apply]
    simp [hk0, hkL]
  have hΔ_left0 : ∀ {k : Fin (N + 2)} {j : Fin (N + 1)}, k.1 < 6 → 7 ≤ j.1 → Δ k j = 0 :=
    fun hk hj ↦ mimeticBoundaryOp_corbino4_sub_exact_left_zero hN hk hj
  have hΔ_right0 : ∀ {k : Fin (N + 2)} {j : Fin (N + 1)},
      N - 5 < k.1 → j.1 < N - 6 → Δ k j = 0 :=
    fun hk hj ↦ mimeticBoundaryOp_corbino4_sub_exact_right_zero hN hk hj
  have hrow_zero : ∀ k : Fin (N + 2), (∑ j : Fin (N + 1), Δ k j) = 0 :=
    mimeticBoundaryOp_corbino4_sub_exact_row_sum (by omega)
  have hcol_zero : ∀ j : Fin (N + 1), (∑ k : Fin (N + 2), Δ k j) = 0 :=
    mimeticBoundaryOp_corbino4_sub_exact_col_sum (by omega)
  have hblock : ∀ (SK : Finset (Fin (N + 2))) (SJ : Finset (Fin (N + 1)))
      (vRef fRef : ℝ),
      SK.card ≤ 6 → SJ.card ≤ 7 →
      (∀ k ∈ SK, ∀ j : Fin (N + 1), j ∉ SJ → Δ k j = 0) →
      (∀ j ∈ SJ, (∑ k ∈ SK, Δ k j) = 0) →
      (∀ j ∈ SJ, |v j - vRef| ≤ Lv * (6 * gridStep N)) →
      (∀ k ∈ SK, |fHat k - fRef| ≤ Lf * (6 * gridStep N)) →
      |∑ k ∈ SK, (Δ *ᵥ v) k * fHat k| ≤ 20000 * Lv * Lf * (gridStep N) ^ 2 := by
    intro SK SJ vRef fRef hSK hSJ hsupp hcol hv_bd hf_bd
    have hsum_eq : (∑ k ∈ SK, (Δ *ᵥ v) k * fHat k) =
        ∑ k ∈ SK, ∑ j ∈ SJ, Δ k j * (v j - vRef) * (fHat k - fRef) := by
      have h1 : ∀ k ∈ SK, (Δ *ᵥ v) k * fHat k =
          ∑ j ∈ SJ, Δ k j * (v j - vRef) * fHat k := by
        intro k hk
        have h0 : (∑ j : Fin (N + 1), Δ k j * vRef) = 0 := by
          rw [← Finset.sum_mul, hrow_zero k, zero_mul]
        rw [Matrix.mulVec, dotProduct]
        have hr : (∑ j : Fin (N + 1), Δ k j * v j) =
            ∑ j : Fin (N + 1), Δ k j * (v j - vRef) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, h0, sub_zero]
        rw [hr, Finset.sum_mul]
        symm
        refine Finset.sum_subset (Finset.subset_univ SJ) fun j _ hj_not ↦ ?_
        rw [hsupp k hk j hj_not, zero_mul, zero_mul]
      have hswap : (∑ k ∈ SK, ∑ j ∈ SJ, Δ k j * (v j - vRef) * fHat k) =
          ∑ j ∈ SJ, ∑ k ∈ SK, Δ k j * (v j - vRef) * fHat k :=
        Finset.sum_comm (f := fun k j ↦ Δ k j * (v j - vRef) * fHat k)
      have hswapR : (∑ k ∈ SK, ∑ j ∈ SJ, Δ k j * (v j - vRef) * (fHat k - fRef)) =
          ∑ j ∈ SJ, ∑ k ∈ SK, Δ k j * (v j - vRef) * (fHat k - fRef) :=
        Finset.sum_comm (f := fun k j ↦ Δ k j * (v j - vRef) * (fHat k - fRef))
      rw [Finset.sum_congr (M := ℝ) (rfl : SK = SK) h1, hswap, hswapR]
      refine Finset.sum_congr (M := ℝ) (rfl : SJ = SJ) fun j hj ↦ ?_
      have h0 : (∑ k ∈ SK, Δ k j * (v j - vRef) * fRef) = 0 := by
        have hfac : ∀ k : Fin (N + 2),
            Δ k j * (v j - vRef) * fRef = Δ k j * ((v j - vRef) * fRef) := fun _ ↦ by ring
        simp_rw [hfac, ← Finset.sum_mul, hcol j hj, zero_mul]
      have hsub : ∀ k : Fin (N + 2),
          Δ k j * (v j - vRef) * (fHat k - fRef) =
            Δ k j * (v j - vRef) * fHat k - Δ k j * (v j - vRef) * fRef := fun _ ↦ by ring
      simp_rw [hsub, Finset.sum_sub_distrib, h0, sub_zero]
    rw [hsum_eq]
    set C : ℝ := 468 * Lv * Lf * (gridStep N) ^ 2
    have hC0 : 0 ≤ C := by positivity
    have hterm : ∀ k ∈ SK, ∀ j ∈ SJ, |Δ k j * (v j - vRef) * (fHat k - fRef)| ≤ C := by
      intro k hk j hj
      rw [abs_mul, abs_mul]
      calc |Δ k j| * |v j - vRef| * |fHat k - fRef|
        _ ≤ 13 * (Lv * (6 * gridStep N)) * (Lf * (6 * gridStep N)) :=
          mul_le_mul (mul_le_mul (abs_mimeticBoundaryOp_corbino4_sub_exact_le (by omega) k j)
            (hv_bd j hj) (abs_nonneg _) (by norm_num)) (hf_bd k hk) (abs_nonneg _) (by positivity)
        _ = C := by dsimp [C]; ring
    have hc1 : (SK.card : ℝ) ≤ 6 := by exact_mod_cast hSK
    have hc2 : (SJ.card : ℝ) ≤ 7 := by exact_mod_cast hSJ
    have h1 : (SJ.card : ℝ) * C ≤ 7 * C := mul_le_mul_of_nonneg_right hc2 hC0
    have h2 : (SK.card : ℝ) * ((SJ.card : ℝ) * C) ≤ 6 * (7 * C) :=
      mul_le_mul hc1 h1 (by positivity) (by norm_num)
    calc |∑ k ∈ SK, ∑ j ∈ SJ, Δ k j * (v j - vRef) * (fHat k - fRef)|
      _ ≤ ∑ k ∈ SK, |∑ j ∈ SJ, Δ k j * (v j - vRef) * (fHat k - fRef)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ SK, ∑ j ∈ SJ, |Δ k j * (v j - vRef) * (fHat k - fRef)| :=
        Finset.sum_le_sum fun k _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ SK, ∑ _j ∈ SJ, C :=
        Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun j hj ↦ hterm k hk j hj
      _ = (SK.card : ℝ) * ((SJ.card : ℝ) * C) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 6 * (7 * C) := h2
      _ ≤ 20000 * Lv * Lf * (gridStep N) ^ 2 := by dsimp [C]; linarith
  let SKL := Finset.univ.filter (fun k : Fin (N + 2) ↦ k.1 < 6)
  let SJL := Finset.univ.filter (fun j : Fin (N + 1) ↦ j.1 < 7)
  let SKR := Finset.univ.filter (fun k : Fin (N + 2) ↦ N - 5 < k.1)
  let SJR := Finset.univ.filter (fun j : Fin (N + 1) ↦ N - 6 ≤ j.1)
  have hleft_col : ∀ j ∈ SJL, (∑ k ∈ SKL, Δ k j) = 0 := by
    intro j hj
    simp only [SJL, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hrest : (∑ k ∈ Finset.univ.filter (fun k : Fin (N + 2) ↦ ¬(k.1 < 6)), Δ k j) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
      by_cases hkR : k.1 ≤ N - 5
      · exact hΔ_int k j hk hkR
      · exact hΔ_right0 (by omega) (by omega)
    have hsum := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun k : Fin (N + 2) ↦ k.1 < 6) (fun k ↦ Δ k j)
    rw [hcol_zero j, hrest, add_zero] at hsum
    exact hsum
  have hright_col : ∀ j ∈ SJR, (∑ k ∈ SKR, Δ k j) = 0 := by
    intro j hj
    simp only [SJR, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hrest : (∑ k ∈ Finset.univ.filter (fun k : Fin (N + 2) ↦ ¬(N - 5 < k.1)), Δ k j) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
      by_cases hkL : k.1 < 6
      · exact hΔ_left0 hkL (by omega)
      · exact hΔ_int k j (by omega) hk
    have hsum := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun k : Fin (N + 2) ↦ N - 5 < k.1) (fun k ↦ Δ k j)
    rw [hcol_zero j, hrest, add_zero] at hsum
    exact hsum
  have hsplit_dot : dotProduct (Δ *ᵥ v) fHat =
      (∑ k ∈ SKL, (Δ *ᵥ v) k * fHat k) + (∑ k ∈ SKR, (Δ *ᵥ v) k * fHat k) := by
    rw [dotProduct, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun k : Fin (N + 2) ↦ k.1 < 6)]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun k : Fin (N + 2) ↦ N - 5 < k.1)]
    have hmid : (∑ k ∈ (Finset.univ.filter (fun k : Fin (N + 2) ↦ ¬(k.1 < 6))).filter
        (fun k : Fin (N + 2) ↦ ¬(N - 5 < k.1)), (Δ *ᵥ v) k * fHat k) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
      have hrow : (Δ *ᵥ v) k = 0 := by
        rw [Matrix.mulVec, dotProduct]
        exact Finset.sum_eq_zero fun j _ ↦ by rw [hΔ_int k j hk.1 hk.2, zero_mul]
      rw [hrow, zero_mul]
    rw [hmid, add_zero, Finset.filter_filter]
    congr 1; ext k; simp only [SKR, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hSKL_card : SKL.card ≤ 6 := by
    calc SKL.card ≤ ((Finset.range 6).image (fun m : ℕ ↦
          (⟨m % (N + 2), Nat.mod_lt _ (by omega)⟩ : Fin (N + 2)))).card :=
        Finset.card_le_card fun k hk ↦ by
          simp only [SKL, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_range] at hk ⊢
          exact ⟨k.1, hk, Fin.ext (Nat.mod_eq_of_lt k.isLt)⟩
      _ ≤ (Finset.range 6).card := Finset.card_image_le
      _ = 6 := Finset.card_range 6
  have hSJL_card : SJL.card ≤ 7 := by
    calc SJL.card ≤ ((Finset.range 7).image (fun m : ℕ ↦
          (⟨m % (N + 1), Nat.mod_lt _ (by omega)⟩ : Fin (N + 1)))).card :=
        Finset.card_le_card fun j hj ↦ by
          simp only [SJL, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_range] at hj ⊢
          exact ⟨j.1, hj, Fin.ext (Nat.mod_eq_of_lt j.isLt)⟩
      _ ≤ (Finset.range 7).card := Finset.card_image_le
      _ = 7 := Finset.card_range 7
  have hSKR_card : SKR.card ≤ 6 := by
    calc SKR.card ≤ ((Finset.Ico (N - 4) (N + 2)).image (fun m : ℕ ↦
          (⟨m % (N + 2), Nat.mod_lt _ (by omega)⟩ : Fin (N + 2)))).card :=
        Finset.card_le_card fun k hk ↦ by
          simp only [SKR, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_Ico] at hk ⊢
          exact ⟨k.1, ⟨by omega, k.isLt⟩, Fin.ext (Nat.mod_eq_of_lt k.isLt)⟩
      _ ≤ (Finset.Ico (N - 4) (N + 2)).card := Finset.card_image_le
      _ = 6 := by simp; omega
  have hSJR_card : SJR.card ≤ 7 := by
    calc SJR.card ≤ ((Finset.Ico (N - 6) (N + 1)).image (fun m : ℕ ↦
          (⟨m % (N + 1), Nat.mod_lt _ (by omega)⟩ : Fin (N + 1)))).card :=
        Finset.card_le_card fun j hj ↦ by
          simp only [SJR, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_Ico] at hj ⊢
          exact ⟨j.1, ⟨hj, j.isLt⟩, Fin.ext (Nat.mod_eq_of_lt j.isLt)⟩
      _ ≤ (Finset.Ico (N - 6) (N + 1)).card := Finset.card_image_le
      _ = 7 := by simp; omega
  have hL := hblock SKL SJL (v 0) (fHat 0) hSKL_card hSJL_card
    (fun k hk j hj ↦ by
      simp only [SKL, SJL, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk hj
      exact hΔ_left0 hk hj)
    hleft_col
    (fun j hj ↦ by
      simp only [SJL, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hdg : |gridNode N j - gridNode N 0| ≤ 6 * gridStep N := by
        rw [gridNode_def, gridNode_def, Fin.val_zero, Nat.cast_zero, zero_mul, sub_zero,
          abs_mul, abs_of_nonneg (Nat.cast_nonneg j.1), abs_of_nonneg hh0]
        have hj6 : (j.1 : ℝ) ≤ 6 := by exact_mod_cast (by omega : j.1 ≤ 6)
        nlinarith
      exact le_trans (hvL j hj) (mul_le_mul_of_nonneg_left hdg hLv0))
    (fun k hk ↦ by
      simp only [SKL, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have hdk : |extCellNode N k - extCellNode N 0| ≤ 6 * gridStep N := by
        rw [extCellNode_zero, sub_zero, extCellNode_def]
        by_cases hk0 : k.1 = 0
        · simp [hk0]
        · have hkL : k.1 ≠ N + 1 := by omega
          simp only [hk0, hkL, ↓reduceIte, abs_mul, abs_of_nonneg hh0]
          have hk5 : ((k.1 - 1 : ℕ) : ℝ) + 1 / 2 ≤ 6 := by
            have : ((k.1 - 1 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast (by omega : k.1 - 1 ≤ 4)
            linarith
          rw [abs_of_nonneg (by positivity)]; nlinarith
      exact le_trans (hfL k hk) (mul_le_mul_of_nonneg_left hdk hLf0))
  have hR := hblock SKR SJR (v (Fin.last N)) (fHat (Fin.last (N + 1))) hSKR_card hSJR_card
    (fun k hk j hj ↦ by
      simp only [SKR, SJR, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hk hj
      exact hΔ_right0 hk hj)
    hright_col
    (fun j hj ↦ by
      simp only [SJR, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hdg : |gridNode N j - gridNode N (Fin.last N)| ≤ 6 * gridStep N := by
        rw [gridNode_last (by omega), gridNode_def]
        have hsub : ((N - j.1 : ℕ) : ℝ) = (N : ℝ) - (j.1 : ℝ) :=
          Nat.cast_sub (Nat.le_of_lt_succ j.isLt)
        have hdiff : (j.1 : ℝ) * gridStep N - 1 = -(((N - j.1 : ℕ) : ℝ) * gridStep N) := by
          rw [hsub]; linear_combination hmulN
        rw [hdiff, abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg hh0]
        have hj6 : ((N - j.1 : ℕ) : ℝ) ≤ 6 := by exact_mod_cast (by omega : N - j.1 ≤ 6)
        nlinarith
      exact le_trans (hvR j hj) (mul_le_mul_of_nonneg_left hdg hLv0))
    (fun k hk ↦ by
      simp only [SKR, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have hdk : |extCellNode N k - extCellNode N (Fin.last (N + 1))| ≤ 6 * gridStep N := by
        rw [extCellNode_last, extCellNode_def]
        by_cases hkL : k.1 = N + 1
        · simp [hkL]
        · have hk0 : k.1 ≠ 0 := by omega
          simp only [hk0, hkL, ↓reduceIte]
          have hsub1 : ((k.1 - 1 : ℕ) : ℝ) = (k.1 : ℝ) - 1 := by
            rw [Nat.cast_sub (Nat.pos_of_ne_zero hk0), Nat.cast_one]
          have hsub2 : ((N + 1 - k.1 : ℕ) : ℝ) = (N : ℝ) + 1 - (k.1 : ℝ) := by
            rw [Nat.cast_sub (Nat.le_of_lt_succ k.isLt), Nat.cast_add, Nat.cast_one]
          have hdiff : (((k.1 - 1 : ℕ) : ℝ) + 1 / 2) * gridStep N - 1 =
              -((((N + 1 - k.1 : ℕ) : ℝ) - 1 / 2) * gridStep N) := by
            rw [hsub1, hsub2]; linear_combination hmulN
          rw [hdiff, abs_neg, abs_mul, abs_of_nonneg hh0]
          have hk0' : (0 : ℝ) ≤ ((N + 1 - k.1 : ℕ) : ℝ) - 1 / 2 := by
            have : (1 : ℝ) ≤ ((N + 1 - k.1 : ℕ) : ℝ) := by
              exact_mod_cast (by omega : 1 ≤ N + 1 - k.1)
            linarith
          have hk6' : ((N + 1 - k.1 : ℕ) : ℝ) - 1 / 2 ≤ 6 := by
            have : ((N + 1 - k.1 : ℕ) : ℝ) ≤ 5 := by
              exact_mod_cast (by omega : N + 1 - k.1 ≤ 5)
            linarith
          rw [abs_of_nonneg hk0']; nlinarith
      exact le_trans (hfR k hk) (mul_le_mul_of_nonneg_left hdk hLf0))
  rw [hsplit_dot]
  have htri := abs_add_le (∑ k ∈ SKL, (Δ *ᵥ v) k * fHat k) (∑ k ∈ SKR, (Δ *ᵥ v) k * fHat k)
  linarith

end Papers.arxiv_2310_04998

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Łoś, Tomasz Służalec, Paweł Maczuga,
   Askold Vilkha, Carlos Uriarte, Maciej Paszyński, "Collocation-based Robust Variational
   Physics-Informed Neural Networks (CRVPINN)", arXiv:2401.02300 (v1),
   https://arxiv.org/abs/2401.02300. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_02300.Grid

import Mathlib.Tactic

/-!
# Discrete Calculus, Norm Equivalence, and Discrete Laplacian

This module formalizes the finite-difference calculus and discrete Laplacian properties in
Section 2 of *Collocation-based Robust Variational Physics-Informed Neural Networks (CRVPINN)*
(`arXiv:2401.02300v1`, `main.tex` lines 265–398):

- summation by parts with explicit boundary terms for `nablaXPos`/`nablaXNeg` and
  `nablaYPos`/`nablaYNeg`, yielding Lemma 1 (`lem:integration-by-parts`) on `D0h` and the
  Kronecker-delta derivative formula used in its proof;
- the skew-symmetry defect identity `2 (∇_{x+} u, u)_h = -h (∇_{x+} u, ∇_{x+} u)_h` (and in
  `y`) on `D0h` for Section 3.3 coercivity analysis;
- pointwise product `mulDh`, forward shift operators `shiftXPos` and `shiftYPos`, the discrete
  product rule (Lemma 2), and `L^2_h`-isometry of shifts on `D0h`;
- discrete norm equivalence / Poincaré inequality (Lemma 3, `lem:equivalence`);
- the five-point discrete Laplacian `discreteLaplacian`, its factored forms `∇_+ ∇_-` and
  `∇_- ∇_+` at interior nodes, and `(-Δ_h u, v)_h = (u, v)_{∇,h}` on `D0h`.

## Source correspondence

- `main.tex:265–300` (`lem:integration-by-parts`): `l2Inner_nablaXPos_d0h`,
  `l2Inner_nablaYPos_d0h`, `nablaXPos_delta`, `nablaXPos_delta_interior`.
- `main.tex:302–321` (Lemma 2): `nablaXPos_mulDh`, `nablaYPos_mulDh`, `nablaXPos_mulDh_d0h`,
  `nablaYPos_mulDh_d0h`.
- `main.tex:323–375` (`lem:equivalence`, Lemma 3): `gradNorm_le_l2Norm`,
  `l2Norm_le_l2Norm_nablaXPos`, `l2Norm_le_gradNorm`, `l2Norm_le_two_mul_gradNorm`,
  `discreteNormEquivalence`.
- `main.tex:381–398`: `discreteLaplacian`, `discreteLaplacian_eq_nablaPos_nablaNeg_interior`,
  `discreteLaplacian_eq_nablaNeg_nablaPos_interior`, `l2Inner_neg_discreteLaplacian_d0h`.

## Formalization Notes

Two statements in the proof of `lem:equivalence` (`main.tex` lines 336 and 349) fail boundary
vanishing on `D0h` as written (both are proof-sketch discrepancies, while the theorem
statement itself holds unconditionally and is proved directly via telescoping):
1. `main.tex:336` defines the shift `τ_x : D_{0,h} → D_{0,h}`, but for `N ≥ 2` and
   `u = δ_{1,1} ∈ D_{0,h}` we have `(τ_x u)_{0,1} = u_{1,1} = 1 ≠ 0`, so `shiftXPos` does not
   preserve `D_{0,h}` (`shiftXPos_not_mem_d0hSubmodule`); nevertheless `shiftXPos` maps `Dh → Dh`,
   vanishes on the remaining three boundary sides, and preserves `l2Norm` on `D0h`
   (`l2Norm_shiftXPos_d0h`).
2. `main.tex:349` takes `ϕ ∈ D_{0,h}` with `ϕ_{i,j} = i * h` (`linearCoordX`), which evaluates to
   `1 ≠ 0` at `(N, 0)` for `N ≥ 1` (`not_mem_d0hSubmodule_linearCoordX`).
-/

namespace Papers.arxiv_2401_02300

open scoped BigOperators

public section

private lemma d0h_eq_zero_x0 {N : ℕ} (u : D0h N) (j : Fin (N + 1)) : u (0, j) = 0 :=
  u.eq_zero_of_isBoundaryIdx ((isBoundaryIdx_iff N (0, j)).mpr (Or.inl rfl))

private lemma d0h_eq_zero_xN {N : ℕ} (u : D0h N) (j : Fin (N + 1)) :
    u (Fin.last N, j) = 0 :=
  u.eq_zero_of_isBoundaryIdx ((isBoundaryIdx_iff N (Fin.last N, j)).mpr (Or.inr (Or.inl rfl)))

private lemma d0h_eq_zero_y0 {N : ℕ} (u : D0h N) (i : Fin (N + 1)) : u (i, 0) = 0 :=
  u.eq_zero_of_isBoundaryIdx
    ((isBoundaryIdx_iff N (i, 0)).mpr (Or.inr (Or.inr (Or.inl rfl))))

private lemma d0h_eq_zero_yN {N : ℕ} (u : D0h N) (i : Fin (N + 1)) :
    u (i, Fin.last N) = 0 :=
  u.eq_zero_of_isBoundaryIdx
    ((isBoundaryIdx_iff N (i, Fin.last N)).mpr (Or.inr (Or.inr (Or.inr rfl))))

private lemma sum_fin_succ_sub_castSucc {N : ℕ} (f : Fin (N + 1) → ℝ) :
    ∑ k : Fin N, (f k.succ - f k.castSucc) = f (Fin.last N) - f 0 := by
  have h1 : ∑ i : Fin (N + 1), f i = f 0 + ∑ k : Fin N, f k.succ := Fin.sum_univ_succ f
  have h2 : ∑ i : Fin (N + 1), f i = (∑ k : Fin N, f k.castSucc) + f (Fin.last N) :=
    Fin.sum_univ_castSucc f
  rw [Finset.sum_sub_distrib]
  linarith

private lemma sum_nablaXPos_mul {N : ℕ} (u v : Dh N) (j : Fin (N + 1)) :
    ∑ i : Fin (N + 1), nablaXPos N u (i, j) * v (i, j) =
      ∑ k : Fin N, ((u (k.succ, j) - u (k.castSucc, j)) / stepSize N) *
        v (k.castSucc, j) := by
  rw [Fin.sum_univ_castSucc]
  have hlast : nablaXPos N u (Fin.last N, j) * v (Fin.last N, j) = 0 := by
    simp [nablaXPos_apply]
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : k.castSucc.1 < N := k.isLt
  have hsucc : (⟨k.castSucc.1 + 1, by omega⟩ : Fin (N + 1)) = k.succ := by ext; simp
  simp only [nablaXPos_apply, hk, ↓reduceDIte, hsucc]

private lemma sum_mul_nablaXNeg {N : ℕ} (u v : Dh N) (j : Fin (N + 1)) :
    ∑ i : Fin (N + 1), u (i, j) * nablaXNeg N v (i, j) =
      ∑ k : Fin N, u (k.succ, j) *
        ((v (k.succ, j) - v (k.castSucc, j)) / stepSize N) := by
  rw [Fin.sum_univ_succ]
  have hzero : u (0, j) * nablaXNeg N v (0, j) = 0 := by
    simp [nablaXNeg_apply]
  rw [hzero, zero_add]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : 0 < k.succ.1 := Nat.succ_pos _
  have hpred : (⟨k.succ.1 - 1, by omega⟩ : Fin (N + 1)) = k.castSucc := by ext; simp
  simp only [nablaXNeg_apply, hk, ↓reduceDIte, hpred]

private lemma sum_nablaYPos_mul {N : ℕ} (u v : Dh N) (i : Fin (N + 1)) :
    ∑ j : Fin (N + 1), nablaYPos N u (i, j) * v (i, j) =
      ∑ k : Fin N, ((u (i, k.succ) - u (i, k.castSucc)) / stepSize N) *
        v (i, k.castSucc) := by
  rw [Fin.sum_univ_castSucc]
  have hlast : nablaYPos N u (i, Fin.last N) * v (i, Fin.last N) = 0 := by
    simp [nablaYPos_apply]
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : k.castSucc.1 < N := k.isLt
  have hsucc : (⟨k.castSucc.1 + 1, by omega⟩ : Fin (N + 1)) = k.succ := by ext; simp
  simp only [nablaYPos_apply, hk, ↓reduceDIte, hsucc]

private lemma sum_mul_nablaYNeg {N : ℕ} (u v : Dh N) (i : Fin (N + 1)) :
    ∑ j : Fin (N + 1), u (i, j) * nablaYNeg N v (i, j) =
      ∑ k : Fin N, u (i, k.succ) *
        ((v (i, k.succ) - v (i, k.castSucc)) / stepSize N) := by
  rw [Fin.sum_univ_succ]
  have hzero : u (i, 0) * nablaYNeg N v (i, 0) = 0 := by
    simp [nablaYNeg_apply]
  rw [hzero, zero_add]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : 0 < k.succ.1 := Nat.succ_pos _
  have hpred : (⟨k.succ.1 - 1, by omega⟩ : Fin (N + 1)) = k.castSucc := by ext; simp
  simp only [nablaYNeg_apply, hk, ↓reduceDIte, hpred]

/-! ### Summation by parts and Kronecker-delta differences -/

/-- Discrete integration by parts in the `x`-direction on `Dh N` with explicit boundary terms. -/
theorem l2Inner_nablaXPos_add_nablaXNeg (N : ℕ) (u v : Dh N) :
    l2Inner N (nablaXPos N u) v + l2Inner N u (nablaXNeg N v) =
      stepSize N * ∑ j : Fin (N + 1),
        (u (Fin.last N, j) * v (Fin.last N, j) - u (0, j) * v (0, j)) := by
  by_cases hN : N = 0
  · subst hN
    simp [l2Inner_def, stepSize_def]
  · have : NeZero N := ⟨hN⟩
    have hh : stepSize N ≠ 0 := stepSize_ne_zero N
    simp only [l2Inner_def]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hswap1 :
        ∑ x : Fin (N + 1), ∑ y : Fin (N + 1), nablaXPos N u (x, y) * v (x, y) =
          ∑ y : Fin (N + 1), ∑ x : Fin (N + 1), nablaXPos N u (x, y) * v (x, y) :=
      Finset.sum_comm
    have hswap2 :
        ∑ x : Fin (N + 1), ∑ y : Fin (N + 1), u (x, y) * nablaXNeg N v (x, y) =
          ∑ y : Fin (N + 1), ∑ x : Fin (N + 1), u (x, y) * nablaXNeg N v (x, y) :=
      Finset.sum_comm
    rw [hswap1, hswap2, ← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sum_nablaXPos_mul, sum_mul_nablaXNeg, ← Finset.sum_add_distrib]
    have hcomb : ∑ k : Fin N,
        (((u (k.succ, j) - u (k.castSucc, j)) / stepSize N) * v (k.castSucc, j) +
          u (k.succ, j) * ((v (k.succ, j) - v (k.castSucc, j)) / stepSize N)) =
        (∑ k : Fin N, (u (k.succ, j) * v (k.succ, j) -
          u (k.castSucc, j) * v (k.castSucc, j))) / stepSize N := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hcomb, sum_fin_succ_sub_castSucc (fun i : Fin (N + 1) ↦ u (i, j) * v (i, j))]
    field_simp [hh]

/-- Discrete integration by parts in the `y`-direction on `Dh N` with explicit boundary terms. -/
theorem l2Inner_nablaYPos_add_nablaYNeg (N : ℕ) (u v : Dh N) :
    l2Inner N (nablaYPos N u) v + l2Inner N u (nablaYNeg N v) =
      stepSize N * ∑ i : Fin (N + 1),
        (u (i, Fin.last N) * v (i, Fin.last N) - u (i, 0) * v (i, 0)) := by
  by_cases hN : N = 0
  · subst hN
    simp [l2Inner_def, stepSize_def]
  · have : NeZero N := ⟨hN⟩
    have hh : stepSize N ≠ 0 := stepSize_ne_zero N
    simp only [l2Inner_def]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_nablaYPos_mul, sum_mul_nablaYNeg, ← Finset.sum_add_distrib]
    have hcomb : ∑ k : Fin N,
        (((u (i, k.succ) - u (i, k.castSucc)) / stepSize N) * v (i, k.castSucc) +
          u (i, k.succ) * ((v (i, k.succ) - v (i, k.castSucc)) / stepSize N)) =
        (∑ k : Fin N, (u (i, k.succ) * v (i, k.succ) -
          u (i, k.castSucc) * v (i, k.castSucc))) / stepSize N := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hcomb, sum_fin_succ_sub_castSucc (fun j : Fin (N + 1) ↦ u (i, j) * v (i, j))]
    field_simp [hh]

/-- Integration by parts in `x` when the pointwise product vanishes on `i = 0` and `i = N`. -/
theorem l2Inner_nablaXPos_eq_neg_nablaXNeg_of_bdry (N : ℕ) (u v : Dh N)
    (hbdry : ∀ j : Fin (N + 1),
      u (0, j) * v (0, j) = 0 ∧ u (Fin.last N, j) * v (Fin.last N, j) = 0) :
    l2Inner N (nablaXPos N u) v = -l2Inner N u (nablaXNeg N v) := by
  have h := l2Inner_nablaXPos_add_nablaXNeg N u v
  have hsum : ∑ j : Fin (N + 1),
      (u (Fin.last N, j) * v (Fin.last N, j) - u (0, j) * v (0, j)) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    obtain ⟨h0, hN⟩ := hbdry j
    rw [h0, hN, sub_zero]
  rw [hsum, mul_zero] at h
  linarith

/-- Integration by parts in `y` when the pointwise product vanishes on `j = 0` and `j = N`. -/
theorem l2Inner_nablaYPos_eq_neg_nablaYNeg_of_bdry (N : ℕ) (u v : Dh N)
    (hbdry : ∀ i : Fin (N + 1),
      u (i, 0) * v (i, 0) = 0 ∧ u (i, Fin.last N) * v (i, Fin.last N) = 0) :
    l2Inner N (nablaYPos N u) v = -l2Inner N u (nablaYNeg N v) := by
  have h := l2Inner_nablaYPos_add_nablaYNeg N u v
  have hsum : ∑ i : Fin (N + 1),
      (u (i, Fin.last N) * v (i, Fin.last N) - u (i, 0) * v (i, 0)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    obtain ⟨h0, hN⟩ := hbdry i
    rw [h0, hN, sub_zero]
  rw [hsum, mul_zero] at h
  linarith

/-- Integration by parts in `x` with an arbitrary left factor and a `D0h` right factor. -/
theorem l2Inner_nablaXPos_d0h_right (N : ℕ) (w : Dh N) (v : D0h N) :
    l2Inner N (nablaXPos N w) v.toDh = -l2Inner N w (nablaXNeg N v.toDh) := by
  refine l2Inner_nablaXPos_eq_neg_nablaXNeg_of_bdry N w v.toDh fun j ↦ ?_
  simp only [D0h.coe_toDh, d0h_eq_zero_x0, d0h_eq_zero_xN, mul_zero, and_self]

/-- Integration by parts in `y` with an arbitrary left factor and a `D0h` right factor. -/
theorem l2Inner_nablaYPos_d0h_right (N : ℕ) (w : Dh N) (v : D0h N) :
    l2Inner N (nablaYPos N w) v.toDh = -l2Inner N w (nablaYNeg N v.toDh) := by
  refine l2Inner_nablaYPos_eq_neg_nablaYNeg_of_bdry N w v.toDh fun i ↦ ?_
  simp only [D0h.coe_toDh, d0h_eq_zero_y0, d0h_eq_zero_yN, mul_zero, and_self]

/-- Integration by parts in `x` with a `D0h` left factor and an arbitrary right factor. -/
theorem l2Inner_nablaXPos_d0h_left (N : ℕ) (u : D0h N) (w : Dh N) :
    l2Inner N (nablaXPos N u.toDh) w = -l2Inner N u.toDh (nablaXNeg N w) := by
  refine l2Inner_nablaXPos_eq_neg_nablaXNeg_of_bdry N u.toDh w fun j ↦ ?_
  simp only [D0h.coe_toDh, d0h_eq_zero_x0, d0h_eq_zero_xN, zero_mul, and_self]

/-- Integration by parts in `y` with a `D0h` left factor and an arbitrary right factor. -/
theorem l2Inner_nablaYPos_d0h_left (N : ℕ) (u : D0h N) (w : Dh N) :
    l2Inner N (nablaYPos N u.toDh) w = -l2Inner N u.toDh (nablaYNeg N w) := by
  refine l2Inner_nablaYPos_eq_neg_nablaYNeg_of_bdry N u.toDh w fun i ↦ ?_
  simp only [D0h.coe_toDh, d0h_eq_zero_y0, d0h_eq_zero_yN, zero_mul, and_self]

/-- Discrete integration by parts in `x` on `D0h`. -/
theorem l2Inner_nablaXPos_d0h (N : ℕ) (u v : D0h N) :
    l2Inner N (nablaXPos N u.toDh) v.toDh = -l2Inner N u.toDh (nablaXNeg N v.toDh) :=
  l2Inner_nablaXPos_d0h_right N u.toDh v

/-- Discrete integration by parts in `y` on `D0h`. -/
theorem l2Inner_nablaYPos_d0h (N : ℕ) (u v : D0h N) :
    l2Inner N (nablaYPos N u.toDh) v.toDh = -l2Inner N u.toDh (nablaYNeg N v.toDh) :=
  l2Inner_nablaYPos_d0h_right N u.toDh v

/-- Pointwise formula for the forward `x`-difference of a Kronecker delta `delta N p` with
`0 < p.1.1`. When `p.1.1 = N`, the `-1 / h` value at `p` is replaced by `0` due to boundary
padding. -/
theorem nablaXPos_delta (N : ℕ) (p q : GridPt N) (hp : 0 < p.1.1) :
    nablaXPos N (delta N p) q =
      if q = (⟨p.1.1 - 1, by omega⟩, p.2) then 1 / stepSize N
      else if q = p ∧ p.1.1 < N then -(1 / stepSize N)
      else 0 := by
  rw [nablaXPos_apply]
  by_cases hqprev : q = (⟨p.1.1 - 1, by omega⟩, p.2)
  · have hq1 : q.1.1 = p.1.1 - 1 := by rw [hqprev]
    have hq2 : q.2 = p.2 := by rw [hqprev]
    have hlt : q.1.1 < N := by omega
    have hsucc : (⟨q.1.1 + 1, by omega⟩, q.2) = p :=
      Prod.ext (Fin.ext (by dsimp; omega)) hq2
    have hne : q ≠ p := by
      intro heq
      have h1 := congrArg (fun r : GridPt N ↦ r.1.1) heq
      omega
    simp only [hlt, ↓reduceDIte, delta_apply, hsucc, ↓reduceIte, hne]
    simp only [hqprev, ↓reduceIte]
    ring
  · simp only [hqprev, ↓reduceIte]
    by_cases hqp : q = p
    · subst hqp
      by_cases hlt : q.1.1 < N
      · have hne : (⟨q.1.1 + 1, by omega⟩, q.2) ≠ q := by
          intro heq
          have h1 := congrArg (fun r : GridPt N ↦ r.1.1) heq
          simp at h1
        simp only [hlt, ↓reduceDIte, delta_apply, hne, ↓reduceIte, and_self]
        ring
      · simp [hlt]
    · have hnp : ¬(q = p ∧ p.1.1 < N) := fun h ↦ hqp h.1
      simp only [hnp, ↓reduceIte]
      split_ifs with hlt
      · have hsucc_ne : (⟨q.1.1 + 1, by omega⟩, q.2) ≠ p := by
          intro heq
          apply hqprev
          have h1 := congrArg (fun r : GridPt N ↦ r.1.1) heq
          have h2 := congrArg Prod.snd heq
          dsimp at h1
          exact Prod.ext (Fin.ext (by dsimp; omega)) h2
        simp [delta_apply, hsucc_ne, hqp]
      · rfl

/-- Pointwise formula for the forward `x`-difference of an interior-in-`x` Kronecker delta. -/
theorem nablaXPos_delta_interior (N : ℕ) (p q : GridPt N) (hp0 : 0 < p.1.1) (hpN : p.1.1 < N) :
    nablaXPos N (delta N p) q =
      if q = (⟨p.1.1 - 1, by omega⟩, p.2) then 1 / stepSize N
      else if q = p then -(1 / stepSize N)
      else 0 := by
  rw [nablaXPos_delta N p q hp0]
  simp [hpN]

/-- Pointwise formula for the forward `y`-difference of a Kronecker delta `delta N p` with
`0 < p.2.1`. -/
theorem nablaYPos_delta (N : ℕ) (p q : GridPt N) (hp : 0 < p.2.1) :
    nablaYPos N (delta N p) q =
      if q = (p.1, ⟨p.2.1 - 1, by omega⟩) then 1 / stepSize N
      else if q = p ∧ p.2.1 < N then -(1 / stepSize N)
      else 0 := by
  rw [nablaYPos_apply]
  by_cases hqprev : q = (p.1, ⟨p.2.1 - 1, by omega⟩)
  · have hq1 : q.1 = p.1 := by rw [hqprev]
    have hq2 : q.2.1 = p.2.1 - 1 := by rw [hqprev]
    have hlt : q.2.1 < N := by omega
    have hsucc : (q.1, ⟨q.2.1 + 1, by omega⟩) = p :=
      Prod.ext hq1 (Fin.ext (by dsimp; omega))
    have hne : q ≠ p := by
      intro heq
      have h2 := congrArg (fun r : GridPt N ↦ r.2.1) heq
      omega
    simp only [hlt, ↓reduceDIte, delta_apply, hsucc, ↓reduceIte, hne]
    simp only [hqprev, ↓reduceIte]
    ring
  · simp only [hqprev, ↓reduceIte]
    by_cases hqp : q = p
    · subst hqp
      by_cases hlt : q.2.1 < N
      · have hne : (q.1, ⟨q.2.1 + 1, by omega⟩) ≠ q := by
          intro heq
          have h2 := congrArg (fun r : GridPt N ↦ r.2.1) heq
          simp at h2
        simp only [hlt, ↓reduceDIte, delta_apply, hne, ↓reduceIte, and_self]
        ring
      · simp [hlt]
    · have hnp : ¬(q = p ∧ p.2.1 < N) := fun h ↦ hqp h.1
      simp only [hnp, ↓reduceIte]
      split_ifs with hlt
      · have hsucc_ne : (q.1, ⟨q.2.1 + 1, by omega⟩) ≠ p := by
          intro heq
          apply hqprev
          have h1 := congrArg Prod.fst heq
          have h2 := congrArg (fun r : GridPt N ↦ r.2.1) heq
          dsimp at h2
          exact Prod.ext h1 (Fin.ext (by dsimp; omega))
        simp [delta_apply, hsucc_ne, hqp]
      · rfl

/-- Pointwise formula for the forward `y`-difference of an interior-in-`y` Kronecker delta. -/
theorem nablaYPos_delta_interior (N : ℕ) (p q : GridPt N) (hp0 : 0 < p.2.1) (hpN : p.2.1 < N) :
    nablaYPos N (delta N p) q =
      if q = (p.1, ⟨p.2.1 - 1, by omega⟩) then 1 / stepSize N
      else if q = p then -(1 / stepSize N)
      else 0 := by
  rw [nablaYPos_delta N p q hp0]
  simp [hpN]

/-! ### Skew-symmetry defect identities -/

/-- Skew-symmetry defect identity in `x` on `D0h`:
`2 (∇_{x+} u, u)_h = -h (∇_{x+} u, ∇_{x+} u)_h`. -/
theorem two_mul_l2Inner_nablaXPos_self (N : ℕ) (u : D0h N) :
    2 * l2Inner N (nablaXPos N u.toDh) u.toDh =
      -stepSize N * l2Inner N (nablaXPos N u.toDh) (nablaXPos N u.toDh) := by
  by_cases hN : N = 0
  · subst hN
    simp [l2Inner_def, stepSize_def]
  · have : NeZero N := ⟨hN⟩
    have hh : stepSize N ≠ 0 := stepSize_ne_zero N
    have hibp := l2Inner_nablaXPos_d0h N u u
    have hsub : 2 * l2Inner N (nablaXPos N u.toDh) u.toDh =
        l2Inner N (nablaXPos N u.toDh) u.toDh - l2Inner N u.toDh (nablaXNeg N u.toDh) := by
      linarith
    rw [hsub]
    simp only [l2Inner_def]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hs1 : ∑ x : Fin (N + 1), ∑ y : Fin (N + 1),
        nablaXPos N u.toDh (x, y) * u.toDh (x, y) =
        ∑ y : Fin (N + 1), ∑ x : Fin (N + 1),
          nablaXPos N u.toDh (x, y) * u.toDh (x, y) := Finset.sum_comm
    have hs2 : ∑ x : Fin (N + 1), ∑ y : Fin (N + 1),
        u.toDh (x, y) * nablaXNeg N u.toDh (x, y) =
        ∑ y : Fin (N + 1), ∑ x : Fin (N + 1),
          u.toDh (x, y) * nablaXNeg N u.toDh (x, y) := Finset.sum_comm
    have hs3 : ∑ x : Fin (N + 1), ∑ y : Fin (N + 1),
        nablaXPos N u.toDh (x, y) * nablaXPos N u.toDh (x, y) =
        ∑ y : Fin (N + 1), ∑ x : Fin (N + 1),
          nablaXPos N u.toDh (x, y) * nablaXPos N u.toDh (x, y) := Finset.sum_comm
    rw [hs1, hs2, hs3, ← mul_sub, ← Finset.sum_sub_distrib, ← mul_assoc,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sum_nablaXPos_mul, sum_mul_nablaXNeg, sum_nablaXPos_mul,
      ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : k.castSucc.1 < N := k.isLt
    have hsucc : (⟨k.castSucc.1 + 1, by omega⟩ : Fin (N + 1)) = k.succ := by ext; simp
    simp only [nablaXPos_apply, hk, ↓reduceDIte, hsucc]
    field_simp [hh]
    ring

/-- Skew-symmetry defect identity in `y` on `D0h`:
`2 (∇_{y+} u, u)_h = -h (∇_{y+} u, ∇_{y+} u)_h`. -/
theorem two_mul_l2Inner_nablaYPos_self (N : ℕ) (u : D0h N) :
    2 * l2Inner N (nablaYPos N u.toDh) u.toDh =
      -stepSize N * l2Inner N (nablaYPos N u.toDh) (nablaYPos N u.toDh) := by
  by_cases hN : N = 0
  · subst hN
    simp [l2Inner_def, stepSize_def]
  · have : NeZero N := ⟨hN⟩
    have hh : stepSize N ≠ 0 := stepSize_ne_zero N
    have hibp := l2Inner_nablaYPos_d0h N u u
    have hsub : 2 * l2Inner N (nablaYPos N u.toDh) u.toDh =
        l2Inner N (nablaYPos N u.toDh) u.toDh - l2Inner N u.toDh (nablaYNeg N u.toDh) := by
      linarith
    rw [hsub]
    simp only [l2Inner_def]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    rw [← mul_sub, ← Finset.sum_sub_distrib, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_nablaYPos_mul, sum_mul_nablaYNeg, sum_nablaYPos_mul,
      ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : k.castSucc.1 < N := k.isLt
    have hsucc : (⟨k.castSucc.1 + 1, by omega⟩ : Fin (N + 1)) = k.succ := by ext; simp
    simp only [nablaYPos_apply, hk, ↓reduceDIte, hsucc]
    field_simp [hh]
    ring

/-- Nonpositivity of `(∇_{x+} u, u)_h` for `u : D0h N`. -/
lemma l2Inner_nablaXPos_self_nonpos (N : ℕ) (u : D0h N) :
    l2Inner N (nablaXPos N u.toDh) u.toDh ≤ 0 := by
  have h := two_mul_l2Inner_nablaXPos_self N u
  have hh : 0 ≤ stepSize N := by rw [stepSize_def]; positivity
  have hnn : 0 ≤ l2Inner N (nablaXPos N u.toDh) (nablaXPos N u.toDh) :=
    l2Inner_self_nonneg _ _
  nlinarith

/-- Nonpositivity of `(∇_{y+} u, u)_h` for `u : D0h N`. -/
lemma l2Inner_nablaYPos_self_nonpos (N : ℕ) (u : D0h N) :
    l2Inner N (nablaYPos N u.toDh) u.toDh ≤ 0 := by
  have h := two_mul_l2Inner_nablaYPos_self N u
  have hh : 0 ≤ stepSize N := by rw [stepSize_def]; positivity
  have hnn : 0 ≤ l2Inner N (nablaYPos N u.toDh) (nablaYPos N u.toDh) :=
    l2Inner_self_nonneg _ _
  nlinarith

/-- Exact formula for `|(∇_{x+} u, u)_h|` on `D0h`. -/
theorem abs_l2Inner_nablaXPos_self (N : ℕ) (u : D0h N) :
    |l2Inner N (nablaXPos N u.toDh) u.toDh| =
      (stepSize N / 2) * l2Inner N (nablaXPos N u.toDh) (nablaXPos N u.toDh) := by
  rw [abs_of_nonpos (l2Inner_nablaXPos_self_nonpos N u)]
  linarith [two_mul_l2Inner_nablaXPos_self N u]

/-- Exact formula for `|(∇_{y+} u, u)_h|` on `D0h`. -/
theorem abs_l2Inner_nablaYPos_self (N : ℕ) (u : D0h N) :
    |l2Inner N (nablaYPos N u.toDh) u.toDh| =
      (stepSize N / 2) * l2Inner N (nablaYPos N u.toDh) (nablaYPos N u.toDh) := by
  rw [abs_of_nonpos (l2Inner_nablaYPos_self_nonpos N u)]
  linarith [two_mul_l2Inner_nablaYPos_self N u]

/-! ### Shift operators and discrete product rule -/

/-- Pointwise multiplication of two grid functions in `Dh N`. -/
noncomputable def mulDh (N : ℕ) (u v : Dh N) : Dh N :=
  ⟨fun p ↦ u p * v p⟩

theorem mulDh_def (N : ℕ) (u v : Dh N) : mulDh N u v = ⟨fun p ↦ u p * v p⟩ := by rfl

@[simp]
lemma mulDh_apply (N : ℕ) (u v : Dh N) (p : GridPt N) :
    mulDh N u v p = u p * v p := by rfl

/-- Forward `x`-shift operator `τ_x` on `Dh N`, returning `u_{i+1,j}` for `i < N` and `0` at
`i = N`. -/
noncomputable def shiftXPos (N : ℕ) : Dh N →ₗ[ℝ] Dh N where
  toFun u := ⟨fun p ↦ if h : p.1.1 < N then u (⟨p.1.1 + 1, by omega⟩, p.2) else 0⟩
  map_add' u v := by
    ext p
    simp only [NumericalAnalysis.DiscreteL2Space.add_apply,
      NumericalAnalysis.DiscreteL2Space.mk_apply]
    split_ifs <;> ring
  map_smul' c u := by
    ext p
    simp only [NumericalAnalysis.DiscreteL2Space.smul_apply,
      NumericalAnalysis.DiscreteL2Space.mk_apply, RingHom.id_apply]
    split_ifs <;> ring

@[simp]
lemma shiftXPos_apply (N : ℕ) (u : Dh N) (p : GridPt N) :
    shiftXPos N u p = if h : p.1.1 < N then u (⟨p.1.1 + 1, by omega⟩, p.2) else 0 := by rfl

/-- Forward `y`-shift operator `τ_y` on `Dh N`, returning `u_{i,j+1}` for `j < N` and `0` at
`j = N`. -/
noncomputable def shiftYPos (N : ℕ) : Dh N →ₗ[ℝ] Dh N where
  toFun u := ⟨fun p ↦ if h : p.2.1 < N then u (p.1, ⟨p.2.1 + 1, by omega⟩) else 0⟩
  map_add' u v := by
    ext p
    simp only [NumericalAnalysis.DiscreteL2Space.add_apply,
      NumericalAnalysis.DiscreteL2Space.mk_apply]
    split_ifs <;> ring
  map_smul' c u := by
    ext p
    simp only [NumericalAnalysis.DiscreteL2Space.smul_apply,
      NumericalAnalysis.DiscreteL2Space.mk_apply, RingHom.id_apply]
    split_ifs <;> ring

@[simp]
lemma shiftYPos_apply (N : ℕ) (u : Dh N) (p : GridPt N) :
    shiftYPos N u p = if h : p.2.1 < N then u (p.1, ⟨p.2.1 + 1, by omega⟩) else 0 := by rfl

/-- Global discrete product rule for `nablaXPos` on `Dh N`. -/
theorem nablaXPos_mulDh (N : ℕ) (u v : Dh N) :
    nablaXPos N (mulDh N u v) =
      mulDh N (shiftXPos N u) (nablaXPos N v) + mulDh N (nablaXPos N u) v := by
  ext p
  simp only [NumericalAnalysis.DiscreteL2Space.add_apply, mulDh_apply, shiftXPos_apply,
    nablaXPos_apply]
  split_ifs with hp
  · ring
  · ring

/-- Global discrete product rule for `nablaYPos` on `Dh N`. -/
theorem nablaYPos_mulDh (N : ℕ) (u v : Dh N) :
    nablaYPos N (mulDh N u v) =
      mulDh N (shiftYPos N u) (nablaYPos N v) + mulDh N (nablaYPos N u) v := by
  ext p
  simp only [NumericalAnalysis.DiscreteL2Space.add_apply, mulDh_apply, shiftYPos_apply,
    nablaYPos_apply]
  split_ifs with hp
  · ring
  · ring

/-- Pointwise discrete product rule in `x` at grid points with `p.1.1 < N`. -/
theorem nablaXPos_mulDh_apply (N : ℕ) (u v : Dh N) {p : GridPt N} (hp : p.1.1 < N) :
    nablaXPos N (mulDh N u v) p =
      u (⟨p.1.1 + 1, by omega⟩, p.2) * nablaXPos N v p + nablaXPos N u p * v p := by
  rw [nablaXPos_mulDh]
  simp [hp]

/-- Pointwise discrete product rule in `y` at grid points with `p.2.1 < N`. -/
theorem nablaYPos_mulDh_apply (N : ℕ) (u v : Dh N) {p : GridPt N} (hp : p.2.1 < N) :
    nablaYPos N (mulDh N u v) p =
      u (p.1, ⟨p.2.1 + 1, by omega⟩) * nablaYPos N v p + nablaYPos N u p * v p := by
  rw [nablaYPos_mulDh]
  simp [hp]

/-- Discrete product rule in `x` restricted to functions in `D0h`. -/
theorem nablaXPos_mulDh_d0h (N : ℕ) (u v : D0h N) :
    nablaXPos N (mulDh N u.toDh v.toDh) =
      mulDh N (shiftXPos N u.toDh) (nablaXPos N v.toDh) +
        mulDh N (nablaXPos N u.toDh) v.toDh :=
  nablaXPos_mulDh N u.toDh v.toDh

/-- Discrete product rule in `y` restricted to functions in `D0h`. -/
theorem nablaYPos_mulDh_d0h (N : ℕ) (u v : D0h N) :
    nablaYPos N (mulDh N u.toDh v.toDh) =
      mulDh N (shiftYPos N u.toDh) (nablaYPos N v.toDh) +
        mulDh N (nablaYPos N u.toDh) v.toDh :=
  nablaYPos_mulDh N u.toDh v.toDh

/-- For `u : D0h N`, `shiftXPos N u.toDh` vanishes on `i = N`, `j = 0`, and `j = N`. -/
theorem shiftXPos_d0h_eq_zero_of_bdry (N : ℕ) (u : D0h N) {p : GridPt N}
    (hp : p.1.1 = N ∨ p.2.1 = 0 ∨ p.2.1 = N) : shiftXPos N u.toDh p = 0 := by
  rw [shiftXPos_apply]
  split_ifs with hlt
  · rcases hp with h1 | h2 | h3
    · omega
    · exact u.eq_zero_of_isBoundaryIdx
        ((isBoundaryIdx_iff N (⟨p.1.1 + 1, by omega⟩, p.2)).mpr (Or.inr (Or.inr (Or.inl h2))))
    · exact u.eq_zero_of_isBoundaryIdx
        ((isBoundaryIdx_iff N (⟨p.1.1 + 1, by omega⟩, p.2)).mpr (Or.inr (Or.inr (Or.inr h3))))
  · rfl

/-- For `u : D0h N`, `shiftYPos N u.toDh` vanishes on `i = 0`, `i = N`, and `j = N`. -/
theorem shiftYPos_d0h_eq_zero_of_bdry (N : ℕ) (u : D0h N) {p : GridPt N}
    (hp : p.1.1 = 0 ∨ p.1.1 = N ∨ p.2.1 = N) : shiftYPos N u.toDh p = 0 := by
  rw [shiftYPos_apply]
  split_ifs with hlt
  · rcases hp with h1 | h2 | h3
    · exact u.eq_zero_of_isBoundaryIdx
        ((isBoundaryIdx_iff N (p.1, ⟨p.2.1 + 1, by omega⟩)).mpr (Or.inl h1))
    · exact u.eq_zero_of_isBoundaryIdx
        ((isBoundaryIdx_iff N (p.1, ⟨p.2.1 + 1, by omega⟩)).mpr (Or.inr (Or.inl h2)))
    · omega
  · rfl

/-- Discrepancy witness for `shiftXPos`: for every `N ≥ 2`, `shiftXPos` does not preserve `D0h`
because shifting an interior delta produces value `1 ≠ 0` at the boundary point `(0, 1)`. -/
theorem shiftXPos_not_mem_d0hSubmodule (N : ℕ) (hN : 2 ≤ N) :
    ∃ u : D0h N, shiftXPos N u.toDh ∉ d0hSubmodule N := by
  let q : InteriorPt N := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let u : D0h N := D0h.deltaInterior N q
  refine ⟨u, ?_⟩
  rw [mem_d0hSubmodule_iff]
  push Not
  let b : GridPt N := (0, ⟨1, by omega⟩)
  refine ⟨b, (isBoundaryIdx_iff N b).mpr (Or.inl rfl), ?_⟩
  have hlt : b.1.1 < N := by dsimp [b]; omega
  simp only [shiftXPos_apply, hlt, ↓reduceDIte]
  have hpt : (⟨b.1.1 + 1, by omega⟩, b.2) = interiorToGrid N q := by
    ext <;> simp [b, q]
  change (D0h.deltaInterior N q).toDh (⟨b.1.1 + 1, by omega⟩, b.2) ≠ 0
  rw [D0h.toDh_deltaInterior, delta_apply]
  simp only [hpt, ↓reduceIte]
  exact one_ne_zero

/-- Isometric preservation of `l2Norm` under `shiftXPos` for functions in `D0h`. -/
theorem l2Norm_shiftXPos_d0h (N : ℕ) (u : D0h N) :
    l2Norm N (shiftXPos N u.toDh) = l2Norm N u.toDh := by
  rw [l2Norm_def, l2Norm_def]
  congr 1
  simp only [l2Inner_def]
  congr 1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hswap1 :
      ∑ x : Fin (N + 1), ∑ y : Fin (N + 1), shiftXPos N u.toDh (x, y) * shiftXPos N u.toDh (x, y) =
        ∑ y : Fin (N + 1), ∑ x : Fin (N + 1),
          shiftXPos N u.toDh (x, y) * shiftXPos N u.toDh (x, y) := Finset.sum_comm
  have hswap2 :
      ∑ x : Fin (N + 1), ∑ y : Fin (N + 1), u.toDh (x, y) * u.toDh (x, y) =
        ∑ y : Fin (N + 1), ∑ x : Fin (N + 1), u.toDh (x, y) * u.toDh (x, y) := Finset.sum_comm
  rw [hswap1, hswap2]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  have hlast : shiftXPos N u.toDh (Fin.last N, j) * shiftXPos N u.toDh (Fin.last N, j) = 0 := by
    simp [shiftXPos_apply]
  have hzero : u.toDh (0, j) * u.toDh (0, j) = 0 := by
    rw [D0h.coe_toDh, d0h_eq_zero_x0, zero_mul]
  rw [hlast, add_zero, hzero, zero_add]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : k.castSucc.1 < N := k.isLt
  have hsucc : (⟨k.castSucc.1 + 1, by omega⟩ : Fin (N + 1)) = k.succ := by ext; simp
  simp only [shiftXPos_apply, hk, ↓reduceDIte, hsucc]

/-- Isometric preservation of `l2Norm` under `shiftYPos` for functions in `D0h`. -/
theorem l2Norm_shiftYPos_d0h (N : ℕ) (u : D0h N) :
    l2Norm N (shiftYPos N u.toDh) = l2Norm N u.toDh := by
  rw [l2Norm_def, l2Norm_def]
  congr 1
  simp only [l2Inner_def]
  congr 1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  have hlast : shiftYPos N u.toDh (i, Fin.last N) * shiftYPos N u.toDh (i, Fin.last N) = 0 := by
    simp [shiftYPos_apply]
  have hzero : u.toDh (i, 0) * u.toDh (i, 0) = 0 := by
    rw [D0h.coe_toDh, d0h_eq_zero_y0, zero_mul]
  rw [hlast, add_zero, hzero, zero_add]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : k.castSucc.1 < N := k.isLt
  have hsucc : (⟨k.castSucc.1 + 1, by omega⟩ : Fin (N + 1)) = k.succ := by ext; simp
  simp only [shiftYPos_apply, hk, ↓reduceDIte, hsucc]

/-! ### Discrete norm equivalence and Poincaré inequality -/

private lemma sum_fin_sub_sq_le {N : ℕ} (f : Fin (N + 1) → ℝ) :
    ∑ k : Fin N, (f k.succ - f k.castSucc) ^ 2 ≤ 4 * ∑ i : Fin (N + 1), f i ^ 2 := by
  have hpt : ∀ k : Fin N,
      (f k.succ - f k.castSucc) ^ 2 ≤ 2 * (f k.succ ^ 2 + f k.castSucc ^ 2) := by
    intro k
    nlinarith [sq_nonneg (f k.succ + f k.castSucc)]
  have h1 : ∑ k : Fin N, f k.succ ^ 2 ≤ ∑ i : Fin (N + 1), f i ^ 2 := by
    rw [Fin.sum_univ_succ]
    linarith [sq_nonneg (f 0)]
  have h2 : ∑ k : Fin N, f k.castSucc ^ 2 ≤ ∑ i : Fin (N + 1), f i ^ 2 := by
    rw [Fin.sum_univ_castSucc]
    linarith [sq_nonneg (f (Fin.last N))]
  calc ∑ k : Fin N, (f k.succ - f k.castSucc) ^ 2
      ≤ ∑ k : Fin N, 2 * (f k.succ ^ 2 + f k.castSucc ^ 2) :=
        Finset.sum_le_sum fun k _ ↦ hpt k
    _ = 2 * (∑ k : Fin N, f k.succ ^ 2 + ∑ k : Fin N, f k.castSucc ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ 2 * (∑ i : Fin (N + 1), f i ^ 2 + ∑ i : Fin (N + 1), f i ^ 2) := by linarith
    _ = 4 * ∑ i : Fin (N + 1), f i ^ 2 := by ring

/-- Inverse-type bound `gradInner N u u ≤ (8 / h^2) * l2Inner N u u` for all `u : Dh N`
(`N ≥ 1`). -/
theorem gradInner_le_l2Inner (N : ℕ) [NeZero N] (u : Dh N) :
    gradInner N u u ≤ (8 / stepSize N ^ 2) * l2Inner N u u := by
  have hh : stepSize N ≠ 0 := stepSize_ne_zero N
  have hx : l2Inner N (nablaXPos N u) (nablaXPos N u) ≤
      (4 / stepSize N ^ 2) * l2Inner N u u := by
    simp only [l2Inner_def]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hswap1 :
        ∑ x : Fin (N + 1), ∑ y : Fin (N + 1), nablaXPos N u (x, y) * nablaXPos N u (x, y) =
          ∑ y : Fin (N + 1), ∑ x : Fin (N + 1),
            nablaXPos N u (x, y) * nablaXPos N u (x, y) := Finset.sum_comm
    have hswap2 :
        ∑ x : Fin (N + 1), ∑ y : Fin (N + 1), u (x, y) * u (x, y) =
          ∑ y : Fin (N + 1), ∑ x : Fin (N + 1), u (x, y) * u (x, y) := Finset.sum_comm
    rw [hswap1, hswap2]
    have hrow : ∀ j : Fin (N + 1),
        stepSize N ^ 2 * ∑ i : Fin (N + 1), nablaXPos N u (i, j) * nablaXPos N u (i, j) ≤
          4 * ∑ i : Fin (N + 1), u (i, j) ^ 2 := by
      intro j
      rw [sum_nablaXPos_mul]
      have hsq : ∀ k : Fin N,
          ((u (k.succ, j) - u (k.castSucc, j)) / stepSize N) *
            nablaXPos N u (k.castSucc, j) =
          ((u (k.succ, j) - u (k.castSucc, j)) / stepSize N) ^ 2 := by
        intro k
        have hk : k.castSucc.1 < N := k.isLt
        have hsucc : (⟨k.castSucc.1 + 1, by omega⟩ : Fin (N + 1)) = k.succ := by ext; simp
        simp only [nablaXPos_apply, hk, ↓reduceDIte, hsucc]
        ring
      simp_rw [hsq]
      have hscale : stepSize N ^ 2 *
          ∑ k : Fin N, ((u (k.succ, j) - u (k.castSucc, j)) / stepSize N) ^ 2 =
          ∑ k : Fin N, (u (k.succ, j) - u (k.castSucc, j)) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        field_simp [hh]
      rw [hscale]
      exact sum_fin_sub_sq_le (fun i : Fin (N + 1) ↦ u (i, j))
    calc stepSize N ^ 2 * ∑ j : Fin (N + 1), ∑ i : Fin (N + 1),
            nablaXPos N u (i, j) * nablaXPos N u (i, j)
        = ∑ j : Fin (N + 1), stepSize N ^ 2 *
            ∑ i : Fin (N + 1), nablaXPos N u (i, j) * nablaXPos N u (i, j) := Finset.mul_sum ..
      _ ≤ ∑ j : Fin (N + 1), 4 * ∑ i : Fin (N + 1), u (i, j) ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ hrow j
      _ = (4 / stepSize N ^ 2) * (stepSize N ^ 2 *
            ∑ j : Fin (N + 1), ∑ i : Fin (N + 1), u (i, j) * u (i, j)) := by
          rw [← Finset.mul_sum]
          have hsq : ∀ j i : Fin (N + 1), u (i, j) ^ 2 = u (i, j) * u (i, j) := fun j i ↦ sq _
          simp_rw [hsq]
          field_simp [hh]
  have hy : l2Inner N (nablaYPos N u) (nablaYPos N u) ≤
      (4 / stepSize N ^ 2) * l2Inner N u u := by
    simp only [l2Inner_def]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hcol : ∀ i : Fin (N + 1),
        stepSize N ^ 2 * ∑ j : Fin (N + 1), nablaYPos N u (i, j) * nablaYPos N u (i, j) ≤
          4 * ∑ j : Fin (N + 1), u (i, j) ^ 2 := by
      intro i
      rw [sum_nablaYPos_mul]
      have hsq : ∀ k : Fin N,
          ((u (i, k.succ) - u (i, k.castSucc)) / stepSize N) *
            nablaYPos N u (i, k.castSucc) =
          ((u (i, k.succ) - u (i, k.castSucc)) / stepSize N) ^ 2 := by
        intro k
        have hk : k.castSucc.1 < N := k.isLt
        have hsucc : (⟨k.castSucc.1 + 1, by omega⟩ : Fin (N + 1)) = k.succ := by ext; simp
        simp only [nablaYPos_apply, hk, ↓reduceDIte, hsucc]
        ring
      simp_rw [hsq]
      have hscale : stepSize N ^ 2 *
          ∑ k : Fin N, ((u (i, k.succ) - u (i, k.castSucc)) / stepSize N) ^ 2 =
          ∑ k : Fin N, (u (i, k.succ) - u (i, k.castSucc)) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        field_simp [hh]
      rw [hscale]
      exact sum_fin_sub_sq_le (fun j : Fin (N + 1) ↦ u (i, j))
    calc stepSize N ^ 2 * ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
            nablaYPos N u (i, j) * nablaYPos N u (i, j)
        = ∑ i : Fin (N + 1), stepSize N ^ 2 *
            ∑ j : Fin (N + 1), nablaYPos N u (i, j) * nablaYPos N u (i, j) := Finset.mul_sum ..
      _ ≤ ∑ i : Fin (N + 1), 4 * ∑ j : Fin (N + 1), u (i, j) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hcol i
      _ = (4 / stepSize N ^ 2) * (stepSize N ^ 2 *
            ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), u (i, j) * u (i, j)) := by
          rw [← Finset.mul_sum]
          have hsq : ∀ i j : Fin (N + 1), u (i, j) ^ 2 = u (i, j) * u (i, j) := fun i j ↦ sq _
          simp_rw [hsq]
          field_simp [hh]
  have h8 : (8 : ℝ) / stepSize N ^ 2 * l2Inner N u u =
      (4 / stepSize N ^ 2) * l2Inner N u u + (4 / stepSize N ^ 2) * l2Inner N u u := by
    ring
  rw [gradInner_def, h8]
  exact add_le_add hx hy

/-- Lower norm-equivalence bound `(h / (2 * √2)) * ‖u‖_{∇,h} ≤ ‖u‖_h` on `D0h` (`N ≥ 1`). -/
theorem gradNorm_le_l2Norm (N : ℕ) [NeZero N] (u : D0h N) :
    (stepSize N / (2 * Real.sqrt 2)) * gradNorm N u.toDh ≤ l2Norm N u.toDh := by
  have hc : 0 ≤ stepSize N / (2 * Real.sqrt 2) := by
    have hh : 0 < stepSize N := stepSize_pos N
    positivity
  have hsq_le : ((stepSize N / (2 * Real.sqrt 2)) * gradNorm N u.toDh) ^ 2 ≤
      l2Norm N u.toDh ^ 2 := by
    rw [mul_pow, gradNorm_sq, l2Norm_sq, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    have hgrad := gradInner_le_l2Inner N u.toDh
    have hh : stepSize N ≠ 0 := stepSize_ne_zero N
    calc (stepSize N ^ 2 / ((2 : ℝ) ^ 2 * 2)) * gradInner N u.toDh u.toDh
        ≤ (stepSize N ^ 2 / 8) * ((8 / stepSize N ^ 2) * l2Inner N u.toDh u.toDh) := by
          have hcoef : (0 : ℝ) ≤ stepSize N ^ 2 / 8 := by positivity
          have h8 : ((2 : ℝ) ^ 2 * 2 : ℝ) = 8 := by norm_num
          rw [h8]
          exact mul_le_mul_of_nonneg_left hgrad hcoef
      _ = l2Inner N u.toDh u.toDh := by
          field_simp [hh]
  exact (sq_le_sq₀ (mul_nonneg hc (gradNorm_nonneg _ _)) (l2Norm_nonneg _ _)).mp hsq_le

private lemma d0h_telescope_x {N : ℕ} [NeZero N] (u : D0h N) (i j : Fin (N + 1)) :
    u (i, j) = stepSize N * ∑ k : Fin N,
      (if k.1 < i.1 then nablaXPos N u.toDh (k.castSucc, j) else 0) := by
  have hh : stepSize N ≠ 0 := stepSize_ne_zero N
  rcases i with ⟨m, hm⟩
  induction m with
  | zero =>
    have h0 : u ((0 : Fin (N + 1)), j) = 0 := d0h_eq_zero_x0 u j
    change u ((⟨0, hm⟩ : Fin (N + 1)), j) = _
    simp [h0]
  | succ m ih =>
    have hm_lt : m < N := by omega
    have ihm := ih (by omega)
    have hstep : u (⟨m + 1, hm⟩, j) - u (⟨m, by omega⟩, j) =
        stepSize N * nablaXPos N u.toDh (⟨m, by omega⟩, j) := by
      simp only [nablaXPos_apply, hm_lt, ↓reduceDIte, D0h.coe_toDh]
      have heq1 : (⟨m + 1, hm⟩ : Fin (N + 1)) = ⟨m + 1, by omega⟩ := rfl
      rw [heq1]
      field_simp [hh]
    have hsplit : ∑ k : Fin N,
        (if k.1 < m + 1 then nablaXPos N u.toDh (k.castSucc, j) else 0) =
        (∑ k : Fin N, (if k.1 < m then nablaXPos N u.toDh (k.castSucc, j) else 0)) +
          nablaXPos N u.toDh (⟨m, by omega⟩, j) := by
      have hterm : ∀ k : Fin N,
          (if k.1 < m + 1 then nablaXPos N u.toDh (k.castSucc, j) else 0) =
          (if k.1 < m then nablaXPos N u.toDh (k.castSucc, j) else 0) +
            (if k = ⟨m, hm_lt⟩ then nablaXPos N u.toDh (k.castSucc, j) else 0) := by
        intro k
        by_cases hkm : k.1 < m
        · have hne : k ≠ ⟨m, hm_lt⟩ := fun h ↦ by
            have := congrArg Fin.val h
            simp at this
            omega
          simp [hkm, hne, Nat.lt_succ_of_lt hkm]
        · by_cases hkeq : k = ⟨m, hm_lt⟩
          · subst hkeq
            simp
          · have hkn : ¬k.1 < m + 1 := by
              intro hlt
              apply hkeq
              ext
              dsimp
              omega
            simp [hkm, hkeq, hkn]
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_ite_eq' Finset.univ (⟨m, hm_lt⟩ : Fin N)]
      simp
    have hval : (⟨m + 1, hm⟩ : Fin (N + 1)).1 = m + 1 := rfl
    have hval0 : (⟨m, by omega⟩ : Fin (N + 1)).1 = m := rfl
    rw [hval, hsplit, mul_add]
    rw [hval0] at ihm
    linarith

/-- Discrete Poincaré inequality in `x`: `‖u‖_h ≤ ‖∇_{x+} u‖_h` for all `u : D0h N`. -/
theorem l2Norm_le_l2Norm_nablaXPos (N : ℕ) (u : D0h N) :
    l2Norm N u.toDh ≤ l2Norm N (nablaXPos N u.toDh) := by
  by_cases hN : N = 0
  · subst hN
    simp [l2Norm_def, l2Inner_def, stepSize_def]
  · have : NeZero N := ⟨hN⟩
    have hh : 0 < stepSize N := stepSize_pos N
    rw [l2Norm_def, l2Norm_def]
    refine Real.sqrt_le_sqrt ?_
    simp only [l2Inner_def]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hswap1 :
        ∑ x : Fin (N + 1), ∑ y : Fin (N + 1), u.toDh (x, y) * u.toDh (x, y) =
          ∑ y : Fin (N + 1), ∑ x : Fin (N + 1), u.toDh (x, y) * u.toDh (x, y) := Finset.sum_comm
    have hswap2 :
        ∑ x : Fin (N + 1), ∑ y : Fin (N + 1),
            nablaXPos N u.toDh (x, y) * nablaXPos N u.toDh (x, y) =
          ∑ y : Fin (N + 1), ∑ x : Fin (N + 1),
            nablaXPos N u.toDh (x, y) * nablaXPos N u.toDh (x, y) := Finset.sum_comm
    rw [hswap1, hswap2]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hpt : ∀ i : Fin (N + 1),
        u.toDh (i, j) * u.toDh (i, j) ≤
          stepSize N * ∑ k : Fin N, nablaXPos N u.toDh (k.castSucc, j) ^ 2 := by
      intro i
      rw [← sq, D0h.coe_toDh, d0h_telescope_x u i j, mul_pow]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
        (fun _ ↦ (1 : ℝ))
        (fun k : Fin N ↦ if k.1 < i.1 then nablaXPos N u.toDh (k.castSucc, j) else 0)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at hcs
      have hterm_le : ∑ k : Fin N,
          (if k.1 < i.1 then nablaXPos N u.toDh (k.castSucc, j) else 0) ^ 2 ≤
          ∑ k : Fin N, nablaXPos N u.toDh (k.castSucc, j) ^ 2 := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        split_ifs
        · exact le_rfl
        · simpa using sq_nonneg (nablaXPos N u.toDh (k.castSucc, j))
      calc stepSize N ^ 2 *
            (∑ k : Fin N, if k.1 < i.1 then nablaXPos N u.toDh (k.castSucc, j) else 0) ^ 2
          ≤ stepSize N ^ 2 * ((N : ℝ) * ∑ k : Fin N, nablaXPos N u.toDh (k.castSucc, j) ^ 2) :=
            mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_left hterm_le
              (Nat.cast_nonneg _))) (sq_nonneg _)
        _ = (stepSize N * (N : ℝ)) *
              (stepSize N * ∑ k : Fin N, nablaXPos N u.toDh (k.castSucc, j) ^ 2) := by ring
        _ = stepSize N * ∑ k : Fin N, nablaXPos N u.toDh (k.castSucc, j) ^ 2 := by
            rw [stepSize_mul_cast N, one_mul]
    have hL : ∑ i : Fin (N + 1), u.toDh (i, j) * u.toDh (i, j) =
        ∑ i : Fin N, u.toDh (i.castSucc, j) * u.toDh (i.castSucc, j) := by
      rw [Fin.sum_univ_castSucc]
      rw [D0h.coe_toDh, d0h_eq_zero_xN, mul_zero, add_zero]
    have hR : ∑ i : Fin (N + 1), nablaXPos N u.toDh (i, j) * nablaXPos N u.toDh (i, j) =
        ∑ k : Fin N, nablaXPos N u.toDh (k.castSucc, j) ^ 2 := by
      rw [Fin.sum_univ_castSucc]
      have hlast : nablaXPos N u.toDh (Fin.last N, j) = 0 := by simp [nablaXPos_apply]
      rw [hlast, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ (sq _).symm
    rw [hL, hR]
    calc ∑ i : Fin N, u.toDh (i.castSucc, j) * u.toDh (i.castSucc, j)
        ≤ ∑ _i : Fin N, (stepSize N * ∑ k : Fin N, nablaXPos N u.toDh (k.castSucc, j) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hpt i.castSucc
      _ = (N : ℝ) * (stepSize N * ∑ k : Fin N, nablaXPos N u.toDh (k.castSucc, j) ^ 2) := by
          simp
      _ = (stepSize N * (N : ℝ)) * ∑ k : Fin N, nablaXPos N u.toDh (k.castSucc, j) ^ 2 := by ring
      _ = ∑ k : Fin N, nablaXPos N u.toDh (k.castSucc, j) ^ 2 := by
          rw [stepSize_mul_cast N, one_mul]

/-- Sharp discrete Poincaré inequality `‖u‖_h ≤ ‖u‖_{∇,h}` on `D0h`. -/
theorem l2Norm_le_gradNorm (N : ℕ) (u : D0h N) :
    l2Norm N u.toDh ≤ gradNorm N u.toDh := by
  have hx := l2Norm_le_l2Norm_nablaXPos N u
  have hle : l2Norm N (nablaXPos N u.toDh) ≤ gradNorm N u.toDh := by
    rw [l2Norm_def, gradNorm_def]
    refine Real.sqrt_le_sqrt ?_
    rw [gradInner_def]
    linarith [l2Inner_self_nonneg N (nablaYPos N u.toDh)]
  exact hx.trans hle

/-- Discrete Poincaré inequality `‖u‖_h ≤ 2 ‖u‖_{∇,h}` on `D0h`. -/
theorem l2Norm_le_two_mul_gradNorm (N : ℕ) (u : D0h N) :
    l2Norm N u.toDh ≤ 2 * gradNorm N u.toDh := by
  linarith [l2Norm_le_gradNorm N u, gradNorm_nonneg N u.toDh]

/-- Equivalence of the discrete `L^2_h` and `H^1_0` gradient norms on `D0h` (`N ≥ 1`). -/
theorem discreteNormEquivalence (N : ℕ) [NeZero N] :
    ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∀ u : D0h N,
      c * gradNorm N u.toDh ≤ l2Norm N u.toDh ∧ l2Norm N u.toDh ≤ C * gradNorm N u.toDh := by
  refine ⟨stepSize N / (2 * Real.sqrt 2), 2, ?_, ?_, fun u ↦ ?_⟩
  · have hh : 0 < stepSize N := stepSize_pos N
    positivity
  · have hle : stepSize N ≤ 1 := by
      rw [stepSize_def]
      exact div_le_one_of_le₀ (by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos N))
        (Nat.cast_nonneg N)
    have hsqrt : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hc : stepSize N / (2 * Real.sqrt 2) < 1 / 2 := by
      calc stepSize N / (2 * Real.sqrt 2)
          ≤ 1 / (2 * Real.sqrt 2) :=
            div_le_div_of_nonneg_right hle (by positivity)
        _ < 1 / 2 := by
            rw [div_lt_div_iff_of_pos_left zero_lt_one (by positivity) two_pos]
            linarith
    linarith
  · exact ⟨gradNorm_le_l2Norm N u, l2Norm_le_two_mul_gradNorm N u⟩

/-- Linear coordinate function `ϕ(i, j) = i * h` in `Dh N`. -/
noncomputable def linearCoordX (N : ℕ) : Dh N :=
  ⟨fun p ↦ (p.1.1 : ℝ) * stepSize N⟩

theorem linearCoordX_def (N : ℕ) :
    linearCoordX N = ⟨fun p ↦ (p.1.1 : ℝ) * stepSize N⟩ := by rfl

@[simp]
lemma linearCoordX_apply (N : ℕ) (p : GridPt N) :
    linearCoordX N p = (p.1.1 : ℝ) * stepSize N := by rfl

/-- Discrepancy witness for the Poincaré proof sketch: for every `N ≥ 1`, `linearCoordX N` does
not belong to `d0hSubmodule N` because it evaluates to `1 ≠ 0` at `(Fin.last N, 0)`. -/
theorem not_mem_d0hSubmodule_linearCoordX (N : ℕ) [NeZero N] :
    linearCoordX N ∉ d0hSubmodule N := by
  intro hmem
  rw [mem_d0hSubmodule_iff] at hmem
  have hzero := hmem (Fin.last N, 0)
    ((isBoundaryIdx_iff N (Fin.last N, 0)).mpr (Or.inr (Or.inl rfl)))
  rw [linearCoordX_apply] at hzero
  have hcast : ((Fin.last N).1 : ℝ) * stepSize N = 1 := by
    rw [Fin.val_last, mul_comm, stepSize_mul_cast N]
  change ((Fin.last N).1 : ℝ) * stepSize N = 0 at hzero
  linarith

/-! ### Discrete five-point Laplacian -/

/-- Discrete five-point Laplacian `Δ_h` on `Dh N`, returning the centered second-difference sum at
interior grid indices and `0` on `∂Ω_h`. -/
noncomputable def discreteLaplacian (N : ℕ) : Dh N →ₗ[ℝ] Dh N where
  toFun u := ⟨fun p ↦
    if hp : isInteriorIdx N p then
      ((u (⟨p.1.1 + 1, by rw [isInteriorIdx_iff] at hp; omega⟩, p.2) - 2 * u p +
          u (⟨p.1.1 - 1, by rw [isInteriorIdx_iff] at hp; omega⟩, p.2)) +
        (u (p.1, ⟨p.2.1 + 1, by rw [isInteriorIdx_iff] at hp; omega⟩) - 2 * u p +
          u (p.1, ⟨p.2.1 - 1, by rw [isInteriorIdx_iff] at hp; omega⟩))) / stepSize N ^ 2
    else 0⟩
  map_add' u v := by
    ext p
    simp only [NumericalAnalysis.DiscreteL2Space.add_apply,
      NumericalAnalysis.DiscreteL2Space.mk_apply]
    split_ifs <;> ring
  map_smul' c u := by
    ext p
    simp only [NumericalAnalysis.DiscreteL2Space.smul_apply,
      NumericalAnalysis.DiscreteL2Space.mk_apply, RingHom.id_apply]
    split_ifs <;> ring

/-- Pointwise evaluation of `discreteLaplacian` at an interior grid point. -/
lemma discreteLaplacian_apply_interior {N : ℕ} (u : Dh N) {p : GridPt N}
    (hp : isInteriorIdx N p) :
    discreteLaplacian N u p =
      ((u (⟨p.1.1 + 1, by rw [isInteriorIdx_iff] at hp; omega⟩, p.2) - 2 * u p +
          u (⟨p.1.1 - 1, by rw [isInteriorIdx_iff] at hp; omega⟩, p.2)) +
        (u (p.1, ⟨p.2.1 + 1, by rw [isInteriorIdx_iff] at hp; omega⟩) - 2 * u p +
          u (p.1, ⟨p.2.1 - 1, by rw [isInteriorIdx_iff] at hp; omega⟩))) / stepSize N ^ 2 := by
  change (if hp' : isInteriorIdx N p then _ else 0) = _
  simp [hp]

/-- Pointwise evaluation of `discreteLaplacian` at a boundary grid point. -/
@[simp]
lemma discreteLaplacian_apply_boundary {N : ℕ} (u : Dh N) {p : GridPt N}
    (hp : ¬ isInteriorIdx N p) :
    discreteLaplacian N u p = 0 := by
  change (if hp' : isInteriorIdx N p then _ else 0) = 0
  simp [hp]

/-- Factored form `Δ_h = ∇_+ ∇_-` at every interior grid point. -/
theorem discreteLaplacian_eq_nablaPos_nablaNeg_interior {N : ℕ} (u : Dh N) {p : GridPt N}
    (hp : isInteriorIdx N p) :
    discreteLaplacian N u p =
      nablaXPos N (nablaXNeg N u) p + nablaYPos N (nablaYNeg N u) p := by
  have hp' := hp
  rw [isInteriorIdx_iff] at hp'
  rcases hp' with ⟨hx0, hxN, hy0, hyN⟩
  have hx : nablaXPos N (nablaXNeg N u) p =
      (u (⟨p.1.1 + 1, by omega⟩, p.2) - 2 * u p + u (⟨p.1.1 - 1, by omega⟩, p.2)) /
        stepSize N ^ 2 := by
    simp only [nablaXPos_apply, hxN, ↓reduceDIte]
    have h1 : 0 < (⟨p.1.1 + 1, by omega⟩ : Fin (N + 1)).1 := by simp
    simp only [nablaXNeg_apply, h1, ↓reduceDIte, hx0]
    have hpred : (⟨(⟨p.1.1 + 1, by omega⟩ : Fin (N + 1)).1 - 1, by omega⟩, p.2) = p := by
      ext <;> simp
    rw [hpred]
    ring
  have hy : nablaYPos N (nablaYNeg N u) p =
      (u (p.1, ⟨p.2.1 + 1, by omega⟩) - 2 * u p + u (p.1, ⟨p.2.1 - 1, by omega⟩)) /
        stepSize N ^ 2 := by
    simp only [nablaYPos_apply, hyN, ↓reduceDIte]
    have h2 : 0 < (⟨p.2.1 + 1, by omega⟩ : Fin (N + 1)).1 := by simp
    simp only [nablaYNeg_apply, h2, ↓reduceDIte, hy0]
    have hpred : (p.1, ⟨(⟨p.2.1 + 1, by omega⟩ : Fin (N + 1)).1 - 1, by omega⟩) = p := by
      ext <;> simp
    rw [hpred]
    ring
  rw [discreteLaplacian_apply_interior u hp, hx, hy, add_div]

/-- Factored form `Δ_h = ∇_- ∇_+` at every interior grid point. -/
theorem discreteLaplacian_eq_nablaNeg_nablaPos_interior {N : ℕ} (u : Dh N) {p : GridPt N}
    (hp : isInteriorIdx N p) :
    discreteLaplacian N u p =
      nablaXNeg N (nablaXPos N u) p + nablaYNeg N (nablaYPos N u) p := by
  have hp' := hp
  rw [isInteriorIdx_iff] at hp'
  rcases hp' with ⟨hx0, hxN, hy0, hyN⟩
  have hx : nablaXNeg N (nablaXPos N u) p =
      (u (⟨p.1.1 + 1, by omega⟩, p.2) - 2 * u p + u (⟨p.1.1 - 1, by omega⟩, p.2)) /
        stepSize N ^ 2 := by
    simp only [nablaXNeg_apply, hx0, ↓reduceDIte]
    have h1 : (⟨p.1.1 - 1, by omega⟩ : Fin (N + 1)).1 < N := by simp; omega
    simp only [nablaXPos_apply, hxN, ↓reduceDIte, h1]
    have hsucc : (⟨(⟨p.1.1 - 1, by omega⟩ : Fin (N + 1)).1 + 1, by omega⟩, p.2) = p := by
      ext
      · dsimp
        omega
      · rfl
    rw [hsucc]
    ring
  have hy : nablaYNeg N (nablaYPos N u) p =
      (u (p.1, ⟨p.2.1 + 1, by omega⟩) - 2 * u p + u (p.1, ⟨p.2.1 - 1, by omega⟩)) /
        stepSize N ^ 2 := by
    simp only [nablaYNeg_apply, hy0, ↓reduceDIte]
    have h2 : (⟨p.2.1 - 1, by omega⟩ : Fin (N + 1)).1 < N := by simp; omega
    simp only [nablaYPos_apply, hyN, ↓reduceDIte, h2]
    have hsucc : (p.1, ⟨(⟨p.2.1 - 1, by omega⟩ : Fin (N + 1)).1 + 1, by omega⟩) = p := by
      ext
      · rfl
      · dsimp
        omega
    rw [hsucc]
    ring
  rw [discreteLaplacian_apply_interior u hp, hx, hy, add_div]

/-- Integration by parts for the discrete Laplacian on `D0h`:
`(-Δ_h u, v)_h = (u, v)_{∇,h}`. -/
theorem l2Inner_neg_discreteLaplacian_d0h (N : ℕ) (u v : D0h N) :
    l2Inner N (-discreteLaplacian N u.toDh) v.toDh = gradInner N u.toDh v.toDh := by
  have hneg : l2Inner N (-discreteLaplacian N u.toDh) v.toDh =
      -l2Inner N (discreteLaplacian N u.toDh) v.toDh := by
    have heq : -discreteLaplacian N u.toDh = (-1 : ℝ) • discreteLaplacian N u.toDh := by
      ext p
      simp
    rw [heq, l2Inner_smul_left]
    ring
  have hsplit : l2Inner N (discreteLaplacian N u.toDh) v.toDh =
      l2Inner N (nablaXPos N (nablaXNeg N u.toDh)) v.toDh +
        l2Inner N (nablaYPos N (nablaYNeg N u.toDh)) v.toDh := by
    rw [← l2Inner_add_left]
    simp only [l2Inner_def]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : isInteriorIdx N p
    · rw [discreteLaplacian_eq_nablaPos_nablaNeg_interior u.toDh hp]
      simp [NumericalAnalysis.DiscreteL2Space.add_apply]
    · have hv : v.toDh p = 0 :=
        v.eq_zero_of_isBoundaryIdx ((not_isInteriorIdx_iff_isBoundaryIdx p).mp hp)
      simp [hv]
  rw [hneg, hsplit, l2Inner_nablaXPos_d0h_right, l2Inner_nablaYPos_d0h_right, gradInner_eq_neg]
  ring

end

end Papers.arxiv_2401_02300

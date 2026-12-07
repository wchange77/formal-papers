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

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2310_04998.MimeticOperators4

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor

/-!
# Fourth-Order Polynomial Exactness and Truncation Error Bounds for Mimetic Operators

This module formalizes fourth-order polynomial exactness and $\mathcal{O}(h^4)$ Taylor
truncation error bounds for the fourth-order Castillo–Grone / Corbino–Castillo staggered
divergence (`corbinoDiv4`) and gradient (`corbinoGrad4`) operators from Section 2 ("Mimetic
Discretization Methods", Eq. 6) of Srinivasan and Castillo, *High Order Mimetic Symplectic Methods
For Hamiltonian Systems* (`arXiv:2310.04998v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2310.04998».corbinoDiv4_mulVec_poly4`
- `Papers.«arxiv-2310.04998».corbinoGrad4_mulVec_poly4`
- `Papers.«arxiv-2310.04998».corbinoDiv4_trunc_bound`
- `Papers.«arxiv-2310.04998».corbinoGrad4_trunc_bound`

## Source correspondence

- `SymplecticMethods_Report.tex`, Section 2 ("Mimetic Discretization Methods", lines 133–136,
  Eq. 6).
-/

public section

namespace Papers.arxiv_2310_04998

open Set Filter Matrix Polynomial
open scoped Topology

/-! ### Fourth-Order Polynomial Exactness and Taylor Truncation Bounds -/

private theorem corbinoDiv4_mulVec_monomial_left {N : ℕ} (hN : 8 ≤ N) {d : ℕ} (hd : d ≤ 4) :
    (corbinoDiv4 N *ᵥ fun j ↦ (gridNode N j) ^ d) ⟨0, by omega⟩ =
      ((X ^ d : ℝ[X]).derivative).eval (cellCenter N ⟨0, by omega⟩) := by
  have hmul : (N : ℝ) * gridStep N = 1 := mul_gridStep_cancel (by omega)
  rw [Matrix.mulVec, dotProduct]
  have hsum6 : (∑ j : Fin (N + 1), corbinoDiv4 N ⟨0, by omega⟩ j * (gridNode N j) ^ d) =
      ∑ c : Fin 6, corbinoDiv4 N ⟨0, by omega⟩ ⟨c.1, by omega⟩ *
        (gridNode N ⟨c.1, by omega⟩) ^ d := by
    let g : ℕ → ℝ := fun m ↦
      if hm : m < N + 1 then corbinoDiv4 N ⟨0, by omega⟩ ⟨m, hm⟩ *
        (gridNode N ⟨m, hm⟩) ^ d else 0
    have hg : ∀ m (hm : m < N + 1), g m =
        corbinoDiv4 N ⟨0, by omega⟩ ⟨m, hm⟩ * (gridNode N ⟨m, hm⟩) ^ d := fun m hm ↦ dite_eq_left hm
    trans ∑ m ∈ Finset.range (N + 1), g m
    · rw [Finset.sum_fin_eq_sum_range]
    · have hsplit : Finset.range (N + 1) = Finset.range 6 ∪ Finset.Ico 6 (N + 1) := by
        ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range 6) (Finset.Ico 6 (N + 1)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
      have hzero : ∑ m ∈ Finset.Ico 6 (N + 1), g m = 0 := by
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        simp only [Finset.mem_Ico] at hm
        rw [hg m hm.2, corbinoDiv4_apply]
        simp [corbinoDiv4Row0_eq_zero_of_ge hm.1]
      rw [hsplit, Finset.sum_union hdisj, hzero, add_zero, ← Fin.sum_univ_eq_sum_range g 6]
      exact Finset.sum_congr rfl fun c _ ↦ hg c.1 (by omega)
  rw [hsum6]
  cases d with
  | zero =>
    simp only [pow_zero, mul_one, derivative_one, eval_zero, corbinoDiv4_apply, ↓reduceIte]
    rw [← Finset.mul_sum, Fin.sum_univ_six]
    norm_num [corbinoDiv4Row0_def]
  | succ m =>
    have hm4 : m < 4 := by omega
    have hterm : ∀ c : Fin 6,
        corbinoDiv4 N ⟨0, by omega⟩ ⟨c.1, by omega⟩ * (gridNode N ⟨c.1, by omega⟩) ^ (m + 1) =
          (corbinoDiv4Row0 c.1 * (c.1 : ℝ) ^ (m + 1)) * (gridStep N) ^ m := by
      intro c
      rw [corbinoDiv4_apply, gridNode_def]
      simp only [↓reduceIte]
      calc (N : ℝ) * corbinoDiv4Row0 c.1 * ((c.1 : ℝ) * gridStep N) ^ (m + 1)
        _ = ((N : ℝ) * gridStep N) *
              ((corbinoDiv4Row0 c.1 * (c.1 : ℝ) ^ (m + 1)) * (gridStep N) ^ m) := by ring
        _ = (corbinoDiv4Row0 c.1 * (c.1 : ℝ) ^ (m + 1)) * (gridStep N) ^ m := by
          rw [hmul, one_mul]
    simp_rw [hterm]
    rw [← Finset.sum_mul]
    simp only [derivative_X_pow, eval_mul, eval_C, eval_X_pow,
      cellCenter_def, Nat.cast_zero, zero_add, mul_pow, Nat.add_sub_cancel]
    have hcoeff : (∑ c : Fin 6, corbinoDiv4Row0 c.1 * (c.1 : ℝ) ^ (m + 1)) =
        ((m + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ m := by
      rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl <;>
        norm_num [Fin.sum_univ_six, corbinoDiv4Row0_def]
    rw [hcoeff]
    ring

private theorem corbinoDiv4_mulVec_monomial_interior {N : ℕ} (hN : 8 ≤ N)
    {i : Fin N} (hi0 : 0 < i.1) (hiN : i.1 < N - 1) {d : ℕ} (hd : d ≤ 4) :
    (corbinoDiv4 N *ᵥ fun j ↦ (gridNode N j) ^ d) i =
      ((X ^ d : ℝ[X]).derivative).eval (cellCenter N i) := by
  have hmul : (N : ℝ) * gridStep N = 1 := mul_gridStep_cancel (by omega)
  let j0 : Fin (N + 1) := ⟨i.1 - 1, by omega⟩
  let j1 : Fin (N + 1) := ⟨i.1, by omega⟩
  let j2 : Fin (N + 1) := ⟨i.1 + 1, by omega⟩
  let j3 : Fin (N + 1) := ⟨i.1 + 2, by omega⟩
  have hsupp : ∀ j : Fin (N + 1), j ≠ j0 → j ≠ j1 → j ≠ j2 → j ≠ j3 →
      corbinoDiv4 N i j * (gridNode N j) ^ d = 0 := by
    intro j h0 h1 h2 h3
    have hv0 : j.1 + 1 ≠ i.1 := fun h ↦ h0 (Fin.ext (by simp [j0]; omega))
    have hv1 : j.1 ≠ i.1 := fun h ↦ h1 (Fin.ext (by simp [j1]; omega))
    have hv2 : j.1 ≠ i.1 + 1 := fun h ↦ h2 (Fin.ext (by simp [j2]; omega))
    have hv3 : j.1 ≠ i.1 + 2 := fun h ↦ h3 (Fin.ext (by simp [j3]; omega))
    rw [corbinoDiv4_apply]
    simp [Nat.ne_of_gt hi0, Nat.ne_of_lt hiN, staggeredInterior4_def, hv0, hv1, hv2, hv3]
  have hsum4 : (corbinoDiv4 N *ᵥ fun j ↦ (gridNode N j) ^ d) i =
      (N : ℝ) * ((1 / 24 : ℝ) * (gridNode N j0) ^ d + (-9 / 8 : ℝ) * (gridNode N j1) ^ d +
        (9 / 8 : ℝ) * (gridNode N j2) ^ d + (-1 / 24 : ℝ) * (gridNode N j3) ^ d) := by
    rw [Matrix.mulVec, dotProduct]
    have hsplit : (∑ j : Fin (N + 1), corbinoDiv4 N i j * (gridNode N j) ^ d) =
        corbinoDiv4 N i j0 * (gridNode N j0) ^ d + corbinoDiv4 N i j1 * (gridNode N j1) ^ d +
        corbinoDiv4 N i j2 * (gridNode N j2) ^ d + corbinoDiv4 N i j3 * (gridNode N j3) ^ d := by
      have hne01 : j0 ≠ j1 := by intro h; have := congrArg Fin.val h; dsimp [j0, j1] at this; omega
      have hne02 : j0 ≠ j2 := by intro h; have := congrArg Fin.val h; dsimp [j0, j2] at this; omega
      have hne03 : j0 ≠ j3 := by intro h; have := congrArg Fin.val h; dsimp [j0, j3] at this; omega
      have hne12 : j1 ≠ j2 := by intro h; have := congrArg Fin.val h; dsimp [j1, j2] at this; omega
      have hne13 : j1 ≠ j3 := by intro h; have := congrArg Fin.val h; dsimp [j1, j3] at this; omega
      have hne23 : j2 ≠ j3 := by intro h; have := congrArg Fin.val h; dsimp [j2, j3] at this; omega
      rw [← Finset.add_sum_erase (f := fun j ↦ corbinoDiv4 N i j * (gridNode N j) ^ d)
          _ (Finset.mem_univ j0),
        ← Finset.add_sum_erase (f := fun j ↦ corbinoDiv4 N i j * (gridNode N j) ^ d) _
          (Finset.mem_erase.mpr ⟨hne01.symm, Finset.mem_univ j1⟩),
        ← Finset.add_sum_erase (f := fun j ↦ corbinoDiv4 N i j * (gridNode N j) ^ d) _
          (Finset.mem_erase.mpr ⟨hne12.symm,
            Finset.mem_erase.mpr ⟨hne02.symm, Finset.mem_univ j2⟩⟩),
        ← Finset.add_sum_erase (f := fun j ↦ corbinoDiv4 N i j * (gridNode N j) ^ d) _
          (Finset.mem_erase.mpr ⟨hne23.symm,
            Finset.mem_erase.mpr ⟨hne13.symm,
              Finset.mem_erase.mpr ⟨hne03.symm, Finset.mem_univ j3⟩⟩⟩)]
      have hrest : ∑ x ∈ (((Finset.univ.erase j0).erase j1).erase j2).erase j3,
          corbinoDiv4 N i x * (gridNode N x) ^ d = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        simp only [Finset.mem_erase] at hx
        exact hsupp x hx.2.2.2.1 hx.2.2.1 hx.2.1 hx.1
      rw [hrest, add_zero]
      ring
    rw [hsplit]
    have e0 : corbinoDiv4 N i j0 = (N : ℝ) * (1 / 24) := by
      rw [corbinoDiv4_apply]
      have h1 : i.1 - 1 + 1 = i.1 := Nat.sub_add_cancel hi0
      simp [Nat.ne_of_gt hi0, Nat.ne_of_lt hiN, staggeredInterior4_def, j0, h1]
    have e1 : corbinoDiv4 N i j1 = (N : ℝ) * (-9 / 8) := by
      rw [corbinoDiv4_apply]
      simp [Nat.ne_of_gt hi0, Nat.ne_of_lt hiN, staggeredInterior4_def, j1]
    have e2 : corbinoDiv4 N i j2 = (N : ℝ) * (9 / 8) := by
      rw [corbinoDiv4_apply]
      have hne2 : i.1 + 1 + 1 ≠ i.1 := by omega
      simp [Nat.ne_of_gt hi0, Nat.ne_of_lt hiN, staggeredInterior4_def, j2, hne2]
    have e3 : corbinoDiv4 N i j3 = (N : ℝ) * (-1 / 24) := by
      rw [corbinoDiv4_apply]
      have hne3 : i.1 + 2 + 1 ≠ i.1 := by omega
      simp [Nat.ne_of_gt hi0, Nat.ne_of_lt hiN, staggeredInterior4_def, j3, hne3]
    rw [e0, e1, e2, e3]
    ring
  rw [hsum4]
  have g0 : gridNode N j0 = ((i.1 : ℝ) - 1) * gridStep N := by
    rw [gridNode_def]; simp only [j0, Nat.cast_sub hi0, Nat.cast_one]
  have g1 : gridNode N j1 = (i.1 : ℝ) * gridStep N := by rw [gridNode_def]
  have g2 : gridNode N j2 = ((i.1 : ℝ) + 1) * gridStep N := by
    rw [gridNode_def]; simp only [j2, Nat.cast_add, Nat.cast_one]
  have g3 : gridNode N j3 = ((i.1 : ℝ) + 2) * gridStep N := by
    rw [gridNode_def]; simp only [j3, Nat.cast_add, Nat.cast_ofNat]
  rw [g0, g1, g2, g3]
  cases d with
  | zero =>
    simp only [pow_zero, derivative_one, eval_zero]
    ring
  | succ m =>
    have hm4 : m < 4 := by omega
    simp only [derivative_X_pow, eval_mul, eval_C, eval_X_pow, cellCenter_def, mul_pow,
      Nat.add_sub_cancel]
    have hpoly : (1 / 24 : ℝ) * ((i.1 : ℝ) - 1) ^ (m + 1) +
        (-9 / 8 : ℝ) * (i.1 : ℝ) ^ (m + 1) +
        (9 / 8 : ℝ) * ((i.1 : ℝ) + 1) ^ (m + 1) +
        (-1 / 24 : ℝ) * ((i.1 : ℝ) + 2) ^ (m + 1) =
        ((m + 1 : ℕ) : ℝ) * ((i.1 : ℝ) + 1 / 2) ^ m := by
      rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl <;>
        norm_num <;> ring
    calc (N : ℝ) * ((1 / 24 : ℝ) * (((i.1 : ℝ) - 1) ^ (m + 1) * (gridStep N) ^ (m + 1)) +
          (-9 / 8 : ℝ) * ((i.1 : ℝ) ^ (m + 1) * (gridStep N) ^ (m + 1)) +
          (9 / 8 : ℝ) * (((i.1 : ℝ) + 1) ^ (m + 1) * (gridStep N) ^ (m + 1)) +
          (-1 / 24 : ℝ) * (((i.1 : ℝ) + 2) ^ (m + 1) * (gridStep N) ^ (m + 1)))
      _ = ((N : ℝ) * gridStep N) *
            (((1 / 24 : ℝ) * ((i.1 : ℝ) - 1) ^ (m + 1) +
              (-9 / 8 : ℝ) * (i.1 : ℝ) ^ (m + 1) +
              (9 / 8 : ℝ) * ((i.1 : ℝ) + 1) ^ (m + 1) +
              (-1 / 24 : ℝ) * ((i.1 : ℝ) + 2) ^ (m + 1)) * (gridStep N) ^ m) := by ring
      _ = ((m + 1 : ℕ) : ℝ) * (((i.1 : ℝ) + 1 / 2) ^ m * (gridStep N) ^ m) := by
        rw [hmul, one_mul, hpoly]; ring

private theorem eval_range_sum (n : ℕ) (g : ℕ → ℝ[X]) (x : ℝ) :
    (∑ i ∈ Finset.range n, g i).eval x = ∑ i ∈ Finset.range n, (g i).eval x :=
  map_sum (evalRingHom x) g _

/-- Fourth-order polynomial exactness of `corbinoDiv4`: for every $N \ge 8$ and every polynomial
$p \in \mathbb{R}[X]$ of degree at most $4$, $\mathbf{D}_4$ reproduces $p'$ at all cell centers
$\mathcal{C}_i$, including both boundary closure layers. -/
theorem corbinoDiv4_mulVec_poly4 {N : ℕ} (hN : 8 ≤ N) (p : ℝ[X]) (hp : p.natDegree ≤ 4)
    (i : Fin N) :
    (corbinoDiv4 N *ᵥ fun j ↦ p.eval (gridNode N j)) i = p.derivative.eval (cellCenter N i) := by
  have hlin : ∀ (q : ℝ[X]), q.natDegree ≤ 4 →
      (corbinoDiv4 N *ᵥ fun j ↦ q.eval (gridNode N j)) ⟨0, by omega⟩ =
        q.derivative.eval (cellCenter N ⟨0, by omega⟩) ∧
      (0 < i.1 → i.1 < N - 1 →
        (corbinoDiv4 N *ᵥ fun j ↦ q.eval (gridNode N j)) i =
          q.derivative.eval (cellCenter N i)) := by
    intro q hq
    rw [Polynomial.as_sum_range' q 5 (Nat.lt_succ_of_le hq)]
    simp only [eval_range_sum, eval_monomial, derivative_sum, derivative_monomial]
    constructor
    · simp only [Matrix.mulVec, dotProduct]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd4 : d ≤ 4 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      have hmon := corbinoDiv4_mulVec_monomial_left hN hd4
      simp only [Matrix.mulVec, dotProduct, derivative_X_pow, eval_mul, eval_C,
        eval_X_pow] at hmon
      calc (∑ j : Fin (N + 1), corbinoDiv4 N ⟨0, by omega⟩ j *
              (q.coeff d * (gridNode N j) ^ d))
        _ = q.coeff d *
              ∑ j : Fin (N + 1), corbinoDiv4 N ⟨0, by omega⟩ j * (gridNode N j) ^ d := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
        _ = q.coeff d * (d : ℝ) * cellCenter N ⟨0, by omega⟩ ^ (d - 1) := by rw [hmon]; ring
    · intro hi0 hiN
      simp only [Matrix.mulVec, dotProduct]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd4 : d ≤ 4 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      have hmon := corbinoDiv4_mulVec_monomial_interior hN hi0 hiN hd4
      simp only [Matrix.mulVec, dotProduct, derivative_X_pow, eval_mul, eval_C,
        eval_X_pow] at hmon
      calc (∑ j : Fin (N + 1), corbinoDiv4 N i j * (q.coeff d * (gridNode N j) ^ d))
        _ = q.coeff d * ∑ j : Fin (N + 1), corbinoDiv4 N i j * (gridNode N j) ^ d := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
        _ = q.coeff d * (d : ℝ) * cellCenter N i ^ (d - 1) := by rw [hmon]; ring
  by_cases hi0 : i.1 = 0
  · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
    rw [hi_eq]
    exact (hlin p hp).1
  · by_cases hiN : i.1 = N - 1
    · let r : ℝ[X] := C 1 - X
      let q : ℝ[X] := p.comp r
      have hr_deg : r.natDegree ≤ 1 := by
        dsimp [r]; exact le_trans (natDegree_sub_le _ _) (by simp)
      have hq_deg : q.natDegree ≤ 4 :=
        le_trans natDegree_comp_le (by nlinarith)
      have hmul : (N : ℝ) * gridStep N = 1 := mul_gridStep_cancel (by omega)
      have hnode_rev : ∀ j : Fin (N + 1),
          p.eval (gridNode N ⟨N - j.1, by omega⟩) = q.eval (gridNode N j) := by
        intro j
        have h1 : gridNode N ⟨N - j.1, by omega⟩ = 1 - gridNode N j := by
          rw [gridNode_def, gridNode_def]
          simp only [Nat.cast_sub (Nat.le_of_lt_succ j.isLt)]
          linear_combination hmul
        simp [q, r, eval_comp, h1]
      have hrow_rev : (corbinoDiv4 N *ᵥ fun j ↦ p.eval (gridNode N j)) i =
          -(corbinoDiv4 N *ᵥ fun j ↦ q.eval (gridNode N j)) ⟨0, by omega⟩ := by
        simp only [Matrix.mulVec, dotProduct]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_bij (fun (j : Fin (N + 1)) _ ↦ ⟨N - j.1, by omega⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun j1 _ j2 _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          (fun j _ ↦ ⟨⟨N - j.1, by omega⟩, Finset.mem_univ _,
            Fin.ext (by dsimp; omega)⟩)
          (fun j _ ↦ ?_)
        have hi_rev : (⟨N - 1 - (⟨0, by omega⟩ : Fin N).1, by omega⟩ : Fin N) = i :=
          Fin.ext (by dsimp; omega)
        have hd := corbinoDiv4_rev hN ⟨0, by omega⟩ j
        rw [hi_rev] at hd
        have hev := hnode_rev ⟨N - j.1, by omega⟩
        have hj_inv : (⟨N - (N - j.1), by omega⟩ : Fin (N + 1)) = j :=
          Fin.ext (by dsimp; omega)
        rw [hj_inv] at hev
        rw [hd, hev]
        ring
      have hcenter_rev : 1 - cellCenter N ⟨0, by omega⟩ = cellCenter N i := by
        rw [cellCenter_def, cellCenter_def, hiN]
        have hN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [hN1]
        linear_combination -hmul
      have hq_deriv : q.derivative.eval (cellCenter N ⟨0, by omega⟩) =
          -p.derivative.eval (cellCenter N i) := by
        have hder : q.derivative = r.derivative * (p.derivative.comp r) :=
          derivative_comp (p := p) (q := r)
        have hr_der : r.derivative = -1 := by simp [r]
        rw [hder, hr_der, eval_mul, eval_comp, eval_neg, eval_one]
        have hr_eval : r.eval (cellCenter N ⟨0, by omega⟩) = cellCenter N i := by
          dsimp [r]; rw [eval_sub, eval_C, eval_X]; exact hcenter_rev
        rw [hr_eval]
        ring
      rw [hrow_rev, (hlin q hq_deg).1, hq_deriv, neg_neg]
    · exact (hlin p hp).2 (Nat.pos_of_ne_zero hi0) (by have := i.isLt; omega)

private noncomputable def gradNodePos0 (c : ℕ) : ℝ :=
  if c = 0 then 0 else (c : ℝ) - 1 / 2

private theorem extCellNode_eq_gradNodePos0 {N : ℕ} (hN : 8 ≤ N) {c : ℕ} (hc : c < 6) :
    extCellNode N ⟨c, by omega⟩ = gradNodePos0 c * gridStep N := by
  rw [extCellNode_def]
  by_cases hc0 : c = 0
  · simp [hc0, gradNodePos0]
  · have hcN : c ≠ N + 1 := by omega
    have hc1 : 1 ≤ c := Nat.pos_of_ne_zero hc0
    simp only [hc0, hcN, ↓reduceIte, gradNodePos0, Nat.cast_sub hc1, Nat.cast_one]
    ring

private theorem corbinoGrad4_mulVec_monomial_row0 {N : ℕ} (hN : 8 ≤ N) {d : ℕ} (hd : d ≤ 4) :
    (corbinoGrad4 N *ᵥ fun k ↦ (extCellNode N k) ^ d) ⟨0, by omega⟩ =
      ((X ^ d : ℝ[X]).derivative).eval (gridNode N ⟨0, by omega⟩) := by
  have hmul : (N : ℝ) * gridStep N = 1 := mul_gridStep_cancel (by omega)
  rw [Matrix.mulVec, dotProduct]
  have hsum6 : (∑ k : Fin (N + 2), corbinoGrad4 N ⟨0, by omega⟩ k * (extCellNode N k) ^ d) =
      ∑ c : Fin 6, corbinoGrad4 N ⟨0, by omega⟩ ⟨c.1, by omega⟩ *
        (extCellNode N ⟨c.1, by omega⟩) ^ d := by
    let g : ℕ → ℝ := fun m ↦
      if hm : m < N + 2 then corbinoGrad4 N ⟨0, by omega⟩ ⟨m, hm⟩ *
        (extCellNode N ⟨m, hm⟩) ^ d else 0
    have hg : ∀ m (hm : m < N + 2), g m =
        corbinoGrad4 N ⟨0, by omega⟩ ⟨m, hm⟩ * (extCellNode N ⟨m, hm⟩) ^ d :=
      fun m hm ↦ dite_eq_left hm
    trans ∑ m ∈ Finset.range (N + 2), g m
    · rw [Finset.sum_fin_eq_sum_range]
    · have hsplit : Finset.range (N + 2) = Finset.range 6 ∪ Finset.Ico 6 (N + 2) := by
        ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range 6) (Finset.Ico 6 (N + 2)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
      have hzero : ∑ m ∈ Finset.Ico 6 (N + 2), g m = 0 := by
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        simp only [Finset.mem_Ico] at hm
        rw [hg m hm.2, corbinoGrad4_apply]
        simp [corbinoGrad4Row0_eq_zero_of_ge hm.1]
      rw [hsplit, Finset.sum_union hdisj, hzero, add_zero, ← Fin.sum_univ_eq_sum_range g 6]
      exact Finset.sum_congr rfl fun c _ ↦ hg c.1 (by omega)
  rw [hsum6]
  cases d with
  | zero =>
    simp only [pow_zero, mul_one, derivative_one, eval_zero, corbinoGrad4_apply, ↓reduceIte]
    rw [← Finset.mul_sum, Fin.sum_univ_six]
    norm_num [corbinoGrad4Row0_def]
  | succ m =>
    have hm4 : m < 4 := by omega
    have hterm : ∀ c : Fin 6,
        corbinoGrad4 N ⟨0, by omega⟩ ⟨c.1, by omega⟩ * (extCellNode N ⟨c.1, by omega⟩) ^ (m + 1) =
          (corbinoGrad4Row0 c.1 * (gradNodePos0 c.1) ^ (m + 1)) * (gridStep N) ^ m := by
      intro c
      rw [corbinoGrad4_apply, extCellNode_eq_gradNodePos0 hN c.isLt]
      simp only [↓reduceIte]
      calc (N : ℝ) * corbinoGrad4Row0 c.1 * (gradNodePos0 c.1 * gridStep N) ^ (m + 1)
        _ = ((N : ℝ) * gridStep N) *
              ((corbinoGrad4Row0 c.1 * (gradNodePos0 c.1) ^ (m + 1)) * (gridStep N) ^ m) := by
          ring
        _ = (corbinoGrad4Row0 c.1 * (gradNodePos0 c.1) ^ (m + 1)) * (gridStep N) ^ m := by
          rw [hmul, one_mul]
    simp_rw [hterm]
    rw [← Finset.sum_mul]
    simp only [derivative_X_pow, eval_mul, eval_C, eval_X_pow, gridNode_def,
      Nat.cast_zero, zero_mul, Nat.add_sub_cancel]
    have hcoeff : (∑ c : Fin 6, corbinoGrad4Row0 c.1 * (gradNodePos0 c.1) ^ (m + 1)) =
        ((m + 1 : ℕ) : ℝ) * (0 : ℝ) ^ m := by
      rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl <;>
        norm_num [Fin.sum_univ_six, corbinoGrad4Row0_def, gradNodePos0]
    rw [hcoeff]
    cases m with
    | zero => simp
    | succ m' => simp [zero_pow (Nat.succ_ne_zero m')]

private theorem corbinoGrad4_mulVec_monomial_row1 {N : ℕ} (hN : 8 ≤ N) {d : ℕ} (hd : d ≤ 4) :
    (corbinoGrad4 N *ᵥ fun k ↦ (extCellNode N k) ^ d) ⟨1, by omega⟩ =
      ((X ^ d : ℝ[X]).derivative).eval (gridNode N ⟨1, by omega⟩) := by
  have hmul : (N : ℝ) * gridStep N = 1 := mul_gridStep_cancel (by omega)
  rw [Matrix.mulVec, dotProduct]
  have hsum5 : (∑ k : Fin (N + 2), corbinoGrad4 N ⟨1, by omega⟩ k * (extCellNode N k) ^ d) =
      ∑ c : Fin 5, corbinoGrad4 N ⟨1, by omega⟩ ⟨c.1, by omega⟩ *
        (extCellNode N ⟨c.1, by omega⟩) ^ d := by
    let g : ℕ → ℝ := fun m ↦
      if hm : m < N + 2 then corbinoGrad4 N ⟨1, by omega⟩ ⟨m, hm⟩ *
        (extCellNode N ⟨m, hm⟩) ^ d else 0
    have hg : ∀ m (hm : m < N + 2), g m =
        corbinoGrad4 N ⟨1, by omega⟩ ⟨m, hm⟩ * (extCellNode N ⟨m, hm⟩) ^ d :=
      fun m hm ↦ dite_eq_left hm
    trans ∑ m ∈ Finset.range (N + 2), g m
    · rw [Finset.sum_fin_eq_sum_range]
    · have hsplit : Finset.range (N + 2) = Finset.range 5 ∪ Finset.Ico 5 (N + 2) := by
        ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range 5) (Finset.Ico 5 (N + 2)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
      have hzero : ∑ m ∈ Finset.Ico 5 (N + 2), g m = 0 := by
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        simp only [Finset.mem_Ico] at hm
        rw [hg m hm.2, corbinoGrad4_apply]
        simp [corbinoGrad4Row1_eq_zero_of_ge hm.1]
      rw [hsplit, Finset.sum_union hdisj, hzero, add_zero, ← Fin.sum_univ_eq_sum_range g 5]
      exact Finset.sum_congr rfl fun c _ ↦ hg c.1 (by omega)
  rw [hsum5]
  cases d with
  | zero =>
    simp only [pow_zero, mul_one, derivative_one, eval_zero, corbinoGrad4_apply, ↓reduceIte,
      one_ne_zero]
    rw [← Finset.mul_sum, Fin.sum_univ_five]
    norm_num [corbinoGrad4Row1_def]
  | succ m =>
    have hm4 : m < 4 := by omega
    have hterm : ∀ c : Fin 5,
        corbinoGrad4 N ⟨1, by omega⟩ ⟨c.1, by omega⟩ * (extCellNode N ⟨c.1, by omega⟩) ^ (m + 1) =
          (corbinoGrad4Row1 c.1 * (gradNodePos0 c.1) ^ (m + 1)) * (gridStep N) ^ m := by
      intro c
      rw [corbinoGrad4_apply, extCellNode_eq_gradNodePos0 hN (by omega)]
      simp only [↓reduceIte, one_ne_zero]
      calc (N : ℝ) * corbinoGrad4Row1 c.1 * (gradNodePos0 c.1 * gridStep N) ^ (m + 1)
        _ = ((N : ℝ) * gridStep N) *
              ((corbinoGrad4Row1 c.1 * (gradNodePos0 c.1) ^ (m + 1)) * (gridStep N) ^ m) := by
          ring
        _ = (corbinoGrad4Row1 c.1 * (gradNodePos0 c.1) ^ (m + 1)) * (gridStep N) ^ m := by
          rw [hmul, one_mul]
    simp_rw [hterm]
    rw [← Finset.sum_mul]
    simp only [derivative_X_pow, eval_mul, eval_C, eval_X_pow, gridNode_def,
      Nat.cast_one, one_mul, Nat.add_sub_cancel]
    have hcoeff : (∑ c : Fin 5, corbinoGrad4Row1 c.1 * (gradNodePos0 c.1) ^ (m + 1)) =
        ((m + 1 : ℕ) : ℝ) * (1 : ℝ) ^ m := by
      rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl <;>
        norm_num [Fin.sum_univ_five, corbinoGrad4Row1_def, gradNodePos0]
    rw [hcoeff]
    ring

private theorem corbinoGrad4_mulVec_monomial_interior {N : ℕ} (hN : 8 ≤ N)
    {j : Fin (N + 1)} (hjL : 2 ≤ j.1) (hjR : j.1 ≤ N - 2) {d : ℕ} (hd : d ≤ 4) :
    (corbinoGrad4 N *ᵥ fun k ↦ (extCellNode N k) ^ d) j =
      ((X ^ d : ℝ[X]).derivative).eval (gridNode N j) := by
  have hmul : (N : ℝ) * gridStep N = 1 := mul_gridStep_cancel (by omega)
  let k0 : Fin (N + 2) := ⟨j.1 - 1, by omega⟩
  let k1 : Fin (N + 2) := ⟨j.1, by omega⟩
  let k2 : Fin (N + 2) := ⟨j.1 + 1, by omega⟩
  let k3 : Fin (N + 2) := ⟨j.1 + 2, by omega⟩
  have hnotB : j.1 ≠ 0 ∧ j.1 ≠ 1 ∧ j.1 ≠ N - 1 ∧ j.1 ≠ N := ⟨by omega, by omega, by omega, by omega⟩
  have hsupp : ∀ k : Fin (N + 2), k ≠ k0 → k ≠ k1 → k ≠ k2 → k ≠ k3 →
      corbinoGrad4 N j k * (extCellNode N k) ^ d = 0 := by
    intro k h0 h1 h2 h3
    have hv0 : k.1 + 1 ≠ j.1 := fun h ↦ h0 (Fin.ext (by simp [k0]; omega))
    have hv1 : k.1 ≠ j.1 := fun h ↦ h1 (Fin.ext (by simp [k1]; omega))
    have hv2 : k.1 ≠ j.1 + 1 := fun h ↦ h2 (Fin.ext (by simp [k2]; omega))
    have hv3 : k.1 ≠ j.1 + 2 := fun h ↦ h3 (Fin.ext (by simp [k3]; omega))
    rw [corbinoGrad4_apply]
    simp [hnotB.1, hnotB.2.1, hnotB.2.2.1, hnotB.2.2.2, staggeredInterior4_def, hv0, hv1, hv2, hv3]
  have hsum4 : (corbinoGrad4 N *ᵥ fun k ↦ (extCellNode N k) ^ d) j =
      (N : ℝ) * ((1 / 24 : ℝ) * (extCellNode N k0) ^ d + (-9 / 8 : ℝ) * (extCellNode N k1) ^ d +
        (9 / 8 : ℝ) * (extCellNode N k2) ^ d + (-1 / 24 : ℝ) * (extCellNode N k3) ^ d) := by
    rw [Matrix.mulVec, dotProduct]
    have hsplit : (∑ k : Fin (N + 2), corbinoGrad4 N j k * (extCellNode N k) ^ d) =
        corbinoGrad4 N j k0 * (extCellNode N k0) ^ d +
        corbinoGrad4 N j k1 * (extCellNode N k1) ^ d +
        corbinoGrad4 N j k2 * (extCellNode N k2) ^ d +
        corbinoGrad4 N j k3 * (extCellNode N k3) ^ d := by
      have hne01 : k0 ≠ k1 := by
        intro h; have := congrArg Fin.val h; simp [k0, k1] at this; omega
      have hne02 : k0 ≠ k2 := by intro h; have := congrArg Fin.val h; simp [k0, k2] at this
      have hne03 : k0 ≠ k3 := by
        intro h; have := congrArg Fin.val h; simp [k0, k3] at this; omega
      have hne12 : k1 ≠ k2 := by intro h; have := congrArg Fin.val h; simp [k1, k2] at this
      have hne13 : k1 ≠ k3 := by intro h; have := congrArg Fin.val h; simp [k1, k3] at this
      have hne23 : k2 ≠ k3 := by intro h; have := congrArg Fin.val h; simp [k2, k3] at this
      rw [← Finset.add_sum_erase (f := fun k ↦ corbinoGrad4 N j k * (extCellNode N k) ^ d)
          _ (Finset.mem_univ k0),
        ← Finset.add_sum_erase (f := fun k ↦ corbinoGrad4 N j k * (extCellNode N k) ^ d) _
          (Finset.mem_erase.mpr ⟨hne01.symm, Finset.mem_univ k1⟩),
        ← Finset.add_sum_erase (f := fun k ↦ corbinoGrad4 N j k * (extCellNode N k) ^ d) _
          (Finset.mem_erase.mpr ⟨hne12.symm,
            Finset.mem_erase.mpr ⟨hne02.symm, Finset.mem_univ k2⟩⟩),
        ← Finset.add_sum_erase (f := fun k ↦ corbinoGrad4 N j k * (extCellNode N k) ^ d) _
          (Finset.mem_erase.mpr ⟨hne23.symm,
            Finset.mem_erase.mpr ⟨hne13.symm,
              Finset.mem_erase.mpr ⟨hne03.symm, Finset.mem_univ k3⟩⟩⟩)]
      have hrest : ∑ x ∈ (((Finset.univ.erase k0).erase k1).erase k2).erase k3,
          corbinoGrad4 N j x * (extCellNode N x) ^ d = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        simp only [Finset.mem_erase] at hx
        exact hsupp x hx.2.2.2.1 hx.2.2.1 hx.2.1 hx.1
      rw [hrest, add_zero]
      ring
    rw [hsplit]
    have e0 : corbinoGrad4 N j k0 = (N : ℝ) * (1 / 24) := by
      rw [corbinoGrad4_apply]
      have h1 : j.1 - 1 + 1 = j.1 := by omega
      simp [hnotB.1, hnotB.2.1, hnotB.2.2.1, hnotB.2.2.2, staggeredInterior4_def, k0, h1]
    have e1 : corbinoGrad4 N j k1 = (N : ℝ) * (-9 / 8) := by
      rw [corbinoGrad4_apply]
      simp [hnotB.1, hnotB.2.1, hnotB.2.2.1, hnotB.2.2.2, staggeredInterior4_def, k1]
    have e2 : corbinoGrad4 N j k2 = (N : ℝ) * (9 / 8) := by
      rw [corbinoGrad4_apply]
      have hne2 : j.1 + 1 + 1 ≠ j.1 := by omega
      simp [hnotB.1, hnotB.2.1, hnotB.2.2.1, hnotB.2.2.2, staggeredInterior4_def, k2, hne2]
    have e3 : corbinoGrad4 N j k3 = (N : ℝ) * (-1 / 24) := by
      rw [corbinoGrad4_apply]
      have hne3 : j.1 + 2 + 1 ≠ j.1 := by omega
      simp [hnotB.1, hnotB.2.1, hnotB.2.2.1, hnotB.2.2.2, staggeredInterior4_def, k3, hne3]
    rw [e0, e1, e2, e3]
    ring
  rw [hsum4]
  have g0 : extCellNode N k0 = ((j.1 : ℝ) - 3 / 2) * gridStep N := by
    rw [extCellNode_def]
    have ha : k0.1 ≠ 0 := by dsimp [k0]; omega
    have hb : k0.1 ≠ N + 1 := by dsimp [k0]; omega
    have hc : ((j.1 - 2 : ℕ) : ℝ) = (j.1 : ℝ) - 2 := by
      rw [Nat.cast_sub hjL, Nat.cast_ofNat]
    simp only [k0, ha, hb, ↓reduceIte, Nat.sub_sub, hc]
    ring
  have g1 : extCellNode N k1 = ((j.1 : ℝ) - 1 / 2) * gridStep N := by
    rw [extCellNode_def]
    have ha : k1.1 ≠ 0 := by dsimp [k1]; omega
    have hb : k1.1 ≠ N + 1 := by dsimp [k1]; omega
    have hc : ((j.1 - 1 : ℕ) : ℝ) = (j.1 : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    simp only [k1, ha, hb, ↓reduceIte, hc]
    ring
  have g2 : extCellNode N k2 = ((j.1 : ℝ) + 1 / 2) * gridStep N := by
    rw [extCellNode_def]
    have ha : k2.1 ≠ 0 := by simp [k2]
    have hb : k2.1 ≠ N + 1 := by simp [k2]; omega
    simp only [k2, ha, hb, ↓reduceIte, Nat.add_sub_cancel]
  have g3 : extCellNode N k3 = ((j.1 : ℝ) + 3 / 2) * gridStep N := by
    rw [extCellNode_def]
    have ha : k3.1 ≠ 0 := by simp [k3]
    have hb : k3.1 ≠ N + 1 := by simp [k3]; omega
    have hsub : j.1 + 2 - 1 = j.1 + 1 := by omega
    have hc : ((j.1 + 1 : ℕ) : ℝ) = (j.1 : ℝ) + 1 := by simp
    simp only [k3, ha, hb, ↓reduceIte, hsub, hc]
    ring
  rw [g0, g1, g2, g3]
  cases d with
  | zero =>
    simp only [pow_zero, derivative_one, eval_zero]
    ring
  | succ m =>
    have hm4 : m < 4 := by omega
    simp only [derivative_X_pow, eval_mul, eval_C, eval_X_pow, gridNode_def, mul_pow,
      Nat.add_sub_cancel]
    have hpoly : (1 / 24 : ℝ) * ((j.1 : ℝ) - 3 / 2) ^ (m + 1) +
        (-9 / 8 : ℝ) * ((j.1 : ℝ) - 1 / 2) ^ (m + 1) +
        (9 / 8 : ℝ) * ((j.1 : ℝ) + 1 / 2) ^ (m + 1) +
        (-1 / 24 : ℝ) * ((j.1 : ℝ) + 3 / 2) ^ (m + 1) =
        ((m + 1 : ℕ) : ℝ) * (j.1 : ℝ) ^ m := by
      rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl <;>
        norm_num <;> ring
    calc (N : ℝ) * ((1 / 24 : ℝ) * (((j.1 : ℝ) - 3 / 2) ^ (m + 1) * (gridStep N) ^ (m + 1)) +
          (-9 / 8 : ℝ) * (((j.1 : ℝ) - 1 / 2) ^ (m + 1) * (gridStep N) ^ (m + 1)) +
          (9 / 8 : ℝ) * (((j.1 : ℝ) + 1 / 2) ^ (m + 1) * (gridStep N) ^ (m + 1)) +
          (-1 / 24 : ℝ) * (((j.1 : ℝ) + 3 / 2) ^ (m + 1) * (gridStep N) ^ (m + 1)))
      _ = ((N : ℝ) * gridStep N) *
            (((1 / 24 : ℝ) * ((j.1 : ℝ) - 3 / 2) ^ (m + 1) +
              (-9 / 8 : ℝ) * ((j.1 : ℝ) - 1 / 2) ^ (m + 1) +
              (9 / 8 : ℝ) * ((j.1 : ℝ) + 1 / 2) ^ (m + 1) +
              (-1 / 24 : ℝ) * ((j.1 : ℝ) + 3 / 2) ^ (m + 1)) * (gridStep N) ^ m) := by ring
      _ = ((m + 1 : ℕ) : ℝ) * ((j.1 : ℝ) ^ m * (gridStep N) ^ m) := by
        rw [hmul, one_mul, hpoly]; ring

/-- Fourth-order polynomial exactness of `corbinoGrad4`: for every $N \ge 8$ and every polynomial
$p \in \mathbb{R}[X]$ of degree at most $4$, $\mathbf{G}_4$ reproduces $p'$ at all grid nodes
$\mathcal{N}_j$, including both boundary closure layers. -/
theorem corbinoGrad4_mulVec_poly4 {N : ℕ} (hN : 8 ≤ N) (p : ℝ[X]) (hp : p.natDegree ≤ 4)
    (j : Fin (N + 1)) :
    (corbinoGrad4 N *ᵥ fun k ↦ p.eval (extCellNode N k)) j = p.derivative.eval (gridNode N j) := by
  have hlin : ∀ (q : ℝ[X]), q.natDegree ≤ 4 →
      (corbinoGrad4 N *ᵥ fun k ↦ q.eval (extCellNode N k)) ⟨0, by omega⟩ =
        q.derivative.eval (gridNode N ⟨0, by omega⟩) ∧
      (corbinoGrad4 N *ᵥ fun k ↦ q.eval (extCellNode N k)) ⟨1, by omega⟩ =
        q.derivative.eval (gridNode N ⟨1, by omega⟩) ∧
      (2 ≤ j.1 → j.1 ≤ N - 2 →
        (corbinoGrad4 N *ᵥ fun k ↦ q.eval (extCellNode N k)) j =
          q.derivative.eval (gridNode N j)) := by
    intro q hq
    rw [Polynomial.as_sum_range' q 5 (Nat.lt_succ_of_le hq)]
    simp only [eval_range_sum, eval_monomial, derivative_sum, derivative_monomial]
    refine ⟨?_, ?_, ?_⟩
    · simp only [Matrix.mulVec, dotProduct]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd4 : d ≤ 4 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      have hmon := corbinoGrad4_mulVec_monomial_row0 hN hd4
      simp only [Matrix.mulVec, dotProduct, derivative_X_pow, eval_mul, eval_C,
        eval_X_pow] at hmon
      calc (∑ k : Fin (N + 2), corbinoGrad4 N ⟨0, by omega⟩ k *
              (q.coeff d * (extCellNode N k) ^ d))
        _ = q.coeff d *
              ∑ k : Fin (N + 2), corbinoGrad4 N ⟨0, by omega⟩ k * (extCellNode N k) ^ d := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
        _ = q.coeff d * (d : ℝ) * gridNode N ⟨0, by omega⟩ ^ (d - 1) := by rw [hmon]; ring
    · simp only [Matrix.mulVec, dotProduct]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd4 : d ≤ 4 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      have hmon := corbinoGrad4_mulVec_monomial_row1 hN hd4
      simp only [Matrix.mulVec, dotProduct, derivative_X_pow, eval_mul, eval_C,
        eval_X_pow] at hmon
      calc (∑ k : Fin (N + 2), corbinoGrad4 N ⟨1, by omega⟩ k *
              (q.coeff d * (extCellNode N k) ^ d))
        _ = q.coeff d *
              ∑ k : Fin (N + 2), corbinoGrad4 N ⟨1, by omega⟩ k * (extCellNode N k) ^ d := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
        _ = q.coeff d * (d : ℝ) * gridNode N ⟨1, by omega⟩ ^ (d - 1) := by rw [hmon]; ring
    · intro hjL hjR
      simp only [Matrix.mulVec, dotProduct]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd4 : d ≤ 4 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      have hmon := corbinoGrad4_mulVec_monomial_interior hN hjL hjR hd4
      simp only [Matrix.mulVec, dotProduct, derivative_X_pow, eval_mul, eval_C,
        eval_X_pow] at hmon
      calc (∑ k : Fin (N + 2), corbinoGrad4 N j k * (q.coeff d * (extCellNode N k) ^ d))
        _ = q.coeff d * ∑ k : Fin (N + 2), corbinoGrad4 N j k * (extCellNode N k) ^ d := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
        _ = q.coeff d * (d : ℝ) * gridNode N j ^ (d - 1) := by rw [hmon]; ring
  have hrefl : ∀ (s : Fin (N + 1)), s.1 < 2 → j.1 = N - s.1 →
      (corbinoGrad4 N *ᵥ fun k ↦ p.eval (extCellNode N k)) j =
        p.derivative.eval (gridNode N j) := by
    intro s hs hjs
    let r : ℝ[X] := C 1 - X
    let q : ℝ[X] := p.comp r
    have hr_deg : r.natDegree ≤ 1 := by
      dsimp [r]; exact le_trans (natDegree_sub_le _ _) (by simp)
    have hq_deg : q.natDegree ≤ 4 := le_trans natDegree_comp_le (by nlinarith)
    have hmul : (N : ℝ) * gridStep N = 1 := mul_gridStep_cancel (by omega)
    have hext_rev : ∀ k : Fin (N + 2),
        p.eval (extCellNode N ⟨N + 1 - k.1, by omega⟩) = q.eval (extCellNode N k) := by
      intro k
      have h1 : extCellNode N ⟨N + 1 - k.1, by omega⟩ = 1 - extCellNode N k := by
        rw [extCellNode_def, extCellNode_def]
        by_cases hk0 : k.1 = 0
        · simp [hk0]
        · by_cases hkN : k.1 = N + 1
          · simp [hkN]
          · have ha : N + 1 - k.1 ≠ 0 := by omega
            have hb : N + 1 - k.1 ≠ N + 1 := by omega
            have hsub1 : N + 1 - k.1 - 1 = N - k.1 := by omega
            have hc : ((N - k.1 : ℕ) : ℝ) = (N : ℝ) - (k.1 : ℝ) := by
              rw [Nat.cast_sub (by omega)]
            have hd : ((k.1 - 1 : ℕ) : ℝ) = (k.1 : ℝ) - 1 := by
              rw [Nat.cast_sub (Nat.pos_of_ne_zero hk0), Nat.cast_one]
            simp only [ha, hb, hk0, hkN, ↓reduceIte, hsub1, hc, hd]
            linear_combination hmul
      simp [q, r, eval_comp, h1]
    have hrow_rev : (corbinoGrad4 N *ᵥ fun k ↦ p.eval (extCellNode N k)) j =
        -(corbinoGrad4 N *ᵥ fun k ↦ q.eval (extCellNode N k)) s := by
      simp only [Matrix.mulVec, dotProduct]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun (k : Fin (N + 2)) _ ↦ ⟨N + 1 - k.1, by omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun k1 _ k2 _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun k _ ↦ ⟨⟨N + 1 - k.1, by omega⟩, Finset.mem_univ _,
          Fin.ext (by dsimp; omega)⟩)
        (fun k _ ↦ ?_)
      have hj_rev : (⟨N - s.1, by omega⟩ : Fin (N + 1)) = j := Fin.ext hjs.symm
      have hg := corbinoGrad4_rev hN s k
      rw [hj_rev] at hg
      have hev := hext_rev ⟨N + 1 - k.1, by omega⟩
      have hk_inv : (⟨N + 1 - (N + 1 - k.1), by omega⟩ : Fin (N + 2)) = k :=
        Fin.ext (by dsimp; omega)
      rw [hk_inv] at hev
      rw [hg, hev]
      ring
    have hnode_rev : 1 - gridNode N s = gridNode N j := by
      rw [gridNode_def, gridNode_def, hjs]
      rw [Nat.cast_sub (by omega)]
      linear_combination -hmul
    have hq_deriv : q.derivative.eval (gridNode N s) =
        -p.derivative.eval (gridNode N j) := by
      have hder : q.derivative = r.derivative * (p.derivative.comp r) :=
        derivative_comp (p := p) (q := r)
      have hr_der : r.derivative = -1 := by simp [r]
      rw [hder, hr_der, eval_mul, eval_comp, eval_neg, eval_one]
      have hr_eval : r.eval (gridNode N s) = gridNode N j := by simp [r, hnode_rev]
      rw [hr_eval]
      ring
    rw [hrow_rev]
    rcases (by omega : s.1 = 0 ∨ s.1 = 1) with hs0 | hs1
    · have hs_eq : s = ⟨0, by omega⟩ := Fin.ext hs0
      rw [hs_eq] at hq_deriv ⊢
      rw [(hlin q hq_deg).1, hq_deriv, neg_neg]
    · have hs_eq : s = ⟨1, by omega⟩ := Fin.ext hs1
      rw [hs_eq] at hq_deriv ⊢
      rw [(hlin q hq_deg).2.1, hq_deriv, neg_neg]
  by_cases hj0 : j.1 = 0
  · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
    rw [hj_eq]
    exact (hlin p hp).1
  · by_cases hj1 : j.1 = 1
    · have hj_eq : j = ⟨1, by omega⟩ := Fin.ext hj1
      rw [hj_eq]
      exact (hlin p hp).2.1
    · by_cases hjN1 : j.1 = N - 1
      · exact hrefl ⟨1, by omega⟩ (by norm_num) hjN1
      · by_cases hjN : j.1 = N
        · exact hrefl ⟨0, by omega⟩ (by norm_num) (by simp [hjN])
        · exact (hlin p hp).2.2 (by omega) (by have := j.isLt; omega)

private noncomputable def taylorPoly4 (f : ℝ → ℝ) (x₀ : ℝ) : ℝ[X] :=
  ∑ k ∈ Finset.range 5,
    Polynomial.C ((k.factorial : ℝ)⁻¹ * iteratedDeriv k f x₀) * (Polynomial.X - Polynomial.C x₀) ^ k

private theorem taylorPoly4_natDegree_le (f : ℝ → ℝ) (x₀ : ℝ) :
    (taylorPoly4 f x₀).natDegree ≤ 4 := by
  dsimp [taylorPoly4]
  refine le_trans (natDegree_sum_le _ _) (Finset.sup_le fun k hk ↦ ?_)
  have hk4 : k ≤ 4 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  refine le_trans (natDegree_C_mul_le _ _) ?_
  calc ((Polynomial.X - Polynomial.C x₀) ^ k).natDegree
    _ ≤ k * (Polynomial.X - Polynomial.C x₀).natDegree := natDegree_pow_le
    _ ≤ k * 1 := Nat.mul_le_mul_left k (le_trans (natDegree_sub_le _ _) (by simp))
    _ = k := mul_one k
    _ ≤ 4 := hk4

private theorem taylorPoly4_derivative_eval (f : ℝ → ℝ) (x₀ : ℝ) :
    (taylorPoly4 f x₀).derivative.eval x₀ = deriv f x₀ := by
  dsimp [taylorPoly4]
  rw [derivative_sum, eval_range_sum, Finset.sum_eq_single 1]
  · simp [iteratedDeriv_one]
  · intro k hk hk1
    rcases Nat.lt_or_ge k 1 with hk0 | hk2
    · interval_cases k
      simp
    · have hk2' : 2 ≤ k := by omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk2'
      simp [derivative_pow, sub_self]
  · simp

private theorem abs_sub_taylorPoly4_eval_le {f : ℝ → ℝ} (hf : ContDiff ℝ 5 f)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ y ∈ Icc (0 : ℝ) 1, |iteratedDeriv 5 f y| ≤ M)
    {x₀ x : ℝ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1) :
    |f x - (taylorPoly4 f x₀).eval x| ≤ M * |x - x₀| ^ 5 / 120 := by
  by_cases hxeq : x = x₀
  · subst hxeq
    have hev : (taylorPoly4 f x).eval x = f x := by
      dsimp [taylorPoly4]
      rw [eval_range_sum, Finset.sum_eq_single 0]
      · simp
      · intro k _ hk0
        simp [sub_self, zero_pow hk0]
      · simp
    rw [hev, sub_self, abs_zero]
    positivity
  · have hne : x₀ ≠ x := Ne.symm hxeq
    have hudiff : UniqueDiffOn ℝ (uIcc x₀ x) := uniqueDiffOn_Icc (min_lt_max.mpr hne)
    have hsubIcc : uIcc x₀ x ⊆ Icc (0 : ℝ) 1 := uIcc_subset_Icc hx₀ hx
    have hcont4 : ContDiffOn ℝ (4 : ℕ) f (uIcc x₀ x) :=
      (hf.of_le (by norm_num)).contDiffOn
    have hdiff4 : DifferentiableOn ℝ (iteratedDerivWithin 4 f (uIcc x₀ x)) (uIoo x₀ x) := by
      have h1 : ContDiff ℝ (4 : ℕ) (deriv f) :=
        ((contDiff_succ_iff_deriv (n := (4 : ℕ))).mp hf).2.2
      have h2 : ContDiff ℝ (3 : ℕ) (deriv (deriv f)) :=
        ((contDiff_succ_iff_deriv (n := (3 : ℕ))).mp h1).2.2
      have h3 : ContDiff ℝ (2 : ℕ) (deriv (deriv (deriv f))) :=
        ((contDiff_succ_iff_deriv (n := (2 : ℕ))).mp h2).2.2
      have h4 : ContDiff ℝ (1 : ℕ) (deriv (deriv (deriv (deriv f)))) :=
        ((contDiff_succ_iff_deriv (n := (1 : ℕ))).mp h3).2.2
      have hcd4 : ContDiff ℝ (1 : ℕ) (iteratedDeriv 4 f) := by
        have heq : iteratedDeriv 4 f = deriv (deriv (deriv (deriv f))) := by
          simp [iteratedDeriv_succ']
        rwa [heq]
      have hdiff4' : DifferentiableOn ℝ (iteratedDeriv 4 f) (uIoo x₀ x) :=
        (hcd4.differentiable one_ne_zero).differentiableOn
      exact hdiff4'.congr fun y hy ↦
        iteratedDerivWithin_eq_iteratedDeriv (n := 4) hudiff
          ((hf.of_le (by norm_num)).contDiffAt) (uIoo_subset_uIcc_self hy)
    obtain ⟨x', hx', hrem⟩ := taylor_mean_remainder_lagrange hne hcont4 hdiff4
    have htay_eq : taylorWithinEval f 4 (uIcc x₀ x) x₀ x = (taylorPoly4 f x₀).eval x := by
      dsimp [taylorWithinEval, taylorWithin, taylorCoeffWithin, taylorPoly4]
      rw [eval_range_sum]
      simp only [map_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk4 : (k : WithTop ℕ∞) ≤ 5 := by
        have hk' : k ≤ 4 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        exact_mod_cast (by omega : k ≤ 5)
      have hid := iteratedDerivWithin_eq_iteratedDeriv (n := k) hudiff
        ((hf.of_le hk4).contDiffAt) (left_mem_uIcc)
      rw [hid]
      simp [mul_comm]
    have hid5 : iteratedDerivWithin 5 f (uIcc x₀ x) x' = iteratedDeriv 5 f x' :=
      iteratedDerivWithin_eq_iteratedDeriv (n := 5) hudiff hf.contDiffAt (uIoo_subset_uIcc_self hx')
    rw [htay_eq, hid5] at hrem
    rw [hrem, abs_div, abs_mul, abs_pow, Nat.factorial]
    norm_num
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hM x' (hsubIcc (uIoo_subset_uIcc_self hx'))) (by positivity))
      (by norm_num)

private theorem corbinoDiv4_stencil_dist_le {N : ℕ} (hN : 8 ≤ N) (i : Fin N) (j : Fin (N + 1))
    (hne : corbinoDiv4 N i j ≠ 0) :
    |gridNode N j - cellCenter N i| ≤ (11 / 2) * gridStep N := by
  have hh0 : 0 ≤ gridStep N := gridStep_nonneg N
  rw [corbinoDiv4_apply] at hne
  by_cases hi0 : i.1 = 0
  · have hj6 : j.1 < 6 := by
      by_contra h
      apply hne
      simp [hi0, corbinoDiv4Row0_eq_zero_of_ge (Nat.not_lt.mp h)]
    have hj_le : (j.1 : ℝ) ≤ 5 := by exact_mod_cast (by omega : j.1 ≤ 5)
    have hj_ge : (0 : ℝ) ≤ j.1 := Nat.cast_nonneg j.1
    have hdiff : gridNode N j - cellCenter N i = ((j.1 : ℝ) - 1 / 2) * gridStep N := by
      rw [gridNode_def, cellCenter_def, hi0]; simp; ring
    rw [hdiff, abs_mul, abs_of_nonneg hh0]
    refine mul_le_mul_of_nonneg_right ?_ hh0
    rw [abs_le]
    constructor <;> linarith
  · by_cases hiN : i.1 = N - 1
    · have hjN : N - j.1 < 6 := by
        by_contra h
        apply hne
        have hi0' : N - 1 ≠ 0 := by omega
        simp [hi0', hiN, corbinoDiv4Row0_eq_zero_of_ge (Nat.not_lt.mp h)]
      have hNj_le : ((N - j.1 : ℕ) : ℝ) ≤ 5 := by exact_mod_cast (by omega : N - j.1 ≤ 5)
      have hNj_ge : (0 : ℝ) ≤ (N - j.1 : ℕ) := Nat.cast_nonneg _
      have hj_cast : ((N - j.1 : ℕ) : ℝ) = (N : ℝ) - (j.1 : ℝ) :=
        Nat.cast_sub (Nat.le_of_lt_succ j.isLt)
      have hi_cast : ((i.1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [hiN, Nat.cast_sub (by omega), Nat.cast_one]
      have hdiff : gridNode N j - cellCenter N i =
          (1 / 2 - ((N - j.1 : ℕ) : ℝ)) * gridStep N := by
        rw [gridNode_def, cellCenter_def, hj_cast, hi_cast]; ring
      rw [hdiff, abs_mul, abs_of_nonneg hh0]
      refine mul_le_mul_of_nonneg_right ?_ hh0
      rw [abs_le]
      constructor <;> linarith
    · have hst : staggeredInterior4 i.1 j.1 ≠ 0 := by
        intro h; apply hne; simp [hi0, hiN, h]
      have hj_ge : i.1 ≤ j.1 + 1 := by
        by_contra h; exact hst (staggeredInterior4_eq_zero_of_lt (by omega))
      have hj_le : j.1 ≤ i.1 + 2 := by
        by_contra h; exact hst (staggeredInterior4_eq_zero_of_gt (by omega))
      have h1 : (i.1 : ℝ) ≤ (j.1 : ℝ) + 1 := by exact_mod_cast hj_ge
      have h2 : (j.1 : ℝ) ≤ (i.1 : ℝ) + 2 := by exact_mod_cast hj_le
      have hdiff : gridNode N j - cellCenter N i =
          ((j.1 : ℝ) - (i.1 : ℝ) - 1 / 2) * gridStep N := by
        rw [gridNode_def, cellCenter_def]; ring
      rw [hdiff, abs_mul, abs_of_nonneg hh0]
      refine mul_le_mul_of_nonneg_right ?_ hh0
      rw [abs_le]
      constructor <;> linarith

private theorem corbinoDiv4_row_l1_le {N : ℕ} (hN : 8 ≤ N) (i : Fin N) :
    (∑ j : Fin (N + 1), |corbinoDiv4 N i j|) ≤ (N : ℝ) * 5 := by
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  by_cases hi0 : i.1 = 0
  · let g : ℕ → ℝ := fun m ↦ if hm : m < N + 1 then |corbinoDiv4 N i ⟨m, hm⟩| else 0
    have hg : ∀ m (hm : m < N + 1), g m = |corbinoDiv4 N i ⟨m, hm⟩| := fun m hm ↦ dite_eq_left hm
    have hsplit : Finset.range (N + 1) = Finset.range 6 ∪ Finset.Ico 6 (N + 1) := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range 6) (Finset.Ico 6 (N + 1)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
    have hzero : ∑ m ∈ Finset.Ico 6 (N + 1), g m = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      simp only [Finset.mem_Ico] at hm
      rw [hg m hm.2, corbinoDiv4_apply]
      simp [hi0, corbinoDiv4Row0_eq_zero_of_ge hm.1]
    have hsum6 : (∑ j : Fin (N + 1), |corbinoDiv4 N i j|) =
        (N : ℝ) * ∑ c : Fin 6, |corbinoDiv4Row0 c.1| := by
      rw [Finset.sum_fin_eq_sum_range]
      trans ∑ m ∈ Finset.range (N + 1), g m
      · dsimp only [g]
      · rw [hsplit, Finset.sum_union hdisj, hzero, add_zero, ← Fin.sum_univ_eq_sum_range g 6,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [hg c.1 (by omega), corbinoDiv4_apply, ite_eq_left hi0, abs_mul, abs_of_nonneg hN0]
    rw [hsum6, Fin.sum_univ_six]
    norm_num [corbinoDiv4Row0_def]
    nlinarith
  · by_cases hiN : i.1 = N - 1
    · have hrev_sum : (∑ j : Fin (N + 1), |corbinoDiv4 N i j|) =
          ∑ j : Fin (N + 1), |corbinoDiv4 N ⟨0, by omega⟩ j| := by
        refine Finset.sum_bij (fun (j : Fin (N + 1)) _ ↦ ⟨N - j.1, by omega⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun j1 _ j2 _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          (fun j _ ↦ ⟨⟨N - j.1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
          (fun j _ ↦ ?_)
        have hi_rev : (⟨N - 1 - (⟨0, by omega⟩ : Fin N).1, by omega⟩ : Fin N) = i :=
          Fin.ext (by dsimp; omega)
        have hd := corbinoDiv4_rev hN ⟨0, by omega⟩ j
        rw [hi_rev] at hd
        rw [hd, abs_neg]
      rw [hrev_sum]
      let g : ℕ → ℝ := fun m ↦
        if hm : m < N + 1 then |corbinoDiv4 N ⟨0, by omega⟩ ⟨m, hm⟩| else 0
      have hg : ∀ m (hm : m < N + 1), g m = |corbinoDiv4 N ⟨0, by omega⟩ ⟨m, hm⟩| :=
        fun m hm ↦ dite_eq_left hm
      have hsplit : Finset.range (N + 1) = Finset.range 6 ∪ Finset.Ico 6 (N + 1) := by
        ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range 6) (Finset.Ico 6 (N + 1)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
      have hzero : ∑ m ∈ Finset.Ico 6 (N + 1), g m = 0 := by
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        simp only [Finset.mem_Ico] at hm
        rw [hg m hm.2, corbinoDiv4_apply]
        simp [corbinoDiv4Row0_eq_zero_of_ge hm.1]
      have hsum6 : (∑ j : Fin (N + 1), |corbinoDiv4 N ⟨0, by omega⟩ j|) =
          (N : ℝ) * ∑ c : Fin 6, |corbinoDiv4Row0 c.1| := by
        rw [Finset.sum_fin_eq_sum_range]
        trans ∑ m ∈ Finset.range (N + 1), g m
        · dsimp only [g]
        · rw [hsplit, Finset.sum_union hdisj, hzero, add_zero, ← Fin.sum_univ_eq_sum_range g 6,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [hg c.1 (by omega), corbinoDiv4_apply]
          simp [abs_mul, abs_of_nonneg hN0]
      rw [hsum6, Fin.sum_univ_six]
      norm_num [corbinoDiv4Row0_def]
      nlinarith
    · let j0 : Fin (N + 1) := ⟨i.1 - 1, by omega⟩
      let j1 : Fin (N + 1) := ⟨i.1, by omega⟩
      let j2 : Fin (N + 1) := ⟨i.1 + 1, by omega⟩
      let j3 : Fin (N + 1) := ⟨i.1 + 2, by omega⟩
      have hne01 : j0 ≠ j1 := by
        intro h; have := congrArg Fin.val h; simp [j0, j1] at this; omega
      have hne02 : j0 ≠ j2 := by
        intro h; have := congrArg Fin.val h; simp [j0, j2] at this
      have hne03 : j0 ≠ j3 := by
        intro h; have := congrArg Fin.val h; simp [j0, j3] at this; omega
      have hne12 : j1 ≠ j2 := by
        intro h; have := congrArg Fin.val h; simp [j1, j2] at this
      have hne13 : j1 ≠ j3 := by
        intro h; have := congrArg Fin.val h; simp [j1, j3] at this
      have hne23 : j2 ≠ j3 := by
        intro h; have := congrArg Fin.val h; simp [j2, j3] at this
      rw [← Finset.add_sum_erase (f := fun j ↦ |corbinoDiv4 N i j|) _ (Finset.mem_univ j0),
        ← Finset.add_sum_erase (f := fun j ↦ |corbinoDiv4 N i j|) _
          (Finset.mem_erase.mpr ⟨hne01.symm, Finset.mem_univ j1⟩),
        ← Finset.add_sum_erase (f := fun j ↦ |corbinoDiv4 N i j|) _
          (Finset.mem_erase.mpr ⟨hne12.symm,
            Finset.mem_erase.mpr ⟨hne02.symm, Finset.mem_univ j2⟩⟩),
        ← Finset.add_sum_erase (f := fun j ↦ |corbinoDiv4 N i j|) _
          (Finset.mem_erase.mpr ⟨hne23.symm,
            Finset.mem_erase.mpr ⟨hne13.symm,
              Finset.mem_erase.mpr ⟨hne03.symm, Finset.mem_univ j3⟩⟩⟩)]
      have hrest : ∑ x ∈ (((Finset.univ.erase j0).erase j1).erase j2).erase j3,
          |corbinoDiv4 N i x| = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        simp only [Finset.mem_erase] at hx
        have hv0 : x.1 + 1 ≠ i.1 := fun h ↦ hx.2.2.2.1 (Fin.ext (by simp [j0]; omega))
        have hv1 : x.1 ≠ i.1 := fun h ↦ hx.2.2.1 (Fin.ext (by simp [j1]; omega))
        have hv2 : x.1 ≠ i.1 + 1 := fun h ↦ hx.2.1 (Fin.ext (by simp [j2]; omega))
        have hv3 : x.1 ≠ i.1 + 2 := fun h ↦ hx.1 (Fin.ext (by simp [j3]; omega))
        rw [corbinoDiv4_apply]
        simp [hi0, hiN, staggeredInterior4_def, hv0, hv1, hv2, hv3]
      rw [hrest, add_zero]
      have e0 : |corbinoDiv4 N i j0| = (N : ℝ) * (1 / 24) := by
        rw [corbinoDiv4_apply, abs_mul, abs_of_nonneg hN0]
        have h1 : i.1 - 1 + 1 = i.1 := Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0)
        simp [hi0, hiN, staggeredInterior4_def, j0, h1]
      have e1 : |corbinoDiv4 N i j1| = (N : ℝ) * (9 / 8) := by
        rw [corbinoDiv4_apply, abs_mul, abs_of_nonneg hN0]
        simp [hi0, hiN, staggeredInterior4_def, j1]
        norm_num
      have e2 : |corbinoDiv4 N i j2| = (N : ℝ) * (9 / 8) := by
        rw [corbinoDiv4_apply, abs_mul, abs_of_nonneg hN0]
        have hne2 : i.1 + 1 + 1 ≠ i.1 := by omega
        simp [hi0, hiN, staggeredInterior4_def, j2, hne2]
        norm_num
      have e3 : |corbinoDiv4 N i j3| = (N : ℝ) * (1 / 24) := by
        rw [corbinoDiv4_apply, abs_mul, abs_of_nonneg hN0]
        have hne3 : i.1 + 2 + 1 ≠ i.1 := by omega
        simp [hi0, hiN, staggeredInterior4_def, j3, hne3]
        norm_num
      rw [e0, e1, e2, e3]
      nlinarith

/-- Fourth-order $\mathcal{O}(h^4)$ truncation error bound for `corbinoDiv4` on $C^5$ vector
fields $v : \mathbb{R} \to \mathbb{R}$: for all $N \ge 8$ and all cell centers $\mathcal{C}_i$,
$|(\mathbf{D}_4 v)_i - v'(\mathcal{C}_i)| \le 215 \, \|v^{(5)}\|_{L^\infty([0,1])} h^4$. -/
theorem corbinoDiv4_trunc_bound {N : ℕ} (hN : 8 ≤ N) {v : ℝ → ℝ} (hv : ContDiff ℝ 5 v)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ y ∈ Icc (0 : ℝ) 1, |iteratedDeriv 5 v y| ≤ M)
    (i : Fin N) :
    |(corbinoDiv4 N *ᵥ fun j ↦ v (gridNode N j)) i - deriv v (cellCenter N i)| ≤
      215 * M * (gridStep N) ^ 4 := by
  have hh0 : 0 ≤ gridStep N := gridStep_nonneg N
  let P := taylorPoly4 v (cellCenter N i)
  have hP := corbinoDiv4_mulVec_poly4 hN P (taylorPoly4_natDegree_le v (cellCenter N i)) i
  rw [taylorPoly4_derivative_eval] at hP
  have hdiff : (corbinoDiv4 N *ᵥ fun j ↦ v (gridNode N j)) i - deriv v (cellCenter N i) =
      ∑ j : Fin (N + 1), corbinoDiv4 N i j * (v (gridNode N j) - P.eval (gridNode N j)) := by
    rw [← hP, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hdiff]
  have hterm : ∀ j : Fin (N + 1),
      |corbinoDiv4 N i j * (v (gridNode N j) - P.eval (gridNode N j))| ≤
        |corbinoDiv4 N i j| * (M * ((11 / 2) * gridStep N) ^ 5 / 120) := by
    intro j
    rw [abs_mul]
    by_cases hne : corbinoDiv4 N i j = 0
    · rw [hne, abs_zero, zero_mul]
      positivity
    · refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hrem := abs_sub_taylorPoly4_eval_le hv hM0 hM
        (Ioo_subset_Icc_self (cellCenter_mem_Ioo N i)) (gridNode_mem_Icc (by omega) j)
      have hdist := corbinoDiv4_stencil_dist_le hN i j hne
      refine le_trans hrem (div_le_div_of_nonneg_right ?_ (by norm_num))
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) hdist 5) hM0
  have hmul : (N : ℝ) * gridStep N = 1 := mul_gridStep_cancel (by omega)
  calc |∑ j : Fin (N + 1), corbinoDiv4 N i j * (v (gridNode N j) - P.eval (gridNode N j))|
    _ ≤ ∑ j : Fin (N + 1), |corbinoDiv4 N i j * (v (gridNode N j) - P.eval (gridNode N j))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin (N + 1), |corbinoDiv4 N i j| * (M * ((11 / 2) * gridStep N) ^ 5 / 120) :=
      Finset.sum_le_sum fun j _ ↦ hterm j
    _ = (∑ j : Fin (N + 1), |corbinoDiv4 N i j|) * (M * ((11 / 2) * gridStep N) ^ 5 / 120) := by
      rw [← Finset.sum_mul]
    _ ≤ ((N : ℝ) * 5) * (M * ((11 / 2) * gridStep N) ^ 5 / 120) :=
      mul_le_mul_of_nonneg_right (corbinoDiv4_row_l1_le hN i) (by positivity)
    _ = (5 * (11 / 2 : ℝ) ^ 5 / 120) * ((N : ℝ) * gridStep N) * M * (gridStep N) ^ 4 := by ring
    _ = (5 * (11 / 2 : ℝ) ^ 5 / 120) * M * (gridStep N) ^ 4 := by rw [hmul, mul_one]
    _ ≤ 215 * M * (gridStep N) ^ 4 := by
      have hconst : (5 * (11 / 2 : ℝ) ^ 5 / 120) ≤ 215 := by norm_num
      nlinarith [pow_nonneg hh0 4]

private theorem corbinoGrad4_stencil_dist_le {N : ℕ} (hN : 8 ≤ N) (j : Fin (N + 1))
    (k : Fin (N + 2)) (hne : corbinoGrad4 N j k ≠ 0) :
    |extCellNode N k - gridNode N j| ≤ (11 / 2) * gridStep N := by
  have hh0 : 0 ≤ gridStep N := gridStep_nonneg N
  have hmul : (N : ℝ) * gridStep N = 1 := mul_gridStep_cancel (by omega)
  rw [corbinoGrad4_apply] at hne
  by_cases hj0 : j.1 = 0
  · have hk6 : k.1 < 6 := by
      by_contra h
      apply hne
      simp [hj0, corbinoGrad4Row0_eq_zero_of_ge (Nat.not_lt.mp h)]
    have hk_le : (k.1 : ℝ) ≤ 5 := by exact_mod_cast (by omega : k.1 ≤ 5)
    have hk_ge : (0 : ℝ) ≤ k.1 := Nat.cast_nonneg k.1
    rw [extCellNode_eq_gradNodePos0 hN hk6, gridNode_def, hj0]
    simp only [Nat.cast_zero, zero_mul, sub_zero, abs_mul, abs_of_nonneg hh0]
    refine mul_le_mul_of_nonneg_right ?_ hh0
    dsimp [gradNodePos0]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  · by_cases hj1 : j.1 = 1
    · have hk5 : k.1 < 5 := by
        by_contra h
        apply hne
        simp [hj1, corbinoGrad4Row1_eq_zero_of_ge (Nat.not_lt.mp h)]
      have hk_le : (k.1 : ℝ) ≤ 4 := by exact_mod_cast (by omega : k.1 ≤ 4)
      have hk_ge : (0 : ℝ) ≤ k.1 := Nat.cast_nonneg k.1
      rw [extCellNode_eq_gradNodePos0 hN (by omega), gridNode_def, hj1]
      simp only [Nat.cast_one, one_mul]
      have hsub : gradNodePos0 k.1 * gridStep N - gridStep N =
          (gradNodePos0 k.1 - 1) * gridStep N := by ring
      rw [hsub, abs_mul, abs_of_nonneg hh0]
      refine mul_le_mul_of_nonneg_right ?_ hh0
      dsimp [gradNodePos0]
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith
    · by_cases hjN1 : j.1 = N - 1
      · have hk5 : N + 1 - k.1 < 5 := by
          by_contra h
          apply hne
          have hj0' : N - 1 ≠ 0 := by omega
          have hj1' : N - 1 ≠ 1 := by omega
          simp [hjN1, hj0', hj1', corbinoGrad4Row1_eq_zero_of_ge (Nat.not_lt.mp h)]
        have hkN : k.1 ≠ 0 := by omega
        have hk_pos : 1 ≤ k.1 := Nat.pos_of_ne_zero hkN
        have hNk_le : ((N + 1 - k.1 : ℕ) : ℝ) ≤ 4 := by
          exact_mod_cast (by omega : N + 1 - k.1 ≤ 4)
        have hNk_ge : (0 : ℝ) ≤ (N + 1 - k.1 : ℕ) := Nat.cast_nonneg _
        have hNk_cast : ((N + 1 - k.1 : ℕ) : ℝ) = (N : ℝ) + 1 - (k.1 : ℝ) := by
          rw [Nat.cast_sub (Nat.le_of_lt_succ k.isLt), Nat.cast_add, Nat.cast_one]
        have hj_cast : ((j.1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
          rw [hjN1, Nat.cast_sub (by omega), Nat.cast_one]
        by_cases hkL : k.1 = N + 1
        · have hdiff : extCellNode N k - gridNode N j = gridStep N := by
            rw [extCellNode_def, gridNode_def, hkL, hj_cast]
            simp only [add_eq_zero, one_ne_zero, and_false, ↓reduceIte]
            linear_combination -hmul
          rw [hdiff, abs_of_nonneg hh0]
          nlinarith
        · have hdiff : extCellNode N k - gridNode N j =
              (3 / 2 - ((N + 1 - k.1 : ℕ) : ℝ)) * gridStep N := by
            rw [extCellNode_def, gridNode_def, hNk_cast, hj_cast]
            simp only [hkN, hkL, ↓reduceIte, Nat.cast_sub hk_pos, Nat.cast_one]
            ring
          rw [hdiff, abs_mul, abs_of_nonneg hh0]
          refine mul_le_mul_of_nonneg_right ?_ hh0
          rw [abs_le]
          constructor <;> linarith
      · by_cases hjN : j.1 = N
        · have hk6 : N + 1 - k.1 < 6 := by
            by_contra h
            apply hne
            have hj0' : N ≠ 0 := by omega
            have hj1' : N ≠ 1 := by omega
            have hjN1' : N ≠ N - 1 := by omega
            simp [hjN, hj0', hj1', hjN1', corbinoGrad4Row0_eq_zero_of_ge (Nat.not_lt.mp h)]
          have hkN : k.1 ≠ 0 := by omega
          have hk_pos : 1 ≤ k.1 := Nat.pos_of_ne_zero hkN
          have hNk_le : ((N + 1 - k.1 : ℕ) : ℝ) ≤ 5 := by
            exact_mod_cast (by omega : N + 1 - k.1 ≤ 5)
          have hNk_ge : (0 : ℝ) ≤ (N + 1 - k.1 : ℕ) := Nat.cast_nonneg _
          have hNk_cast : ((N + 1 - k.1 : ℕ) : ℝ) = (N : ℝ) + 1 - (k.1 : ℝ) := by
            rw [Nat.cast_sub (Nat.le_of_lt_succ k.isLt), Nat.cast_add, Nat.cast_one]
          by_cases hkL : k.1 = N + 1
          · have hdiff : extCellNode N k - gridNode N j = 0 := by
              rw [extCellNode_def, gridNode_def, hkL, hjN]
              simp only [add_eq_zero, one_ne_zero, and_false, ↓reduceIte]
              linear_combination -hmul
            rw [hdiff, abs_zero]
            positivity
          · have hdiff : extCellNode N k - gridNode N j =
                (1 / 2 - ((N + 1 - k.1 : ℕ) : ℝ)) * gridStep N := by
              rw [extCellNode_def, gridNode_def, hNk_cast, hjN]
              simp only [hkN, hkL, ↓reduceIte, Nat.cast_sub hk_pos, Nat.cast_one]
              ring
            rw [hdiff, abs_mul, abs_of_nonneg hh0]
            refine mul_le_mul_of_nonneg_right ?_ hh0
            rw [abs_le]
            constructor <;> linarith
        · have hst : staggeredInterior4 j.1 k.1 ≠ 0 := by
            intro h; apply hne; simp [hj0, hj1, hjN1, hjN, h]
          have hk_ge : j.1 ≤ k.1 + 1 := by
            by_contra h; exact hst (staggeredInterior4_eq_zero_of_lt (by omega))
          have hk_le : k.1 ≤ j.1 + 2 := by
            by_contra h; exact hst (staggeredInterior4_eq_zero_of_gt (by omega))
          have hk0 : k.1 ≠ 0 := by omega
          have hkL : k.1 ≠ N + 1 := by have := j.isLt; omega
          have h1 : (j.1 : ℝ) ≤ (k.1 : ℝ) + 1 := by exact_mod_cast hk_ge
          have h2 : (k.1 : ℝ) ≤ (j.1 : ℝ) + 2 := by exact_mod_cast hk_le
          have hdiff : extCellNode N k - gridNode N j =
              ((k.1 : ℝ) - (j.1 : ℝ) - 1 / 2) * gridStep N := by
            rw [extCellNode_def, gridNode_def]
            simp only [hk0, hkL, ↓reduceIte, Nat.cast_sub (Nat.pos_of_ne_zero hk0), Nat.cast_one]
            ring
          rw [hdiff, abs_mul, abs_of_nonneg hh0]
          refine mul_le_mul_of_nonneg_right ?_ hh0
          rw [abs_le]
          constructor <;> linarith

private theorem corbinoGrad4_row_l1_le {N : ℕ} (hN : 8 ≤ N) (j : Fin (N + 1)) :
    (∑ k : Fin (N + 2), |corbinoGrad4 N j k|) ≤ (N : ℝ) * 10 := by
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hrow0_bound : (∑ k : Fin (N + 2), |corbinoGrad4 N ⟨0, by omega⟩ k|) ≤ (N : ℝ) * 10 := by
    let g : ℕ → ℝ := fun m ↦
      if hm : m < N + 2 then |corbinoGrad4 N ⟨0, by omega⟩ ⟨m, hm⟩| else 0
    have hg : ∀ m (hm : m < N + 2), g m = |corbinoGrad4 N ⟨0, by omega⟩ ⟨m, hm⟩| :=
      fun m hm ↦ dite_eq_left hm
    have hsplit : Finset.range (N + 2) = Finset.range 6 ∪ Finset.Ico 6 (N + 2) := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range 6) (Finset.Ico 6 (N + 2)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
    have hzero : ∑ m ∈ Finset.Ico 6 (N + 2), g m = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      simp only [Finset.mem_Ico] at hm
      rw [hg m hm.2, corbinoGrad4_apply]
      simp [corbinoGrad4Row0_eq_zero_of_ge hm.1]
    have hsum6 : (∑ k : Fin (N + 2), |corbinoGrad4 N ⟨0, by omega⟩ k|) =
        (N : ℝ) * ∑ c : Fin 6, |corbinoGrad4Row0 c.1| := by
      rw [Finset.sum_fin_eq_sum_range]
      trans ∑ m ∈ Finset.range (N + 2), g m
      · dsimp only [g]
      · rw [hsplit, Finset.sum_union hdisj, hzero, add_zero, ← Fin.sum_univ_eq_sum_range g 6,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [hg c.1 (by omega), corbinoGrad4_apply]
        simp [abs_mul, abs_of_nonneg hN0]
    rw [hsum6, Fin.sum_univ_six]
    norm_num [corbinoGrad4Row0_def]
    nlinarith
  have hrow1_bound : (∑ k : Fin (N + 2), |corbinoGrad4 N ⟨1, by omega⟩ k|) ≤ (N : ℝ) * 10 := by
    let g : ℕ → ℝ := fun m ↦
      if hm : m < N + 2 then |corbinoGrad4 N ⟨1, by omega⟩ ⟨m, hm⟩| else 0
    have hg : ∀ m (hm : m < N + 2), g m = |corbinoGrad4 N ⟨1, by omega⟩ ⟨m, hm⟩| :=
      fun m hm ↦ dite_eq_left hm
    have hsplit : Finset.range (N + 2) = Finset.range 5 ∪ Finset.Ico 5 (N + 2) := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range 5) (Finset.Ico 5 (N + 2)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
    have hzero : ∑ m ∈ Finset.Ico 5 (N + 2), g m = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      simp only [Finset.mem_Ico] at hm
      rw [hg m hm.2, corbinoGrad4_apply]
      simp [corbinoGrad4Row1_eq_zero_of_ge hm.1]
    have hsum5 : (∑ k : Fin (N + 2), |corbinoGrad4 N ⟨1, by omega⟩ k|) =
        (N : ℝ) * ∑ c : Fin 5, |corbinoGrad4Row1 c.1| := by
      rw [Finset.sum_fin_eq_sum_range]
      trans ∑ m ∈ Finset.range (N + 2), g m
      · dsimp only [g]
      · rw [hsplit, Finset.sum_union hdisj, hzero, add_zero, ← Fin.sum_univ_eq_sum_range g 5,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [hg c.1 (by omega), corbinoGrad4_apply]
        simp [abs_mul, abs_of_nonneg hN0]
    rw [hsum5, Fin.sum_univ_five]
    norm_num [corbinoGrad4Row1_def]
    nlinarith
  have hrefl : ∀ (s : Fin (N + 1)), s.1 < 2 → j.1 = N - s.1 →
      (∑ k : Fin (N + 2), |corbinoGrad4 N j k|) = ∑ k : Fin (N + 2), |corbinoGrad4 N s k| := by
    intro s _ hjs
    refine Finset.sum_bij (fun (k : Fin (N + 2)) _ ↦ ⟨N + 1 - k.1, by omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun k1 _ k2 _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun k _ ↦ ⟨⟨N + 1 - k.1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
      (fun k _ ↦ ?_)
    have hj_rev : (⟨N - s.1, by omega⟩ : Fin (N + 1)) = j := Fin.ext hjs.symm
    have hg := corbinoGrad4_rev hN s k
    rw [hj_rev] at hg
    rw [hg, abs_neg]
  by_cases hj0 : j.1 = 0
  · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0; rw [hj_eq]; exact hrow0_bound
  · by_cases hj1 : j.1 = 1
    · have hj_eq : j = ⟨1, by omega⟩ := Fin.ext hj1; rw [hj_eq]; exact hrow1_bound
    · by_cases hjN1 : j.1 = N - 1
      · rw [hrefl ⟨1, by omega⟩ (by norm_num) hjN1]; exact hrow1_bound
      · by_cases hjN : j.1 = N
        · rw [hrefl ⟨0, by omega⟩ (by norm_num) (by simp [hjN])]; exact hrow0_bound
        · let k0 : Fin (N + 2) := ⟨j.1 - 1, by omega⟩
          let k1 : Fin (N + 2) := ⟨j.1, by omega⟩
          let k2 : Fin (N + 2) := ⟨j.1 + 1, by omega⟩
          let k3 : Fin (N + 2) := ⟨j.1 + 2, by omega⟩
          have hne01 : k0 ≠ k1 := by
            intro h; have := congrArg Fin.val h; simp [k0, k1] at this; omega
          have hne02 : k0 ≠ k2 := by
            intro h; have := congrArg Fin.val h; simp [k0, k2] at this
          have hne03 : k0 ≠ k3 := by
            intro h; have := congrArg Fin.val h; simp [k0, k3] at this; omega
          have hne12 : k1 ≠ k2 := by
            intro h; have := congrArg Fin.val h; simp [k1, k2] at this
          have hne13 : k1 ≠ k3 := by
            intro h; have := congrArg Fin.val h; simp [k1, k3] at this
          have hne23 : k2 ≠ k3 := by
            intro h; have := congrArg Fin.val h; simp [k2, k3] at this
          rw [← Finset.add_sum_erase (f := fun k ↦ |corbinoGrad4 N j k|) _ (Finset.mem_univ k0),
            ← Finset.add_sum_erase (f := fun k ↦ |corbinoGrad4 N j k|) _
              (Finset.mem_erase.mpr ⟨hne01.symm, Finset.mem_univ k1⟩),
            ← Finset.add_sum_erase (f := fun k ↦ |corbinoGrad4 N j k|) _
              (Finset.mem_erase.mpr ⟨hne12.symm,
                Finset.mem_erase.mpr ⟨hne02.symm, Finset.mem_univ k2⟩⟩),
            ← Finset.add_sum_erase (f := fun k ↦ |corbinoGrad4 N j k|) _
              (Finset.mem_erase.mpr ⟨hne23.symm,
                Finset.mem_erase.mpr ⟨hne13.symm,
                  Finset.mem_erase.mpr ⟨hne03.symm, Finset.mem_univ k3⟩⟩⟩)]
          have hrest : ∑ x ∈ (((Finset.univ.erase k0).erase k1).erase k2).erase k3,
              |corbinoGrad4 N j x| = 0 := by
            refine Finset.sum_eq_zero fun x hx ↦ ?_
            simp only [Finset.mem_erase] at hx
            have hv0 : x.1 + 1 ≠ j.1 := fun h ↦ hx.2.2.2.1 (Fin.ext (by simp [k0]; omega))
            have hv1 : x.1 ≠ j.1 := fun h ↦ hx.2.2.1 (Fin.ext (by simp [k1]; omega))
            have hv2 : x.1 ≠ j.1 + 1 := fun h ↦ hx.2.1 (Fin.ext (by simp [k2]; omega))
            have hv3 : x.1 ≠ j.1 + 2 := fun h ↦ hx.1 (Fin.ext (by simp [k3]; omega))
            rw [corbinoGrad4_apply]
            simp [hj0, hj1, hjN1, hjN, staggeredInterior4_def, hv0, hv1, hv2, hv3]
          rw [hrest, add_zero]
          have e0 : |corbinoGrad4 N j k0| = (N : ℝ) * (1 / 24) := by
            rw [corbinoGrad4_apply, abs_mul, abs_of_nonneg hN0]
            have h1 : j.1 - 1 + 1 = j.1 := Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)
            simp [hj0, hj1, hjN1, hjN, staggeredInterior4_def, k0, h1]
          have e1 : |corbinoGrad4 N j k1| = (N : ℝ) * (9 / 8) := by
            rw [corbinoGrad4_apply, abs_mul, abs_of_nonneg hN0]
            simp [hj0, hj1, hjN1, hjN, staggeredInterior4_def, k1]
            norm_num
          have e2 : |corbinoGrad4 N j k2| = (N : ℝ) * (9 / 8) := by
            rw [corbinoGrad4_apply, abs_mul, abs_of_nonneg hN0]
            have hne2 : j.1 + 1 + 1 ≠ j.1 := by omega
            simp [hj0, hj1, hjN1, hjN, staggeredInterior4_def, k2, hne2]
            norm_num
          have e3 : |corbinoGrad4 N j k3| = (N : ℝ) * (1 / 24) := by
            rw [corbinoGrad4_apply, abs_mul, abs_of_nonneg hN0]
            have hne3 : j.1 + 2 + 1 ≠ j.1 := by omega
            simp [hj0, hj1, hjN1, hjN, staggeredInterior4_def, k3, hne3]
            norm_num
          rw [e0, e1, e2, e3]
          nlinarith

/-- Fourth-order $\mathcal{O}(h^4)$ truncation error bound for `corbinoGrad4` on $C^5$ scalar
fields $f : \mathbb{R} \to \mathbb{R}$: for all $N \ge 8$ and all grid nodes $\mathcal{N}_j$,
$|(\mathbf{G}_4 \hat{f})_j - f'(\mathcal{N}_j)| \le 430 \, \|f^{(5)}\|_{L^\infty([0,1])} h^4$. -/
theorem corbinoGrad4_trunc_bound {N : ℕ} (hN : 8 ≤ N) {f : ℝ → ℝ} (hf : ContDiff ℝ 5 f)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ y ∈ Icc (0 : ℝ) 1, |iteratedDeriv 5 f y| ≤ M)
    (j : Fin (N + 1)) :
    |(corbinoGrad4 N *ᵥ fun k ↦ f (extCellNode N k)) j - deriv f (gridNode N j)| ≤
      430 * M * (gridStep N) ^ 4 := by
  have hh0 : 0 ≤ gridStep N := gridStep_nonneg N
  let P := taylorPoly4 f (gridNode N j)
  have hP := corbinoGrad4_mulVec_poly4 hN P (taylorPoly4_natDegree_le f (gridNode N j)) j
  rw [taylorPoly4_derivative_eval] at hP
  have hdiff : (corbinoGrad4 N *ᵥ fun k ↦ f (extCellNode N k)) j - deriv f (gridNode N j) =
      ∑ k : Fin (N + 2), corbinoGrad4 N j k * (f (extCellNode N k) - P.eval (extCellNode N k)) := by
    rw [← hP, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hdiff]
  have hterm : ∀ k : Fin (N + 2),
      |corbinoGrad4 N j k * (f (extCellNode N k) - P.eval (extCellNode N k))| ≤
        |corbinoGrad4 N j k| * (M * ((11 / 2) * gridStep N) ^ 5 / 120) := by
    intro k
    rw [abs_mul]
    by_cases hne : corbinoGrad4 N j k = 0
    · rw [hne, abs_zero, zero_mul]
      positivity
    · refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hrem := abs_sub_taylorPoly4_eval_le hf hM0 hM
        (gridNode_mem_Icc (by omega) j) (extCellNode_mem_Icc N k)
      have hdist := corbinoGrad4_stencil_dist_le hN j k hne
      refine le_trans hrem (div_le_div_of_nonneg_right ?_ (by norm_num))
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) hdist 5) hM0
  have hmul : (N : ℝ) * gridStep N = 1 := mul_gridStep_cancel (by omega)
  calc |∑ k : Fin (N + 2), corbinoGrad4 N j k * (f (extCellNode N k) - P.eval (extCellNode N k))|
    _ ≤ ∑ k : Fin (N + 2),
          |corbinoGrad4 N j k * (f (extCellNode N k) - P.eval (extCellNode N k))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin (N + 2), |corbinoGrad4 N j k| * (M * ((11 / 2) * gridStep N) ^ 5 / 120) :=
      Finset.sum_le_sum fun k _ ↦ hterm k
    _ = (∑ k : Fin (N + 2), |corbinoGrad4 N j k|) * (M * ((11 / 2) * gridStep N) ^ 5 / 120) := by
      rw [← Finset.sum_mul]
    _ ≤ ((N : ℝ) * 10) * (M * ((11 / 2) * gridStep N) ^ 5 / 120) :=
      mul_le_mul_of_nonneg_right
        (corbinoGrad4_row_l1_le hN j) (by positivity)
    _ = (10 * (11 / 2 : ℝ) ^ 5 / 120) * ((N : ℝ) * gridStep N) * M *
          (gridStep N) ^ 4 := by ring
    _ = (10 * (11 / 2 : ℝ) ^ 5 / 120) * M * (gridStep N) ^ 4 := by rw [hmul, mul_one]
    _ ≤ 430 * M * (gridStep N) ^ 4 := by
      have hconst : (10 * (11 / 2 : ℝ) ^ 5 / 120) ≤ 430 := by
        norm_num
      nlinarith [pow_nonneg hh0 4]

end Papers.arxiv_2310_04998

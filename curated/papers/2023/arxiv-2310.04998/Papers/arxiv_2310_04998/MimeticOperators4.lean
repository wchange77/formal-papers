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

public import Papers.arxiv_2310_04998.MimeticContinuum

/-!
# Fourth-Order Castillo–Grone / Corbino–Castillo Staggered Mimetic Operators

This module formalizes the fourth-order staggered Castillo–Grone / Corbino–Castillo mimetic
operators and their positivity, conservation, and boundary-convergence properties from Section 2
("Mimetic Discretization Methods") of Srinivasan and Castillo, *High Order Mimetic Symplectic
Methods For Hamiltonian Systems* (`arXiv:2310.04998v1`), under standard Lean axioms.
Fourth-order polynomial exactness and Taylor truncation bounds are proved in
`Papers.«arxiv-2310.04998».MimeticAccuracy4`.

For every grid size $N \ge 8$, we construct the fourth-order staggered divergence matrix
`corbinoDiv4`, the gradient matrix `corbinoGrad4`, and the positive-weight diagonal quadrature
vectors `corbinoQuadQ4` and `corbinoQuadP4`, and prove:

1. **Strict positivity** of all diagonal quadrature weights (`corbinoQuadQ4_pos`,
   `corbinoQuadP4_pos`).
2. **Exact discrete global conservation laws** (`quadInner_corbinoDiv4_one`,
   `quadInner_one_corbinoGrad4`).
3. **Second-order staggered interpolants** (`staggeredInterpD2`, `staggeredInterpG2`,
   `staggeredInterpD2_mulVec_affine`, `staggeredInterpG2_mulVec_affine`).

Interior duality, non-exactness of $\hat{\mathbf{B}}_4$, and $\mathcal{O}(h^2)$ boundary
convergence are proved in `Papers.«arxiv-2310.04998».MimeticBoundary4`.

## Main declarations

- `Papers.«arxiv-2310.04998».staggeredInterpD2`, `Papers.«arxiv-2310.04998».staggeredInterpG2`,
  `Papers.«arxiv-2310.04998».staggeredInterpD2_mulVec_affine`,
  `Papers.«arxiv-2310.04998».staggeredInterpG2_mulVec_affine`
- `Papers.«arxiv-2310.04998».corbinoDiv4`, `Papers.«arxiv-2310.04998».corbinoGrad4`,
  `Papers.«arxiv-2310.04998».corbinoQuadQ4`, `Papers.«arxiv-2310.04998».corbinoQuadP4`
- `Papers.«arxiv-2310.04998».corbinoQuadQ4_pos`, `Papers.«arxiv-2310.04998».corbinoQuadP4_pos`
- `Papers.«arxiv-2310.04998».quadInner_corbinoDiv4_one`,
  `Papers.«arxiv-2310.04998».quadInner_one_corbinoGrad4`

## Source correspondence

- `SymplecticMethods_Report.tex`, Section 2 ("Mimetic Discretization Methods", lines 119–146).
-/

public section

namespace Papers.arxiv_2310_04998

open Set Filter Matrix Polynomial
open scoped Topology

/-! ### Stencils, Operators, and Quadrature Weights (`N ≥ 8`) -/

/-- Left boundary row stencil of `corbinoDiv4` on columns `0..5`. -/
noncomputable def corbinoDiv4Row0 (c : ℕ) : ℝ :=
  match c with
  | 0 => -4751 / 5192
  | 1 => 909 / 1298
  | 2 => 6091 / 15576
  | 3 => -1165 / 5192
  | 4 => 129 / 2596
  | 5 => -25 / 15576
  | _ => 0

theorem corbinoDiv4Row0_def (c : ℕ) :
    corbinoDiv4Row0 c =
      match c with
      | 0 => -4751 / 5192
      | 1 => 909 / 1298
      | 2 => 6091 / 15576
      | 3 => -1165 / 5192
      | 4 => 129 / 2596
      | 5 => -25 / 15576
      | _ => 0 := by rfl

/-- Centered fourth-order staggered interior stencil `[1/24, -9/8, 9/8, -1/24]` at index
offset `j = i - 1, i, i + 1, i + 2`. -/
noncomputable def staggeredInterior4 (i j : ℕ) : ℝ :=
  if j + 1 = i then 1 / 24
  else if j = i then -9 / 8
  else if j = i + 1 then 9 / 8
  else if j = i + 2 then -1 / 24
  else 0

theorem staggeredInterior4_def (i j : ℕ) :
    staggeredInterior4 i j =
      if j + 1 = i then 1 / 24
      else if j = i then -9 / 8
      else if j = i + 1 then 9 / 8
      else if j = i + 2 then -1 / 24
      else 0 := by rfl

/-- Fourth-order Castillo–Grone / Corbino–Castillo staggered divergence matrix
$\mathbf{D}_4 \in \mathbb{R}^{N \times (N+1)}$ on $[0, 1]$ (for $N \ge 8$). -/
noncomputable def corbinoDiv4 (N : ℕ) : Matrix (Fin N) (Fin (N + 1)) ℝ :=
  Matrix.of fun i j ↦
    (N : ℝ) *
      if i.1 = 0 then corbinoDiv4Row0 j.1
      else if i.1 = N - 1 then -corbinoDiv4Row0 (N - j.1)
      else staggeredInterior4 i.1 j.1

theorem corbinoDiv4_def (N : ℕ) :
    corbinoDiv4 N = Matrix.of fun i j ↦
      (N : ℝ) *
        if i.1 = 0 then corbinoDiv4Row0 j.1
        else if i.1 = N - 1 then -corbinoDiv4Row0 (N - j.1)
        else staggeredInterior4 i.1 j.1 := by rfl

@[simp, grind =]
theorem corbinoDiv4_apply (N : ℕ) (i : Fin N) (j : Fin (N + 1)) :
    corbinoDiv4 N i j =
      (N : ℝ) *
        if i.1 = 0 then corbinoDiv4Row0 j.1
        else if i.1 = N - 1 then -corbinoDiv4Row0 (N - j.1)
        else staggeredInterior4 i.1 j.1 := by rfl

/-- Dimensionless interior cell weight profile `[649/576, 143/192, 75/64, 551/576]` near a
boundary of `corbinoQuadQ4`. -/
noncomputable def corbinoWeightQ (d : ℕ) : ℝ :=
  match d with
  | 0 => 649 / 576
  | 1 => 143 / 192
  | 2 => 75 / 64
  | 3 => 551 / 576
  | _ => 1

/-- Fourth-order Castillo–Grone / Corbino–Castillo extended cell quadrature weights
$q_4 \in \mathbb{R}^{N+2}$ (for $N \ge 8$). -/
noncomputable def corbinoQuadQ4 (N : ℕ) : Fin (N + 2) → ℝ :=
  fun k ↦
    gridStep N *
      if k.1 = 0 ∨ k.1 = N + 1 then 1
      else if k.1 - 1 < 4 then corbinoWeightQ (k.1 - 1)
      else if N - k.1 < 4 then corbinoWeightQ (N - k.1)
      else 1

theorem corbinoQuadQ4_def (N : ℕ) :
    corbinoQuadQ4 N = fun k ↦
      gridStep N *
        if k.1 = 0 ∨ k.1 = N + 1 then 1
        else if k.1 - 1 < 4 then corbinoWeightQ (k.1 - 1)
        else if N - k.1 < 4 then corbinoWeightQ (N - k.1)
        else 1 := by rfl

@[simp, grind =]
theorem corbinoQuadQ4_apply (N : ℕ) (k : Fin (N + 2)) :
    corbinoQuadQ4 N k =
      gridStep N *
        if k.1 = 0 ∨ k.1 = N + 1 then 1
        else if k.1 - 1 < 4 then corbinoWeightQ (k.1 - 1)
        else if N - k.1 < 4 then corbinoWeightQ (N - k.1)
        else 1 := by rfl

/-- Left boundary row `0` stencil of `corbinoGrad4` on columns `0..5`. -/
noncomputable def corbinoGrad4Row0 (c : ℕ) : ℝ :=
  match c with
  | 0 => -47888 / 14245
  | 1 => 1790 / 407
  | 2 => -14545 / 9768
  | 3 => 8997 / 16280
  | 4 => -2335 / 22792
  | 5 => 25 / 9768
  | _ => 0

theorem corbinoGrad4Row0_def (c : ℕ) :
    corbinoGrad4Row0 c =
      match c with
      | 0 => -47888 / 14245
      | 1 => 1790 / 407
      | 2 => -14545 / 9768
      | 3 => 8997 / 16280
      | 4 => -2335 / 22792
      | 5 => 25 / 9768
      | _ => 0 := by rfl

/-- Near-boundary row `1` stencil of `corbinoGrad4` on columns `0..4`. -/
noncomputable def corbinoGrad4Row1 (c : ℕ) : ℝ :=
  match c with
  | 0 => 16 / 105
  | 1 => -31 / 24
  | 2 => 29 / 24
  | 3 => -3 / 40
  | 4 => 1 / 168
  | _ => 0

theorem corbinoGrad4Row1_def (c : ℕ) :
    corbinoGrad4Row1 c =
      match c with
      | 0 => 16 / 105
      | 1 => -31 / 24
      | 2 => 29 / 24
      | 3 => -3 / 40
      | 4 => 1 / 168
      | _ => 0 := by rfl

/-- Fourth-order Castillo–Grone / Corbino–Castillo staggered gradient matrix
$\mathbf{G}_4 \in \mathbb{R}^{(N+1) \times (N+2)}$ on $[0, 1]$ (for $N \ge 8$). -/
noncomputable def corbinoGrad4 (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 2)) ℝ :=
  Matrix.of fun j k ↦
    (N : ℝ) *
      if j.1 = 0 then corbinoGrad4Row0 k.1
      else if j.1 = 1 then corbinoGrad4Row1 k.1
      else if j.1 = N - 1 then -corbinoGrad4Row1 (N + 1 - k.1)
      else if j.1 = N then -corbinoGrad4Row0 (N + 1 - k.1)
      else staggeredInterior4 j.1 k.1

theorem corbinoGrad4_def (N : ℕ) :
    corbinoGrad4 N = Matrix.of fun j k ↦
      (N : ℝ) *
        if j.1 = 0 then corbinoGrad4Row0 k.1
        else if j.1 = 1 then corbinoGrad4Row1 k.1
        else if j.1 = N - 1 then -corbinoGrad4Row1 (N + 1 - k.1)
        else if j.1 = N then -corbinoGrad4Row0 (N + 1 - k.1)
        else staggeredInterior4 j.1 k.1 := by rfl

@[simp, grind =]
theorem corbinoGrad4_apply (N : ℕ) (j : Fin (N + 1)) (k : Fin (N + 2)) :
    corbinoGrad4 N j k =
      (N : ℝ) *
        if j.1 = 0 then corbinoGrad4Row0 k.1
        else if j.1 = 1 then corbinoGrad4Row1 k.1
        else if j.1 = N - 1 then -corbinoGrad4Row1 (N + 1 - k.1)
        else if j.1 = N then -corbinoGrad4Row0 (N + 1 - k.1)
        else staggeredInterior4 j.1 k.1 := by rfl

/-- Dimensionless nodal weight profile `[407/1152, 473/384, 343/384, 1177/1152]` near a boundary
of `corbinoQuadP4`. -/
noncomputable def corbinoWeightP (d : ℕ) : ℝ :=
  match d with
  | 0 => 407 / 1152
  | 1 => 473 / 384
  | 2 => 343 / 384
  | 3 => 1177 / 1152
  | _ => 1

/-- Fourth-order Castillo–Grone / Corbino–Castillo nodal quadrature weights
$p_4 \in \mathbb{R}^{N+1}$ (for $N \ge 8$). -/
noncomputable def corbinoQuadP4 (N : ℕ) : Fin (N + 1) → ℝ :=
  fun j ↦
    gridStep N *
      if j.1 < 4 then corbinoWeightP j.1
      else if N - j.1 < 4 then corbinoWeightP (N - j.1)
      else 1

theorem corbinoQuadP4_def (N : ℕ) :
    corbinoQuadP4 N = fun j ↦
      gridStep N *
        if j.1 < 4 then corbinoWeightP j.1
        else if N - j.1 < 4 then corbinoWeightP (N - j.1)
        else 1 := by rfl

@[simp, grind =]
theorem corbinoQuadP4_apply (N : ℕ) (j : Fin (N + 1)) :
    corbinoQuadP4 N j =
      gridStep N *
        if j.1 < 4 then corbinoWeightP j.1
        else if N - j.1 < 4 then corbinoWeightP (N - j.1)
        else 1 := by rfl

/-! ### Positivity and Symmetry Helpers -/

private theorem corbinoWeightQ_pos (d : ℕ) : 0 < corbinoWeightQ d := by
  match d with
  | 0 | 1 | 2 | 3 => norm_num [corbinoWeightQ]
  | _ + 4 => norm_num [corbinoWeightQ]

private theorem corbinoWeightP_pos (d : ℕ) : 0 < corbinoWeightP d := by
  match d with
  | 0 | 1 | 2 | 3 => norm_num [corbinoWeightP]
  | _ + 4 => norm_num [corbinoWeightP]

/-- Strict positivity of all fourth-order extended cell quadrature weights for $N \ge 8$. -/
theorem corbinoQuadQ4_pos {N : ℕ} (hN : 8 ≤ N) (k : Fin (N + 2)) :
    0 < corbinoQuadQ4 N k := by
  rw [corbinoQuadQ4_apply]
  refine mul_pos (gridStep_pos (by omega)) ?_
  split_ifs
  · exact zero_lt_one
  · exact corbinoWeightQ_pos _
  · exact corbinoWeightQ_pos _
  · exact zero_lt_one

/-- Strict positivity of all fourth-order nodal quadrature weights for $N \ge 8$. -/
theorem corbinoQuadP4_pos {N : ℕ} (hN : 8 ≤ N) (j : Fin (N + 1)) :
    0 < corbinoQuadP4 N j := by
  rw [corbinoQuadP4_apply]
  refine mul_pos (gridStep_pos (by omega)) ?_
  split_ifs
  · exact corbinoWeightP_pos _
  · exact corbinoWeightP_pos _
  · exact zero_lt_one

/-- Support bound `corbinoDiv4Row0 c = 0` for `6 ≤ c`. -/
theorem corbinoDiv4Row0_eq_zero_of_ge {c : ℕ} (hc : 6 ≤ c) :
    corbinoDiv4Row0 c = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hc
  rw [Nat.add_comm 6 d]
  rfl

/-- Support bound `corbinoGrad4Row0 c = 0` for `6 ≤ c`. -/
theorem corbinoGrad4Row0_eq_zero_of_ge {c : ℕ} (hc : 6 ≤ c) :
    corbinoGrad4Row0 c = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hc
  rw [Nat.add_comm 6 d]
  rfl

/-- Support bound `corbinoGrad4Row1 c = 0` for `5 ≤ c`. -/
theorem corbinoGrad4Row1_eq_zero_of_ge {c : ℕ} (hc : 5 ≤ c) :
    corbinoGrad4Row1 c = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hc
  rw [Nat.add_comm 5 d]
  rfl

/-- Lower support bound `staggeredInterior4 i j = 0` for `j + 1 < i`. -/
theorem staggeredInterior4_eq_zero_of_lt {i j : ℕ} (h : j + 1 < i) :
    staggeredInterior4 i j = 0 := by
  dsimp [staggeredInterior4]; split_ifs <;> first | omega | rfl

/-- Upper support bound `staggeredInterior4 i j = 0` for `i + 2 < j`. -/
theorem staggeredInterior4_eq_zero_of_gt {i j : ℕ} (h : i + 2 < j) :
    staggeredInterior4 i j = 0 := by
  dsimp [staggeredInterior4]; split_ifs <;> first | omega | rfl

/-- Antisymmetry `staggeredInterior4 i j + staggeredInterior4 j (i + 1) = 0`. -/
theorem staggeredInterior4_antisymm (i j : ℕ) :
    staggeredInterior4 i j + staggeredInterior4 j (i + 1) = 0 := by
  dsimp [staggeredInterior4]; split_ifs <;> first | omega | norm_num

/-- Entrywise upper bound `|corbinoWeightQ d| ≤ 4 / 3`. -/
theorem corbinoWeightQ_le (d : ℕ) : |corbinoWeightQ d| ≤ 4 / 3 := by
  match d with
  | 0 | 1 | 2 | 3 => norm_num [corbinoWeightQ]
  | _ + 4 => norm_num [corbinoWeightQ]

/-- Entrywise upper bound `|corbinoWeightP d| ≤ 2`. -/
theorem corbinoWeightP_le (d : ℕ) : |corbinoWeightP d| ≤ 2 := by
  match d with
  | 0 | 1 | 2 | 3 => norm_num [corbinoWeightP]
  | _ + 4 => norm_num [corbinoWeightP]

/-- Entrywise upper bound `|corbinoDiv4Row0 c| ≤ 9 / 8`. -/
theorem abs_corbinoDiv4Row0_le (c : ℕ) : |corbinoDiv4Row0 c| ≤ 9 / 8 := by
  match c with
  | 0 | 1 | 2 | 3 | 4 | 5 => norm_num [corbinoDiv4Row0]
  | _ + 6 => norm_num [corbinoDiv4Row0]

/-- Entrywise upper bound `|corbinoGrad4Row0 c| ≤ 5`. -/
theorem abs_corbinoGrad4Row0_le (c : ℕ) : |corbinoGrad4Row0 c| ≤ 5 := by
  match c with
  | 0 | 1 | 2 | 3 | 4 | 5 => norm_num [corbinoGrad4Row0]
  | _ + 6 => norm_num [corbinoGrad4Row0]

/-- Entrywise upper bound `|corbinoGrad4Row1 c| ≤ 5`. -/
theorem abs_corbinoGrad4Row1_le (c : ℕ) : |corbinoGrad4Row1 c| ≤ 5 := by
  match c with
  | 0 | 1 | 2 | 3 | 4 => norm_num [corbinoGrad4Row1]
  | _ + 5 => norm_num [corbinoGrad4Row1]

/-- Entrywise upper bound `|staggeredInterior4 i j| ≤ 9 / 8`. -/
theorem abs_staggeredInterior4_le (i j : ℕ) : |staggeredInterior4 i j| ≤ 9 / 8 := by
  dsimp [staggeredInterior4]; split_ifs <;> norm_num

/-- Zero row sum of `corbinoDiv4Row0` over `0..5`. -/
theorem sum_range_corbinoDiv4Row0 : (∑ m ∈ Finset.range 6, corbinoDiv4Row0 m) = 0 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num [corbinoDiv4Row0]

/-- Zero row sum of `corbinoGrad4Row0` over `0..5`. -/
theorem sum_range_corbinoGrad4Row0 : (∑ m ∈ Finset.range 6, corbinoGrad4Row0 m) = 0 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num [corbinoGrad4Row0]

/-- Zero row sum of `corbinoGrad4Row1` over `0..4`. -/
theorem sum_range_corbinoGrad4Row1 : (∑ m ∈ Finset.range 5, corbinoGrad4Row1 m) = 0 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num [corbinoGrad4Row1]

/-- Zero 4-point stencil sum of `staggeredInterior4 m` on `m - 1 .. m + 2` for `1 ≤ m`. -/
theorem sum_range_staggeredInterior4 {m : ℕ} (hm : 1 ≤ m) :
    (∑ r ∈ Finset.range 4, staggeredInterior4 m (m - 1 + r)) = 0 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  dsimp only [staggeredInterior4]; split_ifs <;> first | omega | norm_num

/-- Corner entry product `corbinoGrad4Row0 0 * corbinoWeightP 0 = -2993 / 2520`. -/
theorem corbinoGrad4Row0_zero_mul_weightP_zero :
    corbinoGrad4Row0 0 * corbinoWeightP 0 = -2993 / 2520 := by
  norm_num [corbinoGrad4Row0, corbinoWeightP]

private theorem staggeredInterior4_rev {N i j : ℕ} (hi : i < N) (hj : j ≤ N) :
    staggeredInterior4 (N - 1 - i) j = -staggeredInterior4 i (N - j) := by
  dsimp only [staggeredInterior4]; split_ifs <;> first | omega | norm_num

private theorem staggeredInterior4_rev_node {N j k : ℕ} (hj : j ≤ N) (hk : k ≤ N + 1) :
    staggeredInterior4 (N - j) k = -staggeredInterior4 j (N + 1 - k) := by
  dsimp only [staggeredInterior4]; split_ifs <;> first | omega | norm_num

private theorem corbinoQuadQ4_interior_eq {N : ℕ} (i : Fin N) :
    corbinoQuadQ4 N i.castSucc.succ =
      gridStep N *
        if i.1 < 4 then corbinoWeightQ i.1
        else if N - 1 - i.1 < 4 then corbinoWeightQ (N - 1 - i.1)
        else 1 := by
  rw [corbinoQuadQ4_apply]
  have hval : i.castSucc.succ.1 = i.1 + 1 := by simp [Fin.val_castSucc]
  have hne : ¬(i.1 + 1 = 0 ∨ i.1 + 1 = N + 1) := by have := i.isLt; omega
  have hsub1 : (i.1 + 1) - 1 = i.1 := by omega
  have hsub2 : N - (i.1 + 1) = N - 1 - i.1 := by omega
  rw [hval, ite_eq_right_iff.mpr fun h ↦ (hne h).elim, hsub1, hsub2]

/-- Antisymmetric spatial reflection identity for `corbinoDiv4`. -/
theorem corbinoDiv4_rev {N : ℕ} (hN : 8 ≤ N) (i : Fin N) (j : Fin (N + 1)) :
    corbinoDiv4 N ⟨N - 1 - i.1, by omega⟩ j =
      -corbinoDiv4 N i ⟨N - j.1, by omega⟩ := by
  rw [corbinoDiv4_apply, corbinoDiv4_apply]
  have h1 : N - (N - j.1) = j.1 := by have := j.isLt; omega
  dsimp only
  split_ifs <;> first | omega | (ring; done) | (rw [h1]; ring) |
    (rw [staggeredInterior4_rev i.isLt (Nat.le_of_lt_succ j.isLt)]; ring)

private theorem corbinoQuadQ4_rev {N : ℕ} (hN : 8 ≤ N) (i : Fin N) :
    corbinoQuadQ4 N (⟨N - 1 - i.1, by omega⟩ : Fin N).castSucc.succ =
      corbinoQuadQ4 N i.castSucc.succ := by
  rw [corbinoQuadQ4_interior_eq, corbinoQuadQ4_interior_eq]
  have h1 : N - 1 - (N - 1 - i.1) = i.1 := by have := i.isLt; omega
  dsimp only
  split_ifs <;> first | omega | (rw [h1]) | rfl

/-- Antisymmetric spatial reflection identity for `corbinoGrad4`. -/
theorem corbinoGrad4_rev {N : ℕ} (hN : 8 ≤ N) (j : Fin (N + 1)) (k : Fin (N + 2)) :
    corbinoGrad4 N ⟨N - j.1, by omega⟩ k =
      -corbinoGrad4 N j ⟨N + 1 - k.1, by omega⟩ := by
  rw [corbinoGrad4_apply, corbinoGrad4_apply]
  have h1 : N + 1 - (N + 1 - k.1) = k.1 := by have := k.isLt; omega
  dsimp only
  split_ifs <;> first | omega | (ring; done) | (rw [h1]; ring) |
    (rw [staggeredInterior4_rev_node (Nat.le_of_lt_succ j.isLt) (Nat.le_of_lt_succ k.isLt)]; ring)

private theorem corbinoQuadP4_rev {N : ℕ} (hN : 8 ≤ N) (j : Fin (N + 1)) :
    corbinoQuadP4 N ⟨N - j.1, by omega⟩ = corbinoQuadP4 N j := by
  rw [corbinoQuadP4_apply, corbinoQuadP4_apply]
  have h1 : N - (N - j.1) = j.1 := by have := j.isLt; omega
  dsimp only
  split_ifs <;> first | omega | (rw [h1]) | rfl

/-! ### Exact Discrete Global Conservation Laws -/

private noncomputable def fluxPotential4 (m j : ℕ) : ℝ :=
  (if j = 0 then (-1 : ℝ) else 0) +
  (if j = m then (-1 / 24 : ℝ) else 0) +
  (if j = m + 1 then (13 / 12 : ℝ) else 0) +
  (if j = m + 2 then (-1 / 24 : ℝ) else 0)

private theorem fluxPotential4_step {m j : ℕ} (hm : 3 ≤ m) :
    fluxPotential4 m j + staggeredInterior4 (m + 1) j = fluxPotential4 (m + 1) j := by
  dsimp only [fluxPotential4, staggeredInterior4]
  split_ifs <;> first | omega | norm_num

private theorem sum_corbinoDiv4_left4 {N : ℕ} (hN : 8 ≤ N) (j : Fin (N + 1)) :
    (∑ r : Fin 4, corbinoQuadQ4 N ⟨r.1 + 1, by omega⟩ *
      corbinoDiv4 N ⟨r.1, by omega⟩ j) = fluxPotential4 3 j.1 := by
  have hmul : gridStep N * (N : ℝ) = 1 := gridStep_mul_cancel (by omega)
  have hterm : ∀ r : Fin 4,
      corbinoQuadQ4 N ⟨r.1 + 1, by omega⟩ * corbinoDiv4 N ⟨r.1, by omega⟩ j =
        corbinoWeightQ r.1 *
          (if r.1 = 0 then corbinoDiv4Row0 j.1 else staggeredInterior4 r.1 j.1) := by
    intro r
    have hq : corbinoQuadQ4 N ⟨r.1 + 1, by omega⟩ = gridStep N * corbinoWeightQ r.1 := by
      rw [corbinoQuadQ4_apply]
      have hne : ¬(r.1 + 1 = 0 ∨ r.1 + 1 = N + 1) := by omega
      simp only [hne, ↓reduceIte, Nat.add_sub_cancel, r.isLt]
    have hd : corbinoDiv4 N ⟨r.1, by omega⟩ j =
        (N : ℝ) * (if r.1 = 0 then corbinoDiv4Row0 j.1 else staggeredInterior4 r.1 j.1) := by
      rw [corbinoDiv4_apply]
      have hneN : r.1 ≠ N - 1 := by omega
      simp only [hneN, ↓reduceIte]
    rw [hq, hd]
    calc (gridStep N * corbinoWeightQ r.1) *
          ((N : ℝ) * if r.1 = 0 then corbinoDiv4Row0 j.1 else staggeredInterior4 r.1 j.1)
      _ = (gridStep N * (N : ℝ)) * (corbinoWeightQ r.1 *
          if r.1 = 0 then corbinoDiv4Row0 j.1 else staggeredInterior4 r.1 j.1) := by ring
      _ = _ := by rw [hmul, one_mul]
  simp_rw [hterm, Fin.sum_univ_four]
  dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two, fluxPotential4]
  change corbinoWeightQ 0 * corbinoDiv4Row0 j.1 + corbinoWeightQ 1 * staggeredInterior4 1 j.1 +
      corbinoWeightQ 2 * staggeredInterior4 2 j.1 + corbinoWeightQ 3 * staggeredInterior4 3 j.1 =
    (if j.1 = 0 then (-1 : ℝ) else 0) + (if j.1 = 3 then (-1 / 24 : ℝ) else 0) +
      (if j.1 = 3 + 1 then (13 / 12 : ℝ) else 0) + (if j.1 = 3 + 2 then (-1 / 24 : ℝ) else 0)
  rcases Nat.lt_or_ge j.1 6 with hj6 | hj6
  · interval_cases h : j.1 <;>
      norm_num [corbinoWeightQ, corbinoDiv4Row0, staggeredInterior4]
  · rw [corbinoDiv4Row0_eq_zero_of_ge hj6,
      staggeredInterior4_eq_zero_of_gt (by omega),
      staggeredInterior4_eq_zero_of_gt (by omega),
      staggeredInterior4_eq_zero_of_gt (by omega)]
    have hn0 : j.1 ≠ 0 := by omega
    have hn3 : j.1 ≠ 3 := by omega
    have hn4 : j.1 ≠ 3 + 1 := by omega
    have hn5 : j.1 ≠ 3 + 2 := by omega
    simp [hn0, hn3, hn4, hn5]

/-- Column-sum telescoping identity for `corbinoQuadQ4` weighted `corbinoDiv4`. -/
theorem sum_corbinoDiv4_col {N : ℕ} (hN : 8 ≤ N) (j : Fin (N + 1)) :
    (∑ i : Fin N, corbinoQuadQ4 N i.castSucc.succ * corbinoDiv4 N i j) =
      (if j = Fin.last N then (1 : ℝ) else 0) - (if j = 0 then (1 : ℝ) else 0) := by
  have hmul : gridStep N * (N : ℝ) = 1 := gridStep_mul_cancel (by omega)
  let T : Fin N → ℝ := fun i ↦ corbinoQuadQ4 N i.castSucc.succ * corbinoDiv4 N i j
  have hright : (∑ r : Fin 4, T ⟨N - 1 - r.1, by omega⟩) = -fluxPotential4 3 (N - j.1) := by
    let jRev : Fin (N + 1) := ⟨N - j.1, by omega⟩
    have hrev := sum_corbinoDiv4_left4 hN jRev
    have hterm : ∀ r : Fin 4,
        T ⟨N - 1 - r.1, by omega⟩ =
          -(corbinoQuadQ4 N ⟨r.1 + 1, by omega⟩ * corbinoDiv4 N ⟨r.1, by omega⟩ jRev) := by
      intro r
      dsimp only [T]
      have hq := corbinoQuadQ4_rev hN ⟨r.1, by omega⟩
      have hd := corbinoDiv4_rev hN ⟨r.1, by omega⟩ j
      have hcast : (⟨r.1, by omega⟩ : Fin N).castSucc.succ = ⟨r.1 + 1, by omega⟩ := by
        ext; simp
      rw [hq, hcast, hd]; ring
    simp_rw [hterm, Finset.sum_neg_distrib, hrev]
    rfl
  let fNat : ℕ → ℝ := fun m ↦ if hm : m < N then T ⟨m, hm⟩ else 0
  have hval : ∀ (m : ℕ) (hm : m < N), fNat m = T ⟨m, hm⟩ := fun m hm ↦ dite_eq_left hm
  have hrange1 : Finset.range N =
      Finset.range 4 ∪ (Finset.Ico 4 (N - 4) ∪ Finset.Ico (N - 4) N) := by
    ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj1 : Disjoint (Finset.range 4) (Finset.Ico 4 (N - 4) ∪ Finset.Ico (N - 4) N) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico] at hx1 hx2; omega
  have hdisj2 : Disjoint (Finset.Ico 4 (N - 4)) (Finset.Ico (N - 4) N) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Ico] at hx1 hx2; omega
  have hpart1 : (∑ m ∈ Finset.range 4, fNat m) =
      ∑ r : Fin 4, corbinoQuadQ4 N ⟨r.1 + 1, by omega⟩ * corbinoDiv4 N ⟨r.1, by omega⟩ j := by
    rw [← Fin.sum_univ_eq_sum_range fNat 4]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hval r.1 (by omega)]; rfl
  have hpart2 : (∑ m ∈ Finset.Ico 4 (N - 4), fNat m) =
      ∑ m ∈ Finset.Ico 4 (N - 4), staggeredInterior4 m j.1 := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    simp only [Finset.mem_Ico] at hm
    rw [hval m (by omega)]
    dsimp only [T]
    rw [corbinoQuadQ4_interior_eq ⟨m, by omega⟩, corbinoDiv4_apply]
    have hm1 : ¬(m < 4) := by omega
    have hm2 : ¬(N - 1 - m < 4) := by omega
    have hm3 : ¬(m = 0) := by omega
    have hm4 : ¬(m = N - 1) := by omega
    simp only [hm1, hm2, hm3, hm4, ↓reduceIte, mul_one]
    calc gridStep N * ((N : ℝ) * staggeredInterior4 m j.1)
      _ = (gridStep N * (N : ℝ)) * staggeredInterior4 m j.1 := by ring
      _ = staggeredInterior4 m j.1 := by rw [hmul, one_mul]
  have hpart3 : (∑ m ∈ Finset.Ico (N - 4) N, fNat m) =
      ∑ r : Fin 4, T ⟨N - 1 - r.1, by omega⟩ := by
    symm
    refine Finset.sum_bij (fun (r : Fin 4) _ ↦ N - 1 - r.1) ?_ ?_ ?_ ?_
    · intro r _; simp only [Finset.mem_Ico]; omega
    · intro r1 _ r2 _ h; ext; omega
    · intro m hm; simp only [Finset.mem_Ico] at hm
      exact ⟨⟨N - 1 - m, by omega⟩, Finset.mem_univ _, by change N - 1 - (N - 1 - m) = m; omega⟩
    · intro r _; exact (hval (N - 1 - r.1) (by omega)).symm
  have hsum_eq : (∑ i : Fin N, T i) =
      fluxPotential4 (N - 5) j.1 + (-fluxPotential4 3 (N - j.1)) := by
    rw [Finset.sum_fin_eq_sum_range, hrange1, Finset.sum_union hdisj1, Finset.sum_union hdisj2,
      ← add_assoc, hpart1, hpart2, hpart3, sum_corbinoDiv4_left4 hN j, hright]
    have hmid : ∀ K : ℕ, 3 ≤ K →
        fluxPotential4 3 j.1 + (∑ m ∈ Finset.Ico 4 (K + 1), staggeredInterior4 m j.1) =
          fluxPotential4 K j.1 := by
      intro K hK; induction K, hK using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        rw [Finset.sum_Ico_succ_top (by omega), ← add_assoc, ih, fluxPotential4_step hk]
    have hK : N - 4 = (N - 5) + 1 := by omega
    rw [hK, hmid (N - 5) (by omega)]
  change (∑ i : Fin N, T i) = _
  rw [hsum_eq]
  dsimp only [fluxPotential4]
  have := j.isLt
  have hj0 : (j = 0) ↔ (j.1 = 0) := Fin.ext_iff
  have hjN : (j = Fin.last N) ↔ (j.1 = N) := Fin.ext_iff
  simp only [hj0, hjN]
  split_ifs <;> first | omega | norm_num

/-- Exact discrete global conservation law for the fourth-order divergence operator `corbinoDiv4`:
$\langle \hat{\mathbf{D}}_4 v, \mathbf{1} \rangle_{Q_4} = v_N - v_0$ for all $N \ge 8$. -/
theorem quadInner_corbinoDiv4_one {N : ℕ} (hN : 8 ≤ N) (v : Fin (N + 1) → ℝ) :
    quadInner (corbinoQuadQ4 N) (augmentDiv (corbinoDiv4 N) *ᵥ v) 1 =
      v (Fin.last N) - v 0 := by
  rw [quadInner_apply, sum_fin_add_two]
  simp only [Pi.one_apply, mul_one]
  rw [augmentDiv_mulVec_zero, augmentDiv_mulVec_last, zero_mul, zero_mul, zero_add, add_zero]
  have hcast : ∀ i : Fin N, (augmentDiv (corbinoDiv4 N) *ᵥ v) i.castSucc.succ =
      ∑ j : Fin (N + 1), corbinoDiv4 N i j * v j := fun i ↦ by
    rw [augmentDiv_mulVec_castSucc_succ, Matrix.mulVec, dotProduct]
  simp_rw [hcast]
  have hswap : (∑ i : Fin N, (∑ j : Fin (N + 1), corbinoDiv4 N i j * v j) *
      corbinoQuadQ4 N i.castSucc.succ) =
      ∑ j : Fin (N + 1), (∑ i : Fin N, corbinoQuadQ4 N i.castSucc.succ * corbinoDiv4 N i j) *
        v j := by
    trans ∑ i : Fin N, ∑ j : Fin (N + 1),
        (corbinoQuadQ4 N i.castSucc.succ * corbinoDiv4 N i j) * v j
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
  rw [hswap]
  simp_rw [sum_corbinoDiv4_col hN, sub_mul, Finset.sum_sub_distrib]
  simp

private theorem sum_corbinoGrad4_left4 {N : ℕ} (hN : 8 ≤ N) (k : Fin (N + 2)) :
    (∑ r : Fin 4, corbinoQuadP4 N ⟨r.1, by omega⟩ *
      corbinoGrad4 N ⟨r.1, by omega⟩ k) = fluxPotential4 3 k.1 := by
  have hmul : gridStep N * (N : ℝ) = 1 := gridStep_mul_cancel (by omega)
  have hterm : ∀ r : Fin 4,
      corbinoQuadP4 N ⟨r.1, by omega⟩ * corbinoGrad4 N ⟨r.1, by omega⟩ k =
        corbinoWeightP r.1 *
          (if r.1 = 0 then corbinoGrad4Row0 k.1
           else if r.1 = 1 then corbinoGrad4Row1 k.1
           else staggeredInterior4 r.1 k.1) := by
    intro r
    have hp : corbinoQuadP4 N ⟨r.1, by omega⟩ = gridStep N * corbinoWeightP r.1 := by
      rw [corbinoQuadP4_apply]; simp [r.isLt]
    have hg : corbinoGrad4 N ⟨r.1, by omega⟩ k =
        (N : ℝ) *
          (if r.1 = 0 then corbinoGrad4Row0 k.1
           else if r.1 = 1 then corbinoGrad4Row1 k.1
           else staggeredInterior4 r.1 k.1) := by
      rw [corbinoGrad4_apply]
      have hne1 : r.1 ≠ N - 1 := by omega
      have hne2 : r.1 ≠ N := by omega
      simp only [hne1, hne2, ↓reduceIte]
    rw [hp, hg]
    calc (gridStep N * corbinoWeightP r.1) *
          ((N : ℝ) * (if r.1 = 0 then corbinoGrad4Row0 k.1
            else if r.1 = 1 then corbinoGrad4Row1 k.1 else staggeredInterior4 r.1 k.1))
      _ = (gridStep N * (N : ℝ)) * (corbinoWeightP r.1 *
          (if r.1 = 0 then corbinoGrad4Row0 k.1
           else if r.1 = 1 then corbinoGrad4Row1 k.1 else staggeredInterior4 r.1 k.1)) := by ring
      _ = _ := by rw [hmul, one_mul]
  simp_rw [hterm, Fin.sum_univ_four]
  dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two, fluxPotential4]
  change corbinoWeightP 0 * corbinoGrad4Row0 k.1 + corbinoWeightP 1 * corbinoGrad4Row1 k.1 +
      corbinoWeightP 2 * staggeredInterior4 2 k.1 + corbinoWeightP 3 * staggeredInterior4 3 k.1 =
    (if k.1 = 0 then (-1 : ℝ) else 0) + (if k.1 = 3 then (-1 / 24 : ℝ) else 0) +
      (if k.1 = 3 + 1 then (13 / 12 : ℝ) else 0) + (if k.1 = 3 + 2 then (-1 / 24 : ℝ) else 0)
  rcases Nat.lt_or_ge k.1 6 with hk6 | hk6
  · interval_cases h : k.1 <;>
      norm_num [corbinoWeightP, corbinoGrad4Row0, corbinoGrad4Row1, staggeredInterior4]
  · rw [corbinoGrad4Row0_eq_zero_of_ge hk6,
      corbinoGrad4Row1_eq_zero_of_ge (by omega),
      staggeredInterior4_eq_zero_of_gt (by omega),
      staggeredInterior4_eq_zero_of_gt (by omega)]
    have hn0 : k.1 ≠ 0 := by omega
    have hn3 : k.1 ≠ 3 := by omega
    have hn4 : k.1 ≠ 3 + 1 := by omega
    have hn5 : k.1 ≠ 3 + 2 := by omega
    simp [hn0, hn3, hn4, hn5]

/-- Column-sum telescoping identity for `corbinoQuadP4` weighted `corbinoGrad4`. -/
theorem sum_corbinoGrad4_col {N : ℕ} (hN : 8 ≤ N) (k : Fin (N + 2)) :
    (∑ j : Fin (N + 1), corbinoQuadP4 N j * corbinoGrad4 N j k) =
      (if k = Fin.last (N + 1) then (1 : ℝ) else 0) - (if k = 0 then (1 : ℝ) else 0) := by
  have hmul : gridStep N * (N : ℝ) = 1 := gridStep_mul_cancel (by omega)
  let U : Fin (N + 1) → ℝ := fun j ↦ corbinoQuadP4 N j * corbinoGrad4 N j k
  have hright : (∑ r : Fin 4, U ⟨N - r.1, by omega⟩) = -fluxPotential4 3 (N + 1 - k.1) := by
    let kRev : Fin (N + 2) := ⟨N + 1 - k.1, by omega⟩
    have hrev := sum_corbinoGrad4_left4 hN kRev
    have hterm : ∀ r : Fin 4,
        U ⟨N - r.1, by omega⟩ =
          -(corbinoQuadP4 N ⟨r.1, by omega⟩ * corbinoGrad4 N ⟨r.1, by omega⟩ kRev) := by
      intro r
      dsimp only [U]
      rw [corbinoQuadP4_rev hN ⟨r.1, by omega⟩, corbinoGrad4_rev hN ⟨r.1, by omega⟩ k]
      ring
    simp_rw [hterm, Finset.sum_neg_distrib, hrev]
    rfl
  let gNat : ℕ → ℝ := fun m ↦ if hm : m < N + 1 then U ⟨m, hm⟩ else 0
  have hval : ∀ (m : ℕ) (hm : m < N + 1), gNat m = U ⟨m, hm⟩ := fun m hm ↦ dite_eq_left hm
  have hrange1 : Finset.range (N + 1) =
      Finset.range 4 ∪ (Finset.Ico 4 (N - 3) ∪ Finset.Ico (N - 3) (N + 1)) := by
    ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj1 : Disjoint (Finset.range 4)
      (Finset.Ico 4 (N - 3) ∪ Finset.Ico (N - 3) (N + 1)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico] at hx1 hx2; omega
  have hdisj2 : Disjoint (Finset.Ico 4 (N - 3)) (Finset.Ico (N - 3) (N + 1)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Ico] at hx1 hx2; omega
  have hpart1 : (∑ m ∈ Finset.range 4, gNat m) =
      ∑ r : Fin 4, corbinoQuadP4 N ⟨r.1, by omega⟩ * corbinoGrad4 N ⟨r.1, by omega⟩ k := by
    rw [← Fin.sum_univ_eq_sum_range gNat 4]
    refine Finset.sum_congr rfl fun r _ ↦ hval r.1 (by omega)
  have hpart2 : (∑ m ∈ Finset.Ico 4 (N - 3), gNat m) =
      ∑ m ∈ Finset.Ico 4 (N - 3), staggeredInterior4 m k.1 := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    simp only [Finset.mem_Ico] at hm
    rw [hval m (by omega)]
    dsimp only [U]
    rw [corbinoQuadP4_apply, corbinoGrad4_apply]
    have hm1 : ¬(m < 4) := by omega
    have hm2 : ¬(N - m < 4) := by omega
    have hm3 : ¬(m = 0) := by omega
    have hm4 : ¬(m = 1) := by omega
    have hm5 : ¬(m = N - 1) := by omega
    have hm6 : ¬(m = N) := by omega
    simp only [hm1, hm2, hm3, hm4, hm5, hm6, ↓reduceIte, mul_one]
    calc gridStep N * ((N : ℝ) * staggeredInterior4 m k.1)
      _ = (gridStep N * (N : ℝ)) * staggeredInterior4 m k.1 := by ring
      _ = staggeredInterior4 m k.1 := by rw [hmul, one_mul]
  have hpart3 : (∑ m ∈ Finset.Ico (N - 3) (N + 1), gNat m) =
      ∑ r : Fin 4, U ⟨N - r.1, by omega⟩ := by
    symm
    refine Finset.sum_bij (fun (r : Fin 4) _ ↦ N - r.1) ?_ ?_ ?_ ?_
    · intro r _; simp only [Finset.mem_Ico]; omega
    · intro r1 _ r2 _ h; ext; omega
    · intro m hm; simp only [Finset.mem_Ico] at hm
      exact ⟨⟨N - m, by omega⟩, Finset.mem_univ _, by change N - (N - m) = m; omega⟩
    · intro r _; exact (hval (N - r.1) (by omega)).symm
  have hsum_eq : (∑ j : Fin (N + 1), U j) =
      fluxPotential4 (N - 4) k.1 + (-fluxPotential4 3 (N + 1 - k.1)) := by
    rw [Finset.sum_fin_eq_sum_range, hrange1, Finset.sum_union hdisj1, Finset.sum_union hdisj2,
      ← add_assoc, hpart1, hpart2, hpart3, sum_corbinoGrad4_left4 hN k, hright]
    have hmid : ∀ K : ℕ, 3 ≤ K →
        fluxPotential4 3 k.1 + (∑ m ∈ Finset.Ico 4 (K + 1), staggeredInterior4 m k.1) =
          fluxPotential4 K k.1 := by
      intro K hK; induction K, hK using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        rw [Finset.sum_Ico_succ_top (by omega), ← add_assoc, ih, fluxPotential4_step hm]
    have hK : N - 3 = (N - 4) + 1 := by omega
    rw [hK, hmid (N - 4) (by omega)]
  change (∑ j : Fin (N + 1), U j) = _
  rw [hsum_eq]
  dsimp only [fluxPotential4]
  have := k.isLt
  have hk0 : (k = 0) ↔ (k.1 = 0) := Fin.ext_iff
  have hkN : (k = Fin.last (N + 1)) ↔ (k.1 = N + 1) := Fin.ext_iff
  simp only [hk0, hkN]
  split_ifs <;> first | omega | norm_num

/-- Exact discrete global conservation law for the fourth-order gradient operator `corbinoGrad4`:
$\langle \mathbf{1}, \mathbf{G}_4 \hat{f} \rangle_{P_4} = \hat{f}_{N+1} - \hat{f}_0$
for all $N \ge 8$. -/
theorem quadInner_one_corbinoGrad4 {N : ℕ} (hN : 8 ≤ N) (fHat : Fin (N + 2) → ℝ) :
    quadInner (corbinoQuadP4 N) 1 (corbinoGrad4 N *ᵥ fHat) =
      fHat (Fin.last (N + 1)) - fHat 0 := by
  rw [quadInner_apply]
  simp only [Pi.one_apply, one_mul, Matrix.mulVec, dotProduct]
  have hswap : (∑ j : Fin (N + 1), corbinoQuadP4 N j *
      ∑ k : Fin (N + 2), corbinoGrad4 N j k * fHat k) =
      ∑ k : Fin (N + 2), (∑ j : Fin (N + 1), corbinoQuadP4 N j * corbinoGrad4 N j k) *
        fHat k := by
    trans ∑ j : Fin (N + 1), ∑ k : Fin (N + 2),
        (corbinoQuadP4 N j * corbinoGrad4 N j k) * fHat k
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul _ _ _).symm
  rw [hswap]
  simp_rw [sum_corbinoGrad4_col hN, sub_mul, Finset.sum_sub_distrib]
  simp

/-! ### Staggered Interpolants -/

/-- Linear staggered interpolant $I_D \in \mathbb{R}^{(N+2) \times (N+1)}$ mapping nodal values
at $\mathcal{N}$ (`gridNode`) to extended cell centers $\hat{\mathcal{C}}$ (`extCellNode`),
preserving boundary nodes and averaging adjacent nodes on interior cells. -/
noncomputable def staggeredInterpD2 (N : ℕ) : Matrix (Fin (N + 2)) (Fin (N + 1)) ℝ :=
  Matrix.of fun k j ↦
    if k.1 = 0 then (if j.1 = 0 then 1 else 0)
    else if k.1 = N + 1 then (if j.1 = N then 1 else 0)
    else (if j.1 + 1 = k.1 then 1 / 2 else 0) + (if j.1 = k.1 then 1 / 2 else 0)

theorem staggeredInterpD2_def (N : ℕ) :
    staggeredInterpD2 N = Matrix.of fun k j ↦
      if k.1 = 0 then (if j.1 = 0 then 1 else 0)
      else if k.1 = N + 1 then (if j.1 = N then 1 else 0)
      else (if j.1 + 1 = k.1 then 1 / 2 else 0) + (if j.1 = k.1 then 1 / 2 else 0) := by rfl

@[simp, grind =]
theorem staggeredInterpD2_apply (N : ℕ) (k : Fin (N + 2)) (j : Fin (N + 1)) :
    staggeredInterpD2 N k j =
      if k.1 = 0 then (if j.1 = 0 then 1 else 0)
      else if k.1 = N + 1 then (if j.1 = N then 1 else 0)
      else (if j.1 + 1 = k.1 then 1 / 2 else 0) + (if j.1 = k.1 then 1 / 2 else 0) := by rfl

/-- Exactness of `staggeredInterpD2` on affine functions $x \mapsto a + b x$ sampled at grid
nodes (`gridNode`) and evaluated at extended cell centers (`extCellNode`). -/
theorem staggeredInterpD2_mulVec_affine {N : ℕ} (hN : 0 < N) (a b : ℝ) (k : Fin (N + 2)) :
    (staggeredInterpD2 N *ᵥ fun j ↦ a + b * gridNode N j) k = a + b * extCellNode N k := by
  refine fin_add_two_cases
    (P := fun k ↦
      (staggeredInterpD2 N *ᵥ fun j ↦ a + b * gridNode N j) k = a + b * extCellNode N k)
    ?_ ?_ ?_ k
  · rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single 0]
    · simp [staggeredInterpD2_apply]
    · intro j _ hj
      have hjv : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
      simp [staggeredInterpD2_apply, hjv]
    · simp
  · intro i
    rw [Matrix.mulVec, dotProduct, extCellNode_castSucc_succ, cellCenter_def]
    have h0 : i.castSucc.succ.1 ≠ 0 := by simp [Fin.val_castSucc]
    have hN1 : i.castSucc.succ.1 ≠ N + 1 := by simp [Fin.val_castSucc]; omega
    have h1 : ∀ j : Fin (N + 1), (j.1 + 1 = i.castSucc.succ.1) ↔ (j = i.castSucc) :=
      fun j ↦ ⟨fun h ↦ Fin.ext (by simp [Fin.val_castSucc] at h ⊢; omega),
        fun h ↦ by subst h; simp [Fin.val_castSucc]⟩
    have h2 : ∀ j : Fin (N + 1), (j.1 = i.castSucc.succ.1) ↔ (j = i.succ) :=
      fun j ↦ ⟨fun h ↦ Fin.ext (by simp [Fin.val_castSucc] at h ⊢; omega),
        fun h ↦ by subst h; simp [Fin.val_castSucc]⟩
    simp only [staggeredInterpD2_apply, h0, hN1, ↓reduceIte, h1, h2, add_mul,
      Finset.sum_add_distrib]
    have hs1 : (∑ j : Fin (N + 1), (if j = i.castSucc then (1 / 2 : ℝ) else 0) *
        (a + b * gridNode N j)) = (1 / 2 : ℝ) * (a + b * gridNode N i.castSucc) := by
      rw [Finset.sum_eq_single i.castSucc]
      · simp
      · intro j _ hj; simp [hj]
      · simp
    have hs2 : (∑ j : Fin (N + 1), (if j = i.succ then (1 / 2 : ℝ) else 0) *
        (a + b * gridNode N j)) = (1 / 2 : ℝ) * (a + b * gridNode N i.succ) := by
      rw [Finset.sum_eq_single i.succ]
      · simp
      · intro j _ hj; simp [hj]
      · simp
    rw [hs1, hs2, gridNode_def, gridNode_def]
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    ring
  · rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (Fin.last N)]
    · simp [staggeredInterpD2_apply, gridNode_last hN]
    · intro j _ hj
      have hjv : j.1 ≠ N := fun h ↦ hj (Fin.ext h)
      simp [staggeredInterpD2_apply, hjv]
    · simp

/-- Exactness of `staggeredInterpD2` on constant functions. -/
theorem staggeredInterpD2_mulVec_const {N : ℕ} (hN : 0 < N) (c : ℝ) (k : Fin (N + 2)) :
    (staggeredInterpD2 N *ᵥ fun _ ↦ c) k = c := by
  simpa using staggeredInterpD2_mulVec_affine hN c 0 k

/-- Linear staggered interpolant $I_G \in \mathbb{R}^{(N+1) \times (N+2)}$ mapping extended cell
values at $\hat{\mathcal{C}}$ (`extCellNode`) to grid nodes $\mathcal{N}$ (`gridNode`),
preserving boundary nodes and averaging adjacent cell centers at interior nodes. -/
noncomputable def staggeredInterpG2 (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 2)) ℝ :=
  Matrix.of fun j k ↦
    if j.1 = 0 then (if k.1 = 0 then 1 else 0)
    else if j.1 = N then (if k.1 = N + 1 then 1 else 0)
    else (if k.1 = j.1 then 1 / 2 else 0) + (if k.1 = j.1 + 1 then 1 / 2 else 0)

theorem staggeredInterpG2_def (N : ℕ) :
    staggeredInterpG2 N = Matrix.of fun j k ↦
      if j.1 = 0 then (if k.1 = 0 then 1 else 0)
      else if j.1 = N then (if k.1 = N + 1 then 1 else 0)
      else (if k.1 = j.1 then 1 / 2 else 0) + (if k.1 = j.1 + 1 then 1 / 2 else 0) := by rfl

@[simp, grind =]
theorem staggeredInterpG2_apply (N : ℕ) (j : Fin (N + 1)) (k : Fin (N + 2)) :
    staggeredInterpG2 N j k =
      if j.1 = 0 then (if k.1 = 0 then 1 else 0)
      else if j.1 = N then (if k.1 = N + 1 then 1 else 0)
      else (if k.1 = j.1 then 1 / 2 else 0) + (if k.1 = j.1 + 1 then 1 / 2 else 0) := by rfl

/-- Exactness of `staggeredInterpG2` on affine functions $x \mapsto a + b x$ sampled at extended
cell centers (`extCellNode`) and evaluated at grid nodes (`gridNode`). -/
theorem staggeredInterpG2_mulVec_affine {N : ℕ} (hN : 0 < N) (a b : ℝ) (j : Fin (N + 1)) :
    (staggeredInterpG2 N *ᵥ fun k ↦ a + b * extCellNode N k) j = a + b * gridNode N j := by
  by_cases hj0 : j.1 = 0
  · have hj_eq : j = 0 := Fin.ext hj0
    subst hj_eq
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single 0]
    · simp [staggeredInterpG2_apply]
    · intro k _ hk
      have hkv : k.1 ≠ 0 := fun h ↦ hk (Fin.ext h)
      simp [staggeredInterpG2_apply, hkv]
    · simp
  · by_cases hjN : j.1 = N
    · have hj_eq : j = Fin.last N := Fin.ext hjN
      subst hj_eq
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (Fin.last (N + 1))]
      · have h0 : N ≠ 0 := Nat.ne_of_gt hN
        simp [staggeredInterpG2_apply, h0, gridNode_last hN]
      · intro k _ hk
        have hkv : k.1 ≠ N + 1 := fun h ↦ hk (Fin.ext h)
        have h0 : N ≠ 0 := Nat.ne_of_gt hN
        simp [staggeredInterpG2_apply, h0, hkv]
      · simp
    · have hj_lt : j.1 < N := by have := j.isLt; omega
      let k1 : Fin (N + 2) := ⟨j.1, by omega⟩
      let k2 : Fin (N + 2) := ⟨j.1 + 1, by omega⟩
      have h1 : ∀ k : Fin (N + 2), (k.1 = j.1) ↔ (k = k1) :=
        fun k ↦ ⟨fun h ↦ Fin.ext h, fun h ↦ by subst h; rfl⟩
      have h2 : ∀ k : Fin (N + 2), (k.1 = j.1 + 1) ↔ (k = k2) :=
        fun k ↦ ⟨fun h ↦ Fin.ext h, fun h ↦ by subst h; rfl⟩
      rw [Matrix.mulVec, dotProduct]
      simp only [staggeredInterpG2_apply, hj0, hjN, ↓reduceIte, h1, h2, add_mul,
        Finset.sum_add_distrib]
      have hs1 : (∑ k : Fin (N + 2), (if k = k1 then (1 / 2 : ℝ) else 0) *
          (a + b * extCellNode N k)) = (1 / 2 : ℝ) * (a + b * extCellNode N k1) := by
        rw [Finset.sum_eq_single k1]
        · simp
        · intro k _ hk; simp [hk]
        · simp
      have hs2 : (∑ k : Fin (N + 2), (if k = k2 then (1 / 2 : ℝ) else 0) *
          (a + b * extCellNode N k)) = (1 / 2 : ℝ) * (a + b * extCellNode N k2) := by
        rw [Finset.sum_eq_single k2]
        · simp
        · intro k _ hk; simp [hk]
        · simp
      have hk1_eq : extCellNode N k1 = (((j.1 - 1 : ℕ) : ℝ) + 1 / 2) * gridStep N := by
        rw [extCellNode_def]
        have ha : k1.1 ≠ 0 := hj0
        have hb : k1.1 ≠ N + 1 := by simp [k1]; omega
        simp [k1, ha, hb]
      have hk2_eq : extCellNode N k2 = ((j.1 : ℝ) + 1 / 2) * gridStep N := by
        rw [extCellNode_def]
        have ha : k2.1 ≠ 0 := by simp [k2]
        have hb : k2.1 ≠ N + 1 := by simp [k2]; omega
        simp only [k2, ha, hb, ↓reduceIte, Nat.add_sub_cancel]
      have hj_pos : 1 ≤ j.1 := Nat.pos_of_ne_zero hj0
      have hj_sub : ((j.1 - 1 : ℕ) : ℝ) = (j.1 : ℝ) - 1 := by
        rw [Nat.cast_sub hj_pos, Nat.cast_one]
      rw [hs1, hs2, hk1_eq, hk2_eq, hj_sub, gridNode_def]
      ring

/-- Exactness of `staggeredInterpG2` on constant functions. -/
theorem staggeredInterpG2_mulVec_const {N : ℕ} (hN : 0 < N) (c : ℝ) (j : Fin (N + 1)) :
    (staggeredInterpG2 N *ᵥ fun _ ↦ c) j = c := by
  simpa using staggeredInterpG2_mulVec_affine hN c 0 j

attribute [nolint defsWithUnderscore] corbinoDiv4Row0 staggeredInterior4 corbinoDiv4 corbinoWeightQ
  corbinoQuadQ4 corbinoGrad4Row0 corbinoGrad4Row1 corbinoGrad4 corbinoWeightP corbinoQuadP4
  staggeredInterpD2 staggeredInterpG2

end Papers.arxiv_2310_04998

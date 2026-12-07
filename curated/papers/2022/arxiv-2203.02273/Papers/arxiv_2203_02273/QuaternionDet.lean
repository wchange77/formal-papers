module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchao He, Mengda Wu, Yonghui Xia, "The
   eigenvector-eigenvalue identity for the quaternion matrix with its algorithm and computer
   program", arXiv:2203.02273, https://arxiv.org/abs/2203.02273. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Perm.Cycle.Factors
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Papers.arxiv_2203_02273.Spectral

/-!
# Chen's Quaternion Determinant and Elementary Properties

This module defines Chen's permutation-cycle determinant $\det A$ for square quaternion matrices
$A \in \mathbb{H}^{n \times n}$ (Definition 2.1), ordered walk products along disjoint cycles,
and basic evaluations on $0 \times 0$, $1 \times 1$, $2 \times 2$, diagonal, and $1$-bordered
matrices.

## Main declarations

- `Papers.arxiv_2203_02273.cycleProd`, `cycleProd_def`: ordered product along a single disjoint
  cycle starting at its largest element.
- `Papers.arxiv_2203_02273.permTerm`, `permTerm_def`: signed normal-form cycle product.
- `Papers.arxiv_2203_02273.qdet`, `qdet_def`: Chen's quaternion determinant $\det A$
  (Definition 2.1).
- `Papers.arxiv_2203_02273.qdet_zero`, `qdet_one`, `qdet_two`, `qdet_diagonal`,
  `qdet_diagonal_coe`, `qdet_borderOne`: explicit evaluations and $1$-bordering invariance.
- `Papers.arxiv_2203_02273.star_chainProd_of_isHermitian`, `re_chainProd_rotate`:
  conjugation-reversal and cyclic-rotation identities for closed walks in Hermitian matrices.

## Source correspondence

- Section 2 (`main.tex`, lines 177–199): Definition 2.1.
-/

public section

namespace Papers.arxiv_2203_02273

open Matrix Equiv.Perm

/-- Ordered cycle product of entries of $A \in \mathbb{H}^{n \times n}$ at index $m$ for
permutation $\sigma \in S_n$, evaluated in normal form where each cycle starts at its maximum
element (`main.tex`, lines 182–196). -/
def cycleProd {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (σ : Equiv.Perm (Fin n)) (m : Fin n) : Quaternion ℝ :=
  if σ m = m then A m m
  else if ∀ x ∈ (σ.cycleOf m).support, x ≤ m then
    let k := (σ.cycleOf m).support.card
    (List.range k).foldl (fun acc t ↦ acc * A ((σ ^ t) m) ((σ ^ (t + 1)) m)) 1
  else 1

/-- Signed normal-form cycle product associated to $\sigma \in S_n$ (`main.tex`, line 182). -/
def permTerm {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (σ : Equiv.Perm (Fin n)) : Quaternion ℝ :=
  ((Equiv.Perm.sign σ : ℤ) : ℝ) •
    ((List.finRange n).reverse.foldl (fun acc m ↦ acc * cycleProd A σ m) 1)

/-- Definition 2.1: Chen's determinant $\det A$ of a quaternion matrix
$A \in \mathbb{H}^{n \times n}$, defined by summing signed disjoint-cycle products arranged in
descending normal form $n_1 > n_2 > \cdots > n_r \ge 1$ with $n_j$ maximal in its cycle. -/
def qdet {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) : Quaternion ℝ :=
  ∑ σ : Equiv.Perm (Fin n), permTerm A σ

theorem cycleProd_def {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (σ : Equiv.Perm (Fin n)) (m : Fin n) :
    cycleProd A σ m =
      if σ m = m then A m m
      else if ∀ x ∈ (σ.cycleOf m).support, x ≤ m then
        let k := (σ.cycleOf m).support.card
        (List.range k).foldl (fun acc t ↦ acc * A ((σ ^ t) m) ((σ ^ (t + 1)) m)) 1
      else 1 := by
  unfold cycleProd
  rfl

theorem permTerm_def {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (σ : Equiv.Perm (Fin n)) :
    permTerm A σ =
      ((Equiv.Perm.sign σ : ℤ) : ℝ) •
        ((List.finRange n).reverse.foldl (fun acc m ↦ acc * cycleProd A σ m) 1) := by
  unfold permTerm
  rfl

theorem qdet_def {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    qdet A = ∑ σ : Equiv.Perm (Fin n), permTerm A σ := by
  unfold qdet
  rfl

/-- For a $0 \times 0$ quaternion matrix, $\det A = 1$. -/
theorem qdet_zero (A : Matrix (Fin 0) (Fin 0) (Quaternion ℝ)) : qdet A = 1 := by
  simp [qdet, permTerm]

/-- For a $1 \times 1$ quaternion matrix, $\det A = a_{0,0}$. -/
theorem qdet_one (A : Matrix (Fin 1) (Fin 1) (Quaternion ℝ)) : qdet A = A 0 0 := by
  simp [qdet, permTerm, cycleProd, List.finRange]

/-- For a $2 \times 2$ quaternion matrix, $\det A = a_{1,1} a_{0,0} - a_{1,0} a_{0,1}$. -/
theorem qdet_two (A : Matrix (Fin 2) (Fin 2) (Quaternion ℝ)) :
    qdet A = A 1 1 * A 0 0 - A 1 0 * A 0 1 := by
  rw [qdet_def]
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases Fin.exists_fin_two.mp ⟨σ 0, rfl⟩ with h0 | h0
    · left
      refine Equiv.ext fun i ↦ ?_
      fin_cases i
      · exact h0
      · have h1 : σ 1 ≠ 0 := by
          intro h10
          have : (1 : Fin 2) = 0 := σ.injective (h10.trans h0.symm)
          contradiction
        rcases Fin.exists_fin_two.mp ⟨σ 1, rfl⟩ with h1' | h1'
        · exact absurd h1' h1
        · exact h1'
    · right
      refine Equiv.ext fun i ↦ ?_
      fin_cases i
      · simp [h0]
      · have h1 : σ 1 ≠ 1 := by
          intro h11
          have : (1 : Fin 2) = 0 := σ.injective (h11.trans h0.symm)
          contradiction
        rcases Fin.exists_fin_two.mp ⟨σ 1, rfl⟩ with h1' | h1'
        · simp [h1']
        · exact absurd h1' h1
  rw [huniv, Finset.sum_pair (by decide)]
  have h1 : permTerm A 1 = A 1 1 * A 0 0 := by
    simp [permTerm, cycleProd, List.finRange]
  have hswap : permTerm A (Equiv.swap 0 1) = -(A 1 0 * A 0 1) := by
    let τ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    have hsign : Equiv.Perm.sign τ = -1 := Equiv.Perm.sign_swap (by decide)
    have hcyc : Equiv.Perm.IsCycle τ := Equiv.Perm.isCycle_swap (by decide)
    have hcyc1 : τ.cycleOf 1 = τ := hcyc.cycleOf_eq (by decide)
    have hcyc0 : τ.cycleOf 0 = τ := hcyc.cycleOf_eq (by decide)
    have hsupp : τ.support = {0, 1} := Equiv.Perm.support_swap (by decide)
    have hcard : (τ.cycleOf 1).support.card = 2 := by
      rw [hcyc1, hsupp]
      decide
    have hmax1 : ∀ x ∈ (τ.cycleOf 1).support, x ≤ (1 : Fin 2) := by
      intro x hx
      rw [hcyc1, hsupp] at hx
      fin_cases x <;> decide
    have hnmax0 : ¬ ∀ x ∈ (τ.cycleOf 0).support, x ≤ (0 : Fin 2) := by
      intro hall
      have hmem : (1 : Fin 2) ∈ (τ.cycleOf 0).support := by
        rw [hcyc0, hsupp]
        decide
      exact absurd (hall 1 hmem) (by decide)
    have hc1 : cycleProd A τ 1 = A 1 0 * A 0 1 := by
      simp only [cycleProd, show τ 1 ≠ 1 by decide, ↓reduceIte]
      split_ifs
      rw [hcard]
      have hsq : (τ ^ 2) 1 = 1 := by
        rw [pow_two]
        simp [τ]
      simp [τ, List.range_succ, hsq]
    have hc0 : cycleProd A τ 0 = 1 := by
      simp only [cycleProd, show τ 0 ≠ 0 by decide, ↓reduceIte]
      split_ifs
      rfl
    have hfin2 : (List.finRange 2).reverse = [1, 0] := by decide
    change permTerm A τ = -(A 1 0 * A 0 1)
    simp only [permTerm, hsign, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
      neg_smul, one_smul, hfin2, List.foldl_cons, List.foldl_nil, hc1, hc0, one_mul, mul_one]
  rw [h1, hswap, sub_eq_add_neg]

/-- Product of a list of entries along a directed walk starting at `x` and following `ys`. -/
def chainProd {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (x : Fin n)
    (ys : List (Fin n)) : Quaternion ℝ :=
  (ys.foldl (fun (p : Fin n × Quaternion ℝ) y ↦ (y, p.2 * A p.1 y)) (x, 1)).2

private lemma foldl_chain_aux {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    ∀ (ys : List (Fin n)) (x : Fin n) (q : Quaternion ℝ),
      (ys.foldl (fun (p : Fin n × Quaternion ℝ) y ↦ (y, p.2 * A p.1 y)) (x, q)).2 =
        q * chainProd A x ys
  | [], x, q => by
    unfold chainProd
    simp
  | y :: ys, x, q => by
    unfold chainProd
    simp only [List.foldl_cons, one_mul]
    rw [foldl_chain_aux A ys y (q * A x y), foldl_chain_aux A ys y (A x y), mul_assoc]

@[simp]
theorem chainProd_nil {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (x : Fin n) :
    chainProd A x [] = 1 := by
  unfold chainProd
  rfl

@[simp]
theorem chainProd_cons {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (x y : Fin n) (ys : List (Fin n)) :
    chainProd A x (y :: ys) = A x y * chainProd A y ys := by
  unfold chainProd
  simp only [List.foldl_cons, one_mul]
  exact foldl_chain_aux A ys y (A x y)

theorem chainProd_append_cons {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    ∀ (ys zs : List (Fin n)) (x z : Fin n),
      chainProd A x (ys ++ z :: zs) = chainProd A x (ys ++ [z]) * chainProd A z zs
  | [], zs, x, z => by simp
  | y :: ys, zs, x, z => by
    simp only [List.cons_append, chainProd_cons, chainProd_append_cons A ys zs y z, mul_assoc]

/-- Reversing a directed walk in a quaternion Hermitian matrix takes the quaternion conjugate of
its ordered product. -/
theorem star_chainProd_path_of_isHermitian {n : ℕ} {H : Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    (hH : H.IsHermitian) :
    ∀ (ys : List (Fin n)) (x z : Fin n),
      star (chainProd H x (ys ++ [z])) = chainProd H z (ys.reverse ++ [x])
  | [], x, z => by
    have hxz : star (H x z) = H z x := by
      have := congrFun (congrFun hH.eq z) x
      simpa [Matrix.conjTranspose_apply] using this
    simp [hxz]
  | y :: ys, x, z => by
    have hxy : star (H x y) = H y x := by
      have := congrFun (congrFun hH.eq y) x
      simpa [Matrix.conjTranspose_apply] using this
    rw [List.cons_append, chainProd_cons, star_mul, hxy,
      star_chainProd_path_of_isHermitian hH ys y z,
      List.reverse_cons, List.append_assoc, List.singleton_append,
      chainProd_append_cons H ys.reverse [x] z y]
    simp

/-- Reversing a closed cycle in a quaternion Hermitian matrix takes the quaternion conjugate of
its ordered product. -/
theorem star_chainProd_of_isHermitian {n : ℕ} {H : Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    (hH : H.IsHermitian) (ys : List (Fin n)) (x : Fin n) :
    star (chainProd H x (ys ++ [x])) = chainProd H x (ys.reverse ++ [x]) :=
  star_chainProd_path_of_isHermitian hH ys x x

/-- Cyclic rotation of a closed cycle preserves the real part of its ordered product. -/
theorem re_chainProd_rotate {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (u v : List (Fin n)) (x z : Fin n) :
    (chainProd A x (u ++ (z :: (v ++ [x])))).re =
      (chainProd A z (v ++ (x :: (u ++ [z])))).re := by
  rw [chainProd_append_cons A u (v ++ [x]) x z, chainProd_append_cons A v (u ++ [z]) z x]
  simp
  ring

private lemma foldl_mul_zero {α : Type*} (l : List α) (f : α → Quaternion ℝ) :
    l.foldl (fun acc x ↦ acc * f x) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- For a diagonal matrix, Chen's determinant equals the descending diagonal product. -/
theorem qdet_diagonal {n : ℕ} (d : Fin n → Quaternion ℝ) :
    qdet (Matrix.diagonal d) =
      (List.finRange n).reverse.foldl (fun acc m ↦ acc * d m) 1 := by
  rw [qdet_def, Finset.sum_eq_single 1]
  · have hcp1 : ∀ m : Fin n, cycleProd (Matrix.diagonal d) 1 m = d m := fun m ↦ by
      simp [cycleProd]
    simp only [permTerm, map_one, Units.val_one, Int.cast_one, one_smul, hcp1]
  · intro σ _ hσ1
    have hnotfix : ∃ x : Fin n, σ x ≠ x := by
      by_contra hall
      push Not at hall
      exact hσ1 (Equiv.ext hall)
    obtain ⟨x₀, hx₀⟩ := hnotfix
    let B := (σ.cycleOf x₀).support
    have hBne : B.Nonempty := ⟨x₀, Equiv.Perm.mem_support.mpr (by
      rw [Equiv.Perm.cycleOf_apply_self]
      exact hx₀)⟩
    let m := B.max' hBne
    have hmB : m ∈ B := Finset.max'_mem B hBne
    have hsame : σ.SameCycle x₀ m := by
      by_contra hns
      have hmem : (σ.cycleOf x₀) m ≠ m := Equiv.Perm.mem_support.mp hmB
      exact hmem (Equiv.Perm.cycleOf_apply_of_not_sameCycle hns)
    have hcycle_eq : σ.cycleOf m = σ.cycleOf x₀ := hsame.cycleOf_eq.symm
    have hsm : σ m ≠ m := by
      have hm_supp : (σ.cycleOf x₀) m ≠ m := Equiv.Perm.mem_support.mp hmB
      rw [← hcycle_eq, Equiv.Perm.cycleOf_apply_self] at hm_supp
      exact hm_supp
    have hmax : ∀ x ∈ (σ.cycleOf m).support, x ≤ m := by
      intro x hx
      rw [hcycle_eq] at hx
      exact Finset.le_max' B x hx
    have hcard_pos : 0 < (σ.cycleOf m).support.card :=
      Finset.card_pos.mpr ⟨m, by rw [hcycle_eq]; exact hmB⟩
    have hcp : cycleProd (Matrix.diagonal d) σ m = 0 := by
      simp only [cycleProd, hsm, ↓reduceIte]
      split_ifs
      cases hk : (σ.cycleOf m).support.card with
      | zero => omega
      | succ k' =>
        rw [List.range_succ_eq_map, List.foldl_cons]
        have hdiag0 : (Matrix.diagonal d) ((σ ^ 0) m) ((σ ^ 1) m) = 0 := by
          simp [Ne.symm hsm]
        rw [hdiag0, one_mul]
        exact foldl_mul_zero _ _
    have hmem_list : m ∈ (List.finRange n).reverse := by
      simp [List.mem_finRange]
    have hfold0 : (List.finRange n).reverse.foldl
        (fun acc i ↦ acc * cycleProd (Matrix.diagonal d) σ i) 1 = 0 := by
      obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hmem_list
      rw [hl, List.foldl_append, List.foldl_cons, hcp, mul_zero]
      exact foldl_mul_zero _ _
    simp [permTerm, hfold0]
  · intro h
    exact (h (Finset.mem_univ 1)).elim

/-- For a real diagonal matrix embedded in $\mathbb{H}^{n \times n}$, $\det$ equals the product of
its diagonal entries. -/
theorem qdet_diagonal_coe {n : ℕ} (d : Fin n → ℝ) :
    qdet (Matrix.diagonal fun i ↦ (d i : Quaternion ℝ)) =
      ((∏ i : Fin n, d i : ℝ) : Quaternion ℝ) := by
  rw [qdet_diagonal]
  have hfold : ∀ (l : List (Fin n)),
      l.foldl (fun acc m ↦ acc * (d m : Quaternion ℝ)) 1 =
        ((l.foldl (fun acc m ↦ acc * d m) 1 : ℝ) : Quaternion ℝ) := by
    intro l
    suffices ∀ (r : ℝ),
        l.foldl (fun acc m ↦ acc * (d m : Quaternion ℝ)) (r : Quaternion ℝ) =
          ((l.foldl (fun acc m ↦ acc * d m) r : ℝ) : Quaternion ℝ) from this 1
    induction l with
    | nil => intro r; simp
    | cons a l ih =>
      intro r
      simp only [List.foldl_cons]
      have hmul : (r : Quaternion ℝ) * (d a : Quaternion ℝ) = ((r * d a : ℝ) : Quaternion ℝ) := by
        ext <;> simp
      rw [hmul, ih]
  rw [hfold]
  congr 1
  have h1 : ∀ (r : ℝ) (l : List (Fin n)),
      l.foldl (fun acc m ↦ acc * d m) r = r * (l.map d).prod := by
    intro r l
    induction l generalizing r with
    | nil => simp
    | cons a l ih => simp [ih, mul_assoc]
  rw [h1, List.map_reverse, List.prod_reverse, one_mul, ← Fin.prod_univ_def]

/-- Bordering an $n \times n$ quaternion matrix $A$ by $1$ in the $(n, n)$ entry and $0$
elsewhere in the last row and column. -/
def borderOne {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ) :=
  Matrix.of fun i j ↦
    Fin.lastCases (Fin.lastCases 1 (fun _ ↦ 0) j)
      (fun i' ↦ Fin.lastCases 0 (fun j' ↦ A i' j') j) i

@[simp]
theorem borderOne_last_last {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    borderOne A (Fin.last n) (Fin.last n) = 1 := by
  unfold borderOne
  simp

@[simp]
theorem borderOne_last_castSucc {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (j : Fin n) :
    borderOne A (Fin.last n) j.castSucc = 0 := by
  unfold borderOne
  simp

@[simp]
theorem borderOne_castSucc_last {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (i : Fin n) :
    borderOne A i.castSucc (Fin.last n) = 0 := by
  unfold borderOne
  simp

@[simp]
theorem borderOne_castSucc_castSucc {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (i j : Fin n) :
    borderOne A i.castSucc j.castSucc = A i j := by
  unfold borderOne
  simp

/-- Bordering a quaternion matrix by $1$ in the bottom-right corner preserves Chen's determinant. -/
theorem qdet_borderOne {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    qdet (borderOne A) = qdet A := by
  rw [qdet_def, qdet_def]
  have hzero : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin (n + 1)))),
      σ (Fin.last n) ≠ Fin.last n → permTerm (borderOne A) σ = 0 := by
    intro σ _ hne
    have hmax : ∀ x ∈ (σ.cycleOf (Fin.last n)).support, x ≤ Fin.last n :=
      fun x _ ↦ Fin.le_last x
    have hcard_pos : 0 < (σ.cycleOf (Fin.last n)).support.card :=
      Finset.card_pos.mpr ⟨Fin.last n, Equiv.Perm.mem_support.mpr (by
        rw [Equiv.Perm.cycleOf_apply_self]
        exact hne)⟩
    have hcp : cycleProd (borderOne A) σ (Fin.last n) = 0 := by
      simp only [cycleProd, hne, ↓reduceIte]
      split_ifs
      cases hk : (σ.cycleOf (Fin.last n)).support.card with
      | zero => omega
      | succ k' =>
        rw [List.range_succ_eq_map, List.foldl_cons]
        obtain ⟨j', hj'⟩ := Fin.exists_castSucc_eq.mpr hne
        have hb0 : borderOne A ((σ ^ 0) (Fin.last n)) ((σ ^ 1) (Fin.last n)) = 0 := by
          simp [← hj']
        rw [hb0, one_mul]
        exact foldl_mul_zero _ _
    have hfin : (List.finRange (n + 1)).reverse =
        Fin.last n :: (List.finRange n).reverse.map Fin.castSucc := by
      rw [List.finRange_succ_last, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.map_reverse]
    simp only [permTerm, hfin, List.foldl_cons, hcp, mul_zero, foldl_mul_zero, smul_zero]
  rw [← Finset.sum_filter_of_ne (p := fun σ ↦ σ (Fin.last n) = Fin.last n)]
  · let subEq : Fin n ≃ { x : Fin (n + 1) // x ≠ Fin.last n } :=
      { toFun := fun i ↦ ⟨i.castSucc, Fin.castSucc_ne_last i⟩
        invFun := fun x ↦ x.1.castPred x.2
        left_inv := fun _ ↦ Fin.castPred_castSucc
        right_inv := fun x ↦ Subtype.ext (Fin.castSucc_castPred x.1 x.2) }
    have hnot_last : ¬ ((Fin.last n : Fin (n + 1)) ≠ Fin.last n) := not_not.mpr rfl
    let emb : Equiv.Perm (Fin n) ↪ Equiv.Perm (Fin (n + 1)) :=
      ⟨fun τ ↦ Equiv.Perm.extendDomain τ subEq, by
        intro τ₁ τ₂ h
        ext i
        have hi := congrArg (fun f : Equiv.Perm (Fin (n + 1)) ↦ f i.castSucc) h
        have happ₁ := Equiv.Perm.extendDomain_apply_subtype τ₁ subEq (Fin.castSucc_ne_last i)
        have happ₂ := Equiv.Perm.extendDomain_apply_subtype τ₂ subEq (Fin.castSucc_ne_last i)
        dsimp [subEq] at happ₁ happ₂ hi
        rw [happ₁, happ₂] at hi
        exact congrArg Fin.val (Fin.castSucc_inj.mp hi)⟩
    have hfilter : Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + 1)) ↦
        σ (Fin.last n) = Fin.last n) = Finset.univ.map emb := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
      constructor
      · intro hfix
        let τ : Equiv.Perm (Fin n) :=
          { toFun := fun i ↦ (σ i.castSucc).castPred (by
              intro hlast
              have : i.castSucc = Fin.last n := σ.injective (hlast.trans hfix.symm)
              exact Fin.castSucc_ne_last i this)
            invFun := fun i ↦ (σ.symm i.castSucc).castPred (by
              intro hlast
              have hfix' : σ.symm (Fin.last n) = Fin.last n := by
                apply σ.injective
                simpa using hfix.symm
              have : i.castSucc = Fin.last n := σ.symm.injective (hlast.trans hfix'.symm)
              exact Fin.castSucc_ne_last i this)
            left_inv := fun i ↦ by ext; simp
            right_inv := fun i ↦ by ext; simp }
        refine ⟨τ, ?_⟩
        ext x
        induction x using Fin.lastCases with
        | last =>
          have hlast := Equiv.Perm.extendDomain_apply_not_subtype τ subEq hnot_last
          refine congrArg Fin.val ?_
          change (τ.extendDomain subEq) (Fin.last n) = σ (Fin.last n)
          rw [hlast, hfix]
        | cast i =>
          have happ := Equiv.Perm.extendDomain_apply_subtype τ subEq (Fin.castSucc_ne_last i)
          refine congrArg Fin.val ?_
          change (τ.extendDomain subEq) i.castSucc = σ i.castSucc
          rw [happ]
          simp [τ, subEq]
      · rintro ⟨τ, rfl⟩
        exact Equiv.Perm.extendDomain_apply_not_subtype τ subEq hnot_last
    rw [hfilter, Finset.sum_map]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    have hsign : Equiv.Perm.sign (emb τ) = Equiv.Perm.sign τ :=
      Equiv.Perm.sign_extendDomain τ subEq
    have hfin : (List.finRange (n + 1)).reverse =
        Fin.last n :: (List.finRange n).reverse.map Fin.castSucc := by
      rw [List.finRange_succ_last, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.map_reverse]
    have hlast_fix : emb τ (Fin.last n) = Fin.last n :=
      Equiv.Perm.extendDomain_apply_not_subtype τ subEq hnot_last
    have hcp_last : cycleProd (borderOne A) (emb τ) (Fin.last n) = 1 := by
      simp [cycleProd, hlast_fix]
    have hcp_cast : ∀ i : Fin n,
        cycleProd (borderOne A) (emb τ) i.castSucc = cycleProd A τ i := by
      intro i
      have hemb_cast : ∀ x : Fin n, emb τ x.castSucc = (τ x).castSucc := by
        intro x
        have happ := Equiv.Perm.extendDomain_apply_subtype τ subEq (Fin.castSucc_ne_last x)
        change (τ.extendDomain subEq) x.castSucc = (τ x).castSucc
        rw [happ]
        simp [subEq]
      have hemb_inv_cast : ∀ x : Fin n, (emb τ)⁻¹ x.castSucc = (τ⁻¹ x).castSucc := by
        intro x
        apply (emb τ).injective
        simp [hemb_cast]
      have hemb_pow : ∀ (t : ℕ) (x : Fin n), ((emb τ) ^ t) x.castSucc = ((τ ^ t) x).castSucc := by
        intro t x
        induction t with
        | zero => rfl
        | succ t ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, ih, hemb_cast, pow_succ', Equiv.Perm.mul_apply]
      have hemb_zpow : ∀ (k : ℤ) (x : Fin n), ((emb τ) ^ k) x.castSucc = ((τ ^ k) x).castSucc := by
        intro k x
        induction k using Int.induction_on generalizing x with
        | zero => rfl
        | succ k ih =>
          rw [_root_.zpow_add, _root_.zpow_one, Equiv.Perm.mul_apply, hemb_cast, ih,
            _root_.zpow_add, _root_.zpow_one, Equiv.Perm.mul_apply]
        | pred k ih =>
          rw [_root_.zpow_sub, _root_.zpow_one, Equiv.Perm.mul_apply, hemb_inv_cast, ih,
            _root_.zpow_sub, _root_.zpow_one, Equiv.Perm.mul_apply]
      have hemb_zpow_last : ∀ k : ℤ, ((emb τ) ^ k) (Fin.last n) = Fin.last n := by
        intro k
        induction k using Int.induction_on with
        | zero => rfl
        | succ k ih =>
          rw [_root_.zpow_add, _root_.zpow_one, Equiv.Perm.mul_apply, hlast_fix, ih]
        | pred k ih =>
          have hinv_last : (emb τ)⁻¹ (Fin.last n) = Fin.last n := by
            apply (emb τ).injective
            simp [hlast_fix]
          rw [_root_.zpow_sub, _root_.zpow_one, Equiv.Perm.mul_apply, hinv_last, ih]
      by_cases hfix : τ i = i
      · have hfix' : emb τ i.castSucc = i.castSucc := by rw [hemb_cast, hfix]
        simp [cycleProd, hfix, hfix']
      · have hfix' : emb τ i.castSucc ≠ i.castSucc := by
          rw [hemb_cast]
          exact fun h ↦ hfix (Fin.castSucc_inj.mp h)
        have hsupp_eq : ((emb τ).cycleOf i.castSucc).support =
            (τ.cycleOf i).support.map Fin.castSuccEmb := by
          ext y
          simp only [Equiv.Perm.mem_support, Finset.mem_map, Fin.coe_castSuccEmb]
          induction y using Fin.lastCases with
          | last =>
            have hnot : ¬ (emb τ).SameCycle i.castSucc (Fin.last n) := by
              rintro ⟨k, hk⟩
              have hinv_last : ((emb τ) ^ (-k)) (Fin.last n) =
                  ((emb τ) ^ (-k)) (((emb τ) ^ k) i.castSucc) :=
                congrArg ((emb τ) ^ (-k)) hk.symm
              rw [hemb_zpow_last, ← Equiv.Perm.mul_apply, ← _root_.zpow_add, neg_add_cancel,
                zpow_zero] at hinv_last
              exact Fin.castSucc_ne_last i hinv_last.symm
            simp [Equiv.Perm.cycleOf_apply_of_not_sameCycle hnot]
          | cast y' =>
            have hsame_iff : (emb τ).SameCycle i.castSucc y'.castSucc ↔ τ.SameCycle i y' := by
              constructor
              · rintro ⟨k, hk⟩
                refine ⟨k, Fin.castSucc_inj.mp ?_⟩
                rw [← hemb_zpow]
                exact hk
              · rintro ⟨k, hk⟩
                refine ⟨k, ?_⟩
                rw [hemb_zpow, hk]
            constructor
            · intro hy
              have hsame' : (emb τ).SameCycle i.castSucc y'.castSucc := by
                by_contra hns
                exact hy (Equiv.Perm.cycleOf_apply_of_not_sameCycle hns)
              have hsame := hsame_iff.mp hsame'
              refine ⟨y', ?_, rfl⟩
              rw [hsame.cycleOf_apply]
              intro hty
              apply hy
              rw [hsame'.cycleOf_apply, hemb_cast, hty]
            · rintro ⟨x', hx', hxy⟩
              have hxy' : x' = y' := Fin.castSucc_inj.mp hxy
              subst hxy'
              have hsame : τ.SameCycle i x' := by
                by_contra hns
                exact hx' (Equiv.Perm.cycleOf_apply_of_not_sameCycle hns)
              have hsame' := hsame_iff.mpr hsame
              rw [hsame'.cycleOf_apply, hemb_cast]
              intro h
              exact hx' (by rw [hsame.cycleOf_apply]; exact Fin.castSucc_inj.mp h)
        have hmax_iff : (∀ x ∈ ((emb τ).cycleOf i.castSucc).support, x ≤ i.castSucc) ↔
            (∀ x ∈ (τ.cycleOf i).support, x ≤ i) := by
          rw [hsupp_eq]
          simp
        simp only [cycleProd, hfix, hfix', ↓reduceIte, hsupp_eq, Finset.card_map]
        by_cases hm : ∀ x ∈ (τ.cycleOf i).support, x ≤ i
        · have hm' : ∀ x ∈ (τ.cycleOf i).support.map Fin.castSuccEmb, x ≤ i.castSucc :=
            hsupp_eq ▸ hmax_iff.mpr hm
          rw [ite_eq_left_of_eq_true _ _ (eq_true hm'), ite_eq_left_of_eq_true _ _ (eq_true hm)]
          apply List.foldl_ext
          intro acc t _
          rw [hemb_pow, hemb_pow, borderOne_castSucc_castSucc]
        · have hm' : ¬ ∀ x ∈ (τ.cycleOf i).support.map Fin.castSuccEmb, x ≤ i.castSucc :=
            hsupp_eq ▸ fun h ↦ hm (hmax_iff.mp h)
          rw [ite_eq_right_of_eq_false _ _ (eq_false hm'),
            ite_eq_right_of_eq_false _ _ (eq_false hm)]
    simp only [permTerm, hsign, hfin, List.foldl_cons, hcp_last, one_mul, List.foldl_map, hcp_cast]
  · intro σ hmem hne
    by_contra hfix
    exact hne (hzero σ hmem hfix)

end Papers.arxiv_2203_02273

end

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Chernikov, Peter Trifonov,
   "Efficient LLR-Domain Decoding of ABS+ Polar Codes", arXiv:2601.10808 (v2),
   https://arxiv.org/abs/2601.10808. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Permutation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Arıkan Kernel, Kronecker Products, and Adjacent-Bit Matrices

This module formalizes the binary linear matrix building blocks of Arıkan and ABS+ polar codes
from Sections 2.1 and 2.4 of Mikhail Chernikov and Peter Trifonov, *"Efficient LLR-Domain Decoding
of ABS+ Polar Codes"* (`arXiv:2601.10808v2`):

1. **Arıkan polarizing kernel and Kronecker powers**: `arikanKernel`
   ($F = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$), `kroneckerRight`, and `arikanMatrix`
   ($G_m = F^{\otimes m}$), together with invertibility and the mixed-product property.
2. **Adjacent-bit swap and addition matrices**: `swapAdjMatrix` ($S_n(k)$) and `addAdjMatrix`
   ($A_n(k)$), their exact coordinate actions on row vectors, involutivity over $\mathbb{F}_2$,
   and pairwise commutativity at separation $\ge 2$.

## Main declarations

* `Papers.arxiv_2601_10808.arikanKernel`, `Papers.arxiv_2601_10808.kroneckerRight`,
  `Papers.arxiv_2601_10808.arikanMatrix`
* `Papers.arxiv_2601_10808.swapAdjMatrix`, `Papers.arxiv_2601_10808.addAdjMatrix`

## Source correspondence

* Section 2.1: `arikanKernel`, `kroneckerRight`, `arikanMatrix`.
* Section 2.4 (`\label{eq:qabs-def}` building blocks): `swapAdjMatrix`, `addAdjMatrix`.
-/

public section

namespace Papers.arxiv_2601_10808

open Matrix Finset
open scoped BigOperators Kronecker

/-! ### Arıkan polarizing kernel and Kronecker powers -/

/-- The $2 \times 2$ binary Arıkan polarizing kernel
$F = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$ over $\mathbb{F}_2 = \mathrm{ZMod}\,2$. -/
def arikanKernel : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 0 else 1

/-- Definitional unfolding of `arikanKernel`. -/
theorem arikanKernel_def :
    arikanKernel = Matrix.of (fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then (0 : ZMod 2) else 1) := by
  rfl

/-- Entrywise evaluation of `arikanKernel`. -/
@[simp, grind =]
theorem arikanKernel_apply (i j : Fin 2) :
    arikanKernel i j = if i = 0 ∧ j = 1 then 0 else 1 := by
  rfl

theorem arikanKernel_zero_zero : arikanKernel 0 0 = 1 := by rfl

theorem arikanKernel_zero_one : arikanKernel 0 1 = 0 := by rfl

theorem arikanKernel_one_zero : arikanKernel 1 0 = 1 := by rfl

theorem arikanKernel_one_one : arikanKernel 1 1 = 1 := by rfl

/-- Row-vector multiplication by `arikanKernel` maps `(x₀, x₁)` to `(x₀ + x₁, x₁)`. -/
@[simp]
theorem vecMul_arikanKernel_zero (x : Fin 2 → ZMod 2) :
    (x ᵥ* arikanKernel) 0 = x 0 + x 1 := by
  simp [Matrix.vecMul, dotProduct]

/-- Row-vector multiplication by `arikanKernel` fixes the second coordinate. -/
@[simp]
theorem vecMul_arikanKernel_one (x : Fin 2 → ZMod 2) :
    (x ᵥ* arikanKernel) 1 = x 1 := by
  simp [Matrix.vecMul, dotProduct]

/-- Over $\mathbb{F}_2$, the Arıkan kernel satisfies $F^2 = I_2$. -/
@[simp]
theorem arikanKernel_mul_self : arikanKernel * arikanKernel = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, arikanKernel_apply, Matrix.one_apply] <;>
    decide

/-- The Arıkan kernel $F$ is invertible over $\mathbb{F}_2$. -/
theorem isUnit_arikanKernel : IsUnit arikanKernel :=
  ⟨⟨arikanKernel, arikanKernel, arikanKernel_mul_self, arikanKernel_mul_self⟩, rfl⟩

/-- Reindexed Kronecker product $A \otimes B$ on `Fin p` along a product dimension witness
`h : m * n = p`, where `(i₁, i₂) : Fin m × Fin n` maps to `i₁ * n + i₂`. -/
def kroneckerRight {R : Type*} [Mul R] {m n p : ℕ}
    (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin n) (Fin n) R) (h : m * n = p) :
    Matrix (Fin p) (Fin p) R :=
  let e : Fin m × Fin n ≃ Fin p := finProdFinEquiv.trans (finCongr h)
  Matrix.reindex e e (A ⊗ₖ B)

/-- Definitional unfolding of `kroneckerRight`. -/
theorem kroneckerRight_def {R : Type*} [Mul R] {m n p : ℕ}
    (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin n) (Fin n) R) (h : m * n = p) :
    kroneckerRight A B h =
      Matrix.reindex (finProdFinEquiv.trans (finCongr h))
        (finProdFinEquiv.trans (finCongr h)) (A ⊗ₖ B) := by
  rfl

/-- Coordinate formula for `kroneckerRight A B h` at mixed-radix indices `i₁ * n + i₂` and
`j₁ * n + j₂`. -/
@[simp]
theorem kroneckerRight_apply {R : Type*} [Mul R] {m n p : ℕ}
    (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin n) (Fin n) R) (h : m * n = p)
    (i₁ j₁ : Fin m) (i₂ j₂ : Fin n)
    (hi : (i₁ : ℕ) * n + i₂ < p) (hj : (j₁ : ℕ) * n + j₂ < p) :
    kroneckerRight A B h ⟨i₁ * n + i₂, hi⟩ ⟨j₁ * n + j₂, hj⟩ = A i₁ j₁ * B i₂ j₂ := by
  have he : (finProdFinEquiv.trans (finCongr h)) (i₁, i₂) = ⟨i₁ * n + i₂, hi⟩ := by
    ext
    simp [finProdFinEquiv]
    ring
  have he' : (finProdFinEquiv.trans (finCongr h)) (j₁, j₂) = ⟨j₁ * n + j₂, hj⟩ := by
    ext
    simp [finProdFinEquiv]
    ring
  rw [← he, ← he', kroneckerRight_def, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.kroneckerMap_apply]

/-- Coordinate formula for `kroneckerRight A B h` on pairs via
`finProdFinEquiv.trans (finCongr h)`. -/
theorem kroneckerRight_apply_equiv {R : Type*} [Mul R] {m n p : ℕ}
    (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin n) (Fin n) R) (h : m * n = p)
    (x y : Fin m × Fin n) :
    kroneckerRight A B h ((finProdFinEquiv.trans (finCongr h)) x)
      ((finProdFinEquiv.trans (finCongr h)) y) = A x.1 y.1 * B x.2 y.2 := by
  simp [kroneckerRight_def, Matrix.reindex_apply, Matrix.kroneckerMap_apply]

/-- Identity preservation for `kroneckerRight`: $I_m \otimes I_n = I_p$. -/
@[simp]
theorem kroneckerRight_one_one {R : Type*} [CommSemiring R] {m n p : ℕ} (h : m * n = p) :
    kroneckerRight (1 : Matrix (Fin m) (Fin m) R) (1 : Matrix (Fin n) (Fin n) R) h = 1 := by
  ext i j
  let e := finProdFinEquiv.trans (finCongr h)
  obtain ⟨x, rfl⟩ := e.surjective i
  obtain ⟨y, rfl⟩ := e.surjective j
  dsimp only [e]
  rw [kroneckerRight_apply_equiv, Matrix.one_apply, Matrix.one_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy
    simp
  · have hene : e x ≠ e y := fun h' ↦ hxy (e.injective h')
    simp only [hene, ↓reduceIte]
    by_cases hx1 : x.1 = y.1
    · have hx2 : x.2 ≠ y.2 := fun h2 ↦ hxy (Prod.ext hx1 h2)
      simp [hx1, hx2]
    · simp [hx1]

/-- Mixed-product property for `kroneckerRight`:
$(A \otimes B)(C \otimes D) = (AC) \otimes (BD)$. -/
theorem kroneckerRight_mul_kroneckerRight {R : Type*} [CommSemiring R] {m n p : ℕ}
    (A C : Matrix (Fin m) (Fin m) R) (B D : Matrix (Fin n) (Fin n) R) (h : m * n = p) :
    kroneckerRight A B h * kroneckerRight C D h = kroneckerRight (A * C) (B * D) h := by
  ext i j
  obtain ⟨x, rfl⟩ := (finProdFinEquiv.trans (finCongr h)).surjective i
  obtain ⟨y, rfl⟩ := (finProdFinEquiv.trans (finCongr h)).surjective j
  rw [Matrix.mul_apply, ← (finProdFinEquiv.trans (finCongr h)).sum_comp, Fintype.sum_prod_type]
  simp only [kroneckerRight_apply_equiv, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  ring

/-- Invertibility of `kroneckerRight A B h` from invertibility of `A` and `B`. -/
theorem isUnit_kroneckerRight {R : Type*} [CommRing R] {m n p : ℕ}
    {A : Matrix (Fin m) (Fin m) R} {B : Matrix (Fin n) (Fin n) R} (h : m * n = p)
    (hA : IsUnit A) (hB : IsUnit B) :
    IsUnit (kroneckerRight A B h) := by
  obtain ⟨uA, rfl⟩ := hA
  obtain ⟨uB, rfl⟩ := hB
  refine ⟨⟨kroneckerRight uA.val uB.val h, kroneckerRight uA.inv uB.inv h, ?_, ?_⟩, rfl⟩
  · rw [kroneckerRight_mul_kroneckerRight, uA.val_inv, uB.val_inv, kroneckerRight_one_one]
  · rw [kroneckerRight_mul_kroneckerRight, uA.inv_val, uB.inv_val, kroneckerRight_one_one]

/-- The $m$-th Kronecker power $G_m = F^{\otimes m}$ of the Arıkan kernel, defined recursively by
$G_0 = I_1$ and $G_{m+1} = G_m \otimes F$. -/
def arikanMatrix : (m : ℕ) → Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) (ZMod 2)
  | 0 => 1
  | m + 1 => kroneckerRight (arikanMatrix m) arikanKernel (Nat.pow_succ 2 m).symm

/-- Base case $G_0 = I_1$ of `arikanMatrix`. -/
@[simp]
theorem arikanMatrix_zero : arikanMatrix 0 = 1 := by rfl

/-- Recursive step $G_{m+1} = G_m \otimes F$ of `arikanMatrix`. -/
theorem arikanMatrix_succ (m : ℕ) :
    arikanMatrix (m + 1) =
      kroneckerRight (arikanMatrix m) arikanKernel (Nat.pow_succ 2 m).symm := by
  rfl

/-- Every Arıkan matrix $G_m = F^{\otimes m}$ is invertible over $\mathbb{F}_2$. -/
theorem isUnit_arikanMatrix : (m : ℕ) → IsUnit (arikanMatrix m)
  | 0 => isUnit_one
  | m + 1 => isUnit_kroneckerRight _ (isUnit_arikanMatrix m) isUnit_arikanKernel

/-! ### Adjacent-bit swap and addition matrices -/

/-- The $n \times n$ binary adjacent-bit swap matrix $S_n(k)$ (with 1-based index $1 \le k < n$)
that swaps coordinates $k$ and $k + 1$ (0-based coordinates $k - 1$ and $k$), and acts as the
identity matrix when $k$ is out of range. -/
def swapAdjMatrix (n k : ℕ) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  if hk : 1 ≤ k ∧ k < n then
    (Equiv.swap ⟨k - 1, by omega⟩ ⟨k, hk.2⟩).permMatrix (ZMod 2)
  else
    1

/-- The $n \times n$ binary adjacent-bit addition matrix $A_n(k)$ (with 1-based index $1 \le k < n$)
that replaces coordinate $k$ with $x_k + x_{k+1}$ (0-based coordinate $k - 1$ with
$x_{k-1} + x_k$), and acts as the identity matrix when $k$ is out of range. -/
def addAdjMatrix (n k : ℕ) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun i j ↦
    (if i = j then 1 else 0) +
      if 1 ≤ k ∧ k < n ∧ i.val = k ∧ j.val = k - 1 then 1 else 0

/-- Definitional unfolding of `swapAdjMatrix`. -/
theorem swapAdjMatrix_def (n k : ℕ) :
    swapAdjMatrix n k =
      if hk : 1 ≤ k ∧ k < n then
        (Equiv.swap ⟨k - 1, by omega⟩ ⟨k, hk.2⟩).permMatrix (ZMod 2)
      else 1 := by
  rfl

/-- Definitional unfolding of `addAdjMatrix`. -/
theorem addAdjMatrix_def (n k : ℕ) :
    addAdjMatrix n k =
      Matrix.of fun i j ↦
        (if i = j then (1 : ZMod 2) else 0) +
          if 1 ≤ k ∧ k < n ∧ i.val = k ∧ j.val = k - 1 then 1 else 0 := by
  rfl

/-- Row-vector multiplication by `swapAdjMatrix n k` swaps 1-based positions $k$ and $k + 1$
(0-based positions $k - 1$ and $k$). -/
theorem vecMul_swapAdjMatrix {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < n)
    (x : Fin n → ZMod 2) (j : Fin n) :
    (x ᵥ* swapAdjMatrix n k) j =
      if j.val = k - 1 then x ⟨k, hk2⟩
      else if j.val = k then x ⟨k - 1, by omega⟩
      else x j := by
  have hk : 1 ≤ k ∧ k < n := ⟨hk1, hk2⟩
  rw [swapAdjMatrix_def, dite_eq_left hk]
  let p : Fin n := ⟨k - 1, by omega⟩
  let q : Fin n := ⟨k, hk2⟩
  rw [Matrix.vecMul_permMatrix]
  change x (Equiv.swap p q j) = _
  by_cases hj1 : j.val = k - 1
  · have hjp : j = p := Fin.ext hj1
    rw [hjp]
    simp [p, q]
  · by_cases hj2 : j.val = k
    · have hjq : j = q := Fin.ext hj2
      have hne : k ≠ k - 1 := by omega
      rw [hjq]
      simp [p, q, hne]
    · have hnp : j ≠ p := fun h ↦ hj1 (congrArg Fin.val h)
      have hnq : j ≠ q := fun h ↦ hj2 (congrArg Fin.val h)
      rw [Equiv.swap_apply_of_ne_of_ne hnp hnq]
      simp [hj1, hj2]

/-- Row-vector multiplication by `addAdjMatrix n k` adds position $k + 1$ into position $k$
(0-based $x_{k-1} \mapsto x_{k-1} + x_k$) while leaving all other positions unchanged. -/
theorem vecMul_addAdjMatrix {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < n)
    (x : Fin n → ZMod 2) (j : Fin n) :
    (x ᵥ* addAdjMatrix n k) j =
      if j.val = k - 1 then x ⟨k - 1, by omega⟩ + x ⟨k, hk2⟩ else x j := by
  simp only [Matrix.vecMul, dotProduct, addAdjMatrix_def, Matrix.of_apply, mul_add]
  rw [Finset.sum_add_distrib]
  have h1 : (∑ i : Fin n, x i * if i = j then (1 : ZMod 2) else 0) = x j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  rw [h1]
  by_cases hj : j.val = k - 1
  · have hjp : (⟨k - 1, by omega⟩ : Fin n) = j := (Fin.ext hj).symm
    simp only [hj, ↓reduceIte, hjp]
    congr 1
    rw [Finset.sum_eq_single ⟨k, hk2⟩]
    · simp [hk1, hk2]
    · intro i _ hik
      have hiv : i.val ≠ k := fun h ↦ hik (Fin.ext h)
      simp [hiv]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · simp only [hj, ↓reduceIte]
    rw [Finset.sum_eq_zero, add_zero]
    intro i _
    simp

private theorem eq_of_vecMul_eq {n : ℕ} (A B : Matrix (Fin n) (Fin n) (ZMod 2))
    (h : ∀ (x : Fin n → ZMod 2) (j : Fin n), (x ᵥ* A) j = (x ᵥ* B) j) :
    A = B := by
  ext i j
  have hi := h (fun r ↦ if r = i then 1 else 0) j
  simpa [Matrix.vecMul, dotProduct] using hi

/-- Over $\mathbb{F}_2$, every adjacent swap matrix satisfies $S_n(k)^2 = I_n$. -/
@[simp]
theorem swapAdjMatrix_mul_self (n k : ℕ) :
    swapAdjMatrix n k * swapAdjMatrix n k = 1 := by
  refine eq_of_vecMul_eq _ _ fun x j ↦ ?_
  rw [← Matrix.vecMul_vecMul, Matrix.vecMul_one]
  by_cases hk : 1 ≤ k ∧ k < n
  · simp only [vecMul_swapAdjMatrix hk.1 hk.2]
    have hne : (⟨k, hk.2⟩ : Fin n).val ≠ k - 1 := by simp; omega
    have hne2 : ¬ (k = k - 1) := by omega
    by_cases hj1 : j.val = k - 1
    · have hjp : (⟨k - 1, by omega⟩ : Fin n) = j := (Fin.ext hj1).symm
      simp [hj1, hne, hjp]
    · by_cases hj2 : j.val = k
      · have hjq : (⟨k, hk.2⟩ : Fin n) = j := (Fin.ext hj2).symm
        simp [hj2, hne2, hjq]
      · simp [hj1, hj2]
  · simp [swapAdjMatrix_def, hk]

/-- Every adjacent swap matrix $S_n(k)$ is invertible over $\mathbb{F}_2$. -/
theorem isUnit_swapAdjMatrix (n k : ℕ) : IsUnit (swapAdjMatrix n k) :=
  ⟨⟨swapAdjMatrix n k, swapAdjMatrix n k,
    swapAdjMatrix_mul_self n k, swapAdjMatrix_mul_self n k⟩, rfl⟩

private theorem addAdjMatrix_eq_one_of_not {n k : ℕ} (hk : ¬ (1 ≤ k ∧ k < n)) :
    addAdjMatrix n k = 1 := by
  ext i j
  have h : ¬ (1 ≤ k ∧ k < n ∧ i.val = k ∧ j.val = k - 1) := fun h' ↦ hk ⟨h'.1, h'.2.1⟩
  simp [addAdjMatrix_def, h, Matrix.one_apply]

/-- Over $\mathbb{F}_2$, every adjacent addition matrix satisfies $A_n(k)^2 = I_n$. -/
@[simp]
theorem addAdjMatrix_mul_self (n k : ℕ) :
    addAdjMatrix n k * addAdjMatrix n k = 1 := by
  refine eq_of_vecMul_eq _ _ fun x j ↦ ?_
  rw [← Matrix.vecMul_vecMul, Matrix.vecMul_one]
  by_cases hk : 1 ≤ k ∧ k < n
  · simp only [vecMul_addAdjMatrix hk.1 hk.2]
    have hne : (⟨k, hk.2⟩ : Fin n).val ≠ k - 1 := by simp; omega
    by_cases hj : j.val = k - 1
    · have hjp : (⟨k - 1, by omega⟩ : Fin n) = j := (Fin.ext hj).symm
      have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
      simp only [hj, ↓reduceIte, hne, hjp]
      rw [add_assoc, h2, add_zero]
    · simp [hj]
  · rw [addAdjMatrix_eq_one_of_not hk, Matrix.vecMul_one, Matrix.vecMul_one]

/-- Every adjacent addition matrix $A_n(k)$ is invertible over $\mathbb{F}_2$. -/
theorem isUnit_addAdjMatrix (n k : ℕ) : IsUnit (addAdjMatrix n k) :=
  ⟨⟨addAdjMatrix n k, addAdjMatrix n k,
    addAdjMatrix_mul_self n k, addAdjMatrix_mul_self n k⟩, rfl⟩

private theorem commute_of_vecMul_comm {n : ℕ} (A B : Matrix (Fin n) (Fin n) (ZMod 2))
    (h : ∀ (x : Fin n → ZMod 2) (j : Fin n), ((x ᵥ* A) ᵥ* B) j = ((x ᵥ* B) ᵥ* A) j) :
    A * B = B * A := by
  refine eq_of_vecMul_eq _ _ fun x j ↦ ?_
  simpa [Matrix.vecMul_vecMul] using h x j

/-- Two adjacent swap matrices $S_n(k_1)$ and $S_n(k_2)$ commute whenever $k_1 + 2 \le k_2$. -/
theorem commute_swapAdjMatrix {n k₁ k₂ : ℕ} (hsep : k₁ + 2 ≤ k₂) :
    swapAdjMatrix n k₁ * swapAdjMatrix n k₂ = swapAdjMatrix n k₂ * swapAdjMatrix n k₁ := by
  by_cases hk₁ : 1 ≤ k₁ ∧ k₁ < n
  · by_cases hk₂ : 1 ≤ k₂ ∧ k₂ < n
    · refine commute_of_vecMul_comm _ _ fun x j ↦ ?_
      simp only [vecMul_swapAdjMatrix hk₁.1 hk₁.2, vecMul_swapAdjMatrix hk₂.1 hk₂.2]
      split_ifs <;> try rfl
      all_goals omega
    · simp [swapAdjMatrix_def, hk₂]
  · simp [swapAdjMatrix_def, hk₁]

/-- Two adjacent addition matrices $A_n(k_1)$ and $A_n(k_2)$ commute whenever $k_1 + 2 \le k_2$. -/
theorem commute_addAdjMatrix {n k₁ k₂ : ℕ} (hsep : k₁ + 2 ≤ k₂) :
    addAdjMatrix n k₁ * addAdjMatrix n k₂ = addAdjMatrix n k₂ * addAdjMatrix n k₁ := by
  by_cases hk₁ : 1 ≤ k₁ ∧ k₁ < n
  · by_cases hk₂ : 1 ≤ k₂ ∧ k₂ < n
    · refine commute_of_vecMul_comm _ _ fun x j ↦ ?_
      simp only [vecMul_addAdjMatrix hk₁.1 hk₁.2, vecMul_addAdjMatrix hk₂.1 hk₂.2]
      split_ifs <;> try rfl
      all_goals omega
    · rw [addAdjMatrix_eq_one_of_not hk₂, mul_one, one_mul]
  · rw [addAdjMatrix_eq_one_of_not hk₁, one_mul, mul_one]

/-- An adjacent swap matrix $S_n(k_1)$ and addition matrix $A_n(k_2)$ commute whenever
$|k_1 - k_2| \ge 2$. -/
theorem commute_swapAdjMatrix_addAdjMatrix {n k₁ k₂ : ℕ}
    (hsep : k₁ + 2 ≤ k₂ ∨ k₂ + 2 ≤ k₁) :
    swapAdjMatrix n k₁ * addAdjMatrix n k₂ = addAdjMatrix n k₂ * swapAdjMatrix n k₁ := by
  by_cases hk₁ : 1 ≤ k₁ ∧ k₁ < n
  · by_cases hk₂ : 1 ≤ k₂ ∧ k₂ < n
    · refine commute_of_vecMul_comm _ _ fun x j ↦ ?_
      simp only [vecMul_swapAdjMatrix hk₁.1 hk₁.2, vecMul_addAdjMatrix hk₂.1 hk₂.2]
      split_ifs <;> try rfl
      all_goals omega
    · rw [addAdjMatrix_eq_one_of_not hk₂, mul_one, one_mul]
  · simp [swapAdjMatrix_def, hk₁]

end Papers.arxiv_2601_10808

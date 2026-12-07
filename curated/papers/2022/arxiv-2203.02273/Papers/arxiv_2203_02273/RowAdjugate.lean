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

public import Papers.arxiv_2203_02273.QuaternionDetEigen

/-!
# Row Expansion and the Paper's Definition 3.8 Adjugate

This module formalizes Definitions 3.6 and 3.8 and
Example 3.7 from Section 3.2 of Yuchao He, Mengda Wu, and Yonghui Xia (`arXiv:2203.02273`), and
provides a complete Case-1 disproof of Definition 3.8's row-expansion adjugate on $3 \times 3$
quaternion Hermitian matrices (showing it fails both Lemma 3.9 and Theorem 3.10 for any $2 \times 2$
minor row permutation).

## Main declarations

- `Papers.arxiv_2203_02273.rowCycleProd`, `Papers.arxiv_2203_02273.rowPermTerm`,
  `Papers.arxiv_2203_02273.rowExpansion`: Definition 3.6, the
  ascending minimal-element cycle row expansion $|A|^{row}$.
- `Papers.arxiv_2203_02273.rowExpansion_zero`, `rowExpansion_one`, `rowExpansion_two`:
  explicit evaluations of $|A|^{row}$ for $n = 0, 1, 2$.
- `Papers.arxiv_2203_02273.example37_rowPermTerms`: verification of the $4 \times 4$ expansion
  terms in Example 3.7 (`main.tex`, lines 321–330).
- `Papers.arxiv_2203_02273.naturalSubmatrix`, `Papers.arxiv_2203_02273.paperQadjWith`,
  `Papers.arxiv_2203_02273.paperQadj`: Definition 3.8.
- `Papers.arxiv_2203_02273.counterexample3Matrix`,
  `Papers.arxiv_2203_02273.paperQadj_three_counterexample`: Case-1 disproof showing `paperQadj`
  fails Lemma 3.9 ($\mathrm{qadj}(A) A = \det(A) E$) and Theorem 3.10 on a $3 \times 3$ Hermitian
  quaternion matrix regardless of the minor row permutation.

## Source correspondence

- Section 3.2 (`main.tex`, lines 308–343): Definition 3.6,
  Example 3.7, and Definition 3.8.
-/

public section

namespace Papers.arxiv_2203_02273

open Matrix Equiv.Perm

/-! ### 1. Definition 3.6: Row Expansion $|A|^{row}$ -/

/-- Ordered cycle factor in Definition 3.6: each nontrivial disjoint
cycle of $\sigma \in S_n$ starts at its minimal element $m$, multiplying entries
$a_{m, \sigma(m)} a_{\sigma(m), \sigma^2(m)} \cdots$. -/
def rowCycleProd {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (σ : Equiv.Perm (Fin n)) (m : Fin n) : Quaternion ℝ :=
  if σ m = m then A m m
  else if ∀ x ∈ (σ.cycleOf m).support, m ≤ x then
    let k := (σ.cycleOf m).support.card
    (List.range k).foldl (fun acc t ↦ acc * A ((σ ^ t) m) ((σ ^ (t + 1)) m)) 1
  else 1

/-- Signed ascending-cycle product associated to $\sigma \in S_n$ in $|A|^{row}$. -/
def rowPermTerm {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (σ : Equiv.Perm (Fin n)) : Quaternion ℝ :=
  ((Equiv.Perm.sign σ : ℤ) : ℝ) •
    ((List.finRange n).foldl (fun acc m ↦ acc * rowCycleProd A σ m) 1)

/-- Definition 3.6: row expansion $|A|^{row}$ of an $n \times n$
quaternion matrix $A$. -/
def rowExpansion {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) : Quaternion ℝ :=
  ∑ σ : Equiv.Perm (Fin n), rowPermTerm A σ

theorem rowCycleProd_def {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (σ : Equiv.Perm (Fin n)) (m : Fin n) :
    rowCycleProd A σ m =
      if σ m = m then A m m
      else if ∀ x ∈ (σ.cycleOf m).support, m ≤ x then
        let k := (σ.cycleOf m).support.card
        (List.range k).foldl (fun acc t ↦ acc * A ((σ ^ t) m) ((σ ^ (t + 1)) m)) 1
      else 1 := by
  unfold rowCycleProd
  rfl

theorem rowPermTerm_def {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (σ : Equiv.Perm (Fin n)) :
    rowPermTerm A σ =
      ((Equiv.Perm.sign σ : ℤ) : ℝ) •
        ((List.finRange n).foldl (fun acc m ↦ acc * rowCycleProd A σ m) 1) := by
  unfold rowPermTerm
  rfl

theorem rowExpansion_def {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    rowExpansion A = ∑ σ : Equiv.Perm (Fin n), rowPermTerm A σ := by
  unfold rowExpansion
  rfl

/-- For a $0 \times 0$ quaternion matrix, $|A|^{row} = 1$. -/
theorem rowExpansion_zero (A : Matrix (Fin 0) (Fin 0) (Quaternion ℝ)) :
    rowExpansion A = 1 := by
  simp [rowExpansion, rowPermTerm]

/-- For a $1 \times 1$ quaternion matrix, $|A|^{row} = a_{0,0}$. -/
theorem rowExpansion_one (A : Matrix (Fin 1) (Fin 1) (Quaternion ℝ)) :
    rowExpansion A = A 0 0 := by
  simp [rowExpansion, rowPermTerm, rowCycleProd, List.finRange]

/-- For a $2 \times 2$ quaternion matrix, $|A|^{row} = a_{0,0} a_{1,1} - a_{0,1} a_{1,0}$. -/
theorem rowExpansion_two (A : Matrix (Fin 2) (Fin 2) (Quaternion ℝ)) :
    rowExpansion A = A 0 0 * A 1 1 - A 0 1 * A 1 0 := by
  rw [rowExpansion_def]
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases Fin.exists_fin_two.mp ⟨σ 0, rfl⟩ with h0 | h0
    · left
      refine Equiv.ext fun i ↦ ?_
      fin_cases i
      · exact h0
      · have h1 : σ 1 ≠ 0 := fun h ↦ absurd (σ.injective (h.trans h0.symm)) (by decide)
        rcases Fin.exists_fin_two.mp ⟨σ 1, rfl⟩ with h1' | h1'
        · exact absurd h1' h1
        · exact h1'
    · right
      refine Equiv.ext fun i ↦ ?_
      fin_cases i
      · simp [h0]
      · have h1 : σ 1 ≠ 1 := fun h ↦ absurd (σ.injective (h.trans h0.symm)) (by decide)
        rcases Fin.exists_fin_two.mp ⟨σ 1, rfl⟩ with h1' | h1'
        · simp [h1']
        · exact absurd h1' h1
  rw [huniv, Finset.sum_pair (by decide)]
  have h1 : rowPermTerm A 1 = A 0 0 * A 1 1 := by
    simp [rowPermTerm, rowCycleProd, List.finRange]
  have hswap : rowPermTerm A (Equiv.swap 0 1) = -(A 0 1 * A 1 0) := by
    let τ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    have hsign : Equiv.Perm.sign τ = -1 := Equiv.Perm.sign_swap (by decide)
    have hcyc : Equiv.Perm.IsCycle τ := Equiv.Perm.isCycle_swap (by decide)
    have hcyc0 : τ.cycleOf 0 = τ := hcyc.cycleOf_eq (by decide)
    have hcyc1 : τ.cycleOf 1 = τ := hcyc.cycleOf_eq (by decide)
    have hsupp : τ.support = {0, 1} := Equiv.Perm.support_swap (by decide)
    have hcard : (τ.cycleOf 0).support.card = 2 := by rw [hcyc0, hsupp]; decide
    have hmin0 : ∀ x ∈ (τ.cycleOf 0).support, (0 : Fin 2) ≤ x := fun x _ ↦ Fin.zero_le x
    have hnmin1 : ¬ ∀ x ∈ (τ.cycleOf 1).support, (1 : Fin 2) ≤ x := by
      intro hall
      have hmem : (0 : Fin 2) ∈ (τ.cycleOf 1).support := by rw [hcyc1, hsupp]; decide
      exact absurd (hall 0 hmem) (by decide)
    have hc0 : rowCycleProd A τ 0 = A 0 1 * A 1 0 := by
      simp only [rowCycleProd, show τ 0 ≠ 0 by decide, ↓reduceIte]
      split_ifs
      rw [hcard]
      have hsq : (τ ^ 2) 0 = 0 := by rw [pow_two]; simp [τ]
      simp [τ, List.range_succ, hsq]
    have hc1 : rowCycleProd A τ 1 = 1 := by
      simp only [rowCycleProd, show τ 1 ≠ 1 by decide, ↓reduceIte]
      split_ifs
      rfl
    have hfin2 : List.finRange 2 = [0, 1] := by decide
    change rowPermTerm A τ = -(A 0 1 * A 1 0)
    simp only [rowPermTerm, hsign, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
      neg_smul, one_smul, hfin2, List.foldl_cons, List.foldl_nil, hc0, hc1, one_mul, mul_one]
  rw [h1, hswap, sub_eq_add_neg]

/-! ### 2. Example 3.7 (`main.tex`, lines 321–330) -/

private lemma rowCycleProd_4_eval {n : ℕ} (σ : Equiv.Perm (Fin n)) (m : Fin n)
    (hm : σ m ≠ m) (hmin : ∀ x ∈ (σ.cycleOf m).support, m ≤ x)
    (k : ℕ) (hk : (σ.cycleOf m).support.card = k) (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    rowCycleProd A σ m =
      (List.range k).foldl (fun acc t ↦ acc * A ((σ ^ t) m) ((σ ^ (t + 1)) m)) 1 := by
  rw [rowCycleProd_def, ite_eq_right_iff.mpr fun h ↦ absurd h hm,
    ite_eq_left_iff.mpr fun h ↦ absurd hmin h, hk]

private lemma rowCycleProd_4_skip {n : ℕ} (σ : Equiv.Perm (Fin n)) (m : Fin n)
    (hm : σ m ≠ m) (hnmin : ¬ ∀ x ∈ (σ.cycleOf m).support, m ≤ x)
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    rowCycleProd A σ m = 1 := by
  rw [rowCycleProd_def, ite_eq_right_iff.mpr fun h ↦ absurd h hm,
    ite_eq_right_iff.mpr fun h ↦ absurd h hnmin]

/-- Example 3.7 (`main.tex`, lines 321–330): verifies all six displayed permutation terms of the
$4 \times 4$ row expansion $|A|^{row}$. -/
theorem example37_rowPermTerms (A : Matrix (Fin 4) (Fin 4) (Quaternion ℝ)) :
    let s1 : Equiv.Perm (Fin 4) := 1
    let s2 : Equiv.Perm (Fin 4) := Equiv.swap 1 2 * Equiv.swap 2 3
    let s3 : Equiv.Perm (Fin 4) := Equiv.swap 1 3 * Equiv.swap 3 2
    let s4 : Equiv.Perm (Fin 4) := Equiv.swap 1 3
    let s5 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
    let s6 : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 2
    rowPermTerm A s1 = A 0 0 * A 1 1 * A 2 2 * A 3 3 ∧
    rowPermTerm A s2 = A 0 0 * A 1 2 * A 2 3 * A 3 1 ∧
    rowPermTerm A s3 = A 0 0 * A 1 3 * A 3 2 * A 2 1 ∧
    rowPermTerm A s4 = -(A 0 0 * A 1 3 * A 3 1 * A 2 2) ∧
    rowPermTerm A s5 = A 0 1 * A 1 0 * A 2 3 * A 3 2 ∧
    rowPermTerm A s6 = A 0 3 * A 3 0 * A 1 2 * A 2 1 := by
  intro s1 s2 s3 s4 s5 s6
  have hfin4 : List.finRange 4 = [0, 1, 2, 3] := by decide
  have hr2 : List.range 2 = [0, 1] := by decide
  have hr3 : List.range 3 = [0, 1, 2] := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [s1, rowPermTerm, rowCycleProd, hfin4, mul_assoc]
  · have hsign : Equiv.Perm.sign s2 = 1 := by decide
    have hs2_0 : s2 0 = 0 := by decide
    have h0 : rowCycleProd A s2 0 = A 0 0 := by simp [rowCycleProd_def, hs2_0]
    have hs2_1 : s2 1 = 2 := by decide
    have hs2_2 : s2 2 = 3 := by decide
    have hs2_3 : s2 3 = 1 := by decide
    have hs2_p0 : (s2 ^ 0) 1 = 1 := rfl
    have hs2_p1 : (s2 ^ 1) 1 = 2 := by simpa using hs2_1
    have hs2_p2 : (s2 ^ 2) 1 = 3 := by rw [pow_two]; simpa [hs2_1] using hs2_2
    have hs2_p3 : (s2 ^ 3) 1 = 1 := by rw [pow_succ', Equiv.Perm.mul_apply, hs2_p2]; exact hs2_3
    have hc1 : s2.cycleOf 1 = s2 := by
      have hcyc : s2.IsCycle := by
        refine ⟨1, by decide, fun y hy ↦ ?_⟩
        fin_cases y
        · exact absurd rfl hy
        · exact ⟨0, hs2_p0⟩
        · exact ⟨1, hs2_p1⟩
        · exact ⟨2, hs2_p2⟩
      exact hcyc.cycleOf_eq (by decide)
    have hsupp : s2.support = {1, 2, 3} := by
      ext y
      rw [Equiv.Perm.mem_support, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
      revert y
      decide
    have h1 : rowCycleProd A s2 1 = A 1 2 * A 2 3 * A 3 1 := by
      rw [rowCycleProd_4_eval s2 1 (by decide) (by rw [hc1, hsupp]; decide) 3
        (by rw [hc1, hsupp]; decide), hr3]
      simp [hs2_1, hs2_p2, hs2_p3]
    have h2 : rowCycleProd A s2 2 = 1 := rowCycleProd_4_skip s2 2 (by decide) (by
      have hc2 : s2.cycleOf 2 = s2 := by
        rw [← Equiv.Perm.SameCycle.cycleOf_eq (x := 1) (y := 2) ⟨1, hs2_p1⟩, hc1]
      rw [hc2, hsupp]; decide) A
    have h3 : rowCycleProd A s2 3 = 1 := rowCycleProd_4_skip s2 3 (by decide) (by
      have hc3 : s2.cycleOf 3 = s2 := by
        rw [← Equiv.Perm.SameCycle.cycleOf_eq (x := 1) (y := 3) ⟨2, hs2_p2⟩, hc1]
      rw [hc3, hsupp]; decide) A
    simp [rowPermTerm, hsign, hfin4, h0, h1, h2, h3, mul_assoc]
  · have hsign : Equiv.Perm.sign s3 = 1 := by decide
    have hs3_0 : s3 0 = 0 := by decide
    have h0 : rowCycleProd A s3 0 = A 0 0 := by simp [rowCycleProd_def, hs3_0]
    have hs3_1 : s3 1 = 3 := by decide
    have hs3_3 : s3 3 = 2 := by decide
    have hs3_2 : s3 2 = 1 := by decide
    have hs3_p0 : (s3 ^ 0) 1 = 1 := rfl
    have hs3_p1 : (s3 ^ 1) 1 = 3 := by simpa using hs3_1
    have hs3_p2 : (s3 ^ 2) 1 = 2 := by rw [pow_two]; simpa [hs3_1] using hs3_3
    have hs3_p3 : (s3 ^ 3) 1 = 1 := by rw [pow_succ', Equiv.Perm.mul_apply, hs3_p2]; exact hs3_2
    have hc1 : s3.cycleOf 1 = s3 := by
      have hcyc : s3.IsCycle := by
        refine ⟨1, by decide, fun y hy ↦ ?_⟩
        fin_cases y
        · exact absurd rfl hy
        · exact ⟨0, hs3_p0⟩
        · exact ⟨2, hs3_p2⟩
        · exact ⟨1, hs3_p1⟩
      exact hcyc.cycleOf_eq (by decide)
    have hsupp : s3.support = {1, 2, 3} := by
      ext y
      rw [Equiv.Perm.mem_support, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
      revert y
      decide
    have h1 : rowCycleProd A s3 1 = A 1 3 * A 3 2 * A 2 1 := by
      rw [rowCycleProd_4_eval s3 1 (by decide) (by rw [hc1, hsupp]; decide) 3
        (by rw [hc1, hsupp]; decide), hr3]
      simp [hs3_1, hs3_p2, hs3_p3]
    have h2 : rowCycleProd A s3 2 = 1 := rowCycleProd_4_skip s3 2 (by decide) (by
      have hc2 : s3.cycleOf 2 = s3 := by
        rw [← Equiv.Perm.SameCycle.cycleOf_eq (x := 1) (y := 2) ⟨2, hs3_p2⟩, hc1]
      rw [hc2, hsupp]; decide) A
    have h3 : rowCycleProd A s3 3 = 1 := rowCycleProd_4_skip s3 3 (by decide) (by
      have hc3 : s3.cycleOf 3 = s3 := by
        rw [← Equiv.Perm.SameCycle.cycleOf_eq (x := 1) (y := 3) ⟨1, hs3_p1⟩, hc1]
      rw [hc3, hsupp]; decide) A
    simp [rowPermTerm, hsign, hfin4, h0, h1, h2, h3, mul_assoc]
  · have hsign : Equiv.Perm.sign s4 = -1 := by decide
    have hs4_0 : s4 0 = 0 := by decide
    have h0 : rowCycleProd A s4 0 = A 0 0 := by simp [rowCycleProd_def, hs4_0]
    have hcyc : s4.IsCycle := Equiv.Perm.isCycle_swap (by decide)
    have hc1 : s4.cycleOf 1 = s4 := hcyc.cycleOf_eq (by decide)
    have hc3 : s4.cycleOf 3 = s4 := hcyc.cycleOf_eq (by decide)
    have hsupp : s4.support = {1, 3} := Equiv.Perm.support_swap (by decide)
    have hs4_1 : s4 1 = 3 := by decide
    have hs4_p2 : (s4 ^ 2) 1 = 1 := by decide
    have h1 : rowCycleProd A s4 1 = A 1 3 * A 3 1 := by
      rw [rowCycleProd_4_eval s4 1 (by decide) (by rw [hc1, hsupp]; decide) 2
        (by rw [hc1, hsupp]; decide), hr2]
      simp [hs4_1, hs4_p2]
    have hs4_2 : s4 2 = 2 := by decide
    have h2 : rowCycleProd A s4 2 = A 2 2 := by simp [rowCycleProd_def, hs4_2]
    have h3 : rowCycleProd A s4 3 = 1 := rowCycleProd_4_skip s4 3 (by decide) (by
      rw [hc3, hsupp]; decide) A
    simp [rowPermTerm, hsign, hfin4, h0, h1, h2, h3, mul_assoc]
  · have hsign : Equiv.Perm.sign s5 = 1 := by decide
    have hs5_0 : s5 0 = 1 := by decide
    have hs5_p1 : (s5 ^ 1) 0 = 1 := by decide
    have hs5_p2 : (s5 ^ 2) 0 = 0 := by decide
    have hs5_2 : s5 2 = 3 := by decide
    have hs5_q1 : (s5 ^ 1) 2 = 3 := by decide
    have hs5_q2 : (s5 ^ 2) 2 = 2 := by decide
    have hc01 : s5.cycleOf 0 = Equiv.swap 0 1 := by
      have hdisj : Equiv.Perm.Disjoint (Equiv.swap (0 : Fin 4) 1) (Equiv.swap 2 3) := by
        intro x; fin_cases x <;> decide
      rw [show s5 = Equiv.swap 0 1 * Equiv.swap 2 3 from rfl,
        Equiv.Perm.Disjoint.cycleOf_mul_distrib hdisj]
      have hf : (Equiv.swap (2 : Fin 4) 3).cycleOf 0 = 1 := by
        rw [Equiv.Perm.cycleOf_eq_one_iff]; decide
      rw [hf, mul_one, (Equiv.Perm.isCycle_swap (by decide : (0 : Fin 4) ≠ 1)).cycleOf_eq
        (by decide)]
    have hc23 : s5.cycleOf 2 = Equiv.swap 2 3 := by
      have hdisj : Equiv.Perm.Disjoint (Equiv.swap (0 : Fin 4) 1) (Equiv.swap 2 3) := by
        intro x; fin_cases x <;> decide
      rw [show s5 = Equiv.swap 0 1 * Equiv.swap 2 3 from rfl,
        Equiv.Perm.Disjoint.cycleOf_mul_distrib hdisj]
      have hf : (Equiv.swap (0 : Fin 4) 1).cycleOf 2 = 1 := by
        rw [Equiv.Perm.cycleOf_eq_one_iff]; decide
      rw [hf, one_mul, (Equiv.Perm.isCycle_swap (by decide : (2 : Fin 4) ≠ 3)).cycleOf_eq
        (by decide)]
    have h0 : rowCycleProd A s5 0 = A 0 1 * A 1 0 := by
      rw [rowCycleProd_4_eval s5 0 (by decide)
        (by rw [hc01, Equiv.Perm.support_swap (by decide)]; decide) 2
        (by rw [hc01, Equiv.Perm.support_swap (by decide)]; decide), hr2]
      simp [hs5_0, hs5_p2]
    have h1 : rowCycleProd A s5 1 = 1 := rowCycleProd_4_skip s5 1 (by decide) (by
      have hc1 : s5.cycleOf 1 = Equiv.swap 0 1 := by
        rw [← Equiv.Perm.SameCycle.cycleOf_eq (x := 0) (y := 1) ⟨1, hs5_p1⟩, hc01]
      rw [hc1, Equiv.Perm.support_swap (by decide)]; decide) A
    have h2 : rowCycleProd A s5 2 = A 2 3 * A 3 2 := by
      rw [rowCycleProd_4_eval s5 2 (by decide)
        (by rw [hc23, Equiv.Perm.support_swap (by decide)]; decide) 2
        (by rw [hc23, Equiv.Perm.support_swap (by decide)]; decide), hr2]
      simp [hs5_2, hs5_q2]
    have h3 : rowCycleProd A s5 3 = 1 := rowCycleProd_4_skip s5 3 (by decide) (by
      have hc3 : s5.cycleOf 3 = Equiv.swap 2 3 := by
        rw [← Equiv.Perm.SameCycle.cycleOf_eq (x := 2) (y := 3) ⟨1, hs5_q1⟩, hc23]
      rw [hc3, Equiv.Perm.support_swap (by decide)]; decide) A
    simp [rowPermTerm, hsign, hfin4, h0, h1, h2, h3, mul_assoc]
  · have hsign : Equiv.Perm.sign s6 = 1 := by decide
    have hs6_0 : s6 0 = 3 := by decide
    have hs6_p1 : (s6 ^ 1) 0 = 3 := by decide
    have hs6_p2 : (s6 ^ 2) 0 = 0 := by decide
    have hs6_1 : s6 1 = 2 := by decide
    have hs6_q1 : (s6 ^ 1) 1 = 2 := by decide
    have hs6_q2 : (s6 ^ 2) 1 = 1 := by decide
    have hc03 : s6.cycleOf 0 = Equiv.swap 0 3 := by
      have hdisj : Equiv.Perm.Disjoint (Equiv.swap (0 : Fin 4) 3) (Equiv.swap 1 2) := by
        intro x; fin_cases x <;> decide
      rw [show s6 = Equiv.swap 0 3 * Equiv.swap 1 2 from rfl,
        Equiv.Perm.Disjoint.cycleOf_mul_distrib hdisj]
      have hf : (Equiv.swap (1 : Fin 4) 2).cycleOf 0 = 1 := by
        rw [Equiv.Perm.cycleOf_eq_one_iff]; decide
      rw [hf, mul_one, (Equiv.Perm.isCycle_swap (by decide : (0 : Fin 4) ≠ 3)).cycleOf_eq
        (by decide)]
    have hc12 : s6.cycleOf 1 = Equiv.swap 1 2 := by
      have hdisj : Equiv.Perm.Disjoint (Equiv.swap (0 : Fin 4) 3) (Equiv.swap 1 2) := by
        intro x; fin_cases x <;> decide
      rw [show s6 = Equiv.swap 0 3 * Equiv.swap 1 2 from rfl,
        Equiv.Perm.Disjoint.cycleOf_mul_distrib hdisj]
      have hf : (Equiv.swap (0 : Fin 4) 3).cycleOf 1 = 1 := by
        rw [Equiv.Perm.cycleOf_eq_one_iff]; decide
      rw [hf, one_mul, (Equiv.Perm.isCycle_swap (by decide : (1 : Fin 4) ≠ 2)).cycleOf_eq
        (by decide)]
    have h0 : rowCycleProd A s6 0 = A 0 3 * A 3 0 := by
      rw [rowCycleProd_4_eval s6 0 (by decide)
        (by rw [hc03, Equiv.Perm.support_swap (by decide)]; decide) 2
        (by rw [hc03, Equiv.Perm.support_swap (by decide)]; decide), hr2]
      simp [hs6_0, hs6_p2]
    have h1 : rowCycleProd A s6 1 = A 1 2 * A 2 1 := by
      rw [rowCycleProd_4_eval s6 1 (by decide)
        (by rw [hc12, Equiv.Perm.support_swap (by decide)]; decide) 2
        (by rw [hc12, Equiv.Perm.support_swap (by decide)]; decide), hr2]
      simp [hs6_1, hs6_q2]
    have h2 : rowCycleProd A s6 2 = 1 := rowCycleProd_4_skip s6 2 (by decide) (by
      have hc2 : s6.cycleOf 2 = Equiv.swap 1 2 := by
        rw [← Equiv.Perm.SameCycle.cycleOf_eq (x := 1) (y := 2) ⟨1, hs6_q1⟩, hc12]
      rw [hc2, Equiv.Perm.support_swap (by decide)]; decide) A
    have h3 : rowCycleProd A s6 3 = 1 := rowCycleProd_4_skip s6 3 (by decide) (by
      have hc3 : s6.cycleOf 3 = Equiv.swap 0 3 := by
        rw [← Equiv.Perm.SameCycle.cycleOf_eq (x := 0) (y := 3) ⟨1, hs6_p1⟩, hc03]
      rw [hc3, Equiv.Perm.support_swap (by decide)]; decide) A
    simp [rowPermTerm, hsign, hfin4, h0, h1, h2, h3, mul_assoc]

/-! ### 3. Definition 3.8 and $3 \times 3$ Case-1 Disproof -/

/-- Natural $(i, j)$-minor submatrix obtained by removing row $i$ and column $j$. -/
def naturalSubmatrix {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ))
    (i j : Fin (n + 1)) : Matrix (Fin n) (Fin n) (Quaternion ℝ) :=
  A.submatrix i.succAbove j.succAbove

@[simp]
theorem naturalSubmatrix_apply {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ)) (i j : Fin (n + 1)) :
    naturalSubmatrix A i j = A.submatrix i.succAbove j.succAbove := by
  unfold naturalSubmatrix
  rfl

/-- Row-permuted $(i, j)$-minor submatrix (parametric in the minor row permutation $\pi \in S_n$
to cover the rearrangement wording of `main.tex`, line 342). -/
def naturalSubmatrixPerm {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ))
    (i j : Fin (n + 1)) (π : Equiv.Perm (Fin n)) :
    Matrix (Fin n) (Fin n) (Quaternion ℝ) :=
  (A.submatrix i.succAbove j.succAbove).reindex π (Equiv.refl _)

@[simp]
theorem naturalSubmatrixPerm_apply {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ)) (i j : Fin (n + 1))
    (π : Equiv.Perm (Fin n)) :
    naturalSubmatrixPerm A i j π =
      (A.submatrix i.succAbove j.succAbove).reindex π (Equiv.refl _) := by
  unfold naturalSubmatrixPerm
  rfl

/-- Definition 3.8 (`\label{qadj}`, parametric in the minor row permutation):
$(\mathrm{qadj}(A))_{j,i} = |A_{ii}|^{row}$ for $i = j$ and $-|A_{ij}|^{row}$ for $i \ne j$. -/
def paperQadjWith {n : ℕ} (rowPerm : Fin (n + 1) → Fin (n + 1) → Equiv.Perm (Fin n))
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ)) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ) :=
  Matrix.of fun j i ↦
    if i = j then rowExpansion (naturalSubmatrixPerm A i j (rowPerm i j))
    else -rowExpansion (naturalSubmatrixPerm A i j (rowPerm i j))

/-- Literal Definition 3.8 adjugate using standard increasing index order on the
$(i, j)$-minors. -/
def paperQadj {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ)) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ) :=
  paperQadjWith (fun _ _ ↦ 1) A

theorem paperQadjWith_apply {n : ℕ}
    (rowPerm : Fin (n + 1) → Fin (n + 1) → Equiv.Perm (Fin n))
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ)) (j i : Fin (n + 1)) :
    paperQadjWith rowPerm A j i =
      if i = j then rowExpansion (naturalSubmatrixPerm A i j (rowPerm i j))
      else -rowExpansion (naturalSubmatrixPerm A i j (rowPerm i j)) := by
  unfold paperQadjWith
  rfl

theorem paperQadj_apply {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ)) (j i : Fin (n + 1)) :
    paperQadj A j i =
      if i = j then rowExpansion (naturalSubmatrix A i j)
      else -rowExpansion (naturalSubmatrix A i j) := by
  simp only [paperQadj, paperQadjWith_apply, naturalSubmatrixPerm, naturalSubmatrix]
  rfl

/-- Explicit $3 \times 3$ quaternion Hermitian counterexample to Definition 3.8:
$A = \begin{pmatrix} 0 & \mathbf{i} & \mathbf{j} \\ -\mathbf{i} & 0 & \mathbf{k} \\
-\mathbf{j} & -\mathbf{k} & 0 \end{pmatrix}$ has $\det A = -2$ and eigenvalues $-2, 1, 1$. -/
def counterexample3Matrix : Matrix (Fin 3) (Fin 3) (Quaternion ℝ) :=
  !![0, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩;
     ⟨0, -1, 0, 0⟩, 0, ⟨0, 0, 0, 1⟩;
     ⟨0, 0, -1, 0⟩, ⟨0, 0, 0, -1⟩, 0]

theorem counterexample3Matrix_isHermitian : counterexample3Matrix.IsHermitian := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [counterexample3Matrix]

private def ce3U0 : Fin 3 → Quaternion ℝ := ![1, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩]

private def ce3U1 : Fin 3 → Quaternion ℝ := ![1, ⟨0, -1, 0, 0⟩, 0]

private def ce3U2 : Fin 3 → Quaternion ℝ := ![1, ⟨0, 1, 0, 0⟩, ⟨0, 0, -2, 0⟩]

private noncomputable def ce3Vec0 : Fin 3 → Quaternion ℝ :=
  fun i ↦ ((Real.sqrt 3)⁻¹ : ℝ) • ce3U0 i

private noncomputable def ce3Vec1 : Fin 3 → Quaternion ℝ :=
  fun i ↦ ((Real.sqrt 2)⁻¹ : ℝ) • ce3U1 i

private noncomputable def ce3Vec2 : Fin 3 → Quaternion ℝ :=
  fun i ↦ ((Real.sqrt 6)⁻¹ : ℝ) • ce3U2 i

private noncomputable def ce3Basis : Fin 3 → Fin 3 → Quaternion ℝ
  | 0 => ce3Vec0
  | 1 => ce3Vec1
  | 2 => ce3Vec2

private lemma quat_two_coe : (2 : Quaternion ℝ) = ((2 : ℝ) : Quaternion ℝ) := by
  rw [← one_add_one_eq_two]
  ext <;> simp; norm_num

private lemma quat_three_coe : (3 : Quaternion ℝ) = ((3 : ℝ) : Quaternion ℝ) := by
  have h3 : (3 : Quaternion ℝ) = 2 + 1 := by norm_num
  rw [h3, quat_two_coe]
  ext <;> simp; norm_num

private lemma quat_neg_two_coe : (-2 : Quaternion ℝ) = ((-2 : ℝ) : Quaternion ℝ) := by
  rw [quat_two_coe]
  ext <;> simp

private lemma ce3_dot_eq (r₁ r₂ : ℝ) (u₁ u₂ : Fin 3 → Quaternion ℝ) :
    (∑ k : Fin 3, star (r₁ • u₁ k) * (r₂ • u₂ k)) =
      (r₁ * r₂) • ∑ k : Fin 3, star (u₁ k) * u₂ k := by
  have hterm : ∀ k : Fin 3, star (r₁ • u₁ k) * (r₂ • u₂ k) = (r₁ * r₂) • (star (u₁ k) * u₂ k) :=
    fun k ↦ by ext <;> simp <;> ring
  simp_rw [hterm, Finset.smul_sum]

theorem qdet_counterexample3Matrix : qdet counterexample3Matrix = -2 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h6 : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hs2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hs6 : Real.sqrt 6 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hu00 : (∑ k : Fin 3, star (ce3U0 k) * ce3U0 k) = ((3 : ℝ) : Quaternion ℝ) := by
    rw [Fin.sum_univ_three]; ext <;> simp [ce3U0]; norm_num
  have hu11 : (∑ k : Fin 3, star (ce3U1 k) * ce3U1 k) = ((2 : ℝ) : Quaternion ℝ) := by
    rw [Fin.sum_univ_three]; ext <;> simp [ce3U1]; norm_num
  have hu22 : (∑ k : Fin 3, star (ce3U2 k) * ce3U2 k) = ((6 : ℝ) : Quaternion ℝ) := by
    rw [Fin.sum_univ_three]; ext <;> simp [ce3U2]; norm_num
  have hu01 : (∑ k : Fin 3, star (ce3U0 k) * ce3U1 k) = 0 := by
    rw [Fin.sum_univ_three]; ext <;> simp [ce3U0, ce3U1]
  have hu02 : (∑ k : Fin 3, star (ce3U0 k) * ce3U2 k) = 0 := by
    rw [Fin.sum_univ_three]; ext <;> simp [ce3U0, ce3U2]; norm_num
  have hu10 : (∑ k : Fin 3, star (ce3U1 k) * ce3U0 k) = 0 := by
    rw [Fin.sum_univ_three]; ext <;> simp [ce3U0, ce3U1]
  have hu12 : (∑ k : Fin 3, star (ce3U1 k) * ce3U2 k) = 0 := by
    rw [Fin.sum_univ_three]; ext <;> simp [ce3U1, ce3U2]
  have hu20 : (∑ k : Fin 3, star (ce3U2 k) * ce3U0 k) = 0 := by
    rw [Fin.sum_univ_three]; ext <;> simp [ce3U0, ce3U2]; norm_num
  have hu21 : (∑ k : Fin 3, star (ce3U2 k) * ce3U1 k) = 0 := by
    rw [Fin.sum_univ_three]; ext <;> simp [ce3U1, ce3U2]
  have horth : IsQuatOrthonormal ce3Basis := by
    rw [isQuatOrthonormal_iff]
    intro i j
    fin_cases i <;> fin_cases j <;>
      dsimp only [dotProduct, Pi.star_apply, ce3Basis, ce3Vec0, ce3Vec1, ce3Vec2] <;>
      rw [ce3_dot_eq]
    · rw [hu00, ← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul, ← Quaternion.coe_one]
      congr 1; field_simp [hs3]; linarith [h3]
    · rw [hu01, smul_zero]; simp
    · rw [hu02, smul_zero]; simp
    · rw [hu10, smul_zero]; simp
    · rw [hu11, ← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul, ← Quaternion.coe_one]
      congr 1; field_simp [hs2]; linarith [h2]
    · rw [hu12, smul_zero]; simp
    · rw [hu20, smul_zero]; simp
    · rw [hu21, smul_zero]; simp
    · rw [hu22, ← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul, ← Quaternion.coe_one]
      congr 1; field_simp [hs6]; linarith [h6]
  let lam : Fin 3 → ℝ := ![-2, 1, 1]
  have heig : ∀ i : Fin 3,
      counterexample3Matrix.IsRightEigenpair (ce3Basis i) (lam i : Quaternion ℝ) := by
    have hm0 : counterexample3Matrix *ᵥ ce3U0 =
        fun a ↦ ce3U0 a * ((-2 : ℝ) : Quaternion ℝ) := by
      refine funext fun a ↦ ?_
      fin_cases a
      · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        ext <;> simp [counterexample3Matrix, ce3U0]; norm_num
      · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        ext <;> simp [counterexample3Matrix, ce3U0]; norm_num
      · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        ext <;> simp [counterexample3Matrix, ce3U0]; norm_num
    have hm1 : counterexample3Matrix *ᵥ ce3U1 =
        fun a ↦ ce3U1 a * ((1 : ℝ) : Quaternion ℝ) := by
      refine funext fun a ↦ ?_
      fin_cases a <;>
        (rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three];
          ext <;> simp [counterexample3Matrix, ce3U1])
    have hm2 : counterexample3Matrix *ᵥ ce3U2 =
        fun a ↦ ce3U2 a * ((1 : ℝ) : Quaternion ℝ) := by
      refine funext fun a ↦ ?_
      fin_cases a
      · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        ext <;> simp [counterexample3Matrix, ce3U2]; norm_num
      · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        ext <;> simp [counterexample3Matrix, ce3U2]; norm_num
      · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        ext <;> simp [counterexample3Matrix, ce3U2]; norm_num
    intro i
    rw [Matrix.isRightEigenpair_iff]
    fin_cases i
    · refine ⟨fun hz ↦ ?_, ?_⟩
      · have h0 := congrArg QuaternionAlgebra.re (congrFun hz 0)
        simp [ce3Basis, ce3Vec0, ce3U0] at h0
      · change counterexample3Matrix *ᵥ ((Real.sqrt 3)⁻¹ • ce3U0) =
          fun a ↦ ((Real.sqrt 3)⁻¹ • ce3U0) a * ((-2 : ℝ) : Quaternion ℝ)
        rw [Matrix.mulVec_smul, hm0]
        refine funext fun a ↦ ?_
        simp only [Pi.smul_apply, smul_mul_assoc]
    · refine ⟨fun hz ↦ ?_, ?_⟩
      · have h0 := congrArg QuaternionAlgebra.re (congrFun hz 0)
        simp [ce3Basis, ce3Vec1, ce3U1] at h0
      · change counterexample3Matrix *ᵥ ((Real.sqrt 2)⁻¹ • ce3U1) =
          fun a ↦ ((Real.sqrt 2)⁻¹ • ce3U1) a * ((1 : ℝ) : Quaternion ℝ)
        rw [Matrix.mulVec_smul, hm1]
        refine funext fun a ↦ ?_
        simp only [Pi.smul_apply, smul_mul_assoc]
    · refine ⟨fun hz ↦ ?_, ?_⟩
      · have h0 := congrArg QuaternionAlgebra.re (congrFun hz 0)
        simp [ce3Basis, ce3Vec2, ce3U2] at h0
      · change counterexample3Matrix *ᵥ ((Real.sqrt 6)⁻¹ • ce3U2) =
          fun a ↦ ((Real.sqrt 6)⁻¹ • ce3U2) a * ((1 : ℝ) : Quaternion ℝ)
        rw [Matrix.mulVec_smul, hm2]
        refine funext fun a ↦ ?_
        simp only [Pi.smul_apply, smul_mul_assoc]
  have hprod := qdet_eq_prod_of_orthonormal_rightEigenpairs counterexample3Matrix_isHermitian
    horth heig
  rw [hprod, Fin.prod_univ_three]
  simp [lam, quat_neg_two_coe]

private lemma rowExpansion_two_reindex_one (M : Matrix (Fin 2) (Fin 2) (Quaternion ℝ)) :
    rowExpansion (M.reindex (1 : Equiv.Perm (Fin 2)) (Equiv.refl (Fin 2))) =
      M 0 0 * M 1 1 - M 0 1 * M 1 0 := by
  rw [rowExpansion_two]
  simp [Matrix.reindex_apply]; rfl

private lemma rowExpansion_two_reindex_swap (M : Matrix (Fin 2) (Fin 2) (Quaternion ℝ)) :
    rowExpansion (M.reindex (Equiv.swap (0 : Fin 2) 1) (Equiv.refl (Fin 2))) =
      M 1 0 * M 0 1 - M 1 1 * M 0 0 := by
  rw [rowExpansion_two]
  simp [Matrix.reindex_apply]

/-- Case-1 erratum disproof (`main.tex`, lines 331–356): for any choice of minor row permutations
`rowPerm` in Definition 3.8, `paperQadjWith rowPerm counterexample3Matrix` fails both Lemma 3.9
($A \cdot \mathrm{paperQadj}(A) = (\det A) E$, giving entry $+2 \ne -2$ at $(2, 2)$) and Theorem
3.10 (preventing $\mathrm{paperQadj}(-2 E_3 - A)$ from matching any scalar multiple of $v v^*$ via
incompatible signs of the $(0, 0)$ and $(2, 2)$ diagonal entries and nonzero products in
$(-2 E_3 - A)\,\mathrm{paperQadj}(-2 E_3 - A)$). -/
theorem paperQadj_three_counterexample
    (rowPerm : Fin 3 → Fin 3 → Equiv.Perm (Fin 2)) :
    (counterexample3Matrix * paperQadjWith rowPerm counterexample3Matrix) 2 2 = 2 ∧
    counterexample3Matrix * paperQadjWith rowPerm counterexample3Matrix ≠
      qdet counterexample3Matrix • 1 ∧
    ¬ ∃ (c : ℝ) (v : Fin 3 → Quaternion ℝ),
      counterexample3Matrix *ᵥ v = (-2 : ℝ) • v ∧
      paperQadjWith rowPerm ((-2 : Quaternion ℝ) • 1 - counterexample3Matrix) =
        c • Matrix.of fun p q ↦ v p * star (v q) := by
  have hperm2 : ∀ π : Equiv.Perm (Fin 2), π = 1 ∨ π = Equiv.swap 0 1 := by
    intro π
    rcases Fin.exists_fin_two.mp ⟨π 0, rfl⟩ with h0 | h0
    · left
      refine Equiv.ext fun x ↦ ?_
      fin_cases x
      · exact h0
      · have h1 : π 1 ≠ 0 := fun h ↦ absurd (π.injective (h.trans h0.symm)) (by decide)
        rcases Fin.exists_fin_two.mp ⟨π 1, rfl⟩ with h1' | h1'
        · exact absurd h1' h1
        · exact h1'
    · right
      refine Equiv.ext fun x ↦ ?_
      fin_cases x
      · simp [h0]
      · have h1 : π 1 ≠ 1 := fun h ↦ absurd (π.injective (h.trans h0.symm)) (by decide)
        rcases Fin.exists_fin_two.mp ⟨π 1, rfl⟩ with h1' | h1'
        · simp [h1']
        · exact absurd h1' h1
  have hcol0 : paperQadjWith rowPerm counterexample3Matrix 0 2 = ⟨0, 0, 1, 0⟩ := by
    rw [paperQadjWith_apply]
    simp only [Fin.isValue, show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte, naturalSubmatrixPerm]
    rcases hperm2 (rowPerm 2 0) with hπ | hπ
    · rw [hπ, rowExpansion_two_reindex_one]
      simp [counterexample3Matrix, Fin.succAbove]
    · rw [hπ, rowExpansion_two_reindex_swap]
      simp [counterexample3Matrix, Fin.succAbove]
  have hcol1 : paperQadjWith rowPerm counterexample3Matrix 1 2 = ⟨0, 0, 0, 1⟩ := by
    rw [paperQadjWith_apply]
    simp only [Fin.isValue, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte, naturalSubmatrixPerm]
    rcases hperm2 (rowPerm 2 1) with hπ | hπ
    · rw [hπ, rowExpansion_two_reindex_one]
      simp [counterexample3Matrix, Fin.succAbove]
    · rw [hπ, rowExpansion_two_reindex_swap]
      simp [counterexample3Matrix, Fin.succAbove]
  have h22 : (counterexample3Matrix * paperQadjWith rowPerm counterexample3Matrix) 2 2 = 2 := by
    rw [Matrix.mul_apply, Fin.sum_univ_three, hcol0, hcol1, quat_two_coe]
    ext <;> simp [counterexample3Matrix]; norm_num
  refine ⟨h22, ?_, ?_⟩
  · intro heq
    have h := congrFun (congrFun heq 2) 2
    rw [h22, Matrix.smul_apply, Matrix.one_apply_eq, qdet_counterexample3Matrix, smul_eq_mul,
      mul_one, quat_two_coe] at h
    have hre := congrArg QuaternionAlgebra.re h
    simp at hre
    norm_num at hre
  · rintro ⟨c, v, hv, hq⟩
    let B : Matrix (Fin 3) (Fin 3) (Quaternion ℝ) :=
      (-2 : Quaternion ℝ) • 1 - counterexample3Matrix
    have hBv : B *ᵥ v = 0 := by
      refine funext fun a ↦ ?_
      have ha := congrFun hv a
      simp only [B, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
        Pi.smul_apply, ha, smul_eq_mul, quat_neg_two_coe]
      ext <;> simp
    have hBmul : B * paperQadjWith rowPerm B = 0 := by
      rw [hq]
      refine Matrix.ext fun a b ↦ ?_
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, Algebra.mul_smul_comm,
        ← Finset.smul_sum, Matrix.zero_apply]
      have hsum : (∑ k : Fin 3, B a k * (v k * star (v b))) = 0 := by
        have hassoc : (∑ k : Fin 3, B a k * (v k * star (v b))) =
            (∑ k : Fin 3, B a k * v k) * star (v b) := by
          simp_rw [← mul_assoc, ← Finset.sum_mul]
        have ha0 := congrFun hBv a
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at ha0
        rw [hassoc, ha0, zero_mul]
      rw [hsum, smul_zero]
    have hB22 : (B * paperQadjWith rowPerm B) 2 2 = 0 := by
      simpa using congrFun (congrFun hBmul 2) 2
    have hB00 : (B * paperQadjWith rowPerm B) 0 0 = 0 := by
      simpa using congrFun (congrFun hBmul 0) 0
    have h02 : paperQadjWith rowPerm B 0 2 = ⟨0, 0, 3, 0⟩ ∨
        paperQadjWith rowPerm B 0 2 = ⟨0, 0, -1, 0⟩ := by
      rw [paperQadjWith_apply]
      simp only [Fin.isValue, show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte, naturalSubmatrixPerm]
      rcases hperm2 (rowPerm 2 0) with hπ | hπ
      · left
        rw [hπ, rowExpansion_two_reindex_one]
        ext <;> simp [B, counterexample3Matrix, Fin.succAbove, quat_neg_two_coe]; norm_num
      · right
        rw [hπ, rowExpansion_two_reindex_swap]
        ext <;> simp [B, counterexample3Matrix, Fin.succAbove, quat_neg_two_coe]; norm_num
    have h12 : paperQadjWith rowPerm B 1 2 = ⟨0, 0, 0, -1⟩ ∨
        paperQadjWith rowPerm B 1 2 = ⟨0, 0, 0, 3⟩ := by
      rw [paperQadjWith_apply]
      simp only [Fin.isValue, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte, naturalSubmatrixPerm]
      rcases hperm2 (rowPerm 2 1) with hπ | hπ
      · left
        rw [hπ, rowExpansion_two_reindex_one]
        ext <;> simp [B, counterexample3Matrix, Fin.succAbove, quat_neg_two_coe]; norm_num
      · right
        rw [hπ, rowExpansion_two_reindex_swap]
        ext <;> simp [B, counterexample3Matrix, Fin.succAbove, quat_neg_two_coe]; norm_num
    have h22_cases : paperQadjWith rowPerm B 2 2 = 3 ∨
        paperQadjWith rowPerm B 2 2 = -3 := by
      rw [paperQadjWith_apply]
      simp only [Fin.isValue, ↓reduceIte, naturalSubmatrixPerm]
      rcases hperm2 (rowPerm 2 2) with hπ | hπ
      · left
        rw [hπ, rowExpansion_two_reindex_one, quat_three_coe]
        ext <;> simp [B, counterexample3Matrix, Fin.succAbove, quat_neg_two_coe]; norm_num
      · right
        rw [hπ, rowExpansion_two_reindex_swap, quat_three_coe]
        ext <;> simp [B, counterexample3Matrix, Fin.succAbove, quat_neg_two_coe]; norm_num
    have h22_neg3 : paperQadjWith rowPerm B 2 2 = -3 := by
      refine h22_cases.resolve_left fun h22_pos ↦ ?_
      rw [Matrix.mul_apply, Fin.sum_univ_three, h22_pos] at hB22
      have hB20 : B 2 0 = ⟨0, 0, 1, 0⟩ := by simp [B, counterexample3Matrix]
      have hB21 : B 2 1 = ⟨0, 0, 0, 1⟩ := by simp [B, counterexample3Matrix]
      have hB22_entry : B 2 2 = -2 := by simp [B, counterexample3Matrix]
      rw [hB20, hB21, hB22_entry, quat_neg_two_coe, quat_three_coe] at hB22
      rcases h02 with h02 | h02 <;> rcases h12 with h12 | h12 <;>
        (rw [h02, h12] at hB22; have hre := congrArg QuaternionAlgebra.re hB22;
          simp at hre; norm_num at hre)
    have hc_neg : c < 0 := by
      have hq22 := congrFun (congrFun hq 2) 2
      change paperQadjWith rowPerm B 2 2 = c • (v 2 * star (v 2)) at hq22
      rw [h22_neg3, show v 2 * star (v 2) =
        ((Quaternion.normSq (v 2) : ℝ) : Quaternion ℝ) by
          rw [Quaternion.normSq_def']; ext <;> simp [sq] <;> ring] at hq22
      have hre := congrArg QuaternionAlgebra.re hq22
      simp [quat_three_coe] at hre
      have hn2 : 0 ≤ Quaternion.normSq (v 2) := Quaternion.normSq_nonneg
      nlinarith
    have h00_cases : paperQadjWith rowPerm B 0 0 = 3 ∨
        paperQadjWith rowPerm B 0 0 = -3 := by
      rw [paperQadjWith_apply]
      simp only [Fin.isValue, ↓reduceIte, naturalSubmatrixPerm]
      rcases hperm2 (rowPerm 0 0) with hπ | hπ
      · left
        rw [hπ, rowExpansion_two_reindex_one, quat_three_coe]
        ext <;> simp [B, counterexample3Matrix, quat_neg_two_coe]; norm_num
      · right
        rw [hπ, rowExpansion_two_reindex_swap, quat_three_coe]
        ext <;> simp [B, counterexample3Matrix, quat_neg_two_coe]; norm_num
    have h00_neg3 : paperQadjWith rowPerm B 0 0 = -3 := by
      refine h00_cases.resolve_left fun h00_pos ↦ ?_
      have hq00 := congrFun (congrFun hq 0) 0
      change paperQadjWith rowPerm B 0 0 = c • (v 0 * star (v 0)) at hq00
      rw [h00_pos, show v 0 * star (v 0) =
        ((Quaternion.normSq (v 0) : ℝ) : Quaternion ℝ) by
          rw [Quaternion.normSq_def']; ext <;> simp [sq] <;> ring] at hq00
      have hre := congrArg QuaternionAlgebra.re hq00
      simp [quat_three_coe] at hre
      have hn0 : 0 ≤ Quaternion.normSq (v 0) := Quaternion.normSq_nonneg
      nlinarith
    have h10 : paperQadjWith rowPerm B 1 0 = ⟨0, 3, 0, 0⟩ ∨
        paperQadjWith rowPerm B 1 0 = ⟨0, -1, 0, 0⟩ := by
      rw [paperQadjWith_apply]
      simp only [Fin.isValue, show (0 : Fin 3) ≠ 1 by decide, ↓reduceIte, naturalSubmatrixPerm]
      rcases hperm2 (rowPerm 0 1) with hπ | hπ
      · left
        rw [hπ, rowExpansion_two_reindex_one]
        ext <;> simp [B, counterexample3Matrix, Fin.succAbove, quat_neg_two_coe]; norm_num
      · right
        rw [hπ, rowExpansion_two_reindex_swap]
        ext <;> simp [B, counterexample3Matrix, Fin.succAbove, quat_neg_two_coe]; norm_num
    have h20 : paperQadjWith rowPerm B 2 0 = ⟨0, 0, -1, 0⟩ ∨
        paperQadjWith rowPerm B 2 0 = ⟨0, 0, 3, 0⟩ := by
      rw [paperQadjWith_apply]
      simp only [Fin.isValue, show (0 : Fin 3) ≠ 2 by decide, ↓reduceIte, naturalSubmatrixPerm]
      rcases hperm2 (rowPerm 0 2) with hπ | hπ
      · left
        rw [hπ, rowExpansion_two_reindex_one]
        ext <;> simp [B, counterexample3Matrix, Fin.succAbove, quat_neg_two_coe]; norm_num
      · right
        rw [hπ, rowExpansion_two_reindex_swap]
        ext <;> simp [B, counterexample3Matrix, Fin.succAbove, quat_neg_two_coe]; norm_num
    rw [Matrix.mul_apply, Fin.sum_univ_three, h00_neg3] at hB00
    have hB00_entry : B 0 0 = -2 := by simp [B, counterexample3Matrix]
    have hB01 : B 0 1 = ⟨0, -1, 0, 0⟩ := by simp [B, counterexample3Matrix]
    have hB02 : B 0 2 = ⟨0, 0, -1, 0⟩ := by simp [B, counterexample3Matrix]
    rw [hB00_entry, hB01, hB02, quat_neg_two_coe, quat_three_coe] at hB00
    rcases h10 with h10 | h10 <;> rcases h20 with h20 | h20 <;>
      (rw [h10, h20] at hB00; have hre := congrArg QuaternionAlgebra.re hB00;
        simp at hre; norm_num at hre)

end Papers.arxiv_2203_02273

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphaël Candelier, "Graph matching based on
   similarities in structure and attributes", arXiv:2409.20212,
   https://arxiv.org/abs/2409.20212. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2409_20212.Defs

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Structural Quality, QAP Equivalence, and Score-Matrix Degeneracy

This module formalizes the mathematical properties of the structural quality `q_S` from
Section 2.3,
its exact equivalence to the Koopmans–Beckmann QAP objective in Section 4.3,
and the four-vertex path graph `P_4` LAP degeneracy analysis (`\label{fig:ex_undet_0}`,
`main.tex:146`) of Raphaël Candelier, *Graph matching based on similarities in structure and
attributes* (`arXiv:2409.20212`).

## Main results

* `discrepancyMatrix_entry_mem`: entries of `Z = Λ_A M - M Λ_B` lie in `{-1, 0, 1}`.
* `trace_transpose_mul_eq_sum_sq`, `trace_discrepancy_eq_card_ne_zero`: `tr(Zᵀ Z)` equals both
  the sum of squares of entries and the exact number of nonzero discrepancies in `Z`.
* `directedStructuralQuality_mem_Icc`, `directedStructuralQuality_eq_one_iff`,
  `directedStructuralQuality_equiv_eq_one_iff`, `directedStructuralQuality_equiv_eq_qap`.
* `undirected_sum_adjMatrix_eq`, `undirectedStructuralQuality_mem_Icc`,
  `undirectedStructuralQuality_eq_one_iff`, `undirectedStructuralQuality_equiv_eq_one_iff`,
  `undirectedStructuralQuality_equiv_eq_qap`.
* `path4_lap_degeneracy`: under any automorphism-invariant score matrix with `2 * b < a + c`,
  the path graph `P_4` admits exactly 4 optimal LAP permutations (score `2 * (a + c)`), of which
  exactly 2 have `q_S = 1` and 2 have `q_S = 1 / 3`.
-/

public section

namespace Papers.arxiv_2409_20212

open Matrix

private theorem card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x ↦ ¬ p x).card = s.card := by
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  have h : ∀ x ∈ s, (if p x then 1 else 0) + (if ¬ p x then 1 else 0) = 1 := by
    intro x _; by_cases hp : p x <;> simp [hp]
  rw [Finset.sum_congr rfl h, Finset.sum_const, smul_eq_mul, mul_one]

section MatchingMatrixProps

variable {V_A V_B : Type*}

/-- Every row sum of a matching matrix is at most `1`. -/
theorem IsMatchingMatrix.sum_row_le_one [Fintype V_B] {M : Matrix V_A V_B ℝ}
    (hM : IsMatchingMatrix M) (i : V_A) : ∑ j : V_B, M i j ≤ 1 := by
  by_cases h : ∃ j₀ : V_B, M i j₀ = 1
  · rcases h with ⟨j₀, hj₀⟩
    rw [Finset.sum_eq_single j₀]
    · exact le_of_eq hj₀
    · intro j _ hjne
      rcases hM.zero_or_one i j with h0 | h1
      · exact h0
      · exact absurd (hM.row_unique i j j₀ h1 hj₀) hjne
    · intro hmem
      exact absurd (Finset.mem_univ j₀) hmem
  · push Not at h
    have hzero : ∀ j : V_B, M i j = 0 := fun j ↦
      (hM.zero_or_one i j).resolve_right (h j)
    simp [hzero]

/-- Every column sum of a matching matrix is at most `1`. -/
theorem IsMatchingMatrix.sum_col_le_one [Fintype V_A] {M : Matrix V_A V_B ℝ}
    (hM : IsMatchingMatrix M) (j : V_B) : ∑ i : V_A, M i j ≤ 1 := by
  by_cases h : ∃ i₀ : V_A, M i₀ j = 1
  · rcases h with ⟨i₀, hi₀⟩
    rw [Finset.sum_eq_single i₀]
    · exact le_of_eq hi₀
    · intro i _ hine
      rcases hM.zero_or_one i j with h0 | h1
      · exact h0
      · exact absurd (hM.col_unique i i₀ j h1 hi₀) hine
    · intro hmem
      exact absurd (Finset.mem_univ i₀) hmem
  · push Not at h
    have hzero : ∀ i : V_A, M i j = 0 := fun i ↦
      (hM.zero_or_one i j).resolve_right (h i)
    simp [hzero]

/-- Product of a `{0, 1}`-valued matrix on the left with a matching matrix is `{0, 1}`-valued. -/
theorem binary_mul_matching_zero_or_one [Fintype V_A] {Λ_A : Matrix V_A V_A ℝ}
    {M : Matrix V_A V_B ℝ} (hΛ : ∀ i k, Λ_A i k = 0 ∨ Λ_A i k = 1) (hM : IsMatchingMatrix M)
    (i : V_A) (j : V_B) : (Λ_A * M) i j = 0 ∨ (Λ_A * M) i j = 1 := by
  rw [Matrix.mul_apply]
  by_cases h : ∃ k₀ : V_A, M k₀ j = 1
  · rcases h with ⟨k₀, hk₀⟩
    rw [Finset.sum_eq_single k₀]
    · rw [hk₀, mul_one]
      exact hΛ i k₀
    · intro k _ hkne
      rcases hM.zero_or_one k j with h0 | h1
      · rw [h0, mul_zero]
      · exact absurd (hM.col_unique k k₀ j h1 hk₀) hkne
    · intro hmem
      exact absurd (Finset.mem_univ k₀) hmem
  · push Not at h
    left
    apply Finset.sum_eq_zero
    intro k _
    have h0 : M k j = 0 := (hM.zero_or_one k j).resolve_right (h k)
    rw [h0, mul_zero]

/-- Product of a matching matrix on the left with a `{0, 1}`-valued matrix is `{0, 1}`-valued. -/
theorem matching_mul_binary_zero_or_one [Fintype V_B] {M : Matrix V_A V_B ℝ}
    {Λ_B : Matrix V_B V_B ℝ} (hM : IsMatchingMatrix M) (hΛ : ∀ l j, Λ_B l j = 0 ∨ Λ_B l j = 1)
    (i : V_A) (j : V_B) : (M * Λ_B) i j = 0 ∨ (M * Λ_B) i j = 1 := by
  rw [Matrix.mul_apply]
  by_cases h : ∃ l₀ : V_B, M i l₀ = 1
  · rcases h with ⟨l₀, hl₀⟩
    rw [Finset.sum_eq_single l₀]
    · rw [hl₀, one_mul]
      exact hΛ l₀ j
    · intro l _ hlne
      rcases hM.zero_or_one i l with h0 | h1
      · rw [h0, zero_mul]
      · exact absurd (hM.row_unique i l l₀ h1 hl₀) hlne
    · intro hmem
      exact absurd (Finset.mem_univ l₀) hmem
  · push Not at h
    left
    apply Finset.sum_eq_zero
    intro l _
    have h0 : M i l = 0 := (hM.zero_or_one i l).resolve_right (h l)
    rw [h0, zero_mul]

/-- Every entry of the discrepancy matrix `Z = Λ_A M - M Λ_B` lies in `{-1, 0, 1}`
(`main.tex:133`). -/
theorem discrepancyMatrix_entry_mem [Fintype V_A] [Fintype V_B]
    {Λ_A : Matrix V_A V_A ℝ} {Λ_B : Matrix V_B V_B ℝ} {M : Matrix V_A V_B ℝ}
    (hA : ∀ i k, Λ_A i k = 0 ∨ Λ_A i k = 1) (hB : ∀ l j, Λ_B l j = 0 ∨ Λ_B l j = 1)
    (hM : IsMatchingMatrix M) (i : V_A) (j : V_B) :
    discrepancyMatrix Λ_A Λ_B M i j = -1 ∨
      discrepancyMatrix Λ_A Λ_B M i j = 0 ∨
      discrepancyMatrix Λ_A Λ_B M i j = 1 := by
  rw [discrepancyMatrix_eq, Matrix.sub_apply]
  rcases binary_mul_matching_zero_or_one hA hM i j with ha | ha <;>
    rcases matching_mul_binary_zero_or_one hM hB i j with hb | hb <;>
    simp [ha, hb]

/-- For any real matrix `Z`, `tr(Zᵀ Z)` equals the grand sum of the squares of its entries
(`main.tex:133`). -/
theorem trace_transpose_mul_eq_sum_sq [Fintype V_A] [Fintype V_B] (Z : Matrix V_A V_B ℝ) :
    (Zᵀ * Z).trace = ∑ i : V_A, ∑ j : V_B, Z i j ^ 2 := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- For binary adjacency matrices `Λ_A, Λ_B` and a matching matrix `M`, `tr(Zᵀ Z)` equals the
exact count of nonzero entries (edge discrepancies) in `Z = Λ_A M - M Λ_B` (`main.tex:133`). -/
theorem trace_discrepancy_eq_card_ne_zero [Fintype V_A] [Fintype V_B]
    {Λ_A : Matrix V_A V_A ℝ} {Λ_B : Matrix V_B V_B ℝ} {M : Matrix V_A V_B ℝ}
    (hA : ∀ i k, Λ_A i k = 0 ∨ Λ_A i k = 1) (hB : ∀ l j, Λ_B l j = 0 ∨ Λ_B l j = 1)
    (hM : IsMatchingMatrix M)
    [DecidablePred fun p : V_A × V_B ↦ discrepancyMatrix Λ_A Λ_B M p.1 p.2 ≠ 0] :
    ((discrepancyMatrix Λ_A Λ_B M)ᵀ * discrepancyMatrix Λ_A Λ_B M).trace =
      ((Finset.univ.filter fun p : V_A × V_B ↦ discrepancyMatrix Λ_A Λ_B M p.1 p.2 ≠ 0).card :
        ℝ) := by
  rw [trace_transpose_mul_eq_sum_sq, ← Fintype.sum_prod_type', Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rcases discrepancyMatrix_entry_mem hA hB hM p.1 p.2 with h | h | h <;> simp [h]

/-- General Frobenius discrepancy upper bound for binary adjacency matrices and any matching
matrix `M`: `tr(Zᵀ Z) ≤ ∑_{i,k} (Λ_A)_{ik} + ∑_{l,j} (Λ_B)_{lj}`. -/
theorem trace_discrepancy_le_sum_entries [Fintype V_A] [Fintype V_B]
    {Λ_A : Matrix V_A V_A ℝ} {Λ_B : Matrix V_B V_B ℝ} {M : Matrix V_A V_B ℝ}
    (hA : ∀ i k, Λ_A i k = 0 ∨ Λ_A i k = 1) (hB : ∀ l j, Λ_B l j = 0 ∨ Λ_B l j = 1)
    (hM : IsMatchingMatrix M) :
    ((discrepancyMatrix Λ_A Λ_B M)ᵀ * discrepancyMatrix Λ_A Λ_B M).trace ≤
      (∑ i : V_A, ∑ k : V_A, Λ_A i k) + (∑ l : V_B, ∑ j : V_B, Λ_B l j) := by
  rw [trace_transpose_mul_eq_sum_sq]
  have hterm : ∀ i j, discrepancyMatrix Λ_A Λ_B M i j ^ 2 ≤ (Λ_A * M) i j + (M * Λ_B) i j := by
    intro i j
    rw [discrepancyMatrix_eq, Matrix.sub_apply]
    rcases binary_mul_matching_zero_or_one hA hM i j with ha | ha <;>
      rcases matching_mul_binary_zero_or_one hM hB i j with hb | hb <;>
      simp [ha, hb]
  have hsum1 :
      ∑ i : V_A, ∑ j : V_B, (Λ_A * M) i j ≤ ∑ i : V_A, ∑ k : V_A, Λ_A i k := by
    calc ∑ i : V_A, ∑ j : V_B, (Λ_A * M) i j
        = ∑ i : V_A, ∑ k : V_A, Λ_A i k * ∑ j : V_B, M k j := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Matrix.mul_apply, Finset.mul_sum]
          rw [Finset.sum_comm]
      _ ≤ ∑ i : V_A, ∑ k : V_A, Λ_A i k * 1 := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
          have hΛnn : 0 ≤ Λ_A i k := by rcases hA i k with h | h <;> linarith
          exact mul_le_mul_of_nonneg_left (hM.sum_row_le_one k) hΛnn
      _ = ∑ i : V_A, ∑ k : V_A, Λ_A i k := by simp
  have hsum2 :
      ∑ i : V_A, ∑ j : V_B, (M * Λ_B) i j ≤ ∑ l : V_B, ∑ j : V_B, Λ_B l j := by
    calc ∑ i : V_A, ∑ j : V_B, (M * Λ_B) i j
        = ∑ j : V_B, ∑ i : V_A, (M * Λ_B) i j := Finset.sum_comm
      _ = ∑ j : V_B, ∑ l : V_B, (∑ i : V_A, M i l) * Λ_B l j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Matrix.mul_apply, Finset.sum_mul]
          exact Finset.sum_comm
      _ = ∑ l : V_B, ∑ j : V_B, (∑ i : V_A, M i l) * Λ_B l j := Finset.sum_comm
      _ ≤ ∑ l : V_B, ∑ j : V_B, 1 * Λ_B l j := by
          refine Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          have hΛnn : 0 ≤ Λ_B l j := by rcases hB l j with h | h <;> linarith
          exact mul_le_mul_of_nonneg_right (hM.sum_col_le_one l) hΛnn
      _ = ∑ l : V_B, ∑ j : V_B, Λ_B l j := by simp
  calc ∑ i : V_A, ∑ j : V_B, discrepancyMatrix Λ_A Λ_B M i j ^ 2
      ≤ ∑ i : V_A, ∑ j : V_B, ((Λ_A * M) i j + (M * Λ_B) i j) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
    _ = (∑ i : V_A, ∑ j : V_B, (Λ_A * M) i j) + (∑ i : V_A, ∑ j : V_B, (M * Λ_B) i j) := by
        simp [Finset.sum_add_distrib]
    _ ≤ (∑ i : V_A, ∑ k : V_A, Λ_A i k) + (∑ l : V_B, ∑ j : V_B, Λ_B l j) :=
        add_le_add hsum1 hsum2

/-- `tr(Zᵀ Z) = 0` iff `Z = 0`. -/
theorem trace_transpose_mul_eq_zero_iff [Fintype V_A] [Fintype V_B] (Z : Matrix V_A V_B ℝ) :
    (Zᵀ * Z).trace = 0 ↔ Z = 0 := by
  rw [trace_transpose_mul_eq_sum_sq]
  constructor
  · intro h
    ext i j
    have hi : ∑ j' : V_B, Z i j' ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
        Finset.sum_nonneg fun b _ ↦ sq_nonneg (Z a b)).mp h i (Finset.mem_univ i)
    have hij : Z i j ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ sq_nonneg (Z i b)).mp hi j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hij
  · rintro rfl
    simp

/-- For a bijection `e : V_A ≃ V_B`, the Frobenius norm squared of `Z = Λ_A M_e - M_e Λ_B`
expands in terms of the Koopmans–Beckmann QAP objective `tr(Λ_A M_e Λ_Bᵀ M_eᵀ)`. -/
theorem trace_discrepancy_equiv_eq [Fintype V_A] [Fintype V_B] [DecidableEq V_B]
    {Λ_A : Matrix V_A V_A ℝ} {Λ_B : Matrix V_B V_B ℝ}
    (hA : ∀ i k, Λ_A i k = 0 ∨ Λ_A i k = 1) (hB : ∀ l j, Λ_B l j = 0 ∨ Λ_B l j = 1)
    (e : V_A ≃ V_B) :
    let M := equivMatchingMatrix e
    ((discrepancyMatrix Λ_A Λ_B M)ᵀ * discrepancyMatrix Λ_A Λ_B M).trace =
      (∑ i : V_A, ∑ k : V_A, Λ_A i k) + (∑ l : V_B, ∑ j : V_B, Λ_B l j) -
        2 * (Λ_A * M * Λ_Bᵀ * Mᵀ).trace := by
  intro M
  have hAM : ∀ i j, (Λ_A * M) i j = Λ_A i (e.symm j) := by
    intro i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm j)]
    · simp [M, equivMatchingMatrix_apply]
    · intro k _ hk
      have hne : e k ≠ j := fun h ↦ hk (e.symm_apply_eq.mpr h.symm).symm
      simp [M, equivMatchingMatrix_apply, hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hMB : ∀ i j, (M * Λ_B) i j = Λ_B (e i) j := by
    intro i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (e i)]
    · simp [M, equivMatchingMatrix_apply]
    · intro l _ hl
      have hne : e i ≠ l := Ne.symm hl
      simp [M, equivMatchingMatrix_apply, hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hqap :
      (Λ_A * M * Λ_Bᵀ * Mᵀ).trace = ∑ i : V_A, ∑ j : V_B, (Λ_A * M) i j * (M * Λ_B) i j := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply]
    calc ∑ i : V_A, (Λ_A * M * Λ_Bᵀ * Mᵀ) i i
        = ∑ i : V_A, ∑ j : V_B, (Λ_A * M) i j * (Λ_Bᵀ * Mᵀ) j i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Matrix.mul_assoc (Λ_A * M) Λ_Bᵀ Mᵀ, Matrix.mul_apply]
      _ = ∑ i : V_A, ∑ j : V_B, (Λ_A * M) i j * (M * Λ_B) i j := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Matrix.transpose_mul, Matrix.transpose_apply]
  have hsumA : ∑ i : V_A, ∑ j : V_B, (Λ_A * M) i j ^ 2 = ∑ i : V_A, ∑ k : V_A, Λ_A i k := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc ∑ j : V_B, (Λ_A * M) i j ^ 2
        = ∑ j : V_B, Λ_A i (e.symm j) ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hAM]
      _ = ∑ k : V_A, Λ_A i k ^ 2 :=
          Equiv.sum_comp e.symm (fun k ↦ Λ_A i k ^ 2)
      _ = ∑ k : V_A, Λ_A i k :=
          Finset.sum_congr rfl fun k _ ↦ by rcases hA i k with h | h <;> simp [h]
  have hsumB : ∑ i : V_A, ∑ j : V_B, (M * Λ_B) i j ^ 2 = ∑ l : V_B, ∑ j : V_B, Λ_B l j := by
    calc ∑ i : V_A, ∑ j : V_B, (M * Λ_B) i j ^ 2
        = ∑ i : V_A, ∑ j : V_B, Λ_B (e i) j ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hMB]
      _ = ∑ l : V_B, ∑ j : V_B, Λ_B l j ^ 2 :=
          Equiv.sum_comp e (fun l ↦ ∑ j : V_B, Λ_B l j ^ 2)
      _ = ∑ l : V_B, ∑ j : V_B, Λ_B l j :=
          Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rcases hB l j with h | h <;> simp [h]
  rw [trace_transpose_mul_eq_sum_sq, hqap, ← hsumA, ← hsumB]
  have hexpand : ∀ i j,
      discrepancyMatrix Λ_A Λ_B M i j ^ 2 =
        (Λ_A * M) i j ^ 2 + (M * Λ_B) i j ^ 2 - 2 * ((Λ_A * M) i j * (M * Λ_B) i j) := by
    intro i j
    rw [discrepancyMatrix_eq, Matrix.sub_apply]
    ring
  simp_rw [hexpand, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]

end MatchingMatrixProps

/-! ### Directed Structural Quality Theorems (Section 2.3 & Section 4.3) -/

section DirectedStructuralQuality

variable {V_A V_B : Type*}

private theorem directedAdjMatrix_zero_or_one (G : Digraph V_A) [DecidableRel G.Adj] (u v : V_A) :
    directedAdjMatrix G u v = 0 ∨ directedAdjMatrix G u v = 1 := by
  by_cases h : G.Adj u v <;> simp [directedAdjMatrix_apply, h]

/-- The sum of all entries of the adjacency matrix of a directed graph equals its edge count. -/
theorem directed_sum_adjMatrix_eq_edgeCount [Fintype V_A] (G : Digraph V_A) [DecidableRel G.Adj] :
    ∑ u : V_A, ∑ v : V_A, directedAdjMatrix G u v = (directedEdgeCount G : ℝ) := by
  have hprod :
      (∑ u : V_A, ∑ v : V_A, directedAdjMatrix G u v) =
        ∑ p : V_A × V_A, directedAdjMatrix G p.1 p.2 :=
    (Fintype.sum_prod_type' (fun u v ↦ directedAdjMatrix G u v)).symm
  have hset : directedEdgeFinset G = Finset.univ.filter fun p : V_A × V_A ↦ G.Adj p.1 p.2 := by
    ext p; simp [mem_directedEdgeFinset_iff]
  rw [hprod, directedEdgeCount_eq_card, hset, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [directedAdjMatrix_apply]
  by_cases h : G.Adj p.1 p.2 <;> simp [h]

/-- For directed graphs and any matching matrix `M`, `tr(Zᵀ Z) ≤ m_A + m_B`. -/
theorem directed_trace_discrepancy_le [Fintype V_A] [Fintype V_B]
    (G_A : Digraph V_A) (G_B : Digraph V_B) [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    {M : Matrix V_A V_B ℝ} (hM : IsMatchingMatrix M) :
    let Z := discrepancyMatrix (directedAdjMatrix G_A) (directedAdjMatrix G_B) M
    (Zᵀ * Z).trace ≤ ((directedEdgeCount G_A + directedEdgeCount G_B : ℕ) : ℝ) := by
  intro Z
  have h := trace_discrepancy_le_sum_entries
    (directedAdjMatrix_zero_or_one G_A) (directedAdjMatrix_zero_or_one G_B) hM
  rw [directed_sum_adjMatrix_eq_edgeCount, directed_sum_adjMatrix_eq_edgeCount, ← Nat.cast_add] at h
  exact h

/-- Directed structural quality `q_S` lies in `[0, 1]` for every matching matrix `M`
(`\label{eq:strucural_quality}`, `main.tex:125-133`). -/
theorem directedStructuralQuality_mem_Icc [Fintype V_A] [Fintype V_B]
    (G_A : Digraph V_A) (G_B : Digraph V_B) [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    {M : Matrix V_A V_B ℝ} (hM : IsMatchingMatrix M) :
    directedStructuralQuality G_A G_B M ∈ Set.Icc (0 : ℝ) 1 := by
  rw [directedStructuralQuality_eq]
  split_ifs with h0
  · exact ⟨le_rfl, zero_le_one⟩
  · set Z := discrepancyMatrix (directedAdjMatrix G_A) (directedAdjMatrix G_B) M
    have hpos_nat : 0 < directedEdgeCount G_A + directedEdgeCount G_B := by omega
    have hpos : (0 : ℝ) < ((directedEdgeCount G_A + directedEdgeCount G_B : ℕ) : ℝ) :=
      Nat.cast_pos.mpr hpos_nat
    have htr_nn : 0 ≤ (Zᵀ * Z).trace := by
      rw [trace_transpose_mul_eq_sum_sq]
      exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have htr_le : (Zᵀ * Z).trace ≤ ((directedEdgeCount G_A + directedEdgeCount G_B : ℕ) : ℝ) :=
      directed_trace_discrepancy_le G_A G_B hM
    constructor
    · have hdiv := (div_le_one hpos).mpr htr_le
      linarith
    · have hdiv := div_nonneg htr_nn hpos.le
      linarith

/-- For directed graphs with at least one edge, `q_S(M) = 1` iff `Λ_A M = M Λ_B`. -/
theorem directedStructuralQuality_eq_one_iff [Fintype V_A] [Fintype V_B]
    (G_A : Digraph V_A) (G_B : Digraph V_B) [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    (hpos : directedEdgeCount G_A + directedEdgeCount G_B ≠ 0) (M : Matrix V_A V_B ℝ) :
    directedStructuralQuality G_A G_B M = 1 ↔
      directedAdjMatrix G_A * M = M * directedAdjMatrix G_B := by
  have hnot0 : ¬ (directedEdgeCount G_A = 0 ∧ directedEdgeCount G_B = 0) := by omega
  rw [directedStructuralQuality_eq, ite_eq_right_iff.mpr fun h ↦ absurd h hnot0]
  have hden : ((directedEdgeCount G_A + directedEdgeCount G_B : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hpos
  set Z := discrepancyMatrix (directedAdjMatrix G_A) (directedAdjMatrix G_B) M with hZdef
  constructor
  · intro h
    have hdiv : (Zᵀ * Z).trace / ((directedEdgeCount G_A + directedEdgeCount G_B : ℕ) : ℝ) = 0 := by
      linarith
    have htr : (Zᵀ * Z).trace = 0 := (div_eq_zero_iff.mp hdiv).resolve_right hden
    have hZ : Z = 0 := (trace_transpose_mul_eq_zero_iff Z).mp htr
    rw [hZdef, discrepancyMatrix_eq] at hZ
    exact sub_eq_zero.mp hZ
  · intro h
    have hZ : Z = 0 := by
      rw [hZdef, discrepancyMatrix_eq]
      exact sub_eq_zero.mpr h
    rw [hZ]
    simp

/-- For a bijection `e : V_A ≃ V_B` between directed graphs with at least one edge,
`q_S(M_e) = 1` iff `e` is a directed graph isomorphism. -/
theorem directedStructuralQuality_equiv_eq_one_iff [Fintype V_A] [Fintype V_B] [DecidableEq V_B]
    (G_A : Digraph V_A) (G_B : Digraph V_B) [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    (hpos : directedEdgeCount G_A + directedEdgeCount G_B ≠ 0) (e : V_A ≃ V_B) :
    directedStructuralQuality G_A G_B (equivMatchingMatrix e) = 1 ↔
      ∀ u v : V_A, G_A.Adj u v ↔ G_B.Adj (e u) (e v) := by
  rw [directedStructuralQuality_eq_one_iff G_A G_B hpos]
  have hmul : ∀ i j,
      (directedAdjMatrix G_A * equivMatchingMatrix e) i j =
        directedAdjMatrix G_A i (e.symm j) := by
    intro i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm j)]
    · simp [equivMatchingMatrix_apply]
    · intro k _ hk
      have hne : e k ≠ j := fun h ↦ hk (e.symm_apply_eq.mpr h.symm).symm
      simp [equivMatchingMatrix_apply, hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hmul' : ∀ i j,
      (equivMatchingMatrix e * directedAdjMatrix G_B) i j = directedAdjMatrix G_B (e i) j := by
    intro i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (e i)]
    · simp [equivMatchingMatrix_apply]
    · intro l _ hl
      have hne : e i ≠ l := Ne.symm hl
      simp [equivMatchingMatrix_apply, hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  constructor
  · intro h u v
    have hij := congr_fun (congr_fun h u) (e v)
    rw [hmul, hmul', Equiv.symm_apply_apply] at hij
    simp only [directedAdjMatrix_apply] at hij
    by_cases hA : G_A.Adj u v <;> by_cases hB : G_B.Adj (e u) (e v) <;> simp [hA, hB] at hij ⊢
  · intro h
    ext i j
    rw [hmul, hmul']
    simp only [directedAdjMatrix_apply]
    have hij := h i (e.symm j)
    rw [Equiv.apply_symm_apply] at hij
    simp [hij]

/-- Exact QAP equivalence for directed graphs (Section 2.3 and Section 4.3, `main.tex:127, 511`):
for any bijection `e : V_A ≃ V_B`, `q_S(M_e) = 2 tr(Λ_A M_e Λ_Bᵀ M_eᵀ) / (m_A + m_B)`. -/
theorem directedStructuralQuality_equiv_eq_qap [Fintype V_A] [Fintype V_B] [DecidableEq V_B]
    (G_A : Digraph V_A) (G_B : Digraph V_B) [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    (hpos : directedEdgeCount G_A + directedEdgeCount G_B ≠ 0) (e : V_A ≃ V_B) :
    let M := equivMatchingMatrix e
    directedStructuralQuality G_A G_B M =
      2 * (directedAdjMatrix G_A * M * (directedAdjMatrix G_B)ᵀ * Mᵀ).trace /
        ((directedEdgeCount G_A + directedEdgeCount G_B : ℕ) : ℝ) := by
  intro M
  have hnot0 : ¬ (directedEdgeCount G_A = 0 ∧ directedEdgeCount G_B = 0) := by omega
  rw [directedStructuralQuality_eq, ite_eq_right_iff.mpr fun h ↦ absurd h hnot0]
  dsimp only
  have hexp := trace_discrepancy_equiv_eq
    (directedAdjMatrix_zero_or_one G_A) (directedAdjMatrix_zero_or_one G_B) e
  dsimp only at hexp
  rw [directed_sum_adjMatrix_eq_edgeCount, directed_sum_adjMatrix_eq_edgeCount,
    ← Nat.cast_add] at hexp
  have hden : ((directedEdgeCount G_A + directedEdgeCount G_B : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hpos
  rw [hexp]
  field_simp [hden]
  ring

end DirectedStructuralQuality

/-! ### Undirected Structural Quality Theorems (Section 2.3 & Section 4.3) -/

section UndirectedStructuralQuality

variable {V_A V_B : Type*}

private theorem undirected_adjMatrix_zero_or_one (G : UndirectedGraph V_A) [DecidableRel G.Adj]
    (u v : V_A) : G.adjMatrix u v = 0 ∨ G.adjMatrix u v = 1 := by
  by_cases h : G.Adj u v <;> simp [UndirectedGraph.adjMatrix_apply, h]

/-- For an undirected graph with `m` edges and `μ` self-loops, the sum of all entries of its
symmetric adjacency matrix equals `2 * m - μ` (`main.tex:128`). -/
theorem undirected_sum_adjMatrix_eq [Fintype V_A]
    (G : UndirectedGraph V_A) [DecidableRel G.Adj] :
    ∑ u : V_A, ∑ v : V_A, G.adjMatrix u v = ((2 * G.edgeCount - G.selfLoopCount : ℕ) : ℝ) := by
  classical
  have hdiag_card :
      (Finset.univ.filter fun p : V_A × V_A ↦ p.1 = p.2 ∧ G.Adj p.1 p.2).card =
        G.selfLoopCount := by
    rw [UndirectedGraph.selfLoopCount_eq_card]
    refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨_, h12, hadj⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h12 ▸ hadj⟩
    · intro p₁ hp₁ p₂ hp₂ hfst
      rcases Finset.mem_filter.mp hp₁ with ⟨_, h1, _⟩
      rcases Finset.mem_filter.mp hp₂ with ⟨_, h2, _⟩
      exact Prod.ext hfst (h1.symm.trans (hfst.trans h2))
    · intro v hv
      exact ⟨(v, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, (Finset.mem_filter.mp hv).2⟩,
        rfl⟩
  have hoff_card :
      (Finset.univ.filter fun p : V_A × V_A ↦ p.1 ≠ p.2 ∧ G.Adj p.1 p.2).card =
        2 * (G.edgeFinset.filter fun e : Sym2 V_A ↦ ¬ e.IsDiag).card := by
    have hfib :
        ∀ e ∈ G.edgeFinset.filter fun e : Sym2 V_A ↦ ¬ e.IsDiag,
          ((Finset.univ.filter fun p : V_A × V_A ↦ p.1 ≠ p.2 ∧ G.Adj p.1 p.2).filter
            fun p ↦ s(p.1, p.2) = e).card = 2 := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨heG, hnd⟩
      induction e using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := fun h ↦ hnd (Sym2.mk_isDiag_iff.mpr h)
        have hadj : G.Adj a b := (G.hasEdge_mk a b).mp ((G.mem_edgeFinset_iff _).mp heG)
        have hset :
            ((Finset.univ.filter fun p : V_A × V_A ↦ p.1 ≠ p.2 ∧ G.Adj p.1 p.2).filter
              fun p ↦ s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Sym2.eq_iff]
          constructor
          · rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
            · left; rfl
            · right; rfl
          · rintro (rfl | rfl)
            · exact ⟨⟨hab, hadj⟩, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨⟨hab.symm, G.adj_symm hadj⟩, Or.inr ⟨rfl, rfl⟩⟩
        rw [hset, Finset.card_pair]
        intro heq
        exact hab (congr_arg Prod.fst heq)
    have hmaps : ∀ p ∈ Finset.univ.filter (fun p : V_A × V_A ↦ p.1 ≠ p.2 ∧ G.Adj p.1 p.2),
        s(p.1, p.2) ∈ G.edgeFinset.filter (fun e : Sym2 V_A ↦ ¬ e.IsDiag) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨_, hne, hadj⟩
      exact Finset.mem_filter.mpr ⟨(G.mem_edgeFinset_iff _).mpr ((G.hasEdge_mk p.1 p.2).mpr hadj),
        fun hd ↦ hne (Sym2.mk_isDiag_iff.mp hd)⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfib,
      Finset.sum_const, smul_eq_mul, mul_comm]
  have hdiag_edge_card :
      (G.edgeFinset.filter fun e : Sym2 V_A ↦ e.IsDiag).card = G.selfLoopCount := by
    rw [UndirectedGraph.selfLoopCount_eq_card]
    refine Finset.card_bij (fun e he ↦ e.diagElem (Finset.mem_filter.mp he).2) ?_ ?_ ?_
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨heG, hd⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hhas : G.HasEdge s(e.diagElem hd, e.diagElem hd) := by
        have hdiag : s(e.diagElem hd, e.diagElem hd) = e := Sym2.diag_diagElem hd
        rw [hdiag]
        exact (G.mem_edgeFinset_iff _).mp heG
      exact (G.hasEdge_mk _ _).mp hhas
    · intro e₁ he₁ e₂ he₂ hde
      have hd₁ := (Finset.mem_filter.mp he₁).2
      have hd₂ := (Finset.mem_filter.mp he₂).2
      rw [← Sym2.diag_diagElem hd₁, ← Sym2.diag_diagElem hd₂, hde]
    · intro v hv
      refine ⟨Sym2.diag v, ?_, Sym2.diagElem_mk (Sym2.diag_isDiag v)⟩
      have hadj : G.Adj v v := (Finset.mem_filter.mp hv).2
      exact Finset.mem_filter.mpr
        ⟨(G.mem_edgeFinset_iff _).mpr ((G.hasEdge_mk v v).mpr hadj), Sym2.diag_isDiag v⟩
  have hsplit_edge :
      (G.edgeFinset.filter fun e : Sym2 V_A ↦ e.IsDiag).card +
        (G.edgeFinset.filter fun e : Sym2 V_A ↦ ¬ e.IsDiag).card = G.edgeCount := by
    rw [UndirectedGraph.edgeCount_eq_card_edgeFinset]
    exact card_filter_add_not G.edgeFinset Sym2.IsDiag
  have hsplit_pair :
      (Finset.univ.filter fun p : V_A × V_A ↦ G.Adj p.1 p.2).card =
        (Finset.univ.filter fun p : V_A × V_A ↦ p.1 = p.2 ∧ G.Adj p.1 p.2).card +
          (Finset.univ.filter fun p : V_A × V_A ↦ p.1 ≠ p.2 ∧ G.Adj p.1 p.2).card := by
    have h1 :
        (Finset.univ.filter fun p : V_A × V_A ↦ p.1 = p.2 ∧ G.Adj p.1 p.2) =
          (Finset.univ.filter fun p : V_A × V_A ↦ G.Adj p.1 p.2).filter fun p ↦ p.1 = p.2 := by
      ext p; simp [and_comm]
    have h2 :
        (Finset.univ.filter fun p : V_A × V_A ↦ p.1 ≠ p.2 ∧ G.Adj p.1 p.2) =
          (Finset.univ.filter fun p : V_A × V_A ↦ G.Adj p.1 p.2).filter fun p ↦ ¬ p.1 = p.2 := by
      ext p; simp [and_comm]
    rw [h1, h2, card_filter_add_not]
  have hnat :
      (Finset.univ.filter fun p : V_A × V_A ↦ G.Adj p.1 p.2).card =
        2 * G.edgeCount - G.selfLoopCount := by
    rw [hsplit_pair, hdiag_card, hoff_card]
    omega
  have hprod :
      (∑ u : V_A, ∑ v : V_A, G.adjMatrix u v) = ∑ p : V_A × V_A, G.adjMatrix p.1 p.2 :=
    (Fintype.sum_prod_type' (fun u v ↦ G.adjMatrix u v)).symm
  rw [hprod, ← hnat]
  simp only [UndirectedGraph.adjMatrix_apply, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases h : G.Adj p.1 p.2 <;> simp [h]

/-- The denominator `2(m_A + m_B) - μ_A - μ_B` of undirected structural quality is strictly
positive whenever at least one graph has an edge. -/
theorem undirected_denom_pos [Fintype V_A] [Fintype V_B]
    (G_A : UndirectedGraph V_A) (G_B : UndirectedGraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    (hpos : G_A.edgeCount + G_B.edgeCount ≠ 0) :
    0 < 2 * (G_A.edgeCount + G_B.edgeCount) - G_A.selfLoopCount - G_B.selfLoopCount := by
  have hA := G_A.selfLoopCount_le_edgeCount
  have hB := G_B.selfLoopCount_le_edgeCount
  omega

/-- For undirected graphs (with optional self-loops) and any matching matrix `M`,
`tr(Zᵀ Z) ≤ 2(m_A + m_B) - μ_A - μ_B`. -/
theorem undirected_trace_discrepancy_le [Fintype V_A] [Fintype V_B]
    (G_A : UndirectedGraph V_A) (G_B : UndirectedGraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    {M : Matrix V_A V_B ℝ} (hM : IsMatchingMatrix M) :
    let Z := discrepancyMatrix G_A.adjMatrix G_B.adjMatrix M
    (Zᵀ * Z).trace ≤
      ((2 * (G_A.edgeCount + G_B.edgeCount) - G_A.selfLoopCount - G_B.selfLoopCount : ℕ) : ℝ) := by
  intro Z
  have h := trace_discrepancy_le_sum_entries
    (undirected_adjMatrix_zero_or_one G_A) (undirected_adjMatrix_zero_or_one G_B) hM
  rw [undirected_sum_adjMatrix_eq, undirected_sum_adjMatrix_eq, ← Nat.cast_add] at h
  have hA := G_A.selfLoopCount_le_edgeCount
  have hB := G_B.selfLoopCount_le_edgeCount
  have hnat :
      (2 * G_A.edgeCount - G_A.selfLoopCount) + (2 * G_B.edgeCount - G_B.selfLoopCount) =
        2 * (G_A.edgeCount + G_B.edgeCount) - G_A.selfLoopCount - G_B.selfLoopCount := by
    omega
  rwa [hnat] at h

/-- Undirected structural quality `q_S` lies in `[0, 1]` for every matching matrix `M`
(`\label{eq:strucural_quality}`, `main.tex:125-133`). -/
theorem undirectedStructuralQuality_mem_Icc [Fintype V_A] [Fintype V_B]
    (G_A : UndirectedGraph V_A) (G_B : UndirectedGraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    {M : Matrix V_A V_B ℝ} (hM : IsMatchingMatrix M) :
    undirectedStructuralQuality G_A G_B M ∈ Set.Icc (0 : ℝ) 1 := by
  rw [undirectedStructuralQuality_eq]
  split_ifs with h0
  · exact ⟨le_rfl, zero_le_one⟩
  · have hpos_edge : G_A.edgeCount + G_B.edgeCount ≠ 0 := by omega
    have hpos_nat := undirected_denom_pos G_A G_B hpos_edge
    have hpos :
        (0 : ℝ) <
          ((2 * (G_A.edgeCount + G_B.edgeCount) - G_A.selfLoopCount - G_B.selfLoopCount : ℕ) :
            ℝ) :=
      Nat.cast_pos.mpr hpos_nat
    set Z := discrepancyMatrix G_A.adjMatrix G_B.adjMatrix M
    have htr_nn : 0 ≤ (Zᵀ * Z).trace := by
      rw [trace_transpose_mul_eq_sum_sq]
      exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have htr_le := undirected_trace_discrepancy_le G_A G_B hM
    constructor
    · have hdiv := (div_le_one hpos).mpr htr_le
      linarith
    · have hdiv := div_nonneg htr_nn hpos.le
      linarith

/-- For undirected graphs with at least one edge, `q_S(M) = 1` iff `Λ_A M = M Λ_B`. -/
theorem undirectedStructuralQuality_eq_one_iff [Fintype V_A] [Fintype V_B]
    (G_A : UndirectedGraph V_A) (G_B : UndirectedGraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    (hpos : G_A.edgeCount + G_B.edgeCount ≠ 0) (M : Matrix V_A V_B ℝ) :
    undirectedStructuralQuality G_A G_B M = 1 ↔ G_A.adjMatrix * M = M * G_B.adjMatrix := by
  have hnot0 : ¬ (G_A.edgeCount = 0 ∧ G_B.edgeCount = 0) := by omega
  rw [undirectedStructuralQuality_eq, ite_eq_right_iff.mpr fun h ↦ absurd h hnot0]
  have hden :
      ((2 * (G_A.edgeCount + G_B.edgeCount) - G_A.selfLoopCount - G_B.selfLoopCount : ℕ) : ℝ) ≠
        0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (undirected_denom_pos G_A G_B hpos))
  set Z := discrepancyMatrix G_A.adjMatrix G_B.adjMatrix M with hZdef
  constructor
  · intro h
    have hdiv :
        (Zᵀ * Z).trace /
          ((2 * (G_A.edgeCount + G_B.edgeCount) - G_A.selfLoopCount - G_B.selfLoopCount : ℕ) :
            ℝ) = 0 := by linarith
    have htr : (Zᵀ * Z).trace = 0 := (div_eq_zero_iff.mp hdiv).resolve_right hden
    have hZ : Z = 0 := (trace_transpose_mul_eq_zero_iff Z).mp htr
    rw [hZdef, discrepancyMatrix_eq] at hZ
    exact sub_eq_zero.mp hZ
  · intro h
    have hZ : Z = 0 := by
      rw [hZdef, discrepancyMatrix_eq]
      exact sub_eq_zero.mpr h
    rw [hZ]
    simp

/-- For a bijection `e : V_A ≃ V_B` between undirected graphs with at least one edge,
`q_S(M_e) = 1` iff `e` is a graph isomorphism. -/
theorem undirectedStructuralQuality_equiv_eq_one_iff [Fintype V_A] [Fintype V_B] [DecidableEq V_B]
    (G_A : UndirectedGraph V_A) (G_B : UndirectedGraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    (hpos : G_A.edgeCount + G_B.edgeCount ≠ 0) (e : V_A ≃ V_B) :
    undirectedStructuralQuality G_A G_B (equivMatchingMatrix e) = 1 ↔
      ∀ u v : V_A, G_A.Adj u v ↔ G_B.Adj (e u) (e v) := by
  classical
  rw [undirectedStructuralQuality_eq_one_iff G_A G_B hpos]
  have hmul : ∀ i j,
      (G_A.adjMatrix * equivMatchingMatrix e) i j = G_A.adjMatrix i (e.symm j) := by
    intro i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm j)]
    · simp [equivMatchingMatrix_apply]
    · intro k _ hk
      have hne : e k ≠ j := fun h ↦ hk (e.symm_apply_eq.mpr h.symm).symm
      simp [equivMatchingMatrix_apply, hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hmul' : ∀ i j,
      (equivMatchingMatrix e * G_B.adjMatrix) i j = G_B.adjMatrix (e i) j := by
    intro i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (e i)]
    · simp [equivMatchingMatrix_apply]
    · intro l _ hl
      have hne : e i ≠ l := Ne.symm hl
      simp [equivMatchingMatrix_apply, hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  constructor
  · intro h u v
    have hij := congr_fun (congr_fun h u) (e v)
    rw [hmul, hmul', Equiv.symm_apply_apply] at hij
    simp only [UndirectedGraph.adjMatrix_apply] at hij
    by_cases hA : G_A.Adj u v <;> by_cases hB : G_B.Adj (e u) (e v) <;> simp [hA, hB] at hij ⊢
  · intro h
    ext i j
    rw [hmul, hmul']
    simp only [UndirectedGraph.adjMatrix_apply]
    have hij := h i (e.symm j)
    rw [Equiv.apply_symm_apply] at hij
    simp [hij]

/-- Exact QAP equivalence for undirected graphs (Section 2.3 and Section 4.3, `main.tex:128, 511`):
for any bijection `e : V_A ≃ V_B`,
`q_S(M_e) = 2 tr(Λ_A M_e Λ_Bᵀ M_eᵀ) / (2(m_A + m_B) - μ_A - μ_B)`. -/
theorem undirectedStructuralQuality_equiv_eq_qap [Fintype V_A] [Fintype V_B] [DecidableEq V_B]
    (G_A : UndirectedGraph V_A) (G_B : UndirectedGraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    (hpos : G_A.edgeCount + G_B.edgeCount ≠ 0) (e : V_A ≃ V_B) :
    let M := equivMatchingMatrix e
    undirectedStructuralQuality G_A G_B M =
      2 * (G_A.adjMatrix * M * G_B.adjMatrixᵀ * Mᵀ).trace /
        ((2 * (G_A.edgeCount + G_B.edgeCount) - G_A.selfLoopCount - G_B.selfLoopCount : ℕ) :
          ℝ) := by
  classical
  intro M
  have hnot0 : ¬ (G_A.edgeCount = 0 ∧ G_B.edgeCount = 0) := by omega
  rw [undirectedStructuralQuality_eq, ite_eq_right_iff.mpr fun h ↦ absurd h hnot0]
  dsimp only
  have hexp := trace_discrepancy_equiv_eq
    (undirected_adjMatrix_zero_or_one G_A) (undirected_adjMatrix_zero_or_one G_B) e
  dsimp only at hexp
  rw [undirected_sum_adjMatrix_eq, undirected_sum_adjMatrix_eq, ← Nat.cast_add] at hexp
  have hA := G_A.selfLoopCount_le_edgeCount
  have hB := G_B.selfLoopCount_le_edgeCount
  have hnat :
      (2 * G_A.edgeCount - G_A.selfLoopCount) + (2 * G_B.edgeCount - G_B.selfLoopCount) =
        2 * (G_A.edgeCount + G_B.edgeCount) - G_A.selfLoopCount - G_B.selfLoopCount := by
    omega
  rw [hnat] at hexp
  have hden :
      ((2 * (G_A.edgeCount + G_B.edgeCount) - G_A.selfLoopCount - G_B.selfLoopCount : ℕ) : ℝ) ≠
        0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (undirected_denom_pos G_A G_B hpos))
  rw [hexp]
  field_simp [hden]
  ring

end UndirectedStructuralQuality

/-! ### Path Graph `P_4` Score-Matrix Degeneracy (Section 2.3, Fig. 1, `main.tex:146`) -/

section Path4Degeneracy

/-- Indicator for the two side vertices `{0, 3}` of the 4-vertex path `P_4` (`0 - 1 - 2 - 3`,
labelled `1, 2, 3, 4` in `main.tex:146`). -/
def isPath4Side (v : Fin 4) : Bool :=
  v == 0 || v == 3

theorem isPath4Side_eq (v : Fin 4) : isPath4Side v = (v == 0 || v == 3) := by
  rfl

/-- General automorphism-invariant score matrix for self-matching `P_4` (`main.tex:146`): `a` on
side-side pairs, `c` on inner-inner pairs, `b` on side-inner
pairs. -/
def path4ScoreMatrix (a b c : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun u v ↦
    if isPath4Side u then
      if isPath4Side v then a else b
    else
      if isPath4Side v then b else c

theorem path4ScoreMatrix_apply (a b c : ℝ) (u v : Fin 4) :
    path4ScoreMatrix a b c u v =
      if isPath4Side u then
        if isPath4Side v then a else b
      else
        if isPath4Side v then b else c := by
  rfl

/-- The 4-vertex path graph `P_4` as an `UndirectedGraph (Fin 4)` via Mathlib's
`SimpleGraph.pathGraph 4`. -/
@[expose] def path4Graph : UndirectedGraph (Fin 4) :=
  UndirectedGraph.ofSimpleGraph (SimpleGraph.pathGraph 4)

instance instDecidableRelPath4Graph : DecidableRel path4Graph.Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.pathGraph 4).Adj)

theorem path4Graph_adj_iff (u v : Fin 4) :
    path4Graph.Adj u v ↔ (SimpleGraph.pathGraph 4).Adj u v :=
  UndirectedGraph.ofSimpleGraph_adj (SimpleGraph.pathGraph 4) u v

/-- The four optimal LAP permutations for `P_4` under any automorphism-invariant score matrix with
`2 * b < a + c`: identity, reversal, side-swap, and inner-swap. -/
def path4OptimalPerms : Finset (Equiv.Perm (Fin 4)) :=
  {Equiv.refl (Fin 4), Equiv.swap 0 3 * Equiv.swap 1 2, Equiv.swap 0 3, Equiv.swap 1 2}

theorem path4OptimalPerms_card : path4OptimalPerms.card = 4 := by
  decide

private theorem fin4_inner_of_ne_sides {a d x : Fin 4}
    (ha : a = 0 ∨ a = 3) (hd : d = 0 ∨ d = 3) (had : a ≠ d) (hxa : x ≠ a) (hxd : x ≠ d) :
    x = 1 ∨ x = 2 := by
  revert a d x
  decide

private theorem path4_lapScoreBijection_le (a b c : ℝ) (habc : 2 * b < a + c)
    (σ : Equiv.Perm (Fin 4)) :
    lapScoreBijection (path4ScoreMatrix a b c) σ ≤ 2 * (a + c) ∧
      (lapScoreBijection (path4ScoreMatrix a b c) σ = 2 * (a + c) ↔
        σ ∈ path4OptimalPerms) := by
  have hscore :
      lapScoreBijection (path4ScoreMatrix a b c) σ =
        path4ScoreMatrix a b c 0 (σ 0) + path4ScoreMatrix a b c 1 (σ 1) +
          path4ScoreMatrix a b c 2 (σ 2) + path4ScoreMatrix a b c 3 (σ 3) := by
    rw [lapScoreBijection_eq, Fin.sum_univ_four]
  have hmem : ∀ τ : Equiv.Perm (Fin 4),
      τ ∈ path4OptimalPerms ↔
        (τ 0 = 0 ∨ τ 0 = 3) ∧ (τ 3 = 0 ∨ τ 3 = 3) := by
    intro τ
    constructor
    · intro h
      simp only [path4OptimalPerms, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl <;> decide
    · rintro ⟨h0, h3⟩
      have h03 : τ 0 ≠ τ 3 := fun heq ↦ absurd (τ.injective heq) (by decide)
      have h1_ne0 : τ 1 ≠ τ 0 := fun heq ↦ absurd (τ.injective heq) (by decide)
      have h1_ne3 : τ 1 ≠ τ 3 := fun heq ↦ absurd (τ.injective heq) (by decide)
      have h2_ne0 : τ 2 ≠ τ 0 := fun heq ↦ absurd (τ.injective heq) (by decide)
      have h2_ne3 : τ 2 ≠ τ 3 := fun heq ↦ absurd (τ.injective heq) (by decide)
      have h12 : τ 1 ≠ τ 2 := fun heq ↦ absurd (τ.injective heq) (by decide)
      have h1 : τ 1 = 1 ∨ τ 1 = 2 := fin4_inner_of_ne_sides h0 h3 h03 h1_ne0 h1_ne3
      have h2 : τ 2 = 1 ∨ τ 2 = 2 := fin4_inner_of_ne_sides h0 h3 h03 h2_ne0 h2_ne3
      simp only [path4OptimalPerms, Finset.mem_insert, Finset.mem_singleton]
      rcases h0 with h0 | h0 <;> rcases h3 with h3 | h3 <;>
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      all_goals try exact absurd (h0.trans h3.symm) h03
      all_goals try exact absurd (h1.trans h2.symm) h12
      · left; ext x; fin_cases x <;> simp [h0, h1, h2, h3]
      · right; right; right
        ext x; fin_cases x <;> simp [h0, h1, h2, h3, Equiv.swap_apply_def]
      · right; right; left
        ext x; fin_cases x <;> simp [h0, h1, h2, h3, Equiv.swap_apply_def]
      · right; left
        ext x; fin_cases x <;>
          simp [h0, h1, h2, h3, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  have hsum_side :
      (if isPath4Side (σ 0) then (1 : ℕ) else 0) + (if isPath4Side (σ 1) then 1 else 0) +
        (if isPath4Side (σ 2) then 1 else 0) + (if isPath4Side (σ 3) then 1 else 0) = 2 := by
    have hcomp :
        ∑ x : Fin 4, (if isPath4Side (σ x) then (1 : ℕ) else 0) =
          ∑ x : Fin 4, (if isPath4Side x then (1 : ℕ) else 0) :=
      Equiv.sum_comp σ (fun x ↦ if isPath4Side x then (1 : ℕ) else 0)
    rw [Fin.sum_univ_four] at hcomp
    have hrhs : ∑ x : Fin 4, (if isPath4Side x then (1 : ℕ) else 0) = 2 := by decide
    linarith
  have hside_iff : ∀ x : Fin 4, isPath4Side x = true ↔ x = 0 ∨ x = 3 := by
    intro x; fin_cases x <;> decide
  rw [hscore]
  simp only [path4ScoreMatrix_apply]
  have hs0 : isPath4Side (0 : Fin 4) = true := rfl
  have hs1 : isPath4Side (1 : Fin 4) = false := rfl
  have hs2 : isPath4Side (2 : Fin 4) = false := rfl
  have hs3 : isPath4Side (3 : Fin 4) = true := rfl
  rw [hs0, hs1, hs2, hs3]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hmem σ]
  cases h0 : isPath4Side (σ 0) <;> cases h1 : isPath4Side (σ 1) <;>
    cases h2 : isPath4Side (σ 2) <;> cases h3 : isPath4Side (σ 3) <;>
    simp only [h0, h1, h2, h3, Bool.false_eq_true, ↓reduceIte] at hsum_side ⊢
  all_goals try omega
  · have h0' : ¬ (σ 0 = 0 ∨ σ 0 = 3) := by rw [← hside_iff]; simp [h0]
    exact ⟨by linarith, ⟨fun h ↦ by linarith, fun ⟨hc, _⟩ ↦ absurd hc h0'⟩⟩
  · have h0' : ¬ (σ 0 = 0 ∨ σ 0 = 3) := by rw [← hside_iff]; simp [h0]
    exact ⟨by linarith, ⟨fun h ↦ by linarith, fun ⟨hc, _⟩ ↦ absurd hc h0'⟩⟩
  · have h0' : ¬ (σ 0 = 0 ∨ σ 0 = 3) := by rw [← hside_iff]; simp [h0]
    exact ⟨by linarith, ⟨fun h ↦ by linarith, fun ⟨hc, _⟩ ↦ absurd hc h0'⟩⟩
  · have h0' := (hside_iff (σ 0)).mp h0
    have h3' := (hside_iff (σ 3)).mp h3
    exact ⟨by linarith, ⟨fun _ ↦ ⟨h0', h3'⟩, fun _ ↦ by ring⟩⟩
  · have h3' : ¬ (σ 3 = 0 ∨ σ 3 = 3) := by rw [← hside_iff]; simp [h3]
    exact ⟨by linarith, ⟨fun h ↦ by linarith, fun ⟨_, hc⟩ ↦ absurd hc h3'⟩⟩
  · have h3' : ¬ (σ 3 = 0 ∨ σ 3 = 3) := by rw [← hside_iff]; simp [h3]
    exact ⟨by linarith, ⟨fun h ↦ by linarith, fun ⟨_, hc⟩ ↦ absurd hc h3'⟩⟩

private theorem path4_edgeCount : path4Graph.edgeCount = 3 := by
  rw [UndirectedGraph.edgeCount_eq_card_edgeFinset]
  have hset : path4Graph.edgeFinset = {s(0, 1), s(1, 2), s(2, 3)} := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      rw [UndirectedGraph.mem_edgeFinset_iff, UndirectedGraph.hasEdge_mk]
      fin_cases u <;> fin_cases v <;>
        simp [path4Graph, UndirectedGraph.ofSimpleGraph_adj, SimpleGraph.pathGraph_adj]
  rw [hset]
  decide

private theorem path4_selfLoopCount : path4Graph.selfLoopCount = 0 :=
  UndirectedGraph.selfLoopCount_ofSimpleGraph (SimpleGraph.pathGraph 4)

/-- Path graph `P_4` LAP degeneracy theorem (Section 2.3,
`main.tex:146`): for any automorphism-invariant score matrix with `2 * b < a + c`,
there are exactly 4 optimal LAP matchings (each of score `2 * (a + c)`), of which exactly 2
(`id` and reversal `swap 0 3 * swap 1 2`) have structural quality `q_S = 1`, while the remaining 2
(`swap 0 3` and `swap 1 2`) have `q_S = 1 / 3`. -/
theorem path4_lap_degeneracy (a b c : ℝ) (habc : 2 * b < a + c) :
    (∀ σ : Equiv.Perm (Fin 4),
      IsOptimalLAP (path4ScoreMatrix a b c) σ ↔ σ ∈ path4OptimalPerms) ∧
    (∀ σ ∈ path4OptimalPerms, lapScoreBijection (path4ScoreMatrix a b c) σ = 2 * (a + c)) ∧
    undirectedStructuralQuality path4Graph path4Graph
      (equivMatchingMatrix (Equiv.refl (Fin 4))) = 1 ∧
    undirectedStructuralQuality path4Graph path4Graph
      (equivMatchingMatrix (Equiv.swap (0 : Fin 4) 3 * Equiv.swap 1 2)) = 1 ∧
    undirectedStructuralQuality path4Graph path4Graph
      (equivMatchingMatrix (Equiv.swap (0 : Fin 4) 3)) = 1 / 3 ∧
    undirectedStructuralQuality path4Graph path4Graph
      (equivMatchingMatrix (Equiv.swap (1 : Fin 4) 2)) = 1 / 3 := by
  have hmax : ∀ σ : Equiv.Perm (Fin 4),
      lapScoreBijection (path4ScoreMatrix a b c) σ ≤ 2 * (a + c) :=
    fun σ ↦ (path4_lapScoreBijection_le a b c habc σ).1
  have hchar : ∀ σ : Equiv.Perm (Fin 4),
      lapScoreBijection (path4ScoreMatrix a b c) σ = 2 * (a + c) ↔ σ ∈ path4OptimalPerms :=
    fun σ ↦ (path4_lapScoreBijection_le a b c habc σ).2
  have hopt_iff : ∀ σ : Equiv.Perm (Fin 4),
      IsOptimalLAP (path4ScoreMatrix a b c) σ ↔ σ ∈ path4OptimalPerms := by
    intro σ
    rw [isOptimalLAP_iff, ← hchar σ]
    constructor
    · intro hopt
      have hle := hmax σ
      have hge := hopt (Equiv.refl (Fin 4))
      have hrefl : lapScoreBijection (path4ScoreMatrix a b c) (Equiv.refl (Fin 4)) =
          2 * (a + c) := (hchar (Equiv.refl (Fin 4))).mpr (by decide)
      linarith
    · intro heq σ'
      rw [heq]
      exact hmax σ'
  have hq_id :
      undirectedStructuralQuality path4Graph path4Graph
        (equivMatchingMatrix (Equiv.refl (Fin 4))) = 1 := by
    rw [undirectedStructuralQuality_equiv_eq_one_iff path4Graph path4Graph (by
      rw [path4_edgeCount]; norm_num)]
    intro u v; rfl
  have hq_rev :
      undirectedStructuralQuality path4Graph path4Graph
        (equivMatchingMatrix (Equiv.swap (0 : Fin 4) 3 * Equiv.swap 1 2)) = 1 := by
    rw [undirectedStructuralQuality_equiv_eq_one_iff path4Graph path4Graph (by
      rw [path4_edgeCount]; norm_num)]
    intro u v
    fin_cases u <;> fin_cases v <;> decide
  have hq_swap03 :
      undirectedStructuralQuality path4Graph path4Graph
        (equivMatchingMatrix (Equiv.swap (0 : Fin 4) 3)) = 1 / 3 := by
    rw [undirectedStructuralQuality_eq, path4_edgeCount, path4_selfLoopCount]
    simp only [OfNat.ofNat_ne_zero, and_self, ↓reduceIte, trace_transpose_mul_eq_sum_sq,
      discrepancyMatrix_eq, Matrix.sub_apply, Matrix.mul_apply, UndirectedGraph.adjMatrix_apply,
      equivMatchingMatrix_apply, Fin.sum_univ_four, path4Graph_adj_iff,
      SimpleGraph.pathGraph_adj, Equiv.swap_apply_def]
    norm_num
  have hq_swap12 :
      undirectedStructuralQuality path4Graph path4Graph
        (equivMatchingMatrix (Equiv.swap (1 : Fin 4) 2)) = 1 / 3 := by
    rw [undirectedStructuralQuality_eq, path4_edgeCount, path4_selfLoopCount]
    simp only [OfNat.ofNat_ne_zero, and_self, ↓reduceIte, trace_transpose_mul_eq_sum_sq,
      discrepancyMatrix_eq, Matrix.sub_apply, Matrix.mul_apply, UndirectedGraph.adjMatrix_apply,
      equivMatchingMatrix_apply, Fin.sum_univ_four, path4Graph_adj_iff,
      SimpleGraph.pathGraph_adj, Equiv.swap_apply_def]
    norm_num
  exact ⟨hopt_iff, fun σ hσ ↦ (hchar σ).mpr hσ, hq_id, hq_rev, hq_swap03, hq_swap12⟩

/-- Concrete 2-vertex undirected graph with one non-loop edge `{0, 1}` and one self-loop `{0, 0}`,
used to witness non-vacuity of self-loop structural quality bounds. -/
@[expose] def twoVertexLoopGraph : UndirectedGraph (Fin 2) where
  Adj u v := (u = 0 ∧ v = 0) ∨ u ≠ v
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨rfl, rfl⟩ | hne
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr hne.symm⟩

instance instDecidableRelTwoVertexLoopGraph : DecidableRel twoVertexLoopGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u = 0 ∧ v = 0) ∨ u ≠ v))

/-- Non-degenerate unconditional joint-hypothesis witness on `P_4` and on `twoVertexLoopGraph`
(having both a non-loop edge and a self-loop), certifying non-vacuity of the structural quality
bounds and degeneracy theorem. -/
theorem structuralQuality_nonvacuity_witness :
    IsMatchingMatrix (equivMatchingMatrix (Equiv.refl (Fin 2))) ∧
    twoVertexLoopGraph.edgeCount = 2 ∧ twoVertexLoopGraph.selfLoopCount = 1 ∧
    undirectedStructuralQuality twoVertexLoopGraph twoVertexLoopGraph
      (equivMatchingMatrix (Equiv.refl (Fin 2))) = 1 ∧
    (2 * (0 : ℝ) < 2 + 3) := by
  have hedges : twoVertexLoopGraph.edgeCount = 2 := by
    rw [UndirectedGraph.edgeCount_eq_card_edgeFinset]
    have hset : twoVertexLoopGraph.edgeFinset = {s(0, 0), s(0, 1)} := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        rw [UndirectedGraph.mem_edgeFinset_iff, UndirectedGraph.hasEdge_mk]
        fin_cases u <;> fin_cases v <;> simp [twoVertexLoopGraph]
    rw [hset]
    decide
  have hloops : twoVertexLoopGraph.selfLoopCount = 1 := by
    rw [UndirectedGraph.selfLoopCount_eq_card]
    have hset : (Finset.univ.filter fun v : Fin 2 ↦ twoVertexLoopGraph.Adj v v) = {0} := by
      ext v
      fin_cases v <;> simp [twoVertexLoopGraph]
    rw [hset]
    decide
  refine ⟨isMatchingMatrix_equiv (Equiv.refl (Fin 2)), hedges, hloops, ?_, by norm_num⟩
  rw [undirectedStructuralQuality_equiv_eq_one_iff twoVertexLoopGraph twoVertexLoopGraph (by
    rw [hedges]; norm_num)]
  intro u v; rfl

end Path4Degeneracy

end Papers.arxiv_2409_20212

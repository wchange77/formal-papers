module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivien Bammert, Annalisa Cimatti, Orestis
   Alpos, Giuliano Losa, Christian Cachin, "Monotone Erasure Codes", arXiv:2605.22426 (v1),
   https://arxiv.org/abs/2605.22426v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.LinearProgramming.StrongDuality
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2605_22426.LinearCodes

import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith

/-!
# Optimal Linear Monotone Erasure Codes from Threshold MDS Codes

This module formalizes Section 6.1 of Vivien Bammert, Annalisa Cimatti, Orestis Alpos,
Giuliano Losa, and Christian Cachin, *"Monotone Erasure Codes"*, `arXiv:2605.22426v1`, under
standard Lean axioms. Section 6.2 bounds (Theorem 7 and Corollary 8) are formalized in
`Papers.arxiv_2605_22426.OverheadBounds`.

## Main declarations

* `Papers.arxiv_2605_22426.lppMatrix`, `Papers.arxiv_2605_22426.IsLppFeasible`,
  `Papers.arxiv_2605_22426.IsLppOptimal`, `Papers.arxiv_2605_22426.isLppOptimal_real_iff_rat`,
  `Papers.arxiv_2605_22426.exists_rational_isLppOptimal`: incidence linear program `(LPP)`,
  rational solvability, and simultaneous optimality over `ℚ` and `ℝ`.
* `Papers.arxiv_2605_22426.lppDim`, `Papers.arxiv_2605_22426.lppFragCount`,
  `Papers.arxiv_2605_22426.lppTotalFrags`, `Papers.arxiv_2605_22426.blockColAssign`,
  `Papers.arxiv_2605_22426.mdsMatrixBlockCode`, `Papers.arxiv_2605_22426.mdsBlockCode`,
  `Papers.arxiv_2605_22426.galoisMdsBlockCode`, `Papers.arxiv_2605_22426.lppOptimalCode`,
  `Papers.arxiv_2605_22426.exists_optimal_linearMonotoneErasureCode`: denominator-lcm parameter
  extraction, contiguous block column assignments, MDS-backed linear monotone erasure codes over
  prime-power Galois fields, and global storage-overhead optimality.
* `Papers.arxiv_2605_22426.example2Sol`, `Papers.arxiv_2605_22426.isLppOptimal_example2Sol`,
  `Papers.arxiv_2605_22426.exists_example2_optimal_code`: worked five-node `(LPP)` solution
  `(2/5, 2/5, 1/5, 1/5, 1/5)` yielding an optimal `[7, 5]`-code of overhead `2 / 5`.

## Source correspondence

* Section 6.1.1: `lppMatrix`,
  `IsLppFeasible`, `IsLppOptimal`, `isLppFeasible_one`, `isLppOptimal_real_iff_rat`,
  `exists_rational_isLppOptimal`, `lppDim`, `lppFragCount`, `lppTotalFrags`,
  `scaled_lppFragCount_feasible_and_overhead`.
* Section 6.1.1, Example 2: `example2Sol`, `isLppOptimal_example2Sol`, `lppDim_example2Sol`,
  `lppTotalFrags_example2Sol`, `exists_example2_optimal_code`.
* Section 6.1.2 (`\label{Building the code}`, Algorithm 1 `\label{alg:encode-bb}`):
  `finBlockColAssign`, `finBlockColAssign_eq_iff`, `blockColAssign`, `mdsMatrixBlockCode`,
  `mdsBlockCode`, `galoisMdsBlockCode`, `lppOptimalCode`,
  `exists_optimal_linearMonotoneErasureCode`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_22426

open scoped Matrix

/-! ### Section 6.1.1: Incidence linear program `(LPP)` and rational optimality -/

/-- Binary `𝒜 × P` incidence matrix `Γ` of a set family `𝒜` on `P`, with `Γ A p = 1` if `p ∈ A`
and `0` otherwise. -/
@[expose] noncomputable def lppMatrix {P : Type*} (𝒜 : Set (Set P)) (K : Type*) [Zero K] [One K] :
    Matrix 𝒜 P K :=
  fun A p ↦ if p ∈ (A : Set P) then 1 else 0

@[simp] theorem lppMatrix_apply {P : Type*} (𝒜 : Set (Set P)) (K : Type*) [Zero K] [One K]
    (A : 𝒜) (p : P) :
    lppMatrix 𝒜 K A p = if p ∈ (A : Set P) then 1 else 0 := rfl

/-- Matrix-vector product `(Γ *ᵥ y) A` equals the subset sum `∑ p : P, if p ∈ A then y p else 0`. -/
theorem lppMatrix_mulVec_apply {P K : Type*} [Fintype P] [NonAssocSemiring K] (𝒜 : Set (Set P))
    (y : P → K) (A : 𝒜) :
    (lppMatrix 𝒜 K *ᵥ y) A = ∑ p : P, if p ∈ (A : Set P) then y p else 0 := by
  simp [Matrix.mulVec, dotProduct]

/-- Transpose matrix-vector product `(Γᵀ *ᵥ z) p` sums `z A` across sets `A ∈ 𝒜` containing `p`. -/
theorem lppMatrix_transpose_mulVec_apply {P K : Type*} (𝒜 : Set (Set P)) [Fintype 𝒜]
    [NonAssocSemiring K] (z : 𝒜 → K) (p : P) :
    ((lppMatrix 𝒜 K)ᵀ *ᵥ z) p = ∑ A : 𝒜, if p ∈ (A : Set P) then z A else 0 := by
  simp [Matrix.mulVec, dotProduct]

/-- Feasibility of `y : P → K` for the access-structure incidence linear program:
`Γ *ᵥ y ≥ 1` and `y ≥ 0`. -/
@[expose] def IsLppFeasible {P K : Type*} [Fintype P] [CommSemiring K] [PartialOrder K]
    (𝒜 : Set (Set P)) (y : P → K) : Prop :=
  LinearProgramming.IsIneqPrimalFeasible (lppMatrix 𝒜 K) (fun _ ↦ 1) y

theorem isLppFeasible_def {P K : Type*} [Fintype P] [CommSemiring K] [PartialOrder K]
    (𝒜 : Set (Set P)) (y : P → K) :
    IsLppFeasible 𝒜 y = LinearProgramming.IsIneqPrimalFeasible (lppMatrix 𝒜 K) (fun _ ↦ 1) y := rfl

@[simp] theorem isLppFeasible_iff {P K : Type*} [Fintype P] [CommSemiring K] [PartialOrder K]
    {𝒜 : Set (Set P)} {y : P → K} :
    IsLppFeasible 𝒜 y ↔
      (∀ A ∈ 𝒜, 1 ≤ ∑ p : P, if p ∈ A then y p else 0) ∧ ∀ p : P, 0 ≤ y p := by
  rw [IsLppFeasible, LinearProgramming.isIneqPrimalFeasible_iff]
  refine and_congr ?_ Iff.rfl
  simp only [Subtype.forall, lppMatrix_mulVec_apply]

/-- Every feasible incidence-LP vector sums to at least `1` on every access set `A ∈ 𝒜`. -/
theorem IsLppFeasible.one_le_sum {P K : Type*} [Fintype P] [CommSemiring K] [PartialOrder K]
    {𝒜 : Set (Set P)} {y : P → K} (hy : IsLppFeasible 𝒜 y) {A : Set P} (hA : A ∈ 𝒜) :
    1 ≤ ∑ p : P, if p ∈ A then y p else 0 :=
  (isLppFeasible_iff.mp hy).1 A hA

/-- Every coordinate of a feasible incidence-LP vector is nonnegative. -/
theorem IsLppFeasible.nonneg {P K : Type*} [Fintype P] [CommSemiring K] [PartialOrder K]
    {𝒜 : Set (Set P)} {y : P → K} (hy : IsLppFeasible 𝒜 y) (p : P) : 0 ≤ y p :=
  (isLppFeasible_iff.mp hy).2 p

/-- Optimality of `y : P → K` for the access-structure incidence linear program:
`y` is feasible and minimizes `∑ p, y p`. -/
@[expose] def IsLppOptimal {P K : Type*} [Fintype P] [CommSemiring K] [PartialOrder K]
    (𝒜 : Set (Set P)) (y : P → K) : Prop :=
  LinearProgramming.IsIneqPrimalOptimal (lppMatrix 𝒜 K) (fun _ ↦ 1) (fun _ ↦ 1) y

theorem isLppOptimal_def {P K : Type*} [Fintype P] [CommSemiring K] [PartialOrder K]
    (𝒜 : Set (Set P)) (y : P → K) :
    IsLppOptimal 𝒜 y =
      LinearProgramming.IsIneqPrimalOptimal (lppMatrix 𝒜 K) (fun _ ↦ 1) (fun _ ↦ 1) y := rfl

@[simp] theorem isLppOptimal_iff {P K : Type*} [Fintype P] [CommSemiring K] [PartialOrder K]
    {𝒜 : Set (Set P)} {y : P → K} :
    IsLppOptimal 𝒜 y ↔
      IsLppFeasible 𝒜 y ∧ ∀ y' : P → K, IsLppFeasible 𝒜 y' → ∑ p : P, y p ≤ ∑ p : P, y' p := by
  rw [IsLppOptimal, LinearProgramming.isIneqPrimalOptimal_iff, ← isLppFeasible_def]
  refine and_congr Iff.rfl (forall_congr' fun y' ↦ ?_)
  rw [isLppFeasible_iff]
  simp only [LinearProgramming.isIneqPrimalFeasible_iff, Subtype.forall, lppMatrix_mulVec_apply,
    dotProduct, one_mul]

/-- Underlying feasibility of an optimal incidence-LP vector. -/
theorem IsLppOptimal.isLppFeasible {P K : Type*} [Fintype P] [CommSemiring K] [PartialOrder K]
    {𝒜 : Set (Set P)} {y : P → K} (hy : IsLppOptimal 𝒜 y) : IsLppFeasible 𝒜 y :=
  (isLppOptimal_iff.mp hy).1

/-- An optimal incidence-LP vector minimizes `∑ p, y p` across all feasible vectors. -/
theorem IsLppOptimal.sum_le {P K : Type*} [Fintype P] [CommSemiring K] [PartialOrder K]
    {𝒜 : Set (Set P)} {y y' : P → K} (hy : IsLppOptimal 𝒜 y) (hy' : IsLppFeasible 𝒜 y') :
    ∑ p : P, y p ≤ ∑ p : P, y' p :=
  (isLppOptimal_iff.mp hy).2 y' hy'

/-- Whenever `∅ ∉ 𝒜`, the all-ones vector `fun _ ↦ 1` satisfies `IsLppFeasible 𝒜`. -/
theorem isLppFeasible_one {P K : Type*} [Fintype P] [CommSemiring K] [PartialOrder K]
    [IsOrderedRing K] {𝒜 : Set (Set P)} (h𝒜 : ∅ ∉ 𝒜) :
    IsLppFeasible 𝒜 (fun _ : P ↦ (1 : K)) := by
  rw [isLppFeasible_iff]
  refine ⟨fun A hA ↦ ?_, fun _ ↦ zero_le_one⟩
  have hne : A.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h0 ↦ h𝒜 (h0 ▸ hA)
  obtain ⟨p₀, hp₀⟩ := hne
  calc (1 : K) = if p₀ ∈ A then (1 : K) else 0 := by simp [hp₀]
    _ ≤ ∑ p : P, if p ∈ A then (1 : K) else 0 :=
        Finset.single_le_sum (f := fun p : P ↦ if p ∈ A then (1 : K) else 0)
          (fun p _ ↦ by split_ifs <;> simp [zero_le_one]) (Finset.mem_univ p₀)

/-- Rational incidence-LP feasibility is invariant under casting coordinates from `ℚ` to `ℝ`. -/
theorem isLppFeasible_real_iff_rat {P : Type*} [Fintype P] {𝒜 : Set (Set P)} {y : P → ℚ} :
    IsLppFeasible 𝒜 (fun p ↦ (y p : ℝ)) ↔ IsLppFeasible 𝒜 y := by
  rw [isLppFeasible_iff, isLppFeasible_iff]
  refine and_congr (forall₂_congr fun A _ ↦ ?_) (forall_congr' fun p ↦ by exact_mod_cast Iff.rfl)
  have hcast : (∑ p : P, if p ∈ A then (y p : ℝ) else 0) =
      ((∑ p : P, if p ∈ A then y p else 0 : ℚ) : ℝ) := by
    push_cast; refine Finset.sum_congr rfl fun p _ ↦ ?_; split_ifs <;> simp
  rw [hcast]; exact_mod_cast Iff.rfl

/-- Simultaneous `ℚ`/`ℝ` optimality equivalence: a rational vector `y : P → ℚ` satisfies
`IsLppOptimal 𝒜` over `ℝ` if and only if it satisfies `IsLppOptimal 𝒜` over `ℚ`. -/
theorem isLppOptimal_real_iff_rat {P : Type*} [Fintype P] {𝒜 : Set (Set P)} {y : P → ℚ} :
    IsLppOptimal 𝒜 (fun p ↦ (y p : ℝ)) ↔ IsLppOptimal 𝒜 y := by
  classical
  let _ : Fintype 𝒜 := Fintype.ofFinite 𝒜
  refine ⟨fun hyR ↦ ?_, fun hyQ ↦ ?_⟩
  · rw [isLppOptimal_iff]
    refine ⟨isLppFeasible_real_iff_rat.mp hyR.isLppFeasible, fun y' hy' ↦ ?_⟩
    have hle := hyR.sum_le (isLppFeasible_real_iff_rat.mpr hy')
    exact_mod_cast hle
  · rw [IsLppOptimal] at hyQ ⊢
    obtain ⟨z, hz, hEq⟩ := LinearProgramming.exists_isIneqDualFeasible_of_isIneqPrimalOptimal hyQ
    rw [LinearProgramming.isIneqPrimalOptimal_iff_exists_isIneqDualFeasible_eq]
    refine ⟨isLppFeasible_real_iff_rat.mpr hyQ.isIneqPrimalFeasible, fun A ↦ (z A : ℝ), ?_, ?_⟩
    · rw [LinearProgramming.isIneqDualFeasible_iff] at hz ⊢
      refine ⟨fun p ↦ ?_, fun A ↦ by exact_mod_cast hz.2 A⟩
      have hp := hz.1 p
      rw [lppMatrix_transpose_mulVec_apply] at hp ⊢
      have hcast : (∑ A : 𝒜, if p ∈ (A : Set P) then (z A : ℝ) else 0) =
          ((∑ A : 𝒜, if p ∈ (A : Set P) then z A else 0 : ℚ) : ℝ) := by
        push_cast; refine Finset.sum_congr rfl fun A _ ↦ ?_; split_ifs <;> simp
      rw [hcast]; exact_mod_cast hp
    · simp only [dotProduct, one_mul] at hEq ⊢
      exact_mod_cast hEq.symm

/-- Rational solvability of the incidence linear program: whenever `∅ ∉ 𝒜`, there exists a rational
vector `y : P → ℚ` that satisfies `IsLppOptimal 𝒜` simultaneously over `ℚ` and `ℝ`. -/
theorem exists_rational_isLppOptimal {P : Type*} [Fintype P] {𝒜 : Set (Set P)} (h𝒜 : ∅ ∉ 𝒜) :
    ∃ y : P → ℚ, IsLppOptimal 𝒜 y ∧ IsLppOptimal 𝒜 (fun p ↦ (y p : ℝ)) := by
  classical
  let _ : Fintype 𝒜 := Fintype.ofFinite 𝒜
  have hP : ∃ y : P → ℚ, LinearProgramming.IsIneqPrimalFeasible (lppMatrix 𝒜 ℚ) (fun _ ↦ 1) y :=
    ⟨fun _ ↦ 1, isLppFeasible_one h𝒜⟩
  have hD : ∃ z : 𝒜 → ℚ, LinearProgramming.IsIneqDualFeasible (lppMatrix 𝒜 ℚ) (fun _ ↦ 1) z :=
    ⟨0, by simp [LinearProgramming.isIneqDualFeasible_iff]⟩
  obtain ⟨y, _, hy, -, -⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible hP hD
  exact ⟨y, hy, isLppOptimal_real_iff_rat.mpr hy⟩

/-- File dimension `k = lcm_{p ∈ P} den(y p)` extracted from the reduced rational denominators of
`y`. -/
@[expose] noncomputable def lppDim {P : Type*} [Fintype P] (y : P → ℚ) : ℕ :=
  Finset.univ.lcm fun p ↦ (y p).den

/-- `lppDim y` is strictly positive for every `y : P → ℚ`. -/
theorem lppDim_pos {P : Type*} [Fintype P] (y : P → ℚ) : 0 < lppDim y := by
  refine Nat.pos_of_ne_zero fun h0 ↦ ?_
  rw [lppDim, Finset.lcm_eq_zero_iff] at h0
  obtain ⟨p, _, hp0⟩ := h0
  exact (y p).den_nz hp0

/-- Every reduced denominator `(y p).den` divides `lppDim y`. -/
theorem den_dvd_lppDim {P : Type*} [Fintype P] (y : P → ℚ) (p : P) :
    (y p).den ∣ lppDim y :=
  Finset.dvd_lcm (Finset.mem_univ p)

/-- Scaling `y p` by `lppDim y` produces an integer-valued rational (`den = 1`). -/
theorem mul_lppDim_den_eq_one {P : Type*} [Fintype P] (y : P → ℚ) (p : P) :
    (y p * (lppDim y : ℚ)).den = 1 := by
  obtain ⟨r, hr⟩ := den_dvd_lppDim y p
  have hden0 : ((y p).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (y p).den_nz
  have hmul : y p * (lppDim y : ℚ) = (((y p).num * (r : ℤ) : ℤ) : ℚ) :=
    calc y p * (lppDim y : ℚ)
        = ((y p).num / ((y p).den : ℚ)) * (((y p).den : ℚ) * (r : ℚ)) := by
            rw [Rat.num_div_den (y p), hr, Nat.cast_mul]
      _ = (((y p).num * (r : ℤ) : ℤ) : ℚ) := by
            rw [← mul_assoc, div_mul_cancel₀ _ hden0]; push_cast; rfl
  rw [hmul, Rat.den_intCast]

/-- Per-node base-fragment count `m_p = y_p · k` extracted from `y`. -/
@[expose] noncomputable def lppFragCount {P : Type*} [Fintype P] (y : P → ℚ) (p : P) : ℕ :=
  ((y p * (lppDim y : ℚ)).num).toNat

/-- For nonnegative `y p`, `(lppFragCount y p : ℚ) = y p * lppDim y`. -/
theorem cast_lppFragCount_rat {P : Type*} [Fintype P] {y : P → ℚ} {p : P} (hy : 0 ≤ y p) :
    (lppFragCount y p : ℚ) = y p * (lppDim y : ℚ) := by
  have hprod : 0 ≤ y p * (lppDim y : ℚ) := mul_nonneg hy (Nat.cast_nonneg _)
  have hnum : 0 ≤ (y p * (lppDim y : ℚ)).num := Rat.num_nonneg.mpr hprod
  have h1 := Rat.num_div_den (y p * (lppDim y : ℚ))
  rw [mul_lppDim_den_eq_one, Nat.cast_one, div_one] at h1
  calc (lppFragCount y p : ℚ)
      = (((y p * (lppDim y : ℚ)).num.toNat : ℤ) : ℚ) := (Int.cast_natCast _).symm
    _ = ((y p * (lppDim y : ℚ)).num : ℚ) := by rw [Int.toNat_of_nonneg hnum]
    _ = y p * (lppDim y : ℚ) := h1

/-- Real cast identity `(lppFragCount y p : ℝ) = (y p : ℝ) * lppDim y` for `0 ≤ y p`. -/
theorem cast_lppFragCount_real {P : Type*} [Fintype P] {y : P → ℚ} {p : P} (hy : 0 ≤ y p) :
    (lppFragCount y p : ℝ) = (y p : ℝ) * (lppDim y : ℝ) := by
  exact_mod_cast cast_lppFragCount_rat hy

/-- Total base-fragment count `m = ∑ p, m_p` extracted from `y`. -/
@[expose] noncomputable def lppTotalFrags {P : Type*} [Fintype P] (y : P → ℚ) : ℕ :=
  ∑ p : P, lppFragCount y p

/-- For `y ≥ 0`, `(lppTotalFrags y : ℚ) = (∑ p, y p) * lppDim y`. -/
theorem cast_lppTotalFrags_rat {P : Type*} [Fintype P] {y : P → ℚ} (hy : ∀ p, 0 ≤ y p) :
    (lppTotalFrags y : ℚ) = (∑ p : P, y p) * (lppDim y : ℚ) := by
  rw [lppTotalFrags, Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ ↦ cast_lppFragCount_rat (hy p)

/-- For `y ≥ 0`, `(lppTotalFrags y : ℝ) = (∑ p, (y p : ℝ)) * lppDim y`. -/
theorem cast_lppTotalFrags_real {P : Type*} [Fintype P] {y : P → ℚ} (hy : ∀ p, 0 ≤ y p) :
    (lppTotalFrags y : ℝ) = (∑ p : P, (y p : ℝ)) * (lppDim y : ℝ) := by
  have h := congrArg ((↑) : ℚ → ℝ) (cast_lppTotalFrags_rat hy)
  simpa using h

/-- Integer completeness constraint: if `y` satisfies `IsLppFeasible 𝒜 y`, every access set
`A ∈ 𝒜` holds at least `lppDim y` fragments. -/
theorem lppDim_le_sum_lppFragCount {P : Type*} [Fintype P] {𝒜 : Set (Set P)} {y : P → ℚ}
    (hy : IsLppFeasible 𝒜 y) {A : Set P} (hA : A ∈ 𝒜) :
    lppDim y ≤ ∑ p : P, if p ∈ A then lppFragCount y p else 0 := by
  have hsum : ((∑ p : P, if p ∈ A then lppFragCount y p else 0 : ℕ) : ℚ) =
      (∑ p : P, if p ∈ A then y p else 0) * (lppDim y : ℚ) := by
    rw [Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : p ∈ A <;> simp [hp, cast_lppFragCount_rat (hy.nonneg p)]
  have hle : (lppDim y : ℚ) ≤ (∑ p : P, if p ∈ A then y p else 0) * (lppDim y : ℚ) := by
    simpa using mul_le_mul_of_nonneg_right (hy.one_le_sum hA) (Nat.cast_nonneg (lppDim y))
  exact_mod_cast hle.trans_eq hsum.symm

/-- Whenever `IsLppFeasible 𝒜 y` and `𝒜` is nonempty, `lppDim y ≤ lppTotalFrags y`. -/
theorem lppDim_le_lppTotalFrags {P : Type*} [Fintype P] {𝒜 : Set (Set P)} {y : P → ℚ}
    (hy : IsLppFeasible 𝒜 y) (hne : 𝒜.Nonempty) : lppDim y ≤ lppTotalFrags y := by
  obtain ⟨A, hA⟩ := hne
  refine (lppDim_le_sum_lppFragCount hy hA).trans (Finset.sum_le_sum fun p _ ↦ ?_)
  by_cases hp : p ∈ A <;> simp [hp]

/-- Infinite family of scaled integer solutions: for any positive multiple `s * lppDim y` (`0 < s`),
scaling fragment counts to `s * lppFragCount y p` preserves both access-set coverage and the
overhead `(∑ p, (y p : ℝ)) - 1`. -/
theorem scaled_lppFragCount_feasible_and_overhead {P : Type*} [Fintype P] {𝒜 : Set (Set P)}
    {y : P → ℚ} (hy : IsLppFeasible 𝒜 y) {s : ℕ} (hs : 0 < s) :
    (∀ A ∈ 𝒜, s * lppDim y ≤ ∑ p : P, if p ∈ A then s * lppFragCount y p else 0) ∧
      codeOverhead (s * lppDim y) (∑ p : P, s * lppFragCount y p) =
        (∑ p : P, (y p : ℝ)) - 1 := by
  refine ⟨fun A hA ↦ ?_, ?_⟩
  · have hmul : (∑ p : P, if p ∈ A then s * lppFragCount y p else 0) =
        s * ∑ p : P, if p ∈ A then lppFragCount y p else 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_; split_ifs <;> simp
    rw [hmul]; exact Nat.mul_le_mul_left s (lppDim_le_sum_lppFragCount hy hA)
  · have hk0 : (lppDim y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (lppDim_pos y).ne'
    have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
    have hpos : 0 < s * lppDim y := Nat.mul_pos hs (lppDim_pos y)
    apply add_right_cancel (b := 1)
    rw [codeOverhead_add_one hpos, sub_add_cancel, ← Finset.mul_sum, ← lppTotalFrags]
    rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ hs0, cast_lppTotalFrags_real hy.nonneg,
      mul_div_cancel_right₀ _ hk0]

/-! ### Section 6.1.2: Contiguous block assignments, MDS block codes, and global optimality -/

/-- Contiguous column-to-node assignment on `Fin n`, partitioning `Fin (∑ i, h i)` into successive
blocks `Ω₀, …, Ω_{n-1}` of sizes `h 0, …, h (n - 1)`. -/
@[expose] def finBlockColAssign {n : ℕ} (h : Fin n → ℕ) : Fin (∑ i : Fin n, h i) → Fin n :=
  fun j ↦ (finSigmaFinEquiv.symm j).1

private lemma sum_castLE_le_of_lt {n : ℕ} (h : Fin n → ℕ) {a b : Fin n} (hab : a < b) :
    (∑ c : Fin a.1, h (Fin.castLE a.2.le c)) + h a ≤
      ∑ c : Fin b.1, h (Fin.castLE b.2.le c) := by
  let emb : Option (Fin a.1) ↪ Fin b.1 :=
    { toFun := fun o ↦ match o with
        | none => ⟨a.1, hab⟩
        | some c => ⟨c.1, c.2.trans hab⟩
      inj' := fun o₁ o₂ hEq ↦ by
        cases o₁ <;> cases o₂ <;> simp only [Fin.mk.injEq] at hEq ⊢
        · exact absurd hEq.symm (ne_of_lt (Fin.is_lt _))
        · exact absurd hEq (ne_of_lt (Fin.is_lt _))
        · exact congrArg some (Fin.ext hEq) }
  have hsub := Finset.sum_le_sum_of_subset (f := fun c : Fin b.1 ↦ h (Fin.castLE b.2.le c))
    (Finset.subset_univ (Finset.univ.map emb))
  rw [Finset.sum_map, Fintype.sum_option] at hsub
  have hEq : h (Fin.castLE b.2.le (emb none)) +
      (∑ x : Fin a.1, h (Fin.castLE b.2.le (emb (some x)))) =
      (∑ c : Fin a.1, h (Fin.castLE a.2.le c)) + h a := by
    rw [add_comm]; congr 1
  rwa [hEq] at hsub

/-- Exact contiguous interval characterization of `finBlockColAssign`: column `j` maps to
`i : Fin n` iff `j` lies in `[offset_i, offset_i + h i)`. -/
theorem finBlockColAssign_eq_iff {n : ℕ} (h : Fin n → ℕ) (j : Fin (∑ i : Fin n, h i))
    (i : Fin n) :
    finBlockColAssign h j = i ↔
      (∑ c : Fin i.1, h (Fin.castLE i.2.le c)) ≤ j.1 ∧
        j.1 < (∑ c : Fin i.1, h (Fin.castLE i.2.le c)) + h i := by
  obtain ⟨⟨a, r⟩, rfl⟩ := finSigmaFinEquiv.surjective j
  simp only [finBlockColAssign, Equiv.symm_apply_apply, finSigmaFinEquiv_apply]
  refine ⟨fun hEq ↦ ?_, fun ⟨hle, hlt⟩ ↦ ?_⟩
  · subst hEq; exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left r.2 _⟩
  · rcases lt_trichotomy a i with hai | rfl | hia
    · have := sum_castLE_le_of_lt h hai; have := r.2; omega
    · rfl
    · have := sum_castLE_le_of_lt h hia; omega

/-- Canonical equivalence `(Σ p : P, Fin (h p)) ≃ Fin (∑ p : P, h p)` partitioning
`Fin (∑ p, h p)` into contiguous node blocks along `Fintype.equivFin P`. -/
noncomputable def blockSigmaEquiv {P : Type*} [Fintype P] (h : P → ℕ) :
    (Σ p : P, Fin (h p)) ≃ Fin (∑ p : P, h p) :=
  let e : P ≃ Fin (Fintype.card P) := Fintype.equivFin P
  let h' : Fin (Fintype.card P) → ℕ := fun i ↦ h (e.symm i)
  have hsum : ∑ i : Fin (Fintype.card P), h' i = ∑ p : P, h p := e.symm.sum_comp h
  ((Equiv.sigmaCongrRight fun p ↦ finCongr (congrArg h (e.symm_apply_apply p).symm)).trans
    (Equiv.sigmaCongrLeft (β := fun i ↦ Fin (h' i)) e)).trans
    (finSigmaFinEquiv.trans (finCongr hsum))

/-- Column-to-node assignment `ϕ : Fin (∑ p, h p) → P` assigning each node `p : P` a disjoint block
`Ω_p` of `h p` columns. -/
@[expose] noncomputable def blockColAssign {P : Type*} [Fintype P] (h : P → ℕ) :
    Fin (∑ p : P, h p) → P :=
  fun j ↦ ((blockSigmaEquiv h).symm j).1

/-- Explicit fiber equivalence between the columns assigned to `p` by `blockColAssign h` and
`Fin (h p)`. -/
noncomputable def blockColFiberEquiv {P : Type*} [Fintype P] (h : P → ℕ) (p : P) :
    {j : Fin (∑ q : P, h q) // blockColAssign h j = p} ≃ Fin (h p) where
  toFun j := Fin.cast (congrArg h j.2) ((blockSigmaEquiv h).symm j.1).2
  invFun i := ⟨blockSigmaEquiv h ⟨p, i⟩, by simp [blockColAssign]⟩
  left_inv := fun ⟨j, hj⟩ ↦ Subtype.ext <| by
    rw [← (blockSigmaEquiv h).eq_symm_apply]
    have hx : ∀ (x : Σ q : P, Fin (h q)) (hx : x.1 = p),
        (⟨p, Fin.cast (congrArg h hx) x.2⟩ : Σ q : P, Fin (h q)) = x := by
      rintro ⟨q, i⟩ rfl; rfl
    exact hx ((blockSigmaEquiv h).symm j) hj
  right_inv i := Fin.ext <|
    congrArg (fun x : Σ q : P, Fin (h q) ↦ (x.2 : ℕ))
      ((blockSigmaEquiv h).symm_apply_apply ⟨p, i⟩)

/-- Node `p` receives exactly `h p` columns under `blockColAssign h`. -/
@[simp] theorem card_blockColAssign_eq {P : Type*} [Fintype P] (h : P → ℕ) (p : P) :
    Nat.card {j : Fin (∑ q : P, h q) // blockColAssign h j = p} = h p := by
  rw [Nat.card_congr (blockColFiberEquiv h p), Nat.card_fin]

/-- Any node subset `B ⊆ P` receives `∑ p : P, if p ∈ B then h p else 0` columns under
`blockColAssign h`. -/
theorem ncard_blockColAssign_mem {P : Type*} [Fintype P] (h : P → ℕ) (B : Set P) :
    {j : Fin (∑ p : P, h p) | blockColAssign h j ∈ B}.ncard =
      ∑ p : P, if p ∈ B then h p else 0 := by
  classical
  let e : {j : Fin (∑ p : P, h p) // blockColAssign h j ∈ B} ≃
      Σ p : B, {j : Fin (∑ q : P, h q) // blockColAssign h j = p.1} :=
    { toFun := fun j ↦ ⟨⟨blockColAssign h j.1, j.2⟩, ⟨j.1, rfl⟩⟩
      invFun := fun ⟨p, j⟩ ↦ ⟨j.1, j.2.symm ▸ p.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun ⟨⟨p, hp⟩, ⟨j, hj⟩⟩ ↦ by dsimp at hj; subst hj; rfl }
  rw [← Nat.card_coe_set_eq]
  change Nat.card {j : Fin (∑ p : P, h p) // blockColAssign h j ∈ B} = _
  rw [Nat.card_eq_fintype_card, Fintype.card_congr e, Fintype.card_sigma]
  simp_rw [← Nat.card_eq_fintype_card, card_blockColAssign_eq]; rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun (p : B) _ ↦ p.1) (fun p _ ↦ by simp [p.2])
    (fun _ _ _ _ hEq ↦ Subtype.ext hEq)
    (fun p hp ↦ ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, by simp, rfl⟩) (fun _ _ ↦ rfl)

/-- General MDS-matrix-backed `[∑ p, h p, k]`-linear monotone erasure code equipping a full-row-rank
generator matrix `G` with `blockColAssign h`. -/
@[expose] noncomputable def mdsMatrixBlockCode {F P : Type*} [Field F] [Fintype P] {k : ℕ}
    (h : P → ℕ) (G : Matrix (Fin k) (Fin (∑ p : P, h p)) F) (hli : LinearIndependent F G.row) :
    LinearMonotoneErasureCode F P k (∑ p : P, h p) :=
  linearCodeOfMDS G hli (blockColAssign h)

@[simp] theorem fragSize_mdsMatrixBlockCode {F P : Type*} [Field F] [Fintype P] {k : ℕ}
    (h : P → ℕ) (G : Matrix (Fin k) (Fin (∑ p : P, h p)) F) (hli : LinearIndependent F G.row)
    (p : P) : (mdsMatrixBlockCode h G hli).fragSize p = h p :=
  card_blockColAssign_eq h p

/-- When `h p = 0`, encoding under `mdsMatrixBlockCode h G hli` outputs `none` at node `p`. -/
theorem encode_mdsMatrixBlockCode_of_eq_zero {F P : Type*} [Field F] [Fintype P] {k : ℕ}
    (h : P → ℕ) (G : Matrix (Fin k) (Fin (∑ p : P, h p)) F) (hli : LinearIndependent F G.row)
    (f : Fin k → F) {p : P} (hp : h p = 0) :
    (mdsMatrixBlockCode h G hli).encode f p = none := by
  have : IsEmpty ((mdsMatrixBlockCode h G hli).NodeCols p) :=
    (blockColFiberEquiv h p).isEmpty_congr.mpr (hp ▸ Fin.isEmpty)
  exact (mdsMatrixBlockCode h G hli).encode_of_isEmpty f p

/-- When `0 < h p`, encoding under `mdsMatrixBlockCode h G hli` at node `p` selects the codeword
entries `(f ᵥ* G) j` across columns `j` assigned to `p`. -/
theorem encode_mdsMatrixBlockCode_of_pos {F P : Type*} [Field F] [Fintype P] {k : ℕ}
    (h : P → ℕ) (G : Matrix (Fin k) (Fin (∑ p : P, h p)) F) (hli : LinearIndependent F G.row)
    (f : Fin k → F) {p : P} (hp : 0 < h p) :
    (mdsMatrixBlockCode h G hli).encode f p =
      some (fun j : (mdsMatrixBlockCode h G hli).NodeCols p ↦ (f ᵥ* G) j.1) := by
  have : Nonempty ((mdsMatrixBlockCode h G hli).NodeCols p) :=
    ⟨(blockColFiberEquiv h p).symm ⟨0, hp⟩⟩
  rw [(mdsMatrixBlockCode h G hli).encode_of_nonempty f p]
  rfl

/-- Sufficiency characterization for `mdsMatrixBlockCode` backed by an `[∑ p, h p, k]`-MDS code. -/
theorem mdsMatrixBlockCode_isSufficient_iff {F P : Type*} [Field F] [DecidableEq F] [Fintype P]
    {k : ℕ} (h : P → ℕ) {C_mds : TauCeti.LinearCode F (Fin (∑ p : P, h p))}
    (hMDS : TauCeti.IsMDS C_mds) (hdim : Module.finrank F C_mds = k)
    {G : Matrix (Fin k) (Fin (∑ p : P, h p)) F} (hG : C_mds.IsGeneratorMatrix G)
    (hli : LinearIndependent F G.row) (B : Set P) :
    (mdsMatrixBlockCode h G hli).IsSufficient B ↔ k ≤ ∑ p : P, if p ∈ B then h p else 0 := by
  rw [mdsMatrixBlockCode, isSufficient_linearCodeOfMDS_iff hMDS hdim hG hli (blockColAssign h) B,
    ncard_blockColAssign_mem]

/-- Completeness characterization for `mdsMatrixBlockCode` backed by an `[∑ p, h p, k]`-MDS code. -/
theorem mdsMatrixBlockCode_isComplete_iff {F P : Type*} [Field F] [DecidableEq F] [Fintype P]
    {k : ℕ} (h : P → ℕ) {C_mds : TauCeti.LinearCode F (Fin (∑ p : P, h p))}
    (hMDS : TauCeti.IsMDS C_mds) (hdim : Module.finrank F C_mds = k)
    {G : Matrix (Fin k) (Fin (∑ p : P, h p)) F} (hG : C_mds.IsGeneratorMatrix G)
    (hli : LinearIndependent F G.row) (𝒜 : Set (Set P)) :
    (mdsMatrixBlockCode h G hli).IsComplete 𝒜 ↔
      ∀ A ∈ 𝒜, k ≤ ∑ p : P, if p ∈ A then h p else 0 :=
  ((mdsMatrixBlockCode h G hli).isComplete_iff_forall_isSufficient 𝒜).trans <|
    forall₂_congr fun A _ ↦ mdsMatrixBlockCode_isSufficient_iff h hMDS hdim hG hli A

/-- Reed–Solomon MDS-backed `[∑ p, h p, k]`-linear monotone erasure code over `F` using evaluation
points `α : Fin (∑ p, h p) ↪ F` and block column assignment `blockColAssign h`. -/
@[expose] noncomputable def mdsBlockCode {F P : Type*} [Field F] [Fintype P] {k : ℕ}
    (h : P → ℕ) (hk : k ≤ ∑ p : P, h p) (α : Fin (∑ p : P, h p) ↪ F) :
    LinearMonotoneErasureCode F P k (∑ p : P, h p) :=
  reedSolomonLinearCode hk α (blockColAssign h)

@[simp] theorem fragSize_mdsBlockCode {F P : Type*} [Field F] [Fintype P] {k : ℕ}
    (h : P → ℕ) (hk : k ≤ ∑ p : P, h p) (α : Fin (∑ p : P, h p) ↪ F) (p : P) :
    (mdsBlockCode h hk α).fragSize p = h p :=
  card_blockColAssign_eq h p

@[simp] theorem toLinearCode_mdsBlockCode {F P : Type*} [Field F] [Fintype P] {k : ℕ}
    (h : P → ℕ) (hk : k ≤ ∑ p : P, h p) (α : Fin (∑ p : P, h p) ↪ F) :
    (mdsBlockCode h hk α).toLinearCode = TauCeti.reedSolomonCode α k :=
  toLinearCode_reedSolomonLinearCode hk α (blockColAssign h)

/-- `B ⊆ P` is sufficient for `mdsBlockCode h hk α` iff `B` holds at least `k` fragments. -/
theorem mdsBlockCode_isSufficient_iff {F P : Type*} [Field F] [Fintype P] {k : ℕ}
    (h : P → ℕ) (hk : k ≤ ∑ p : P, h p) (α : Fin (∑ p : P, h p) ↪ F) (B : Set P) :
    (mdsBlockCode h hk α).IsSufficient B ↔ k ≤ ∑ p : P, if p ∈ B then h p else 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · rw [(mdsBlockCode h hk α).isSufficient_iff_rank_setSubmatrix_eq]
    have hrk : ((mdsBlockCode h hk α).setSubmatrix B).rank ≤ 0 :=
      ((mdsBlockCode h hk α).setSubmatrix B).rank_transpose ▸
        ((mdsBlockCode h hk α).setSubmatrix B)ᵀ.rank_le_card_width.trans_eq (Fintype.card_fin 0)
    exact ⟨fun _ ↦ Nat.zero_le _, fun _ ↦ Nat.eq_zero_of_le_zero hrk⟩
  · rw [mdsBlockCode, isSufficient_reedSolomonLinearCode_iff hk1 hk α (blockColAssign h) B,
      ncard_blockColAssign_mem]

/-- `mdsBlockCode h hk α` is complete for `𝒜` iff every `A ∈ 𝒜` holds at least `k` fragments. -/
theorem mdsBlockCode_isComplete_iff {F P : Type*} [Field F] [Fintype P] {k : ℕ}
    (h : P → ℕ) (hk : k ≤ ∑ p : P, h p) (α : Fin (∑ p : P, h p) ↪ F) (𝒜 : Set (Set P)) :
    (mdsBlockCode h hk α).IsComplete 𝒜 ↔ ∀ A ∈ 𝒜, k ≤ ∑ p : P, if p ∈ A then h p else 0 :=
  ((mdsBlockCode h hk α).isComplete_iff_forall_isSufficient 𝒜).trans <|
    forall₂_congr fun A _ ↦ mdsBlockCode_isSufficient_iff h hk α A

/-- Existence of a prime-power finite field `GaloisField 2 (max 1 m)` of order
`q = 2 ^ max 1 m ≥ m`. -/
theorem exists_primePow_galoisField_ge (m : ℕ) :
    ∃ (p e q : ℕ) (_ : Fact p.Prime),
      1 ≤ e ∧ q = p ^ e ∧ IsPrimePow q ∧ m ≤ q ∧ Nat.card (GaloisField p e) = q := by
  refine ⟨2, max 1 m, 2 ^ max 1 m, inferInstance, le_max_left 1 m, rfl,
    Nat.prime_two.isPrimePow.pow (by omega), ?_, GaloisField.card 2 (max 1 m) (by omega)⟩
  exact m.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by omega) (le_max_right 1 m))

/-- Canonical injection `Fin m ↪ GaloisField 2 (max 1 m)` supplying `m` distinct evaluation points
over a finite field of prime-power order `2 ^ max 1 m`. -/
noncomputable def galoisFieldEmb (m : ℕ) : Fin m ↪ GaloisField 2 (max 1 m) :=
  let _ : Fintype (GaloisField 2 (max 1 m)) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 2 (max 1 m)) = 2 ^ max 1 m :=
    (Nat.card_eq_fintype_card (α := GaloisField 2 (max 1 m))).symm.trans
      (GaloisField.card 2 (max 1 m) (by omega))
  have hm : m ≤ 2 ^ max 1 m :=
    m.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by omega) (le_max_right 1 m))
  (Fin.castLEEmb hm).trans (Fintype.equivFinOfCardEq hcard).symm.toEmbedding

/-- Unconditional MDS-backed `[∑ p, h p, k]`-linear monotone erasure code over the prime-power
finite field `GaloisField 2 (max 1 (∑ p, h p))`. -/
@[expose] noncomputable def galoisMdsBlockCode {P : Type*} [Fintype P] {k : ℕ} (h : P → ℕ)
    (hk : k ≤ ∑ p : P, h p) :
    LinearMonotoneErasureCode (GaloisField 2 (max 1 (∑ p : P, h p))) P k (∑ p : P, h p) :=
  mdsBlockCode h hk (galoisFieldEmb (∑ p : P, h p))

@[simp] theorem fragSize_galoisMdsBlockCode {P : Type*} [Fintype P] {k : ℕ} (h : P → ℕ)
    (hk : k ≤ ∑ p : P, h p) (p : P) : (galoisMdsBlockCode h hk).fragSize p = h p :=
  fragSize_mdsBlockCode h hk _ p

/-- `B ⊆ P` is sufficient for `galoisMdsBlockCode h hk` iff `B` holds at least `k` fragments. -/
theorem galoisMdsBlockCode_isSufficient_iff {P : Type*} [Fintype P] {k : ℕ} (h : P → ℕ)
    (hk : k ≤ ∑ p : P, h p) (B : Set P) :
    (galoisMdsBlockCode h hk).IsSufficient B ↔ k ≤ ∑ p : P, if p ∈ B then h p else 0 :=
  mdsBlockCode_isSufficient_iff h hk _ B

/-- `galoisMdsBlockCode h hk` is complete for `𝒜` iff every `A ∈ 𝒜` holds at least `k` fragments. -/
theorem galoisMdsBlockCode_isComplete_iff {P : Type*} [Fintype P] {k : ℕ} (h : P → ℕ)
    (hk : k ≤ ∑ p : P, h p) (𝒜 : Set (Set P)) :
    (galoisMdsBlockCode h hk).IsComplete 𝒜 ↔ ∀ A ∈ 𝒜, k ≤ ∑ p : P, if p ∈ A then h p else 0 :=
  mdsBlockCode_isComplete_iff h hk _ 𝒜

/-- Every complete `[m', k']`-linear monotone erasure code (`0 < k'`) over any field `F'` induces
a rational feasible normalized fragment vector `p ↦ C'.fragSize p / k'`. -/
theorem isLppFeasible_rat_of_isComplete {F' P : Type*} [Field F'] [Fintype P] {k' m' : ℕ}
    {𝒜 : Set (Set P)} (C' : LinearMonotoneErasureCode F' P k' m') (hk' : 0 < k')
    (hcomp : C'.IsComplete 𝒜) :
    IsLppFeasible 𝒜 (fun p : P ↦ (C'.fragSize p : ℚ) / (k' : ℚ)) := by
  have hk'0 : (0 : ℚ) < (k' : ℚ) := Nat.cast_pos.mpr hk'
  rw [isLppFeasible_iff]
  refine ⟨fun A hA ↦ ?_, fun p ↦ div_nonneg (Nat.cast_nonneg _) hk'0.le⟩
  have hle : (k' : ℚ) ≤ ((∑ p : P, if p ∈ A then C'.fragSize p else 0 : ℕ) : ℚ) := by
    exact_mod_cast C'.k_le_sum_fragSize_of_isSufficient
      ((C'.isComplete_iff_forall_isSufficient 𝒜).mp hcomp A hA)
  have hdiv : 1 ≤ ((∑ p : P, if p ∈ A then C'.fragSize p else 0 : ℕ) : ℚ) / (k' : ℚ) := by
    rwa [one_le_div hk'0]
  refine hdiv.trans_eq ?_
  rw [Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : p ∈ A <;> simp [hp]

/-- Real incidence-LP feasibility of `p ↦ (C'.fragSize p : ℝ) / k'` for any complete code `C'` with
`0 < k'`. -/
theorem isLppFeasible_real_of_isComplete {F' P : Type*} [Field F'] [Fintype P] {k' m' : ℕ}
    {𝒜 : Set (Set P)} (C' : LinearMonotoneErasureCode F' P k' m') (hk' : 0 < k')
    (hcomp : C'.IsComplete 𝒜) :
    IsLppFeasible 𝒜 (fun p : P ↦ (C'.fragSize p : ℝ) / (k' : ℝ)) := by
  have hQ := isLppFeasible_rat_of_isComplete C' hk' hcomp
  have hcast : (fun p : P ↦ (((C'.fragSize p : ℚ) / (k' : ℚ) : ℚ) : ℝ)) =
      fun p : P ↦ (C'.fragSize p : ℝ) / (k' : ℝ) := by ext p; push_cast; rfl
  exact hcast ▸ isLppFeasible_real_iff_rat.mpr hQ

/-- Universal incidence-LP lower bound on storage overhead: if `y` satisfies `IsLppOptimal 𝒜 y` over
`ℝ`, every complete `[m', k']`-code `C'` (`0 < k'`) over any field `F'` satisfies
`(∑ p, y p) - 1 ≤ C'.overhead`. -/
theorem sum_sub_one_le_overhead_of_isLppOptimal_real {F' P : Type*} [Field F'] [Fintype P]
    {k' m' : ℕ} {𝒜 : Set (Set P)} {y : P → ℝ} (hy : IsLppOptimal 𝒜 y)
    (C' : LinearMonotoneErasureCode F' P k' m') (hk' : 0 < k') (hcomp : C'.IsComplete 𝒜) :
    (∑ p : P, y p) - 1 ≤ C'.overhead := by
  have hle := hy.sum_le (isLppFeasible_real_of_isComplete C' hk' hcomp)
  have hsum : (∑ p : P, (C'.fragSize p : ℝ) / (k' : ℝ)) = C'.overhead + 1 := by
    rw [← Finset.sum_div, ← Nat.cast_sum, C'.sum_fragSize, C'.overhead_add_one hk']
  linarith

/-- Rational incidence-LP lower bound on storage overhead: if `y : P → ℚ` satisfies
`IsLppOptimal 𝒜 y`, every complete `[m', k']`-code `C'` (`0 < k'`) over any field `F'` satisfies
`(∑ p, (y p : ℝ)) - 1 ≤ C'.overhead`. -/
theorem sum_sub_one_le_overhead_of_isLppOptimal {F' P : Type*} [Field F'] [Fintype P] {k' m' : ℕ}
    {𝒜 : Set (Set P)} {y : P → ℚ} (hy : IsLppOptimal 𝒜 y)
    (C' : LinearMonotoneErasureCode F' P k' m') (hk' : 0 < k') (hcomp : C'.IsComplete 𝒜) :
    (∑ p : P, (y p : ℝ)) - 1 ≤ C'.overhead :=
  sum_sub_one_le_overhead_of_isLppOptimal_real (isLppOptimal_real_iff_rat.mpr hy) C' hk' hcomp

/-- General integer-parameter optimality transfer: for any `0 < k` and `h : P → ℕ` whose normalized
vector `p ↦ (h p : ℚ) / k` satisfies `IsLppOptimal 𝒜` (`𝒜.Nonempty`), `k ≤ ∑ p, h p` and any
`mdsBlockCode h hk α` is complete for `𝒜` and minimizes overhead globally across all fields. -/
theorem mdsBlockCode_isComplete_and_overhead_le_of_isLppOptimal {F P : Type*} [Field F] [Fintype P]
    {𝒜 : Set (Set P)} (hne : 𝒜.Nonempty) {k : ℕ} (hk : 0 < k) (h : P → ℕ)
    (hy : IsLppOptimal 𝒜 (fun p : P ↦ (h p : ℚ) / (k : ℚ))) :
    ∃ hk_le : k ≤ ∑ p : P, h p,
      ∀ α : Fin (∑ p : P, h p) ↪ F,
        (mdsBlockCode h hk_le α).IsComplete 𝒜 ∧
          (mdsBlockCode h hk_le α).overhead =
            ((∑ p : P, (h p : ℝ)) - (k : ℝ)) / (k : ℝ) ∧
          ∀ {F' : Type*} [Field F'] {k' m' : ℕ} (C' : LinearMonotoneErasureCode F' P k' m'),
            0 < k' → C'.IsComplete 𝒜 → (mdsBlockCode h hk_le α).overhead ≤ C'.overhead := by
  have hk0Q : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hk
  have hcov : ∀ A ∈ 𝒜, k ≤ ∑ p : P, if p ∈ A then h p else 0 := fun A hA ↦ by
    have h1 := hy.isLppFeasible.one_le_sum hA
    have hEq : (∑ p : P, if p ∈ A then (h p : ℚ) / (k : ℚ) else 0) =
        ((∑ p : P, if p ∈ A then h p else 0 : ℕ) : ℚ) / (k : ℚ) := by
      rw [Nat.cast_sum, Finset.sum_div]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hp : p ∈ A <;> simp [hp]
    rw [hEq, one_le_div hk0Q] at h1; exact_mod_cast h1
  have hk_le : k ≤ ∑ p : P, h p := by
    obtain ⟨A, hA⟩ := hne
    exact (hcov A hA).trans (Finset.sum_le_sum fun p _ ↦ by by_cases hp : p ∈ A <;> simp [hp])
  refine ⟨hk_le, fun α ↦ ⟨(mdsBlockCode_isComplete_iff h hk_le α 𝒜).mpr hcov,
    by simp [LinearMonotoneErasureCode.overhead_def], fun C' hk' hcomp' ↦ ?_⟩⟩
  have hle := sum_sub_one_le_overhead_of_isLppOptimal hy C' hk' hcomp'
  have hov : (mdsBlockCode h hk_le α).overhead =
      (∑ p : P, (((h p : ℚ) / (k : ℚ) : ℚ) : ℝ)) - 1 := by
    have hk0R : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    apply add_right_cancel (b := 1)
    rw [(mdsBlockCode h hk_le α).overhead_add_one hk, sub_add_cancel]
    push_cast; rw [← Finset.sum_div]
  exact hov ▸ hle

/-- Canonical `[lppTotalFrags y, lppDim y]`-linear monotone erasure code over
`GaloisField 2 (max 1 (lppTotalFrags y))` extracted from a rational feasible vector `y`. -/
@[expose] noncomputable def lppOptimalCode {P : Type*} [Fintype P] {𝒜 : Set (Set P)}
    {y : P → ℚ} (hy : IsLppFeasible 𝒜 y) (hne : 𝒜.Nonempty) :
    LinearMonotoneErasureCode (GaloisField 2 (max 1 (lppTotalFrags y))) P
      (lppDim y) (lppTotalFrags y) :=
  galoisMdsBlockCode (lppFragCount y) (lppDim_le_lppTotalFrags hy hne)

@[simp] theorem fragSize_lppOptimalCode {P : Type*} [Fintype P] {𝒜 : Set (Set P)}
    {y : P → ℚ} (hy : IsLppFeasible 𝒜 y) (hne : 𝒜.Nonempty) (p : P) :
    (lppOptimalCode hy hne).fragSize p = lppFragCount y p :=
  fragSize_galoisMdsBlockCode (lppFragCount y) _ p

/-- `lppOptimalCode hy hne` is complete for `𝒜`. -/
theorem lppOptimalCode_isComplete {P : Type*} [Fintype P] {𝒜 : Set (Set P)}
    {y : P → ℚ} (hy : IsLppFeasible 𝒜 y) (hne : 𝒜.Nonempty) :
    (lppOptimalCode hy hne).IsComplete 𝒜 :=
  (galoisMdsBlockCode_isComplete_iff (lppFragCount y) _ 𝒜).mpr fun _ hA ↦
    lppDim_le_sum_lppFragCount hy hA

/-- Exact storage overhead `(∑ p, (y p : ℝ)) - 1` of `lppOptimalCode hy hne`. -/
theorem lppOptimalCode_overhead {P : Type*} [Fintype P] {𝒜 : Set (Set P)}
    {y : P → ℚ} (hy : IsLppFeasible 𝒜 y) (hne : 𝒜.Nonempty) :
    (lppOptimalCode hy hne).overhead = (∑ p : P, (y p : ℝ)) - 1 := by
  have hk0 : (lppDim y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (lppDim_pos y).ne'
  apply add_right_cancel (b := 1)
  rw [(lppOptimalCode hy hne).overhead_add_one (lppDim_pos y), sub_add_cancel,
    cast_lppTotalFrags_real hy.nonneg, mul_div_cancel_right₀ _ hk0]

/-- Global overhead optimality of `lppOptimalCode`: when `IsLppOptimal 𝒜 y`, `lppOptimalCode`
minimizes overhead over all complete linear monotone erasure codes for `𝒜` over any field. -/
theorem lppOptimalCode_overhead_le_of_isComplete {F' P : Type*} [Field F'] [Fintype P]
    {k' m' : ℕ} {𝒜 : Set (Set P)} {y : P → ℚ} (hy : IsLppOptimal 𝒜 y) (hne : 𝒜.Nonempty)
    (C' : LinearMonotoneErasureCode F' P k' m') (hk' : 0 < k') (hcomp : C'.IsComplete 𝒜) :
    (lppOptimalCode hy.isLppFeasible hne).overhead ≤ C'.overhead := by
  rw [lppOptimalCode_overhead]
  exact sum_sub_one_le_overhead_of_isLppOptimal hy C' hk' hcomp

/-- Global storage-overhead optimality for nontrivial access structures: for any nontrivial access
structure `𝒜` on finite `P`, there exists a rational vector `y` satisfying `IsLppOptimal 𝒜 y` such
that (1) every complete `[m', k']`-linear monotone erasure code `C'` (`0 < k'`) over any field `F'`
induces a feasible vector `p ↦ (C'.fragSize p : ℝ) / k'` and satisfies
`(∑ p, (y p : ℝ)) - 1 ≤ C'.overhead`, and (2) `lppOptimalCode` is complete for `𝒜` with
`overhead = (∑ p, (y p : ℝ)) - 1`, globally minimizing overhead across all fields and parameters. -/
theorem exists_optimal_linearMonotoneErasureCode {P : Type*} [Fintype P] {𝒜 : Set (Set P)}
    (h𝒜 : IsNontrivialAccessStructure 𝒜) :
    ∃ (y : P → ℚ) (hy : IsLppOptimal 𝒜 y),
      IsLppOptimal 𝒜 (fun p ↦ (y p : ℝ)) ∧
        0 < lppDim y ∧
        (lppOptimalCode hy.isLppFeasible h𝒜.nonempty).IsComplete 𝒜 ∧
        (∀ p : P, (lppOptimalCode hy.isLppFeasible h𝒜.nonempty).fragSize p = lppFragCount y p) ∧
        (lppOptimalCode hy.isLppFeasible h𝒜.nonempty).overhead = (∑ p : P, (y p : ℝ)) - 1 ∧
        ∀ {F' : Type*} [Field F'] {k' m' : ℕ} (C' : LinearMonotoneErasureCode F' P k' m'),
          0 < k' → C'.IsComplete 𝒜 →
            IsLppFeasible 𝒜 (fun p ↦ (C'.fragSize p : ℝ) / (k' : ℝ)) ∧
              (lppOptimalCode hy.isLppFeasible h𝒜.nonempty).overhead ≤ C'.overhead := by
  obtain ⟨y, hyQ, hyR⟩ := exists_rational_isLppOptimal h𝒜.empty_notMem
  exact ⟨y, hyQ, hyR, lppDim_pos y, lppOptimalCode_isComplete hyQ.isLppFeasible h𝒜.nonempty,
    fragSize_lppOptimalCode hyQ.isLppFeasible h𝒜.nonempty,
    lppOptimalCode_overhead hyQ.isLppFeasible h𝒜.nonempty,
    fun C' hk' hcomp ↦ ⟨isLppFeasible_real_of_isComplete C' hk' hcomp,
      lppOptimalCode_overhead_le_of_isComplete hyQ h𝒜.nonempty C' hk' hcomp⟩⟩

/-! ### Worked Example 2: Five-node LP solution and optimal `[7, 5]`-code -/

/-- Optimal rational incidence-LP solution `y = (2/5, 2/5, 1/5, 1/5, 1/5)` on `Example1Node`. -/
@[expose] def example2Sol : Example1Node → ℚ
  | .a => 2 / 5
  | .b => 2 / 5
  | .c => 1 / 5
  | .d => 1 / 5
  | .e => 1 / 5

@[simp] theorem sum_example2Sol : ∑ p : Example1Node, example2Sol p = 7 / 5 := by
  rw [sum_example1Node]; norm_num [example2Sol]

/-- `example2Sol` satisfies `IsLppFeasible` on `example1Tree.toAccessStructure`. -/
theorem isLppFeasible_example2Sol : IsLppFeasible example1Tree.toAccessStructure example2Sol := by
  rw [example1Tree_toAccessStructure, isLppFeasible_iff]
  refine ⟨?_, fun p ↦ by cases p <;> norm_num [example2Sol]⟩
  rintro A (rfl | rfl | rfl | rfl | rfl) <;>
    · rw [sum_example1Node]; norm_num [example2Sol]

/-- `example2Sol` satisfies `IsLppOptimal` on `example1Tree.toAccessStructure` (certified by the
dual multipliers `(2/5, 2/5, 1/5, 1/5, 1/5)` across the five minimal access sets). -/
theorem isLppOptimal_example2Sol : IsLppOptimal example1Tree.toAccessStructure example2Sol := by
  rw [isLppOptimal_iff]
  refine ⟨isLppFeasible_example2Sol, fun y' hy' ↦ ?_⟩
  rw [example1Tree_toAccessStructure] at hy'
  have h1 := hy'.one_le_sum (A := {.a, .c, .d, .e}) (Or.inl rfl)
  have h2 := hy'.one_le_sum (A := {.b, .c, .d, .e}) (Or.inr (Or.inl rfl))
  have h3 := hy'.one_le_sum (A := {.a, .b, .c}) (Or.inr (Or.inr (Or.inl rfl)))
  have h4 := hy'.one_le_sum (A := {.a, .b, .d}) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have h5 := hy'.one_le_sum (A := {.a, .b, .e}) (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  rw [sum_example1Node] at h1 h2 h3 h4 h5
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq, or_self, or_true, true_or,
    ↓reduceIte] at h1 h2 h3 h4 h5
  rw [sum_example2Sol, sum_example1Node]
  linarith

/-- `example2Sol` simultaneously satisfies `IsLppOptimal` over `ℝ` on
`example1Tree.toAccessStructure`. -/
theorem isLppOptimal_example2Sol_real :
    IsLppOptimal example1Tree.toAccessStructure (fun p ↦ (example2Sol p : ℝ)) :=
  isLppOptimal_real_iff_rat.mpr isLppOptimal_example2Sol

@[simp] theorem lppDim_example2Sol : lppDim example2Sol = 5 := by
  refine Nat.dvd_antisymm (Finset.lcm_dvd fun p _ ↦ by cases p <;> norm_num [example2Sol]) ?_
  have h5 : (example2Sol .a).den = 5 := by norm_num [example2Sol]
  exact h5 ▸ den_dvd_lppDim example2Sol .a

/-- Extracted per-node fragment counts `(2, 2, 1, 1, 1)` for `example2Sol`. -/
theorem lppFragCount_example2Sol :
    lppFragCount example2Sol .a = 2 ∧
      lppFragCount example2Sol .b = 2 ∧
      lppFragCount example2Sol .c = 1 ∧
      lppFragCount example2Sol .d = 1 ∧
      lppFragCount example2Sol .e = 1 := by
  simp [lppFragCount, example2Sol]

@[simp] theorem lppTotalFrags_example2Sol : lppTotalFrags example2Sol = 7 := by
  rw [lppTotalFrags, sum_example1Node]
  rcases lppFragCount_example2Sol with ⟨ha, hb, hc, hd, he⟩
  omega

/-- Local primality witness for `7`, providing `Field (ZMod 7)` for
`exists_example2_optimal_code`. -/
local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Explicit `[7, 5]` Reed–Solomon block code over `ZMod 7` achieving globally minimal storage
overhead `2 / 5` on `example1Tree.toAccessStructure`. -/
theorem exists_example2_optimal_code :
    ∃ C : LinearMonotoneErasureCode (ZMod 7) Example1Node 5 7,
      C.IsComplete example1Tree.toAccessStructure ∧
        C.fragSize .a = 2 ∧ C.fragSize .b = 2 ∧
        C.fragSize .c = 1 ∧ C.fragSize .d = 1 ∧ C.fragSize .e = 1 ∧
        C.overhead = (2 : ℝ) / 5 ∧
        ∀ {F' : Type*} [Field F'] {k' m' : ℕ}
            (C' : LinearMonotoneErasureCode F' Example1Node k' m'),
          0 < k' → C'.IsComplete example1Tree.toAccessStructure → C.overhead ≤ C'.overhead := by
  let h : Example1Node → ℕ := lppFragCount example2Sol
  have hsum : ∑ p : Example1Node, h p = 7 := lppTotalFrags_example2Sol
  let e7 : Fin 7 ≃ Fin (∑ p : Example1Node, h p) := finCongr hsum.symm
  let φ : Fin 7 → Example1Node := fun j ↦ blockColAssign h (e7 j)
  let α : Fin 7 ↪ ZMod 7 :=
    ⟨fun i ↦ (i.1 : ZMod 7), fun i j hij ↦ Fin.ext <| by
      have hv := congrArg ZMod.val hij
      rwa [ZMod.val_natCast_of_lt i.2, ZMod.val_natCast_of_lt j.2] at hv⟩
  let C : LinearMonotoneErasureCode (ZMod 7) Example1Node 5 7 :=
    reedSolomonLinearCode (by omega) α φ
  have hfrag : ∀ p : Example1Node, C.fragSize p = h p := fun p ↦ by
    rw [LinearMonotoneErasureCode.fragSize_def]
    let ef : {j : Fin 7 // φ j = p} ≃ {j : Fin (∑ q, h q) // blockColAssign h j = p} :=
      { toFun := fun j ↦ ⟨e7 j.1, j.2⟩
        invFun := fun j ↦ ⟨e7.symm j.1, by simp [φ, j.2]⟩
        left_inv := fun j ↦ Subtype.ext (e7.symm_apply_apply j.1)
        right_inv := fun j ↦ Subtype.ext (e7.apply_symm_apply j.1) }
    exact (Nat.card_congr ef).trans (card_blockColAssign_eq h p)
  have hC_comp : C.IsComplete example1Tree.toAccessStructure := by
    rw [C.isComplete_iff_forall_isSufficient]
    intro A hA
    rw [isSufficient_reedSolomonLinearCode_iff (by omega) (by omega) α φ A,
      ← Nat.card_coe_set_eq]
    change 5 ≤ Nat.card {j : Fin 7 // C.colAssign j ∈ A}
    rw [C.card_cols_eq_sum_fragSize A]
    simp_rw [hfrag]
    simpa [lppDim_example2Sol] using lppDim_le_sum_lppFragCount isLppFeasible_example2Sol hA
  rcases lppFragCount_example2Sol with ⟨ha, hb, hc, hd, he⟩
  have hov : C.overhead = (2 : ℝ) / 5 := by
    rw [LinearMonotoneErasureCode.overhead_def]; norm_num
  refine ⟨C, hC_comp, (hfrag .a).trans ha, (hfrag .b).trans hb, (hfrag .c).trans hc,
    (hfrag .d).trans hd, (hfrag .e).trans he, hov, fun C' hk' hcomp' ↦ ?_⟩
  have hle := sum_sub_one_le_overhead_of_isLppOptimal isLppOptimal_example2Sol C' hk' hcomp'
  have hval : (∑ p : Example1Node, (example2Sol p : ℝ)) - 1 = (2 : ℝ) / 5 := by
    have hs : (∑ p : Example1Node, (example2Sol p : ℝ)) = ((7 / 5 : ℚ) : ℝ) := by
      exact_mod_cast sum_example2Sol
    rw [hs]; norm_num
  linarith

end Papers.arxiv_2605_22426

end

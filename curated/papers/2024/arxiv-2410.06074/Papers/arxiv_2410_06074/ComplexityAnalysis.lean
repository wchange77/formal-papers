module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiale Chen, Dingling Yao, Adeel Pervez, Dan
   Alistarh, Francesco Locatello, "Scalable Mechanistic Neural Networks for Differential
   Equations and Machine Learning", arXiv:2410.06074 (v1), https://arxiv.org/abs/2410.06074v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.BlockSplitting
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Matrix.Block

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Time and Space Complexity and Block-Tridiagonal Sparsity of S-MNN

This module formalizes the computational complexity reduction of Scalable Mechanistic Neural
Networks (S-MNN) over the original dense MNN solver and the combinatorial block-tridiagonal
sparsity analysis of the S-MNN linear system, proved under standard Lean axioms.

## Main declarations

* `denseSolveOps`, `denseSolveSpace`, `smnnDecomposeOps`, `smnnSubstituteOps`, `smnnSolveOps`,
  `smnnSpace`: structural operation-count and memory-footprint functions in `(T, V, R)`.
* `smnnSpace_le`, `smnnSolveOps_le`, `smnnSolveOps_speedup_le`,
  `denseSolveOps_le_smnnSolveOps_mul`, `smnnSolveOps_le_cubic`, `smnnSpace_le_quadratic`:
  non-asymptotic bounds showing a factor of `T^2` operation reduction and linear-in-`T` memory.
* `smnnSolveOps_isBigO_time`, `smnnSpace_isBigO_time`, `denseSolveOps_isBigO_time`,
  `denseSolveSpace_isBigO_time`, `smnnSolveOps_speedup_isTheta_time`,
  `smnnSpace_isTheta_time`: asymptotic `IsBigO` and `IsTheta` scaling as `T → Filter.atTop`.
* `Matrix.IsBlockTridiagonal`, `bandBlocks`, `offBandBlocks`, `card_bandBlocks`,
  `card_offBandBlocks`, `card_offBandEntries`, `isBlockTridiagonal_eq_zero_on_offBand`,
  `nonZeroBlockFrac`, `nonZeroBlockFrac_le`, `one_sub_nonZeroBlockFrac`,
  `nonZeroBlockFrac_isBigO`, `zeroBlockFrac_sub_one_isBigO`: combinatorial block-tridiagonal
  sparsity analysis showing `1 - O(1/T)` guaranteed-zero blocks.

## Source correspondence

Formalizes `arXiv:2410.06074v1` (`main.tex`):
* Section 1 (`line 188`, `line 199`) and Section 3.2 (`\label{sec:method:solver_design}`,
  `line 372`): operation and space counts,
  `Θ(T^2)` speedup, `O(T V^3 R^3)` / `O(T V^2 R^2)` scaling, and `1 - O(1/T)` sparsity.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_06074

open Asymptotics Matrix

/-! ### Part 1: Time and Space Complexity of Dense MNN vs. S-MNN -/

/-- Operation count model for the dense exact MNN solver. -/
def denseSolveOps (T V R : ℕ) : ℕ := (T * (V * (R + 1))) ^ 3

/-- Definitional equation for `denseSolveOps`. -/
theorem denseSolveOps_def : denseSolveOps = fun T V R ↦ (T * (V * (R + 1))) ^ 3 := by rfl

/-- Applied formula for `denseSolveOps`. -/
@[simp]
theorem denseSolveOps_apply (T V R : ℕ) : denseSolveOps T V R = (T * (V * (R + 1))) ^ 3 := by
  rfl

/-- Memory space model for the dense exact MNN solver. -/
def denseSolveSpace (T V R : ℕ) : ℕ := (T * (V * (R + 1))) ^ 2

/-- Definitional equation for `denseSolveSpace`. -/
theorem denseSolveSpace_def : denseSolveSpace = fun T V R ↦ (T * (V * (R + 1))) ^ 2 := by
  rfl

/-- Applied formula for `denseSolveSpace`. -/
@[simp]
theorem denseSolveSpace_apply (T V R : ℕ) :
    denseSolveSpace T V R = (T * (V * (R + 1))) ^ 2 := by
  rfl

/-- Operation count model for S-MNN block-tridiagonal decomposition. -/
def smnnDecomposeOps (T V R : ℕ) : ℕ :=
  T * (V * (R + 1)) ^ 3 + (T - 1) * (3 * (V * (R + 1)) ^ 3)

/-- Definitional equation for `smnnDecomposeOps`. -/
theorem smnnDecomposeOps_def :
    smnnDecomposeOps = fun T V R ↦
      T * (V * (R + 1)) ^ 3 + (T - 1) * (3 * (V * (R + 1)) ^ 3) := by
  rfl

/-- Applied formula for `smnnDecomposeOps`. -/
@[simp]
theorem smnnDecomposeOps_apply (T V R : ℕ) :
    smnnDecomposeOps T V R = T * (V * (R + 1)) ^ 3 + (T - 1) * (3 * (V * (R + 1)) ^ 3) := by
  rfl

/-- Operation count model for S-MNN forward and backward block substitution. -/
def smnnSubstituteOps (T V R : ℕ) : ℕ :=
  2 * (T - 1) * (V * (R + 1)) ^ 2 + 2 * T * (V * (R + 1)) ^ 2

/-- Definitional equation for `smnnSubstituteOps`. -/
theorem smnnSubstituteOps_def :
    smnnSubstituteOps = fun T V R ↦
      2 * (T - 1) * (V * (R + 1)) ^ 2 + 2 * T * (V * (R + 1)) ^ 2 := by
  rfl

/-- Applied formula for `smnnSubstituteOps`. -/
@[simp]
theorem smnnSubstituteOps_apply (T V R : ℕ) :
    smnnSubstituteOps T V R = 2 * (T - 1) * (V * (R + 1)) ^ 2 + 2 * T * (V * (R + 1)) ^ 2 := by
  rfl

/-- Total operation count model for one S-MNN linear solve. -/
def smnnSolveOps (T V R : ℕ) : ℕ := smnnDecomposeOps T V R + smnnSubstituteOps T V R

/-- Definitional equation for `smnnSolveOps`. -/
theorem smnnSolveOps_def :
    smnnSolveOps = fun T V R ↦ smnnDecomposeOps T V R + smnnSubstituteOps T V R := by
  rfl

/-- Applied formula for `smnnSolveOps`. -/
@[simp]
theorem smnnSolveOps_apply (T V R : ℕ) :
    smnnSolveOps T V R = smnnDecomposeOps T V R + smnnSubstituteOps T V R := by
  rfl

/-- Memory space model for storing the S-MNN factor blocks `L_{1:T}` and `P_{1:T-1}`. -/
def smnnSpace (T V R : ℕ) : ℕ := T * (V * (R + 1)) ^ 2 + (T - 1) * (V * (R + 1)) ^ 2

/-- Definitional equation for `smnnSpace`. -/
theorem smnnSpace_def :
    smnnSpace = fun T V R ↦ T * (V * (R + 1)) ^ 2 + (T - 1) * (V * (R + 1)) ^ 2 := by
  rfl

/-- Applied formula for `smnnSpace`. -/
@[simp]
theorem smnnSpace_apply (T V R : ℕ) :
    smnnSpace T V R = T * (V * (R + 1)) ^ 2 + (T - 1) * (V * (R + 1)) ^ 2 := by
  rfl

private lemma sq_le_cube_nat (d : ℕ) : d ^ 2 ≤ d ^ 3 := by
  rcases d with _ | d
  · simp
  · calc (d + 1) ^ 2 = (d + 1) ^ 2 * 1 := by ring
      _ ≤ (d + 1) ^ 2 * (d + 1) := Nat.mul_le_mul_left _ (by omega)
      _ = (d + 1) ^ 3 := by ring

/-- Non-asymptotic linear-in-`T` upper bound on the S-MNN memory footprint. -/
theorem smnnSpace_le (T V R : ℕ) : smnnSpace T V R ≤ 2 * T * (V * (R + 1)) ^ 2 := by
  simp only [smnnSpace_apply]
  have hT : T - 1 ≤ T := Nat.sub_le T 1
  nlinarith

/-- Non-asymptotic linear-in-`T` upper bound on the S-MNN operation count. -/
theorem smnnSolveOps_le (T V R : ℕ) : smnnSolveOps T V R ≤ 8 * T * (V * (R + 1)) ^ 3 := by
  simp only [smnnSolveOps_apply, smnnDecomposeOps_apply, smnnSubstituteOps_apply]
  have hT : T - 1 ≤ T := Nat.sub_le T 1
  have hd : (V * (R + 1)) ^ 2 ≤ (V * (R + 1)) ^ 3 := sq_le_cube_nat (V * (R + 1))
  nlinarith

/-- Non-asymptotic `T^2` speedup upper bound comparing S-MNN against the dense exact solver. -/
theorem smnnSolveOps_speedup_le (T V R : ℕ) :
    T ^ 2 * smnnSolveOps T V R ≤ 8 * denseSolveOps T V R := by
  have h := Nat.mul_le_mul_left (T ^ 2) (smnnSolveOps_le T V R)
  have heq : T ^ 2 * (8 * T * (V * (R + 1)) ^ 3) = 8 * denseSolveOps T V R := by
    simp only [denseSolveOps_apply]; ring
  omega

/-- Lower bound establishing the matching `Ω(T^2)` speedup ratio between dense and S-MNN
solves. -/
theorem denseSolveOps_le_smnnSolveOps_mul (T V R : ℕ) :
    denseSolveOps T V R ≤ T ^ 2 * smnnSolveOps T V R := by
  simp only [denseSolveOps_apply, smnnSolveOps_apply, smnnDecomposeOps_apply,
    smnnSubstituteOps_apply]
  calc (T * (V * (R + 1))) ^ 3 = T ^ 2 * (T * (V * (R + 1)) ^ 3) := by ring
    _ ≤ T ^ 2 * (T * (V * (R + 1)) ^ 3 + (T - 1) * (3 * (V * (R + 1)) ^ 3) +
        (2 * (T - 1) * (V * (R + 1)) ^ 2 + 2 * T * (V * (R + 1)) ^ 2)) := by gcongr; omega

/-- Explicit `O(T V^3 R^3)` non-asymptotic operation bound for `1 ≤ R`. -/
theorem smnnSolveOps_le_cubic (T V R : ℕ) (hR : 1 ≤ R) :
    smnnSolveOps T V R ≤ 64 * T * V ^ 3 * R ^ 3 := by
  have h1 := smnnSolveOps_le T V R
  have hR2 : R + 1 ≤ 2 * R := by omega
  have hcube : (V * (R + 1)) ^ 3 ≤ 8 * V ^ 3 * R ^ 3 := by
    calc (V * (R + 1)) ^ 3 = V ^ 3 * (R + 1) ^ 3 := by ring
      _ ≤ V ^ 3 * (2 * R) ^ 3 := by gcongr
      _ = 8 * V ^ 3 * R ^ 3 := by ring
  nlinarith

/-- Explicit `O(T V^2 R^2)` non-asymptotic space bound for `1 ≤ R`. -/
theorem smnnSpace_le_quadratic (T V R : ℕ) (hR : 1 ≤ R) :
    smnnSpace T V R ≤ 8 * T * V ^ 2 * R ^ 2 := by
  have h1 := smnnSpace_le T V R
  have hR2 : R + 1 ≤ 2 * R := by omega
  have hsq : (V * (R + 1)) ^ 2 ≤ 4 * V ^ 2 * R ^ 2 := by
    calc (V * (R + 1)) ^ 2 = V ^ 2 * (R + 1) ^ 2 := by ring
      _ ≤ V ^ 2 * (2 * R) ^ 2 := by gcongr
      _ = 4 * V ^ 2 * R ^ 2 := by ring
  nlinarith

/-- Asymptotic linear time complexity `O(T)` of the S-MNN solver as `T → Filter.atTop`. -/
theorem smnnSolveOps_isBigO_time (V R : ℕ) :
    (fun T : ℕ ↦ (smnnSolveOps T V R : ℝ)) =O[Filter.atTop] (fun T : ℕ ↦ (T : ℝ)) := by
  refine IsBigO.of_bound ((8 * (V * (R + 1)) ^ 3 : ℕ) : ℝ)
    (Filter.Eventually.of_forall fun T ↦ ?_)
  rw [Real.norm_natCast, Real.norm_natCast]
  exact_mod_cast (by
    calc smnnSolveOps T V R ≤ 8 * T * (V * (R + 1)) ^ 3 := smnnSolveOps_le T V R
      _ = 8 * (V * (R + 1)) ^ 3 * T := by ring)

/-- Asymptotic linear space complexity `O(T)` of the S-MNN solver as `T → Filter.atTop`. -/
theorem smnnSpace_isBigO_time (V R : ℕ) :
    (fun T : ℕ ↦ (smnnSpace T V R : ℝ)) =O[Filter.atTop] (fun T : ℕ ↦ (T : ℝ)) := by
  refine IsBigO.of_bound ((2 * (V * (R + 1)) ^ 2 : ℕ) : ℝ)
    (Filter.Eventually.of_forall fun T ↦ ?_)
  rw [Real.norm_natCast, Real.norm_natCast]
  exact_mod_cast (by
    calc smnnSpace T V R ≤ 2 * T * (V * (R + 1)) ^ 2 := smnnSpace_le T V R
      _ = 2 * (V * (R + 1)) ^ 2 * T := by ring)

/-- Asymptotic cubic time complexity `O(T^3)` of the dense exact MNN solver. -/
theorem denseSolveOps_isBigO_time (V R : ℕ) :
    (fun T : ℕ ↦ (denseSolveOps T V R : ℝ)) =O[Filter.atTop] (fun T : ℕ ↦ (T : ℝ) ^ 3) := by
  refine IsBigO.of_bound (((V * (R + 1)) ^ 3 : ℕ) : ℝ) (Filter.Eventually.of_forall fun T ↦ ?_)
  rw [Real.norm_natCast, Real.norm_of_nonneg (by positivity)]
  have heq : (denseSolveOps T V R : ℝ) = ((V * (R + 1)) ^ 3 : ℕ) * (T : ℝ) ^ 3 := by
    simp only [denseSolveOps_apply]; push_cast; ring
  rw [heq]

/-- Asymptotic quadratic space complexity `O(T^2)` of the dense exact MNN solver. -/
theorem denseSolveSpace_isBigO_time (V R : ℕ) :
    (fun T : ℕ ↦ (denseSolveSpace T V R : ℝ)) =O[Filter.atTop] (fun T : ℕ ↦ (T : ℝ) ^ 2) := by
  refine IsBigO.of_bound (((V * (R + 1)) ^ 2 : ℕ) : ℝ) (Filter.Eventually.of_forall fun T ↦ ?_)
  rw [Real.norm_natCast, Real.norm_of_nonneg (by positivity)]
  have heq : (denseSolveSpace T V R : ℝ) = ((V * (R + 1)) ^ 2 : ℕ) * (T : ℝ) ^ 2 := by
    simp only [denseSolveSpace_apply]; push_cast; ring
  rw [heq]

/-- Exact `Θ(T^2)` speedup equivalence between S-MNN and the dense exact MNN solver. -/
theorem smnnSolveOps_speedup_isTheta_time (V R : ℕ) :
    (fun T : ℕ ↦ (T : ℝ) ^ 2 * (smnnSolveOps T V R : ℝ)) =Θ[Filter.atTop]
      (fun T : ℕ ↦ (denseSolveOps T V R : ℝ)) := by
  refine IsBigO.antisymm ?_ ?_
  · refine IsBigO.of_bound 8 (Filter.Eventually.of_forall fun T ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_natCast]
    exact_mod_cast smnnSolveOps_speedup_le T V R
  · refine IsBigO.of_bound 1 (Filter.Eventually.of_forall fun T ↦ ?_)
    rw [one_mul, Real.norm_natCast, Real.norm_of_nonneg (by positivity)]
    exact_mod_cast denseSolveOps_le_smnnSolveOps_mul T V R

/-- Tight `Θ(T)` space scaling of the S-MNN solver for any `1 ≤ V`. -/
theorem smnnSpace_isTheta_time {V : ℕ} (hV : 1 ≤ V) (R : ℕ) :
    (fun T : ℕ ↦ (smnnSpace T V R : ℝ)) =Θ[Filter.atTop] (fun T : ℕ ↦ (T : ℝ)) := by
  refine IsBigO.antisymm (smnnSpace_isBigO_time V R) ?_
  refine IsBigO.of_bound 1 (Filter.Eventually.of_forall fun T ↦ ?_)
  rw [one_mul, Real.norm_natCast, Real.norm_natCast]
  have hd : 1 ≤ (V * (R + 1)) ^ 2 := by
    have : 1 ≤ V * (R + 1) := Nat.mul_pos hV (Nat.succ_pos R)
    nlinarith
  have hle : T ≤ smnnSpace T V R := by simp only [smnnSpace_apply]; nlinarith
  exact_mod_cast hle

/-! ### Part 2: Block-Tridiagonal Sparsity and Nonzero Block Fraction -/

/-- The finset of block coordinates `(t₁, t₂) ∈ Fin T × Fin T` inside the tridiagonal band. -/
def bandBlocks (T : ℕ) : Finset (Fin T × Fin T) :=
  Finset.univ.filter (fun p ↦ p.1.1 ≤ p.2.1 + 1 ∧ p.2.1 ≤ p.1.1 + 1)

/-- Definitional equation for `bandBlocks`. -/
theorem bandBlocks_def :
    bandBlocks = fun T : ℕ ↦
      Finset.univ.filter (fun p : Fin T × Fin T ↦ p.1.1 ≤ p.2.1 + 1 ∧ p.2.1 ≤ p.1.1 + 1) := by
  rfl

/-- Applied formula for `bandBlocks`. -/
@[simp]
theorem bandBlocks_apply (T : ℕ) :
    bandBlocks T =
      Finset.univ.filter (fun p : Fin T × Fin T ↦ p.1.1 ≤ p.2.1 + 1 ∧ p.2.1 ≤ p.1.1 + 1) := by
  rfl

/-- The finset of block coordinates `(t₁, t₂) ∈ Fin T × Fin T` outside the tridiagonal band. -/
def offBandBlocks (T : ℕ) : Finset (Fin T × Fin T) :=
  Finset.univ.filter (fun p ↦ p.1.1 + 2 ≤ p.2.1 ∨ p.2.1 + 2 ≤ p.1.1)

/-- Definitional equation for `offBandBlocks`. -/
theorem offBandBlocks_def :
    offBandBlocks = fun T : ℕ ↦
      Finset.univ.filter (fun p : Fin T × Fin T ↦ p.1.1 + 2 ≤ p.2.1 ∨ p.2.1 + 2 ≤ p.1.1) := by
  rfl

/-- Applied formula for `offBandBlocks`. -/
@[simp]
theorem offBandBlocks_apply (T : ℕ) :
    offBandBlocks T =
      Finset.univ.filter (fun p : Fin T × Fin T ↦ p.1.1 + 2 ≤ p.2.1 ∨ p.2.1 + 2 ≤ p.1.1) := by
  rfl

private lemma sum_fin_lt_sub_one (T k : ℕ) (hk : k ≤ T) :
    (∑ i : Fin T, if i.1 + 2 ≤ k then 1 else 0) = k - 1 := by
  induction T generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    simp
  | succ T ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rcases le_or_gt k T with hle | hgt
    · rw [ih k hle]
      have h2 : ¬(T + 2 ≤ k) := by omega
      simp [h2]
    · have hk1 : k = T + 1 := by omega
      subst hk1
      have hall : ∀ x : Fin T, x.1 + 2 ≤ T + 1 := fun x ↦ by have := x.isLt; omega
      have h2 : ¬(T + 2 ≤ T + 1) := by omega
      simp [hall, h2]

private lemma two_mul_sum_fin_sub_one (T : ℕ) :
    2 * ∑ y : Fin T, (y.1 - 1) = (T - 1) * (T - 2) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [mul_add, ih]
    rcases T with _ | _ | T
    · simp
    · simp
    · have h1 : T + 1 + 1 - 1 = T + 1 := by omega
      have h2 : T + 1 + 1 - 2 = T := by omega
      have h3 : T + 1 + 1 + 1 - 1 = T + 2 := by omega
      have h4 : T + 1 + 1 + 1 - 2 = T + 1 := by omega
      rw [h1, h2, h3, h4]
      ring

private lemma card_upperOffBandBlocks (T : ℕ) :
    2 * (Finset.univ.filter (fun p : Fin T × Fin T ↦ p.1.1 + 2 ≤ p.2.1)).card =
      (T - 1) * (T - 2) := by
  rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
  have hswap : (∑ y : Fin T, ∑ x : Fin T, if x.1 + 2 ≤ y.1 then 1 else 0) =
      ∑ y : Fin T, (y.1 - 1) :=
    Finset.sum_congr rfl fun y _ ↦ sum_fin_lt_sub_one T y.1 y.isLt.le
  rw [hswap, two_mul_sum_fin_sub_one]

/-- Exact count of block entries outside the block-tridiagonal band in a `T × T` block matrix. -/
theorem card_offBandBlocks (T : ℕ) : (offBandBlocks T).card = (T - 1) * (T - 2) := by
  simp only [offBandBlocks_apply]
  let U : Finset (Fin T × Fin T) := Finset.univ.filter (fun p ↦ p.1.1 + 2 ≤ p.2.1)
  let L : Finset (Fin T × Fin T) := Finset.univ.filter (fun p ↦ p.2.1 + 2 ≤ p.1.1)
  have hpart : Finset.univ.filter (fun p : Fin T × Fin T ↦
      p.1.1 + 2 ≤ p.2.1 ∨ p.2.1 + 2 ≤ p.1.1) = U ∪ L := by ext p; simp [U, L]
  have hdisj : Disjoint U L := Finset.disjoint_left.mpr fun p hpU hpL ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, U, L] at hpU hpL; omega
  have hswap : L.card = U.card := by
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) (fun p hp ↦ by simpa [U, L] using hp)
      (fun p q _ _ hpq ↦ Prod.ext (congrArg Prod.snd hpq) (congrArg Prod.fst hpq))
      (fun p hp ↦ ⟨(p.2, p.1), by simpa [U, L] using hp, by ext <;> rfl⟩)
  rw [hpart, Finset.card_union_of_disjoint hdisj, hswap, ← two_mul]
  exact card_upperOffBandBlocks T

private lemma card_bandBlocks_add_offBandBlocks (T : ℕ) :
    (bandBlocks T).card + (offBandBlocks T).card = T ^ 2 := by
  have hdisj : Disjoint (bandBlocks T) (offBandBlocks T) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [bandBlocks_apply, offBandBlocks_apply, Finset.mem_filter, Finset.mem_univ,
      true_and] at hp1 hp2
    omega
  have hunion : bandBlocks T ∪ offBandBlocks T = Finset.univ := by
    ext p
    simp only [Finset.mem_union, bandBlocks_apply, offBandBlocks_apply, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]
    omega
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, sq]

/-- Exact count of block entries inside the block-tridiagonal band in a `T × T` block matrix. -/
theorem card_bandBlocks (T : ℕ) : (bandBlocks T).card = 3 * T - 2 := by
  have hsum := card_bandBlocks_add_offBandBlocks T
  rw [card_offBandBlocks] at hsum
  rcases T with _ | _ | T
  · simp at hsum ⊢
  · simp at hsum ⊢
  · have h1 : (T + 1 + 1 - 1) * (T + 1 + 1 - 2) = (T + 1) * T := rfl
    have h2 : 3 * (T + 1 + 1) - 2 = 3 * T + 4 := by omega
    rw [h1] at hsum; rw [h2]; nlinarith

/-- Exact count of scalar entries outside the block-tridiagonal band in a `(T * d) × (T * d)`
matrix partitioned into `T × T` blocks of size `d × d`. -/
theorem card_offBandEntries (T d : ℕ) :
    (Finset.univ.filter (fun p : (Fin T × Fin d) × (Fin T × Fin d) ↦
      p.1.1.1 + 2 ≤ p.2.1.1 ∨ p.2.1.1 + 2 ≤ p.1.1.1)).card = (T - 1) * (T - 2) * d ^ 2 := by
  have hbij : (Finset.univ.filter (fun p : (Fin T × Fin d) × (Fin T × Fin d) ↦
      p.1.1.1 + 2 ≤ p.2.1.1 ∨ p.2.1.1 + 2 ≤ p.1.1.1)).card =
      (offBandBlocks T ×ˢ (Finset.univ : Finset (Fin d × Fin d))).card := by
    refine Finset.card_bij (fun p _ ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2)))
      (fun p hp ↦ by simpa [offBandBlocks_apply] using hp)
      (fun p q _ _ hpq ↦ by
        simp only [Prod.mk.injEq] at hpq
        ext <;> simp [hpq.1.1, hpq.1.2, hpq.2.1, hpq.2.2])
      (fun q hq ↦ ⟨((q.1.1, q.2.1), (q.1.2, q.2.2)), by simpa [offBandBlocks_apply] using hq,
        by ext <;> rfl⟩)
  rw [hbij, Finset.card_product, card_offBandBlocks]; simp [sq]

/-- Every block-tridiagonal matrix vanishes on all `(T - 1) * (T - 2) * d^2` off-band scalar
entries. -/
theorem isBlockTridiagonal_eq_zero_on_offBand {T d : ℕ}
    {M : Matrix (Fin T × Fin d) (Fin T × Fin d) ℝ}
    (hM : (M.submatrix (Equiv.sigmaEquivProd (Fin T) (Fin d))
      (Equiv.sigmaEquivProd (Fin T) (Fin d))).IsBlockTridiagonal Fin.val)
    {p : (Fin T × Fin d) × (Fin T × Fin d)}
    (hp : p ∈ Finset.univ.filter (fun p : (Fin T × Fin d) × (Fin T × Fin d) ↦
      p.1.1.1 + 2 ≤ p.2.1.1 ∨ p.2.1.1 + 2 ≤ p.1.1.1)) :
    M p.1 p.2 = 0 := by
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  have hdist : 1 < Nat.dist p.1.1.1 p.2.1.1 := by
    rcases hp with h | h <;> rw [Nat.dist_eq_max_sub_min] <;> omega
  simpa [Matrix.submatrix_apply] using hM p.1.1 p.2.1 p.1.2 p.2.2 hdist

/-- Fraction of `T × T` blocks lying inside the block-tridiagonal band. -/
noncomputable def nonZeroBlockFrac (T : ℕ) : ℝ := ((bandBlocks T).card : ℝ) / (T : ℝ) ^ 2

/-- Definitional equation for `nonZeroBlockFrac`. -/
theorem nonZeroBlockFrac_def :
    nonZeroBlockFrac = fun T : ℕ ↦ ((bandBlocks T).card : ℝ) / (T : ℝ) ^ 2 := by rfl

/-- Applied formula for `nonZeroBlockFrac`. -/
@[simp]
theorem nonZeroBlockFrac_apply (T : ℕ) :
    nonZeroBlockFrac T = ((bandBlocks T).card : ℝ) / (T : ℝ) ^ 2 := by rfl

/-- For `1 ≤ T`, at most a `3 / T` fraction of blocks lie in the block-tridiagonal band. -/
theorem nonZeroBlockFrac_le (T : ℕ) (hT : 1 ≤ T) : nonZeroBlockFrac T ≤ 3 / (T : ℝ) := by
  simp only [nonZeroBlockFrac_apply, card_bandBlocks]
  have hTp : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hle : ((3 * T - 2 : ℕ) : ℝ) ≤ 3 * (T : ℝ) := by exact_mod_cast Nat.sub_le (3 * T) 2
  calc ((3 * T - 2 : ℕ) : ℝ) / (T : ℝ) ^ 2 ≤ (3 * (T : ℝ)) / (T : ℝ) ^ 2 := by gcongr
    _ = 3 / (T : ℝ) := by field_simp

/-- The complementary fraction of off-band zero blocks equals `(T - 1)(T - 2) / T^2` for `1 ≤ T`.
-/
theorem one_sub_nonZeroBlockFrac (T : ℕ) (hT : 1 ≤ T) :
    1 - nonZeroBlockFrac T = ((offBandBlocks T).card : ℝ) / (T : ℝ) ^ 2 := by
  simp only [nonZeroBlockFrac_apply]
  have hTp : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hcardR : ((bandBlocks T).card : ℝ) + ((offBandBlocks T).card : ℝ) = (T : ℝ) ^ 2 := by
    exact_mod_cast card_bandBlocks_add_offBandBlocks T
  rw [eq_div_iff (pow_ne_zero 2 hTp.ne'), sub_mul, one_mul,
    div_mul_cancel₀ _ (pow_ne_zero 2 hTp.ne')]
  linarith

/-- The nonzero block fraction of a block-tridiagonal matrix is `O(1 / T)` as `T → Filter.atTop`.
-/
theorem nonZeroBlockFrac_isBigO :
    nonZeroBlockFrac =O[Filter.atTop] (fun T : ℕ ↦ (1 : ℝ) / (T : ℝ)) := by
  refine IsBigO.of_bound 3 (Filter.eventually_atTop.mpr ⟨1, fun T hT ↦ ?_⟩)
  have hTp : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hnn : 0 ≤ nonZeroBlockFrac T := by simp only [nonZeroBlockFrac_apply]; positivity
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (by positivity)]
  calc nonZeroBlockFrac T ≤ 3 / (T : ℝ) := nonZeroBlockFrac_le T hT
    _ = 3 * ((1 : ℝ) / (T : ℝ)) := by ring

/-- Consequently, the fraction of guaranteed-zero blocks satisfies
`1 - nonZeroBlockFrac T = 1 + O(1 / T)`. -/
theorem zeroBlockFrac_sub_one_isBigO :
    (fun T : ℕ ↦ (1 - nonZeroBlockFrac T) - 1) =O[Filter.atTop]
      (fun T : ℕ ↦ (1 : ℝ) / (T : ℝ)) := by
  have h : (fun T : ℕ ↦ (1 - nonZeroBlockFrac T) - 1) = fun T : ℕ ↦ -nonZeroBlockFrac T := by
    ext T; ring
  rw [h]
  exact nonZeroBlockFrac_isBigO.neg_left

end Papers.arxiv_2410_06074

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiwei Cao, Hongfei Zhu, Yuping Zhao, Dou
   Li, "Nonuniform Quantized Decoder for Polar Codes with Minimum Distortion Quantizer",
   arXiv:2011.07202 (v1), https://arxiv.org/abs/2011.07202v1. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Logic.Equiv.Fin.Basic
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.Matrix

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polar Codes, Successive Cancellation, and List Decoding

This file formalizes Section II (Preliminaries) of *Nonuniform Quantized Decoder for Polar Codes
with Minimum Distortion Quantizer* (`arXiv:2011.07202v1`), establishing Arikan's polarization
kernel and Kronecker generator matrices, polar encoding and linear code dimension, exact
message-bit log-likelihood ratios, min-sum processing functions, recursive successive cancellation
(SC) decoding, and successive cancellation list (SCL) path metrics and pruning.

## Main declarations

* `polarKernel`, `finTwoPowSuccEquiv`, `leftHalfIdx`, `rightHalfIdx`, `polarGeneratorMatrix`,
  `polarGeneratorMatrix_mul_self`, `det_polarGeneratorMatrix`: polarization kernel $F_2$,
  recursive Kronecker generator matrix $G_N = F_2^{\otimes n}$, block structure, and involutivity.
* `polarEncode`, `polarEncode_involutive`, `polarEncode_succ_left`, `polarEncode_succ_right`,
  `polarCodeSet`, `zeroFrozenPolarCode`, `finrank_zeroFrozenPolarCode`, `card_polarCodeSet`:
  polar encoding, Plotkin recursion, and the $(N, K)$ polar code on `TauCeti.LinearCode`.
* `bmcBlockLikelihood`, `channelLLR`, `bmcMessageLLR`, `bmcBit0LLR`, `bmcBit1LLR`,
  `bmcBit0LLR_eq_log`, `bmcBit1LLR_eq_polarG`, `polarF`, `polarG`: channel block likelihoods,
  exact message-bit LLRs, $n = 1$ LLR polarization, and min-sum functions.
* `scHardDecision`, `quantizedSCDecode`, `scDecode`, `scDecode_frozen`, `scDecode_succ_eq`,
  `preferredBit`, `sclPathMetricStep`, `sclPathMetric`, `sclPruneIndices`,
  `sclPrune_preserves_min`: SC decoding, SCL path metrics, and minimum-preserving list pruning.

## Source correspondence

* Section II-A, Eq. (1) (`CL.tex`, lines 56–68): `polarKernel`, `polarGeneratorMatrix`,
  `polarEncode`, `polarCodeSet`, `zeroFrozenPolarCode`.
* Section II-B, Eqs. (2)–(5) (`CL.tex`, lines 70–88): `bmcBlockLikelihood`, `bmcMessageLLR`,
  `bmcBit0LLR_eq_log`, `bmcBit1LLR_eq_polarG`, `polarF`, `polarG`, `scHardDecision`,
  `quantizedSCDecode`, `scDecode`.
* Section II-C, Eq. (6) (`CL.tex`, lines 90–102): `preferredBit`, `sclPathMetricStep`,
  `sclPathMetric`, `sclPruneIndices`, `sclPrune_preserves_min`.

## Formalization Notes

* Eq. (3) (`CL.tex`, line 77) writes `\alpha_{i, j + N/2^i}` inside the second `sign` factor
  where `\alpha_{i-1, j + N/2^i}` is intended (matching `\min`); `polarF` uses stage `i - 1`.
* Eq. (5) (`CL.tex`, lines 84–87) writes `0` when `\alpha < 0` on non-frozen bits, inverting
  Eqs. (2) and (6); `scHardDecision` uses `\hat{u}_i = 1` iff `\alpha < 0` on information bits
  and returns `frozenBit` on frozen positions.
-/

@[expose] public section

namespace Papers.arxiv_2011_07202

open Matrix
open scoped Kronecker

/-! ### Polarization Kernel and Kronecker Generator Matrix -/

/-- The `2 × 2` binary Arikan polarization kernel over `ZMod 2`. -/
def polarKernel : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 0 else 1

/-- Unfolding definition of `polarKernel`. -/
theorem polarKernel_def :
    polarKernel = Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 0 else 1 := rfl

/-- Entrywise evaluation of `polarKernel`. -/
@[simp, grind =]
theorem polarKernel_apply (i j : Fin 2) :
    polarKernel i j = if i = 0 ∧ j = 1 then 0 else 1 := rfl

/-- The polarization kernel is involutive over `ZMod 2`. -/
theorem polarKernel_mul_self : polarKernel * polarKernel = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, polarKernel_apply, Matrix.one_apply] <;> decide

/-- The polarization kernel has determinant `1`. -/
theorem det_polarKernel : polarKernel.det = 1 := by
  rw [Matrix.det_fin_two]; decide

/-- Equivalence splitting `Fin (2 ^ (n + 1))` into block pair `Fin 2 × Fin (2 ^ n)`. -/
def finTwoPowSuccEquiv (n : ℕ) : Fin 2 × Fin (2 ^ n) ≃ Fin (2 ^ (n + 1)) :=
  finProdFinEquiv.trans (finCongr (by ring))

/-- Unfolding definition of `finTwoPowSuccEquiv`. -/
theorem finTwoPowSuccEquiv_def (n : ℕ) :
    finTwoPowSuccEquiv n = finProdFinEquiv.trans (finCongr (by ring)) := rfl

/-- Evaluation of `finTwoPowSuccEquiv`. -/
theorem finTwoPowSuccEquiv_apply (n : ℕ) (p : Fin 2 × Fin (2 ^ n)) :
    finTwoPowSuccEquiv n p = finCongr (by ring) (finProdFinEquiv p) := rfl

/-- Left-half coordinate embedding of `Fin (2 ^ n)` into `Fin (2 ^ (n + 1))`. -/
def leftHalfIdx (n : ℕ) : Fin (2 ^ n) ↪ Fin (2 ^ (n + 1)) where
  toFun j := finTwoPowSuccEquiv n (0, j)
  inj' _ _ h := congrArg Prod.snd ((finTwoPowSuccEquiv n).injective h)

/-- Unfolding definition of `leftHalfIdx`. -/
theorem leftHalfIdx_def (n : ℕ) :
    (leftHalfIdx n : Fin (2 ^ n) → Fin (2 ^ (n + 1))) =
      fun j ↦ finTwoPowSuccEquiv n (0, j) := rfl

/-- Application formula for `leftHalfIdx`. -/
@[simp, grind =]
theorem leftHalfIdx_apply (n : ℕ) (j : Fin (2 ^ n)) :
    leftHalfIdx n j = finTwoPowSuccEquiv n (0, j) := rfl

/-- Right-half coordinate embedding of `Fin (2 ^ n)` into `Fin (2 ^ (n + 1))`. -/
def rightHalfIdx (n : ℕ) : Fin (2 ^ n) ↪ Fin (2 ^ (n + 1)) where
  toFun j := finTwoPowSuccEquiv n (1, j)
  inj' _ _ h := congrArg Prod.snd ((finTwoPowSuccEquiv n).injective h)

/-- Unfolding definition of `rightHalfIdx`. -/
theorem rightHalfIdx_def (n : ℕ) :
    (rightHalfIdx n : Fin (2 ^ n) → Fin (2 ^ (n + 1))) =
      fun j ↦ finTwoPowSuccEquiv n (1, j) := rfl

/-- Application formula for `rightHalfIdx`. -/
@[simp, grind =]
theorem rightHalfIdx_apply (n : ℕ) (j : Fin (2 ^ n)) :
    rightHalfIdx n j = finTwoPowSuccEquiv n (1, j) := rfl

/-- Underlying natural-number value of `leftHalfIdx n j`. -/
theorem leftHalfIdx_val (n : ℕ) (j : Fin (2 ^ n)) : (leftHalfIdx n j : ℕ) = j.1 := by
  rw [leftHalfIdx_apply, finTwoPowSuccEquiv_apply]; simp

/-- Underlying natural-number value of `rightHalfIdx n j`. -/
theorem rightHalfIdx_val (n : ℕ) (j : Fin (2 ^ n)) : (rightHalfIdx n j : ℕ) = j.1 + 2 ^ n := by
  rw [rightHalfIdx_apply, finTwoPowSuccEquiv_apply]; simp

/-- Left-half and right-half indices are always distinct. -/
theorem leftHalfIdx_ne_rightHalfIdx (n : ℕ) (i j : Fin (2 ^ n)) :
    leftHalfIdx n i ≠ rightHalfIdx n j := by
  intro h
  rw [leftHalfIdx_apply, rightHalfIdx_apply] at h
  have h01 : (0 : Fin 2) = 1 := congrArg Prod.fst ((finTwoPowSuccEquiv n).injective h)
  exact absurd h01 (by decide)

/-- The `n`-th Kronecker power generator matrix of dimension `2^n × 2^n`. -/
def polarGeneratorMatrix : (n : ℕ) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2)
  | 0 => 1
  | n + 1 =>
    Matrix.reindex (finTwoPowSuccEquiv n) (finTwoPowSuccEquiv n)
      (polarKernel ⊗ₖ polarGeneratorMatrix n)

/-- Base case of `polarGeneratorMatrix` at `n = 0`. -/
@[simp, grind =]
theorem polarGeneratorMatrix_zero : polarGeneratorMatrix 0 = 1 := rfl

/-- Recursive Kronecker-product characterization of `polarGeneratorMatrix (n + 1)`. -/
theorem polarGeneratorMatrix_succ_eq_kronecker (n : ℕ) :
    polarGeneratorMatrix (n + 1) =
      Matrix.reindex (finTwoPowSuccEquiv n) (finTwoPowSuccEquiv n)
        (polarKernel ⊗ₖ polarGeneratorMatrix n) := rfl

/-- Top-left block of `polarGeneratorMatrix (n + 1)` equals `polarGeneratorMatrix n`. -/
theorem polarGeneratorMatrix_succ_left_left (n : ℕ) (i j : Fin (2 ^ n)) :
    polarGeneratorMatrix (n + 1) (leftHalfIdx n i) (leftHalfIdx n j) =
      polarGeneratorMatrix n i j := by
  simp [polarGeneratorMatrix_succ_eq_kronecker]

/-- Top-right block of `polarGeneratorMatrix (n + 1)` vanishes. -/
theorem polarGeneratorMatrix_succ_left_right (n : ℕ) (i j : Fin (2 ^ n)) :
    polarGeneratorMatrix (n + 1) (leftHalfIdx n i) (rightHalfIdx n j) = 0 := by
  simp [polarGeneratorMatrix_succ_eq_kronecker]

/-- Bottom-left block of `polarGeneratorMatrix (n + 1)` equals `polarGeneratorMatrix n`. -/
theorem polarGeneratorMatrix_succ_right_left (n : ℕ) (i j : Fin (2 ^ n)) :
    polarGeneratorMatrix (n + 1) (rightHalfIdx n i) (leftHalfIdx n j) =
      polarGeneratorMatrix n i j := by
  simp [polarGeneratorMatrix_succ_eq_kronecker]

/-- Bottom-right block of `polarGeneratorMatrix (n + 1)` equals `polarGeneratorMatrix n`. -/
theorem polarGeneratorMatrix_succ_right_right (n : ℕ) (i j : Fin (2 ^ n)) :
    polarGeneratorMatrix (n + 1) (rightHalfIdx n i) (rightHalfIdx n j) =
      polarGeneratorMatrix n i j := by
  simp [polarGeneratorMatrix_succ_eq_kronecker]

/-- Every polar generator matrix is involutive. -/
theorem polarGeneratorMatrix_mul_self (n : ℕ) :
    polarGeneratorMatrix n * polarGeneratorMatrix n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [polarGeneratorMatrix_succ_eq_kronecker, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
      ← Matrix.mul_kronecker_mul, polarKernel_mul_self, ih, Matrix.one_kronecker_one,
      Matrix.submatrix_one_equiv]

/-- Every polar generator matrix is a unit in the matrix ring. -/
theorem isUnit_polarGeneratorMatrix (n : ℕ) : IsUnit (polarGeneratorMatrix n) :=
  ⟨⟨polarGeneratorMatrix n, polarGeneratorMatrix n,
    polarGeneratorMatrix_mul_self n, polarGeneratorMatrix_mul_self n⟩, rfl⟩

/-- Every polar generator matrix has determinant `1` over `ZMod 2`. -/
theorem det_polarGeneratorMatrix (n : ℕ) : (polarGeneratorMatrix n).det = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [polarGeneratorMatrix_succ_eq_kronecker, Matrix.det_reindex_self, Matrix.det_kronecker,
      det_polarKernel, ih, one_pow, one_pow, mul_one]

/-! ### Polar Encoding and `(N, K)` Polar Codes -/

/-- Polar encoding `u ↦ u ᵥ* polarGeneratorMatrix n`. -/
def polarEncode (n : ℕ) (u : Fin (2 ^ n) → ZMod 2) : Fin (2 ^ n) → ZMod 2 :=
  u ᵥ* polarGeneratorMatrix n

/-- Unfolding definition of `polarEncode`. -/
theorem polarEncode_def (n : ℕ) :
    polarEncode n = fun u ↦ u ᵥ* polarGeneratorMatrix n := rfl

/-- Coordinate application of `polarEncode`. -/
@[simp, grind =]
theorem polarEncode_apply (n : ℕ) (u : Fin (2 ^ n) → ZMod 2) (j : Fin (2 ^ n)) :
    polarEncode n u j = (u ᵥ* polarGeneratorMatrix n) j := rfl

/-- Polar encoding is involutive. -/
theorem polarEncode_involutive (n : ℕ) (u : Fin (2 ^ n) → ZMod 2) :
    polarEncode n (polarEncode n u) = u := by
  simp only [polarEncode_def, Matrix.vecMul_vecMul, polarGeneratorMatrix_mul_self,
    Matrix.vecMul_one]

/-- Polar encoding is injective. -/
theorem polarEncode_injective (n : ℕ) : Function.Injective (polarEncode n) := by
  intro u v h
  have h' := congrArg (polarEncode n) h
  rwa [polarEncode_involutive, polarEncode_involutive] at h'

/-- Polar encoding is `ZMod 2`-additive. -/
theorem polarEncode_add (n : ℕ) (u v : Fin (2 ^ n) → ZMod 2) :
    polarEncode n (u + v) = polarEncode n u + polarEncode n v := by
  simp [polarEncode_def, Matrix.add_vecMul]

/-- Plotkin left-half recursion for `polarEncode (n + 1)`. -/
theorem polarEncode_succ_left (n : ℕ) (u : Fin (2 ^ (n + 1)) → ZMod 2) (j : Fin (2 ^ n)) :
    polarEncode (n + 1) u (leftHalfIdx n j) =
      polarEncode n (fun i ↦ u (leftHalfIdx n i) + u (rightHalfIdx n i)) j := by
  simp only [polarEncode_apply, Matrix.vecMul, dotProduct]
  rw [Fintype.sum_equiv (finTwoPowSuccEquiv n).symm _
    (fun p ↦ u (finTwoPowSuccEquiv n p) *
      polarGeneratorMatrix (n + 1) (finTwoPowSuccEquiv n p) (leftHalfIdx n j))
    (fun _ ↦ by simp), Fintype.sum_prod_type, Fin.sum_univ_two]
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change u (leftHalfIdx n i) * polarGeneratorMatrix (n + 1) (leftHalfIdx n i) (leftHalfIdx n j) +
      u (rightHalfIdx n i) * polarGeneratorMatrix (n + 1) (rightHalfIdx n i) (leftHalfIdx n j) =
    (u (leftHalfIdx n i) + u (rightHalfIdx n i)) * polarGeneratorMatrix n i j
  rw [polarGeneratorMatrix_succ_left_left, polarGeneratorMatrix_succ_right_left, add_mul]

/-- Plotkin right-half recursion for `polarEncode (n + 1)`. -/
theorem polarEncode_succ_right (n : ℕ) (u : Fin (2 ^ (n + 1)) → ZMod 2) (j : Fin (2 ^ n)) :
    polarEncode (n + 1) u (rightHalfIdx n j) =
      polarEncode n (fun i ↦ u (rightHalfIdx n i)) j := by
  simp only [polarEncode_apply, Matrix.vecMul, dotProduct]
  rw [Fintype.sum_equiv (finTwoPowSuccEquiv n).symm _
    (fun p ↦ u (finTwoPowSuccEquiv n p) *
      polarGeneratorMatrix (n + 1) (finTwoPowSuccEquiv n p) (rightHalfIdx n j))
    (fun _ ↦ by simp), Fintype.sum_prod_type, Fin.sum_univ_two]
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change u (leftHalfIdx n i) * polarGeneratorMatrix (n + 1) (leftHalfIdx n i) (rightHalfIdx n j) +
      u (rightHalfIdx n i) *
        polarGeneratorMatrix (n + 1) (rightHalfIdx n i) (rightHalfIdx n j) =
    u (rightHalfIdx n i) * polarGeneratorMatrix n i j
  rw [polarGeneratorMatrix_succ_left_right, polarGeneratorMatrix_succ_right_right, mul_zero,
    zero_add]

private theorem polarEncode_zero (u : Fin 1 → ZMod 2) : polarEncode 0 u = u := by
  simp [polarEncode_def]

private theorem polarEncode_one (u : Fin 2 → ZMod 2) : polarEncode 1 u = ![u 0 + u 1, u 1] := by
  have hl0 : leftHalfIdx 0 0 = (0 : Fin 2) := Fin.ext (by rw [leftHalfIdx_val]; rfl)
  have hr0 : rightHalfIdx 0 0 = (1 : Fin 2) := Fin.ext (by rw [rightHalfIdx_val]; rfl)
  ext i
  fin_cases i <;> dsimp only
  · change polarEncode 1 u (leftHalfIdx 0 0) = _
    rw [polarEncode_succ_left]; simp [hl0, hr0]
  · change polarEncode 1 u (rightHalfIdx 0 0) = _
    rw [polarEncode_succ_right]; simp [hr0]

/-- The `(N, K)` polar code set with information set `infoSet` and frozen values `frozenVal`. -/
def polarCodeSet (n : ℕ) (infoSet : Finset (Fin (2 ^ n)))
    (frozenVal : Fin (2 ^ n) → ZMod 2) : Set (Fin (2 ^ n) → ZMod 2) :=
  {x | ∃ u, (∀ i ∉ infoSet, u i = frozenVal i) ∧ polarEncode n u = x}

/-- Unfolding definition of `polarCodeSet`. -/
theorem polarCodeSet_def (n : ℕ) (infoSet : Finset (Fin (2 ^ n)))
    (frozenVal : Fin (2 ^ n) → ZMod 2) :
    polarCodeSet n infoSet frozenVal =
      {x | ∃ u, (∀ i ∉ infoSet, u i = frozenVal i) ∧ polarEncode n u = x} := rfl

/-- Membership characterization for `polarCodeSet`. -/
@[simp, grind =]
theorem mem_polarCodeSet_iff {n : ℕ} {infoSet : Finset (Fin (2 ^ n))}
    {frozenVal x : Fin (2 ^ n) → ZMod 2} :
    x ∈ polarCodeSet n infoSet frozenVal ↔
      ∃ u, (∀ i ∉ infoSet, u i = frozenVal i) ∧ polarEncode n u = x := Iff.rfl

/-- The zero-frozen polar code as a binary `TauCeti.LinearCode`. -/
def zeroFrozenPolarCode (n : ℕ) (infoSet : Finset (Fin (2 ^ n))) :
    TauCeti.LinearCode (ZMod 2) (Fin (2 ^ n)) :=
  ((polarGeneratorMatrix n).submatrix ((↑) : infoSet → Fin (2 ^ n)) id).generatedBy

/-- Unfolding definition of `zeroFrozenPolarCode`. -/
theorem zeroFrozenPolarCode_def (n : ℕ) (infoSet : Finset (Fin (2 ^ n))) :
    zeroFrozenPolarCode n infoSet =
      ((polarGeneratorMatrix n).submatrix ((↑) : infoSet → Fin (2 ^ n)) id).generatedBy := rfl

/-- Membership characterization of `zeroFrozenPolarCode` via zero-frozen source vectors. -/
@[simp, grind =]
theorem mem_zeroFrozenPolarCode_iff {n : ℕ} {infoSet : Finset (Fin (2 ^ n))}
    {x : Fin (2 ^ n) → ZMod 2} :
    x ∈ zeroFrozenPolarCode n infoSet ↔
      ∃ u, (∀ i ∉ infoSet, u i = 0) ∧ polarEncode n u = x := by
  rw [zeroFrozenPolarCode_def, Matrix.mem_generatedBy_iff]
  constructor
  · rintro ⟨a, ha⟩
    let u : Fin (2 ^ n) → ZMod 2 := fun i ↦ if hi : i ∈ infoSet then a ⟨i, hi⟩ else 0
    refine ⟨u, fun i hi ↦ by simp [u, hi], ?_⟩
    rw [← ha]; ext j
    simp only [polarEncode_apply, Matrix.vecMul, dotProduct, Matrix.submatrix_apply, id_eq]
    have hcoe : (∑ i ∈ infoSet, u i * polarGeneratorMatrix n i j) =
        ∑ i : infoSet, u i.1 * polarGeneratorMatrix n i.1 j :=
      (Finset.sum_coe_sort infoSet fun i ↦ u i * polarGeneratorMatrix n i j).symm
    rw [← Finset.sum_subset (Finset.subset_univ infoSet) (fun i _ hi ↦ by simp [u, hi]), hcoe]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [u, i.2]
  · rintro ⟨u, hu, rfl⟩
    refine ⟨fun i ↦ u i.1, ?_⟩
    ext j
    simp only [polarEncode_apply, Matrix.vecMul, dotProduct, Matrix.submatrix_apply, id_eq]
    have hcoe : (∑ i ∈ infoSet, u i * polarGeneratorMatrix n i j) =
        ∑ i : infoSet, u i.1 * polarGeneratorMatrix n i.1 j :=
      (Finset.sum_coe_sort infoSet fun i ↦ u i * polarGeneratorMatrix n i j).symm
    rw [← hcoe]
    exact Finset.sum_subset (Finset.subset_univ infoSet) (fun i _ hi ↦ by simp [hu i hi])

/-- The dimension (`finrank`) of `zeroFrozenPolarCode n infoSet` equals `infoSet.card`. -/
theorem finrank_zeroFrozenPolarCode (n : ℕ) (infoSet : Finset (Fin (2 ^ n))) :
    Module.finrank (ZMod 2) (zeroFrozenPolarCode n infoSet) = infoSet.card := by
  let G := (polarGeneratorMatrix n).submatrix ((↑) : infoSet → Fin (2 ^ n)) id
  have hG : (zeroFrozenPolarCode n infoSet).IsGeneratorMatrix G :=
    Matrix.isGeneratorMatrix_generatedBy G
  have hli : LinearIndependent (ZMod 2) G.row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    let u : Fin (2 ^ n) → ZMod 2 := fun j ↦ if hj : j ∈ infoSet then c ⟨j, hj⟩ else 0
    have hsum : polarEncode n u = ∑ k : infoSet, c k • G.row k := by
      ext j
      simp only [polarEncode_apply, Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.row_apply]
      have hcoe : (∑ k ∈ infoSet, u k * polarGeneratorMatrix n k j) =
          ∑ k : infoSet, u k.1 * polarGeneratorMatrix n k.1 j :=
        (Finset.sum_coe_sort infoSet fun k ↦ u k * polarGeneratorMatrix n k j).symm
      rw [← Finset.sum_subset (Finset.subset_univ infoSet) (fun k _ hk ↦ by simp [u, hk]), hcoe]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [G, u, k.2]
    have henc : polarEncode n u = polarEncode n 0 := by rw [hsum, hc]; simp [polarEncode_def]
    simpa [u, i.2] using congrFun (polarEncode_injective n henc) i.1
  have hcard := TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent hG hli
  simpa [Fintype.card_coe] using hcard.symm

/-- The cardinality of `polarCodeSet n infoSet frozenVal` is `2 ^ infoSet.card`. -/
theorem card_polarCodeSet (n : ℕ) (infoSet : Finset (Fin (2 ^ n)))
    (frozenVal : Fin (2 ^ n) → ZMod 2) :
    (polarCodeSet n infoSet frozenVal).ncard = 2 ^ infoSet.card := by
  let e : (infoSet → ZMod 2) ≃ polarCodeSet n infoSet frozenVal :=
    { toFun := fun m ↦
        ⟨polarEncode n (fun i ↦ if hi : i ∈ infoSet then m ⟨i, hi⟩ else frozenVal i),
          ⟨fun i ↦ if hi : i ∈ infoSet then m ⟨i, hi⟩ else frozenVal i,
            fun i hi ↦ by simp [hi], rfl⟩⟩
      invFun := fun x i ↦ polarEncode n x.1 i.1
      left_inv := fun m ↦ by ext i; dsimp only; rw [polarEncode_involutive]; simp [i.2]
      right_inv := fun x ↦ by
        rcases x with ⟨_, u, hu, rfl⟩
        apply Subtype.ext; dsimp only; congr 1; ext i; rw [polarEncode_involutive]
        by_cases hi : i ∈ infoSet <;> simp [hi, hu] }
  rw [← Nat.card_coe_set_eq, Nat.card_congr e.symm, Nat.card_fun, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, ZMod.card, Fintype.card_coe]

/-! ### Exact Message-Bit LLRs and Min-Sum `f, g` Functions -/

/-- Block likelihood `∏ j, W (polarEncode n u j) (y j)` of input `u` on channel `W`. -/
def bmcBlockLikelihood (n : ℕ) {Y : Type*} (W : ZMod 2 → Y → ℝ)
    (y : Fin (2 ^ n) → Y) (u : Fin (2 ^ n) → ZMod 2) : ℝ :=
  ∏ j : Fin (2 ^ n), W (polarEncode n u j) (y j)

/-- Unfolding definition of `bmcBlockLikelihood`. -/
theorem bmcBlockLikelihood_def (n : ℕ) {Y : Type*} (W : ZMod 2 → Y → ℝ) (y : Fin (2 ^ n) → Y) :
    bmcBlockLikelihood n W y = fun u ↦ ∏ j : Fin (2 ^ n), W (polarEncode n u j) (y j) := rfl

/-- Evaluation of `bmcBlockLikelihood`. -/
@[simp, grind =]
theorem bmcBlockLikelihood_apply (n : ℕ) {Y : Type*} (W : ZMod 2 → Y → ℝ)
    (y : Fin (2 ^ n) → Y) (u : Fin (2 ^ n) → ZMod 2) :
    bmcBlockLikelihood n W y u = ∏ j : Fin (2 ^ n), W (polarEncode n u j) (y j) := rfl

/-- Channel log-likelihood ratio `ln (W 0 y / W 1 y)`. -/
noncomputable def channelLLR {Y : Type*} (W : ZMod 2 → Y → ℝ) (y : Y) : ℝ :=
  Real.log (W 0 y / W 1 y)

/-- Unfolding definition of `channelLLR`. -/
theorem channelLLR_def {Y : Type*} (W : ZMod 2 → Y → ℝ) :
    channelLLR W = fun y ↦ Real.log (W 0 y / W 1 y) := rfl

/-- Evaluation of `channelLLR`. -/
@[simp, grind =]
theorem channelLLR_apply {Y : Type*} (W : ZMod 2 → Y → ℝ) (y : Y) :
    channelLLR W y = Real.log (W 0 y / W 1 y) := rfl

/-- Exact message-bit LLR of bit `i` given prefix `uHat` for a memoryless channel `W`. -/
noncomputable def bmcMessageLLR (n : ℕ) {Y : Type*} (W : ZMod 2 → Y → ℝ)
    (y : Fin (2 ^ n) → Y) (i : Fin (2 ^ n)) (uHat : Fin i → ZMod 2) : ℝ :=
  Real.log
    ((∑ u : Fin (2 ^ n) → ZMod 2 with
        (∀ j : Fin i, u ⟨j.1, j.2.trans i.2⟩ = uHat j) ∧ u i = 0,
        bmcBlockLikelihood n W y u) /
     (∑ u : Fin (2 ^ n) → ZMod 2 with
        (∀ j : Fin i, u ⟨j.1, j.2.trans i.2⟩ = uHat j) ∧ u i = 1,
        bmcBlockLikelihood n W y u))

/-- Unfolding definition of `bmcMessageLLR`. -/
theorem bmcMessageLLR_def (n : ℕ) {Y : Type*} (W : ZMod 2 → Y → ℝ)
    (y : Fin (2 ^ n) → Y) (i : Fin (2 ^ n)) :
    bmcMessageLLR n W y i = fun uHat ↦ Real.log
      ((∑ u : Fin (2 ^ n) → ZMod 2 with
          (∀ j : Fin i, u ⟨j.1, j.2.trans i.2⟩ = uHat j) ∧ u i = 0,
          bmcBlockLikelihood n W y u) /
       (∑ u : Fin (2 ^ n) → ZMod 2 with
          (∀ j : Fin i, u ⟨j.1, j.2.trans i.2⟩ = uHat j) ∧ u i = 1,
          bmcBlockLikelihood n W y u)) := rfl

/-- Exact `n = 1` LLR of message bit `0`. -/
noncomputable def bmcBit0LLR {Y : Type*} (W : ZMod 2 → Y → ℝ) (y : Fin 2 → Y) : ℝ :=
  bmcMessageLLR 1 W y 0 Fin.elim0

/-- Unfolding definition of `bmcBit0LLR`. -/
theorem bmcBit0LLR_def {Y : Type*} (W : ZMod 2 → Y → ℝ) :
    bmcBit0LLR W = fun y ↦ bmcMessageLLR 1 W y 0 Fin.elim0 := rfl

/-- Exact `n = 1` LLR of message bit `1` given previous bit `u₀`. -/
noncomputable def bmcBit1LLR {Y : Type*} (W : ZMod 2 → Y → ℝ) (y : Fin 2 → Y)
    (u₀ : ZMod 2) : ℝ :=
  bmcMessageLLR 1 W y 1 (fun _ ↦ u₀)

/-- Unfolding definition of `bmcBit1LLR`. -/
theorem bmcBit1LLR_def {Y : Type*} (W : ZMod 2 → Y → ℝ) (y : Fin 2 → Y) :
    bmcBit1LLR W y = fun u₀ ↦ bmcMessageLLR 1 W y 1 (fun _ ↦ u₀) := rfl

/-- Min-sum check-node `f` function `sign a * sign b * min |a| |b|`. -/
noncomputable def polarF (a b : ℝ) : ℝ := Real.sign a * Real.sign b * min |a| |b|

/-- Unfolding definition of `polarF`. -/
theorem polarF_def : polarF = fun a b ↦ Real.sign a * Real.sign b * min |a| |b| := rfl

/-- Evaluation of `polarF`. -/
@[simp, grind =]
theorem polarF_apply (a b : ℝ) : polarF a b = Real.sign a * Real.sign b * min |a| |b| := rfl

/-- Min-sum variable-node `g` function `(if u = 0 then 1 else -1) * a + b`. -/
noncomputable def polarG (a b : ℝ) (u : ZMod 2) : ℝ := (if u = 0 then (1 : ℝ) else -1) * a + b

/-- Unfolding definition of `polarG`. -/
theorem polarG_def : polarG = fun a b u ↦ (if u = 0 then (1 : ℝ) else -1) * a + b := rfl

/-- Evaluation of `polarG`. -/
@[simp, grind =]
theorem polarG_apply (a b : ℝ) (u : ZMod 2) :
    polarG a b u = (if u = 0 then (1 : ℝ) else -1) * a + b := rfl

/-- Commutativity of `polarF`. -/
theorem polarF_comm (a b : ℝ) : polarF a b = polarF b a := by
  simp only [polarF_apply, min_comm, mul_comm (Real.sign a)]

/-- Negating the left argument negates `polarF`. -/
theorem polarF_neg_left (a b : ℝ) : polarF (-a) b = -polarF a b := by
  simp only [polarF_apply, Real.sign_neg, abs_neg]; ring

/-- Negating the right argument negates `polarF`. -/
theorem polarF_neg_right (a b : ℝ) : polarF a (-b) = -polarF a b := by
  simp only [polarF_apply, Real.sign_neg, abs_neg]; ring

/-- The magnitude of `polarF a b` equals `min |a| |b|`. -/
theorem abs_polarF_eq_min (a b : ℝ) : |polarF a b| = min |a| |b| := by
  rw [polarF_apply, abs_mul, abs_mul, abs_of_nonneg (le_min (abs_nonneg a) (abs_nonneg b))]
  rcases eq_or_ne a 0 with rfl | ha; · simp
  rcases eq_or_ne b 0 with rfl | hb; · simp
  rcases Real.sign_apply_eq_of_ne_zero a ha with hsa | hsa <;>
    rcases Real.sign_apply_eq_of_ne_zero b hb with hsb | hsb <;> simp [hsa, hsb]

/-- Magnitude bound `|polarF a b| ≤ |a|`. -/
theorem abs_polarF_le_left (a b : ℝ) : |polarF a b| ≤ |a| :=
  (abs_polarF_eq_min a b).le.trans (min_le_left _ _)

/-- Magnitude bound `|polarF a b| ≤ |b|`. -/
theorem abs_polarF_le_right (a b : ℝ) : |polarF a b| ≤ |b| :=
  (abs_polarF_eq_min a b).le.trans (min_le_right _ _)

/-- Evaluation of `polarG` at `u = 0`. -/
theorem polarG_zero (a b : ℝ) : polarG a b 0 = a + b := by simp [polarG_apply]

/-- Evaluation of `polarG` at `u = 1`. -/
theorem polarG_one (a b : ℝ) : polarG a b 1 = -a + b := by
  simp only [polarG_apply, one_ne_zero, ↓reduceIte]; ring

/-- Sign-reversal symmetry of `polarG`. -/
theorem polarG_add_neg (a b : ℝ) (u : ZMod 2) : polarG a b u + polarG (-a) (-b) u = 0 := by
  simp only [polarG_apply]; split_ifs <;> ring

private lemma zmod2_cases (u : ZMod 2) : u = 0 ∨ u = 1 := by
  fin_cases u <;> (dsimp only; first | exact Or.inl rfl | exact Or.inr rfl)

private lemma fin2_cases (j : Fin 2) : j = 0 ∨ j = 1 := by
  fin_cases j <;> (dsimp only; first | exact Or.inl rfl | exact Or.inr rfl)

private lemma fin4_cases (j : Fin 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
  fin_cases j <;> (dsimp only; decide)

/-- Expression of `polarG` via `(-1 : ℝ) ^ u.val`. -/
theorem polarG_eq_neg_one_pow (a b : ℝ) (u : ZMod 2) :
    polarG a b u = (-1 : ℝ) ^ u.val * a + b := by
  rcases zmod2_cases u with rfl | rfl
  · simp
  · rw [polarG_one, ZMod.val_one]; ring

private theorem sum_fin2_likelihood {Y : Type*} (W : ZMod 2 → Y → ℝ) (y : Fin (2 ^ 1) → Y)
    (P : (Fin (2 ^ 1) → ZMod 2) → Prop) [DecidablePred P] :
    (∑ u : Fin (2 ^ 1) → ZMod 2 with P u, bmcBlockLikelihood 1 W y u) =
      (if P ![0, 0] then W 0 (y 0) * W 0 (y 1) else 0) +
      (if P ![0, 1] then W 1 (y 0) * W 1 (y 1) else 0) +
      (if P ![1, 0] then W 1 (y 0) * W 0 (y 1) else 0) +
      (if P ![1, 1] then W 0 (y 0) * W 1 (y 1) else 0) := by
  let e : (Fin (2 ^ 1) → ZMod 2) ≃ ZMod 2 × ZMod 2 :=
    (Equiv.piCongrLeft (fun _ ↦ ZMod 2) (finCongr (by decide : 2 ^ 1 = 2))).trans
      (finTwoArrowEquiv (ZMod 2))
  have hz (f : ZMod 2 → ℝ) : ∑ x : ZMod 2, f x = f 0 + f 1 :=
    Fin.sum_univ_two (fun i : Fin 2 ↦ f i)
  rw [Finset.sum_filter,
    Fintype.sum_equiv e
      (fun u ↦ if P u then bmcBlockLikelihood 1 W y u else 0)
      (fun p ↦ if P (e.symm p) then bmcBlockLikelihood 1 W y (e.symm p) else 0)
      (fun u ↦ by simp),
    Fintype.sum_prod_type]
  simp only [hz]
  have h00 : e.symm (0, 0) = ![0, 0] := by ext i; fin_cases i <;> rfl
  have h01 : e.symm (0, 1) = ![0, 1] := by ext i; fin_cases i <;> rfl
  have h10 : e.symm (1, 0) = ![1, 0] := by ext i; fin_cases i <;> rfl
  have h11 : e.symm (1, 1) = ![1, 1] := by ext i; fin_cases i <;> rfl
  rw [h00, h01, h10, h11]
  simp only [bmcBlockLikelihood_apply]
  have hprod (f : Fin (2 ^ 1) → ℝ) : ∏ j : Fin (2 ^ 1), f j = f 0 * f 1 :=
    Fin.prod_univ_two (fun i : Fin 2 ↦ f i)
  simp only [hprod, polarEncode_one, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num
  have h2 : (2 : ZMod 2) = 0 := rfl
  rw [h2]; ring

private theorem channel_w0_eq {Y : Type*} (W : ZMod 2 → Y → ℝ) {y : Y}
    (h0 : 0 < W 0 y) (h1 : 0 < W 1 y) :
    W 0 y = Real.exp (channelLLR W y) * W 1 y := by
  rw [channelLLR_apply, Real.exp_log (div_pos h0 h1), div_mul_cancel₀ _ h1.ne']

/-- Exact `n = 1` LLR polarization formula for the first synthetic channel `bit 0`. -/
theorem bmcBit0LLR_eq_log {Y : Type*} (W : ZMod 2 → Y → ℝ) (y : Fin 2 → Y)
    (hW : ∀ b j, 0 < W b (y j)) :
    bmcBit0LLR W y =
      Real.log ((Real.exp (channelLLR W (y 0) + channelLLR W (y 1)) + 1) /
        (Real.exp (channelLLR W (y 0)) + Real.exp (channelLLR W (y 1)))) := by
  have hα0 := channel_w0_eq W (hW 0 0) (hW 1 0)
  have hα1 := channel_w0_eq W (hW 0 1) (hW 1 1)
  set α₀ := channelLLR W (y 0)
  set α₁ := channelLLR W (y 1)
  rw [bmcBit0LLR, bmcMessageLLR, sum_fin2_likelihood, sum_fin2_likelihood]
  simp only [Matrix.cons_val_zero]
  norm_num
  rw [hα0, hα1, Real.exp_add]
  have hw10 : W 1 (y 0) ≠ 0 := (hW 1 0).ne'
  have hw11 : W 1 (y 1) ≠ 0 := (hW 1 1).ne'
  have hexp : Real.exp α₀ + Real.exp α₁ ≠ 0 := (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
  congr 1; field_simp [hw10, hw11, hexp]; ring

/-- Exact `n = 1` LLR polarization formula for the second synthetic channel `bit 1`. -/
theorem bmcBit1LLR_eq_polarG {Y : Type*} (W : ZMod 2 → Y → ℝ) (y : Fin 2 → Y)
    (hW : ∀ b j, 0 < W b (y j)) (u₀ : ZMod 2) :
    bmcBit1LLR W y u₀ = polarG (channelLLR W (y 0)) (channelLLR W (y 1)) u₀ := by
  have hα0 := channel_w0_eq W (hW 0 0) (hW 1 0)
  have hα1 := channel_w0_eq W (hW 0 1) (hW 1 1)
  set α₀ := channelLLR W (y 0)
  set α₁ := channelLLR W (y 1)
  have hw10 : W 1 (y 0) ≠ 0 := (hW 1 0).ne'
  have hw11 : W 1 (y 1) ≠ 0 := (hW 1 1).ne'
  have hexp0 : Real.exp α₀ ≠ 0 := (Real.exp_pos _).ne'
  rw [bmcBit1LLR, bmcMessageLLR, sum_fin2_likelihood, sum_fin2_likelihood]
  simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rcases zmod2_cases u₀ with rfl | rfl
  · norm_num; rw [hα0, hα1, ← Real.log_exp (α₀ + α₁), Real.exp_add]
    congr 1; field_simp [hw10, hw11]
  · norm_num; rw [hα0, hα1, ← Real.log_exp (-α₀ + α₁), Real.exp_add, Real.exp_neg]
    congr 1; field_simp [hw10, hw11, hexp0]

/-! ### Successive Cancellation (SC) and List (SCL) Decoding -/

/-- Leaf hard-decision rule for SC decoding: `frozenBit` if frozen, else `1` iff `α < 0`. -/
noncomputable def scHardDecision (isFrozen : Bool) (frozenBit : ZMod 2) (α : ℝ) : ZMod 2 :=
  if isFrozen then frozenBit else if α < 0 then 1 else 0

/-- Unfolding definition of `scHardDecision`. -/
theorem scHardDecision_def :
    scHardDecision = fun isFrozen frozenBit α ↦
      if isFrozen then frozenBit else if α < 0 then 1 else 0 := rfl

/-- Evaluation of `scHardDecision`. -/
@[simp, grind =]
theorem scHardDecision_apply (isFrozen : Bool) (frozenBit : ZMod 2) (α : ℝ) :
    scHardDecision isFrozen frozenBit α =
      if isFrozen then frozenBit else if α < 0 then 1 else 0 := rfl

/-- Recursive quantized SC decoder applying stage quantizers `qF` and `qG`. -/
noncomputable def quantizedSCDecode (qF qG : ℕ → ℝ → ℝ) :
    (n : ℕ) → Finset (Fin (2 ^ n)) → (Fin (2 ^ n) → ZMod 2) → (Fin (2 ^ n) → ℝ) →
      (Fin (2 ^ n) → ZMod 2)
  | 0, infoSet, frozenVal, α =>
    fun i ↦ scHardDecision (decide (i ∉ infoSet)) (frozenVal i) (α i)
  | n + 1, infoSet, frozenVal, α =>
    let leftInfo : Finset (Fin (2 ^ n)) := Finset.univ.filter fun i ↦ leftHalfIdx n i ∈ infoSet
    let rightInfo : Finset (Fin (2 ^ n)) := Finset.univ.filter fun i ↦ rightHalfIdx n i ∈ infoSet
    let uHatL := quantizedSCDecode qF qG n leftInfo (fun i ↦ frozenVal (leftHalfIdx n i))
      (fun j ↦ qF n (polarF (α (leftHalfIdx n j)) (α (rightHalfIdx n j))))
    let uHatR := quantizedSCDecode qF qG n rightInfo (fun i ↦ frozenVal (rightHalfIdx n i))
      (fun j ↦ qG n (polarG (α (leftHalfIdx n j)) (α (rightHalfIdx n j))
        (polarEncode n uHatL j)))
    fun k ↦ if ((finTwoPowSuccEquiv n).symm k).1 = 0
      then uHatL ((finTwoPowSuccEquiv n).symm k).2
      else uHatR ((finTwoPowSuccEquiv n).symm k).2

/-- Base case of `quantizedSCDecode` at `n = 0`. -/
@[simp, grind =]
theorem quantizedSCDecode_zero (qF qG : ℕ → ℝ → ℝ) (infoSet : Finset (Fin (2 ^ 0)))
    (frozenVal : Fin (2 ^ 0) → ZMod 2) (α : Fin (2 ^ 0) → ℝ) (i : Fin (2 ^ 0)) :
    quantizedSCDecode qF qG 0 infoSet frozenVal α i =
      scHardDecision (decide (i ∉ infoSet)) (frozenVal i) (α i) := rfl

/-- Frozen positions always decode to `frozenVal i` under `quantizedSCDecode`. -/
theorem quantizedSCDecode_frozen (qF qG : ℕ → ℝ → ℝ) :
    ∀ {n : ℕ} {infoSet : Finset (Fin (2 ^ n))} {frozenVal : Fin (2 ^ n) → ZMod 2}
      {α : Fin (2 ^ n) → ℝ} {i : Fin (2 ^ n)},
      i ∉ infoSet → quantizedSCDecode qF qG n infoSet frozenVal α i = frozenVal i
  | 0, _, _, _, i, hi => by simp [hi]
  | n + 1, infoSet, frozenVal, α, k, hk => by
    have hk_eq := (finTwoPowSuccEquiv n).apply_symm_apply k
    rcases hp : (finTwoPowSuccEquiv n).symm k with ⟨b, j⟩
    rw [hp] at hk_eq
    rcases fin2_cases b with rfl | rfl
    · have hkL : leftHalfIdx n j = k := hk_eq
      have hj : j ∉ Finset.univ.filter fun i ↦ leftHalfIdx n i ∈ infoSet :=
        fun h ↦ hk (hkL ▸ (Finset.mem_filter.mp h).2)
      rw [← hkL]; dsimp only [quantizedSCDecode]
      simp only [leftHalfIdx_apply, Equiv.symm_apply_apply, ↓reduceIte]
      exact quantizedSCDecode_frozen qF qG (n := n) hj
    · have hkR : rightHalfIdx n j = k := hk_eq
      have hj : j ∉ Finset.univ.filter fun i ↦ rightHalfIdx n i ∈ infoSet :=
        fun h ↦ hk (hkR ▸ (Finset.mem_filter.mp h).2)
      rw [← hkR]; dsimp only [quantizedSCDecode]
      simp only [rightHalfIdx_apply, Equiv.symm_apply_apply, one_ne_zero, ↓reduceIte]
      exact quantizedSCDecode_frozen qF qG (n := n) hj

/-- Unquantized recursive SC decoder. -/
noncomputable def scDecode (n : ℕ) (infoSet : Finset (Fin (2 ^ n)))
    (frozenVal : Fin (2 ^ n) → ZMod 2) (α : Fin (2 ^ n) → ℝ) : Fin (2 ^ n) → ZMod 2 :=
  quantizedSCDecode (fun _ ↦ id) (fun _ ↦ id) n infoSet frozenVal α

/-- Unfolding definition of `scDecode`. -/
theorem scDecode_def (n : ℕ) (infoSet : Finset (Fin (2 ^ n)))
    (frozenVal : Fin (2 ^ n) → ZMod 2) (α : Fin (2 ^ n) → ℝ) :
    scDecode n infoSet frozenVal α =
      quantizedSCDecode (fun _ ↦ id) (fun _ ↦ id) n infoSet frozenVal α := rfl

/-- Base case of `scDecode` at `n = 0`. -/
@[simp, grind =]
theorem scDecode_zero (infoSet : Finset (Fin (2 ^ 0)))
    (frozenVal : Fin (2 ^ 0) → ZMod 2) (α : Fin (2 ^ 0) → ℝ) (i : Fin (2 ^ 0)) :
    scDecode 0 infoSet frozenVal α i =
      scHardDecision (decide (i ∉ infoSet)) (frozenVal i) (α i) := rfl

/-- Frozen positions always decode to `frozenVal i` under `scDecode`. -/
theorem scDecode_frozen {n : ℕ} {infoSet : Finset (Fin (2 ^ n))}
    {frozenVal : Fin (2 ^ n) → ZMod 2} {α : Fin (2 ^ n) → ℝ} {i : Fin (2 ^ n)}
    (hi : i ∉ infoSet) :
    scDecode n infoSet frozenVal α i = frozenVal i :=
  quantizedSCDecode_frozen (fun _ ↦ id) (fun _ ↦ id) hi

/-- Recursive step decomposition of `scDecode (n + 1)`. -/
theorem scDecode_succ_eq (n : ℕ) (infoSet : Finset (Fin (2 ^ (n + 1))))
    (frozenVal : Fin (2 ^ (n + 1)) → ZMod 2) (α : Fin (2 ^ (n + 1)) → ℝ) :
    scDecode (n + 1) infoSet frozenVal α =
      let leftInfo := Finset.univ.filter fun i ↦ leftHalfIdx n i ∈ infoSet
      let rightInfo := Finset.univ.filter fun i ↦ rightHalfIdx n i ∈ infoSet
      let uHatL := scDecode n leftInfo (fun i ↦ frozenVal (leftHalfIdx n i))
        (fun j ↦ polarF (α (leftHalfIdx n j)) (α (rightHalfIdx n j)))
      let uHatR := scDecode n rightInfo (fun i ↦ frozenVal (rightHalfIdx n i))
        (fun j ↦ polarG (α (leftHalfIdx n j)) (α (rightHalfIdx n j)) (polarEncode n uHatL j))
      fun k ↦ if ((finTwoPowSuccEquiv n).symm k).1 = 0
        then uHatL ((finTwoPowSuccEquiv n).symm k).2
        else uHatR ((finTwoPowSuccEquiv n).symm k).2 := rfl

/-- Left-half output of `scDecode (n + 1)`. -/
theorem scDecode_succ_left (n : ℕ) (infoSet : Finset (Fin (2 ^ (n + 1))))
    (frozenVal : Fin (2 ^ (n + 1)) → ZMod 2) (α : Fin (2 ^ (n + 1)) → ℝ) (i : Fin (2 ^ n)) :
    scDecode (n + 1) infoSet frozenVal α (leftHalfIdx n i) =
      scDecode n (Finset.univ.filter fun j ↦ leftHalfIdx n j ∈ infoSet)
        (fun j ↦ frozenVal (leftHalfIdx n j))
        (fun j ↦ polarF (α (leftHalfIdx n j)) (α (rightHalfIdx n j))) i := by
  simp [scDecode_succ_eq]

/-- Right-half output of `scDecode (n + 1)`. -/
theorem scDecode_succ_right (n : ℕ) (infoSet : Finset (Fin (2 ^ (n + 1))))
    (frozenVal : Fin (2 ^ (n + 1)) → ZMod 2) (α : Fin (2 ^ (n + 1)) → ℝ) (i : Fin (2 ^ n)) :
    scDecode (n + 1) infoSet frozenVal α (rightHalfIdx n i) =
      scDecode n (Finset.univ.filter fun j ↦ rightHalfIdx n j ∈ infoSet)
        (fun j ↦ frozenVal (rightHalfIdx n j))
        (fun j ↦ polarG (α (leftHalfIdx n j)) (α (rightHalfIdx n j))
          (polarEncode n
            (scDecode n (Finset.univ.filter fun k ↦ leftHalfIdx n k ∈ infoSet)
              (fun k ↦ frozenVal (leftHalfIdx n k))
              (fun k ↦ polarF (α (leftHalfIdx n k)) (α (rightHalfIdx n k)))) j)) i := by
  simp [scDecode_succ_eq]

/-- Preferred binary bit according to the sign of `α`: `1` if `α < 0`, else `0`. -/
noncomputable def preferredBit (α : ℝ) : ZMod 2 := if α < 0 then 1 else 0

/-- Unfolding definition of `preferredBit`. -/
theorem preferredBit_def : preferredBit = fun α ↦ if α < 0 then 1 else 0 := rfl

/-- Evaluation of `preferredBit`. -/
@[simp, grind =]
theorem preferredBit_apply (α : ℝ) : preferredBit α = if α < 0 then 1 else 0 := rfl

/-- One-step LLR-based SCL path metric update. -/
noncomputable def sclPathMetricStep (pm α : ℝ) (uHat : ZMod 2) : ℝ :=
  pm + if uHat ≠ preferredBit α then |α| else 0

/-- Unfolding definition of `sclPathMetricStep`. -/
theorem sclPathMetricStep_def :
    sclPathMetricStep = fun pm α uHat ↦ pm + if uHat ≠ preferredBit α then |α| else 0 := rfl

/-- Evaluation of `sclPathMetricStep`. -/
@[simp, grind =]
theorem sclPathMetricStep_apply (pm α : ℝ) (uHat : ZMod 2) :
    sclPathMetricStep pm α uHat = pm + if uHat ≠ preferredBit α then |α| else 0 := rfl

/-- Path metric updates are monotonically nondecreasing. -/
theorem sclPathMetricStep_ge (pm α : ℝ) (uHat : ZMod 2) :
    pm ≤ sclPathMetricStep pm α uHat := by
  rw [sclPathMetricStep_apply]; split_ifs <;> linarith [abs_nonneg α]

/-- Max-form identity for the hardware-friendly SCL path metric update. -/
theorem sclPathMetricStep_eq_add_max (pm α : ℝ) (uHat : ZMod 2) :
    sclPathMetricStep pm α uHat = pm + max (if uHat = 0 then -α else α) 0 := by
  rw [sclPathMetricStep_apply, preferredBit_apply]
  rcases zmod2_cases uHat with rfl | rfl <;> by_cases hα : α < 0
  · simp [hα, abs_of_neg hα, max_eq_left (by linarith : (0 : ℝ) ≤ -α)]
  · simp [hα, max_eq_right (by linarith : -α ≤ 0)]
  · simp [hα, max_eq_right hα.le]
  · have hge : 0 ≤ α := not_lt.mp hα
    simp [hα, abs_of_nonneg hge, max_eq_left hge]

/-- Equivalence between `sclPathMetricStep` and the `Real.sign` formula. -/
theorem sclPathMetricStep_eq_sign (pm α : ℝ) (uHat : ZMod 2) :
    sclPathMetricStep pm α uHat =
      pm + if (uHat.val : ℝ) ≠ (1 - Real.sign α) / 2 then |α| else 0 := by
  rw [sclPathMetricStep_apply, preferredBit_apply]
  rcases lt_trichotomy α 0 with hneg | rfl | hpos
  · rw [Real.sign_of_neg hneg]
    rcases zmod2_cases uHat with rfl | rfl
    · simp only [hneg, ↓reduceIte, ZMod.val_zero, Nat.cast_zero]
      have h01 : (0 : ZMod 2) ≠ 1 := by decide
      have hne : (0 : ℝ) ≠ (1 - (-1 : ℝ)) / 2 := by norm_num
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h01 h), ite_eq_left_iff.mpr (fun h ↦ absurd hne h)]
    · simp only [hneg, ↓reduceIte, ne_eq, not_true_eq_false, ZMod.val_one, Nat.cast_one]
      have heq : ¬((1 : ℝ) ≠ (1 - (-1 : ℝ)) / 2) := by norm_num
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h heq)]
  · simp
  · rw [Real.sign_of_pos hpos]
    rcases zmod2_cases uHat with rfl | rfl
    · simp [not_lt.mpr hpos.le, ZMod.val_zero]
    · simp only [not_lt.mpr hpos.le, ↓reduceIte, ZMod.val_one, Nat.cast_one]
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      have hne : (1 : ℝ) ≠ (1 - (1 : ℝ)) / 2 := by norm_num
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h10 h), ite_eq_left_iff.mpr (fun h ↦ absurd hne h)]

/-- Cumulative SCL path metric along a sequence of `m` leaf decisions. -/
noncomputable def sclPathMetric : {m : ℕ} → (Fin m → ℝ) → (Fin m → ZMod 2) → ℝ
  | 0, _, _ => 0
  | _ + 1, α, uHat =>
    sclPathMetricStep (sclPathMetric (fun i ↦ α i.castSucc) (fun i ↦ uHat i.castSucc))
      (α (Fin.last _)) (uHat (Fin.last _))

/-- Base case of `sclPathMetric` at length `0`. -/
@[simp, grind =]
theorem sclPathMetric_zero (α : Fin 0 → ℝ) (uHat : Fin 0 → ZMod 2) :
    sclPathMetric α uHat = 0 := rfl

/-- Recursive step of `sclPathMetric`. -/
@[simp, grind =]
theorem sclPathMetric_succ {m : ℕ} (α : Fin (m + 1) → ℝ) (uHat : Fin (m + 1) → ZMod 2) :
    sclPathMetric α uHat =
      sclPathMetricStep (sclPathMetric (fun i ↦ α i.castSucc) (fun i ↦ uHat i.castSucc))
        (α (Fin.last m)) (uHat (Fin.last m)) := rfl

/-- Closed-form sum representation of `sclPathMetric`. -/
theorem sclPathMetric_eq_sum :
    ∀ {m : ℕ} (α : Fin m → ℝ) (uHat : Fin m → ZMod 2),
      sclPathMetric α uHat = ∑ i : Fin m, if uHat i ≠ preferredBit (α i) then |α i| else 0
  | 0, _, _ => by simp
  | m + 1, α, uHat => by
    rw [sclPathMetric_succ, sclPathMetricStep_apply,
      sclPathMetric_eq_sum (fun i ↦ α i.castSucc) (fun i ↦ uHat i.castSucc),
      Fin.sum_univ_castSucc]

/-- Every SCL path metric is nonnegative. -/
theorem sclPathMetric_nonneg {m : ℕ} (α : Fin m → ℝ) (uHat : Fin m → ZMod 2) :
    0 ≤ sclPathMetric α uHat := by
  rw [sclPathMetric_eq_sum]
  exact Finset.sum_nonneg fun i _ ↦ by split_ifs <;> simp [abs_nonneg]

/-- Unconstrained SC hard decisions incur zero SCL path metric penalty. -/
theorem sclPathMetric_scHardDecision_eq_zero {m : ℕ} (α : Fin m → ℝ)
    (frozenVal : Fin m → ZMod 2) :
    sclPathMetric α (fun i ↦ scHardDecision false (frozenVal i) (α i)) = 0 := by
  rw [sclPathMetric_eq_sum]; simp [scHardDecision_apply, preferredBit_apply]

/-- List-pruning index map selecting the `L` smallest-PM paths from `2 * L` candidates. -/
noncomputable def sclPruneIndices {L : ℕ} (pm : Fin (2 * L) → ℝ) : Fin L → Fin (2 * L) :=
  fun j ↦ Tuple.sort pm ⟨j.1, by omega⟩

/-- Unfolding definition of `sclPruneIndices`. -/
theorem sclPruneIndices_def {L : ℕ} (pm : Fin (2 * L) → ℝ) :
    sclPruneIndices pm = fun j ↦ Tuple.sort pm ⟨j.1, by omega⟩ := rfl

/-- Evaluation of `sclPruneIndices`. -/
@[simp, grind =]
theorem sclPruneIndices_apply {L : ℕ} (pm : Fin (2 * L) → ℝ) (j : Fin L) :
    sclPruneIndices pm j = Tuple.sort pm ⟨j.1, by omega⟩ := rfl

/-- The `L` selected indices returned by `sclPruneIndices` are pairwise distinct. -/
theorem sclPruneIndices_injective {L : ℕ} (pm : Fin (2 * L) → ℝ) :
    Function.Injective (sclPruneIndices pm) := by
  intro i j h
  exact Fin.ext (Fin.mk.inj ((Tuple.sort pm).injective h))

/-- Every retained path has path metric at most every discarded path. -/
theorem sclPrune_le_discarded {L : ℕ} (pm : Fin (2 * L) → ℝ) (j : Fin L)
    (k : Fin (2 * L)) (hk : L ≤ k.1) :
    pm (sclPruneIndices pm j) ≤ pm (Tuple.sort pm k) := by
  have hle : (⟨j.1, by omega⟩ : Fin (2 * L)) ≤ k := Fin.mk_le_mk.mpr (by omega)
  simpa [sclPruneIndices_apply] using Tuple.monotone_sort pm hle

/-- Whenever `0 < L`, list pruning retains a path achieving the global minimum path metric. -/
theorem sclPrune_preserves_min {L : ℕ} (hL : 0 < L) (pm : Fin (2 * L) → ℝ) :
    ∀ k : Fin (2 * L), pm (sclPruneIndices pm ⟨0, hL⟩) ≤ pm k := by
  intro k
  obtain ⟨r, rfl⟩ := (Tuple.sort pm).surjective k
  have hle : (⟨0, by omega⟩ : Fin (2 * L)) ≤ r := Fin.mk_le_mk.mpr (Nat.zero_le _)
  simpa [sclPruneIndices_apply] using Tuple.monotone_sort pm hle

/-! ### Concrete $\mathcal{P}(4, 2)$ Intended-Domain Witness -/

/-- The `P(4, 2)` polar code with `infoSet = {1, 3}` has dimension `2`. -/
theorem finrank_polarCode_4_2 :
    Module.finrank (ZMod 2) (zeroFrozenPolarCode 2 ({1, 3} : Finset (Fin 4))) = 2 := by
  rw [finrank_zeroFrozenPolarCode]; decide

/-- The `P(4, 2)` zero-frozen polar code set has cardinality `4`. -/
theorem card_polarCodeSet_4_2 :
    (polarCodeSet 2 ({1, 3} : Finset (Fin 4)) 0).ncard = 4 := by
  rw [card_polarCodeSet]; decide

/-- Concrete `P(4, 2)` encoding witness for `u = ![0, 1, 0, 1]`. -/
theorem polarEncode_4_2_witness :
    polarEncode 2 ![0, 1, 0, 1] = ![0, 0, 1, 1] := by
  have hl0 : leftHalfIdx 1 0 = (0 : Fin 4) := Fin.ext (by rw [leftHalfIdx_val]; rfl)
  have hl1 : leftHalfIdx 1 1 = (1 : Fin 4) := Fin.ext (by rw [leftHalfIdx_val]; rfl)
  have hr0 : rightHalfIdx 1 0 = (2 : Fin 4) := Fin.ext (by rw [rightHalfIdx_val]; rfl)
  have hr1 : rightHalfIdx 1 1 = (3 : Fin 4) := Fin.ext (by rw [rightHalfIdx_val]; rfl)
  ext j
  rcases fin4_cases j with rfl | rfl | rfl | rfl
  · rw [← hl0, polarEncode_succ_left, polarEncode_one]
    simp only [hl0, hl1, hr0, hr1]; decide
  · rw [← hl1, polarEncode_succ_left, polarEncode_one]
    simp only [hl0, hl1, hr0, hr1]; decide
  · rw [← hr0, polarEncode_succ_right, polarEncode_one]
    simp only [hr0, hr1]; decide
  · rw [← hr1, polarEncode_succ_right, polarEncode_one]
    simp only [hr0, hr1]; decide

/-- Concrete `P(4, 2)` codeword membership witness. -/
theorem mem_zeroFrozenPolarCode_4_2_witness :
    (![0, 0, 1, 1] : Fin 4 → ZMod 2) ∈ zeroFrozenPolarCode 2 ({1, 3} : Finset (Fin 4)) := by
  rw [mem_zeroFrozenPolarCode_iff]
  refine ⟨![0, 1, 0, 1], fun i hi ↦ ?_, polarEncode_4_2_witness⟩
  rcases fin4_cases i with rfl | rfl | rfl | rfl
  · rfl
  · exact absurd (by decide : (1 : Fin 4) ∈ ({1, 3} : Finset (Fin 4))) hi
  · rfl
  · exact absurd (by decide : (3 : Fin 4) ∈ ({1, 3} : Finset (Fin 4))) hi

/-- Concrete `P(4, 2)` SC decoding witness recovering `![0, 1, 0, 1]` from `![2, 2, -2, -2]`. -/
theorem scDecode_4_2_witness :
    scDecode 2 ({1, 3} : Finset (Fin 4)) 0 ![2, 2, -2, -2] = ![0, 1, 0, 1] := by
  have hl00 : leftHalfIdx 0 0 = (0 : Fin 2) := Fin.ext (by rw [leftHalfIdx_val]; rfl)
  have hr00 : rightHalfIdx 0 0 = (1 : Fin 2) := Fin.ext (by rw [rightHalfIdx_val]; rfl)
  have hl0 : leftHalfIdx 1 0 = (0 : Fin 4) := Fin.ext (by rw [leftHalfIdx_val]; rfl)
  have hl1 : leftHalfIdx 1 1 = (1 : Fin 4) := Fin.ext (by rw [leftHalfIdx_val]; rfl)
  have hr0 : rightHalfIdx 1 0 = (2 : Fin 4) := Fin.ext (by rw [rightHalfIdx_val]; rfl)
  have hr1 : rightHalfIdx 1 1 = (3 : Fin 4) := Fin.ext (by rw [rightHalfIdx_val]; rfl)
  have hf : ∀ j : Fin 2, polarF ((![2, 2, -2, -2] : Fin 4 → ℝ) (leftHalfIdx 1 j))
      ((![2, 2, -2, -2] : Fin 4 → ℝ) (rightHalfIdx 1 j)) = -2 := fun j ↦ by
    rcases fin2_cases j with rfl | rfl
    · rw [hl0, hr0]; norm_num [polarF_apply, Real.sign_of_pos, Real.sign_of_neg]
    · rw [hl1, hr1]; norm_num [polarF_apply, Real.sign_of_pos, Real.sign_of_neg]
  have hg2 : polarG (-2 : ℝ) (-2 : ℝ) 0 = -4 := by norm_num [polarG_apply]
  have hL : scDecode 1 (Finset.univ.filter fun j ↦ leftHalfIdx 1 j ∈ ({1, 3} : Finset (Fin 4)))
      (fun j ↦ (0 : Fin 4 → ZMod 2) (leftHalfIdx 1 j))
      (fun j ↦ polarF ((![2, 2, -2, -2] : Fin 4 → ℝ) (leftHalfIdx 1 j))
        ((![2, 2, -2, -2] : Fin 4 → ℝ) (rightHalfIdx 1 j))) = ![0, 1] := by
    ext k
    rcases fin2_cases k with rfl | rfl
    · rw [← hl00, scDecode_succ_left]; simp [hl0, hl00, scDecode_zero, scHardDecision_apply]
    · rw [← hr00, scDecode_succ_right]
      have h1in : (1 : Fin 4) ∈ ({1, 3} : Finset (Fin 4)) := by decide
      simp only [hf, polarEncode_zero, scDecode_zero, scHardDecision_apply, hl00, hr00, hl1,
        h1in, Finset.mem_filter, Finset.mem_univ, true_and, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Pi.zero_apply]
      norm_num
  have hg_r : ∀ j : Fin 2, polarG ((![2, 2, -2, -2] : Fin 4 → ℝ) (leftHalfIdx 1 j))
      ((![2, 2, -2, -2] : Fin 4 → ℝ) (rightHalfIdx 1 j))
      (polarEncode 1 ![0, 1] j) = -4 := fun j ↦ by
    rw [polarEncode_one]
    rcases fin2_cases j with rfl | rfl
    · rw [hl0, hr0]; simp only [polarG_apply, Matrix.cons_val_zero]; norm_num
    · rw [hl1, hr1]
      simp only [polarG_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num
  have hg4 : polarG (-4 : ℝ) (-4 : ℝ) 0 = -8 := by norm_num [polarG_apply]
  have hR : scDecode 1 (Finset.univ.filter fun j ↦ rightHalfIdx 1 j ∈ ({1, 3} : Finset (Fin 4)))
      (fun j ↦ (0 : Fin 4 → ZMod 2) (rightHalfIdx 1 j))
      (fun j ↦ polarG ((![2, 2, -2, -2] : Fin 4 → ℝ) (leftHalfIdx 1 j))
        ((![2, 2, -2, -2] : Fin 4 → ℝ) (rightHalfIdx 1 j))
        (polarEncode 1 (scDecode 1
          (Finset.univ.filter fun k ↦ leftHalfIdx 1 k ∈ ({1, 3} : Finset (Fin 4)))
          (fun k ↦ (0 : Fin 4 → ZMod 2) (leftHalfIdx 1 k))
          (fun k ↦ polarF ((![2, 2, -2, -2] : Fin 4 → ℝ) (leftHalfIdx 1 k))
            ((![2, 2, -2, -2] : Fin 4 → ℝ) (rightHalfIdx 1 k)))) j)) = ![0, 1] := by
    rw [hL]
    ext k
    rcases fin2_cases k with rfl | rfl
    · rw [← hl00, scDecode_succ_left]; simp [hr0, hl00, scDecode_zero, scHardDecision_apply]
    · rw [← hr00, scDecode_succ_right]
      have h3in : (3 : Fin 4) ∈ ({1, 3} : Finset (Fin 4)) := by decide
      simp only [hg_r, polarEncode_zero, scDecode_zero, scHardDecision_apply, hl00, hr00, hr1,
        h3in, Finset.mem_filter, Finset.mem_univ, true_and, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Pi.zero_apply]
      norm_num
  ext k
  rcases fin4_cases k with rfl | rfl | rfl | rfl
  · change scDecode 2 ({1, 3} : Finset (Fin 4)) 0 ![2, 2, -2, -2] (leftHalfIdx 1 0) = _
    rw [scDecode_succ_left, hL]; rfl
  · change scDecode 2 ({1, 3} : Finset (Fin 4)) 0 ![2, 2, -2, -2] (leftHalfIdx 1 1) = _
    rw [scDecode_succ_left, hL]; rfl
  · change scDecode 2 ({1, 3} : Finset (Fin 4)) 0 ![2, 2, -2, -2] (rightHalfIdx 1 0) = _
    rw [scDecode_succ_right, hR]; rfl
  · change scDecode 2 ({1, 3} : Finset (Fin 4)) 0 ![2, 2, -2, -2] (rightHalfIdx 1 1) = _
    rw [scDecode_succ_right, hR]; rfl

/-- Concrete SCL path metric witness distinguishing the preferred path from a flipped-bit path. -/
theorem sclPathMetric_4_2_witness :
    sclPathMetric ![2, -4, 4, -8] ![0, 1, 0, 1] = 0 ∧
      sclPathMetric ![2, -4, 4, -8] ![0, 1, 0, 0] = 8 := by
  constructor <;>
    · rw [sclPathMetric_eq_sum, Fin.sum_univ_four]
      norm_num [preferredBit_apply]

end Papers.arxiv_2011_07202

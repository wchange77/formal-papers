/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
Authors: Minh Hoang Trinh, Dung Van Vu, Quoc Van Tran, Hyo-Sung Ahn.
Title: Matrix-Scaled Consensus (arXiv:2204.10723v1, 2022-04-22).
Source: https://arxiv.org/abs/2204.10723.
Copyright © 2022 Minh Hoang Trinh, Dung Van Vu, Quoc Van Tran, Hyo-Sung Ahn.
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/ and
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint;
no endorsement by the original authors is implied. -/

public import PaperLib.Analysis.Matrix.NumericalRange
public import PaperLib.Analysis.ODE.ComplexQuadratic
public import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Data.Matrix.Block

/-!
# Matrix-Scaled Consensus: Preliminaries, Definiteness, Kronecker Blocks, and Consensus Subspaces

This module develops the Section 2 foundations for matrix-scaled consensus (`arXiv:2204.10723v1`)
on canonical `Mathlib` and `PaperLib` carriers inside `namespace Papers.arxiv_2204_10723`:

1. **Possibly asymmetric positive and negative definite matrices**: models real matrices
   satisfying `∀ x ≠ 0, 0 < x ⬝ᵥ A *ᵥ x` (resp. `< 0`) via `Matrix.IsStrictlyAccretive`
   (`(-A).IsStrictlyAccretive`), defines `signDefinite` and `absMatrix`
   (`|S_i| = sign(S_i) S_i`), establishes `sign(S_i) = sign(S_iᵀ) = sign(S_i⁻¹)` and
   `|S_i⁻¹| = |S_i|⁻¹`, and proves complexification preservation
   `isStrictlyAccretive_map_ofReal`.
2. **Repaired Bilharz–Frank lemma**: `complexQuadratic_hurwitz_iff` exports the sharp
   necessary and sufficient Hurwitz stability criterion `0 < a ∧ 0 < a * b * d + a ^ 2 * c - d ^ 2`
   for `s ^ 2 + (a + b I) s + (c + d I)` from `PaperLib.Analysis.ODE.ComplexQuadratic`
   (see `README.md#formalization-notes` for the missing `0 < a` hypothesis in the source preprint).
3. **Agent block-diagonal and Kronecker graph Laplacian calculus**: defines `agentBlkDiag`
   on `V × Fin d` (reindexed from `Matrix.blockDiagonal` via `Prod.swap`) together with
   coordinate-level formulas and kernel/PSD characterizations for `G.lapMatrix ℝ ⊗ₖ 1`.
4. **Consensus sets, normalization matrix, and spectral projection**: defines
   `mscConsensusSet`, `mscDoubleConsensusSet`, `mscNormMatrixP`,
   `virtualConsensusPoint`, and the idempotent consensus projection `mscProj`,
   together with its rank `d` and pairwise inverse-scaling characterization
   `mem_mscConsensusSet_iff_pairwise_inv`.

## Main declarations

* `isStrictlyAccretive_iff_dotProduct_real`,
  `neg_isStrictlyAccretive_iff_dotProduct_real`,
  `signDefinite`, `absMatrix`, `absMatrix_isStrictlyAccretive`,
  `signDefinite_transpose`, `signDefinite_inv`, `absMatrix_inv`,
  `isStrictlyAccretive_map_ofReal`,
  `re_star_dotProduct_mulVec_pos_of_isStrictlyAccretive`,
  `exists_pos_mul_dotProduct_le_of_isStrictlyAccretive`.
* `complexQuadratic_hurwitz_iff`.
* `agentBlkDiag`, `agentBlkDiag_mulVec`, `agentBlkDiag_inv`,
  `agentBlkDiag_isStrictlyAccretive_iff`, `lapMatrix_kronecker_one_posSemidef`,
  `lapMatrix_kronecker_one_mulVec_eq_zero_iff_const`.
* `mscConsensusSet`, `mem_mscConsensusSet_iff_pairwise_inv`, `mscDoubleConsensusSet`,
  `mscNormMatrixP`, `virtualConsensusPoint`, `mscProj`, `isIdempotentElem_mscProj`,
  `finrank_range_mscProj_mulVecLin`.

## Source correspondence

* Section 2 of `generic-color.tex`
  (`arXiv:2204.10723v1`):
  * Section 2.1: `isStrictlyAccretive_iff_dotProduct_real`,
    `neg_isStrictlyAccretive_iff_dotProduct_real`.
  * Section 2.2, Lemma 1 (, repaired):
    `complexQuadratic_hurwitz_iff`.
  * Section 2.3: `lapMatrix_kronecker_one_posSemidef`,
    `dotProduct_lapMatrix_kronecker_one_mulVec_eq_zero_iff`,
    `lapMatrix_kronecker_one_mulVec_eq_zero_iff_const`.
  * Section 2.4 (, `sign(S_i)`, `|S_i|`, `x^a`, `P`):
    `signDefinite`, `absMatrix`, `signDefinite_transpose`,
    `signDefinite_inv`, `absMatrix_inv`, `mscConsensusSet`,
    `mem_mscConsensusSet_iff_pairwise_inv`, `mscDoubleConsensusSet`,
    `mscNormMatrixP`, `virtualConsensusPoint`,
    `mscProj`, `finrank_range_mscProj_mulVecLin`.

## Formalization Notes

Lemma 1 (, `generic-color.tex`, line 115,
`arXiv:2204.10723v1`) omits the trace positivity hypothesis `0 < a` in its statement;
`complexQuadratic_hurwitz_iff` records the sharp repaired equivalence
`0 < a ∧ 0 < a * b * d + a ^ 2 * c - d ^ 2` (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2204_10723

open scoped Kronecker Matrix

/-! ### 1. Possibly Asymmetric Positive/Negative Definite Matrices and Signum -/

section Definiteness

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma matrix_inv_neg (A : Matrix ι ι ℝ) : (-A)⁻¹ = -A⁻¹ := by
  by_cases h : IsUnit A.det
  · refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_nonsing_inv A h]
  · have hneg : ¬ IsUnit (-A).det := by
      intro hn
      apply h
      rw [Matrix.det_neg] at hn
      exact isUnit_iff_ne_zero.mpr fun hd ↦ by simp [hd] at hn
    rw [Matrix.nonsing_inv_apply_not_isUnit _ h, Matrix.nonsing_inv_apply_not_isUnit _ hneg,
      neg_zero]

/-- Over `ℝ`, a square matrix `A` is strictly accretive (positive definite without requiring
symmetry) if and only if `0 < x ⬝ᵥ A *ᵥ x` for every nonzero vector `x : ι → ℝ`. -/
theorem isStrictlyAccretive_iff_dotProduct_real {A : Matrix ι ι ℝ} :
    A.IsStrictlyAccretive ↔ ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (A *ᵥ x) := by
  simp only [Matrix.isStrictlyAccretive_iff_dotProduct, star_trivial, RCLike.re_to_real]

/-- Over `ℝ`, `-A` is strictly accretive (i.e. `A` is negative definite without requiring
symmetry) if and only if `x ⬝ᵥ A *ᵥ x < 0` for every nonzero vector `x : ι → ℝ`. -/
theorem neg_isStrictlyAccretive_iff_dotProduct_real {A : Matrix ι ι ℝ} :
    (-A).IsStrictlyAccretive ↔ ∀ x : ι → ℝ, x ≠ 0 → x ⬝ᵥ (A *ᵥ x) < 0 := by
  rw [isStrictlyAccretive_iff_dotProduct_real]
  refine forall_congr' fun x ↦ forall_congr' fun _ ↦ ?_
  rw [Matrix.neg_mulVec, dotProduct_neg, neg_pos]

/-- Transposition preserves strict accretivity of real matrices. -/
theorem isStrictlyAccretive_transpose_iff {A : Matrix ι ι ℝ} :
    Aᵀ.IsStrictlyAccretive ↔ A.IsStrictlyAccretive := by
  rw [isStrictlyAccretive_iff_dotProduct_real, isStrictlyAccretive_iff_dotProduct_real]
  refine forall_congr' fun x ↦ forall_congr' fun _ ↦ ?_
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]

/-- Matrix inversion preserves and reflects strict accretivity of real matrices. -/
theorem isStrictlyAccretive_inv_iff {A : Matrix ι ι ℝ} :
    A⁻¹.IsStrictlyAccretive ↔ A.IsStrictlyAccretive := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.inv⟩
  by_cases hA : IsUnit A.det
  · have hinv := h.inv
    rwa [Matrix.nonsing_inv_nonsing_inv A hA] at hinv
  · exfalso
    have h0 : A⁻¹ = 0 := Matrix.nonsing_inv_apply_not_isUnit A hA
    rw [h0, isStrictlyAccretive_iff_dotProduct_real] at h
    rcases isEmpty_or_nonempty ι with hemp | ⟨⟨i₀⟩⟩
    · exact hA (by simp [Matrix.det_eq_one_of_card_eq_zero Fintype.card_eq_zero])
    · have hpos := h (Pi.single i₀ 1) fun hs ↦ by simpa using congrFun hs i₀
      simp at hpos

/-- On a nonempty index type, `A` and `-A` cannot both be strictly accretive. -/
theorem not_isStrictlyAccretive_and_neg [Nonempty ι] {A : Matrix ι ι ℝ} :
    ¬ (A.IsStrictlyAccretive ∧ (-A).IsStrictlyAccretive) := by
  rintro ⟨hpos, hneg⟩
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let e : ι → ℝ := Pi.single i₀ 1
  have he : e ≠ 0 := fun h0 ↦ by simpa [e] using congrFun h0 i₀
  have h1 := isStrictlyAccretive_iff_dotProduct_real.mp hpos e he
  have h2 := neg_isStrictlyAccretive_iff_dotProduct_real.mp hneg e he
  linarith

/-- Any matrix that is either positive definite (`IsStrictlyAccretive`) or negative definite
(`(-A).IsStrictlyAccretive`) is a unit. -/
theorem isUnit_of_isStrictlyAccretive_or_neg {A : Matrix ι ι ℝ}
    (hA : A.IsStrictlyAccretive ∨ (-A).IsStrictlyAccretive) : IsUnit A := by
  rcases hA with hp | hn
  · exact hp.isUnit
  · simpa using hn.isUnit.neg

/-- Nonempty finite sums of strictly accretive matrices are strictly accretive. -/
theorem isStrictlyAccretive_sum {α : Type*} {s : Finset α} (hs : s.Nonempty)
    {f : α → Matrix ι ι ℝ} (hf : ∀ i ∈ s, (f i).IsStrictlyAccretive) :
    (∑ i ∈ s, f i).IsStrictlyAccretive := by
  rw [isStrictlyAccretive_iff_dotProduct_real]
  intro x hx
  simp only [Matrix.sum_mulVec, dotProduct_sum]
  exact Finset.sum_pos (fun i hi ↦ isStrictlyAccretive_iff_dotProduct_real.mp (hf i hi) x hx) hs

/-- Real-to-complex lifting preserves strict accretivity: if `A : Matrix ι ι ℝ` is strictly
accretive, then `A.map Complex.ofReal` is strictly accretive over `ℂ`. -/
theorem isStrictlyAccretive_map_ofReal {A : Matrix ι ι ℝ} (hA : A.IsStrictlyAccretive) :
    (A.map Complex.ofReal).IsStrictlyAccretive := by
  rw [Matrix.isStrictlyAccretive_iff_dotProduct]
  intro z hz
  let u : ι → ℝ := fun i ↦ (z i).re
  let v : ι → ℝ := fun i ↦ (z i).im
  have hre : RCLike.re (star z ⬝ᵥ (A.map Complex.ofReal *ᵥ z)) =
      u ⬝ᵥ (A *ᵥ u) + v ⬝ᵥ (A *ᵥ v) := by
    change (star z ⬝ᵥ (A.map Complex.ofReal *ᵥ z)).re = _
    simp [u, v, dotProduct, Matrix.mulVec, Complex.re_sum, Complex.im_sum,
      Finset.sum_add_distrib]
  have hu_nn : 0 ≤ u ⬝ᵥ (A *ᵥ u) := by
    by_cases hu : u = 0
    · simp [hu]
    · exact (isStrictlyAccretive_iff_dotProduct_real.mp hA u hu).le
  have hv_nn : 0 ≤ v ⬝ᵥ (A *ᵥ v) := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (isStrictlyAccretive_iff_dotProduct_real.mp hA v hv).le
  have huv : u ≠ 0 ∨ v ≠ 0 := by
    by_contra h
    push Not at h
    apply hz
    refine funext fun i ↦ Complex.ext ?_ ?_
    · simpa [u] using congrFun h.1 i
    · simpa [v] using congrFun h.2 i
  rw [hre]
  rcases huv with hu | hv
  · exact add_pos_of_pos_of_nonneg (isStrictlyAccretive_iff_dotProduct_real.mp hA u hu) hv_nn
  · exact add_pos_of_nonneg_of_pos hu_nn (isStrictlyAccretive_iff_dotProduct_real.mp hA v hv)

/-- For any real strictly accretive matrix `A` and nonzero complex vector `z : ι → ℂ`,
`0 < (star z ⬝ᵥ (A.map Complex.ofReal *ᵥ z)).re`. -/
theorem re_star_dotProduct_mulVec_pos_of_isStrictlyAccretive {A : Matrix ι ι ℝ}
    (hA : A.IsStrictlyAccretive) {z : ι → ℂ} (hz : z ≠ 0) :
    0 < (star z ⬝ᵥ (A.map Complex.ofReal *ᵥ z)).re := by
  have hc := isStrictlyAccretive_map_ofReal hA
  rw [Matrix.isStrictlyAccretive_iff_dotProduct] at hc
  simpa using hc z hz

/-- Matrix signum: `1` if `A` is positive definite (`IsStrictlyAccretive`), `-1` if `A` is
negative definite (`(-A).IsStrictlyAccretive`), and `0` otherwise. -/
noncomputable def signDefinite (A : Matrix ι ι ℝ) : ℝ :=
  by classical exact if A.IsStrictlyAccretive then 1 else if (-A).IsStrictlyAccretive then -1 else 0

/-- Definitional unfolding of `signDefinite`. -/
theorem signDefinite_def (A : Matrix ι ι ℝ) :
    signDefinite A =
      by classical exact
        if A.IsStrictlyAccretive then 1 else if (-A).IsStrictlyAccretive then -1 else 0 := by
  rfl

/-- `signDefinite A = 1` whenever `A` is positive definite. -/
theorem signDefinite_of_isStrictlyAccretive {A : Matrix ι ι ℝ} (hA : A.IsStrictlyAccretive) :
    signDefinite A = 1 := by
  classical
  simp only [signDefinite_def, hA, ↓reduceIte]

/-- `signDefinite A = -1` whenever `A` is negative definite on a nonempty index type. -/
theorem signDefinite_of_neg_isStrictlyAccretive [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : (-A).IsStrictlyAccretive) : signDefinite A = -1 := by
  classical
  have hnot : ¬ A.IsStrictlyAccretive := fun hp ↦ not_isStrictlyAccretive_and_neg ⟨hp, hA⟩
  simp only [signDefinite_def, hnot, ↓reduceIte, hA]

/-- For any positive or negative definite matrix on a nonempty index type, `signDefinite A ^ 2 = 1`.
-/
theorem signDefinite_sq [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsStrictlyAccretive ∨ (-A).IsStrictlyAccretive) :
    signDefinite A ^ 2 = 1 := by
  rcases hA with hp | hn
  · rw [signDefinite_of_isStrictlyAccretive hp]; norm_num
  · rw [signDefinite_of_neg_isStrictlyAccretive hn]; norm_num

/-- For any positive or negative definite matrix on a nonempty index type, `signDefinite A ≠ 0`. -/
theorem signDefinite_ne_zero [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsStrictlyAccretive ∨ (-A).IsStrictlyAccretive) :
    signDefinite A ≠ 0 := by
  intro h0
  have hsq := signDefinite_sq hA
  rw [h0] at hsq
  norm_num at hsq

/-- `sign(Aᵀ) = sign(A)` for any square matrix `A`. -/
@[simp]
theorem signDefinite_transpose (A : Matrix ι ι ℝ) :
    signDefinite Aᵀ = signDefinite A := by
  classical
  have hneg : (-Aᵀ).IsStrictlyAccretive ↔ (-A).IsStrictlyAccretive := by
    rw [← Matrix.transpose_neg]
    exact isStrictlyAccretive_transpose_iff
  simp only [signDefinite_def, isStrictlyAccretive_transpose_iff, hneg]

/-- `sign(A⁻¹) = sign(A)` for any square matrix `A`. -/
@[simp]
theorem signDefinite_inv (A : Matrix ι ι ℝ) :
    signDefinite A⁻¹ = signDefinite A := by
  classical
  have hneg : (-A⁻¹).IsStrictlyAccretive ↔ (-A).IsStrictlyAccretive := by
    rw [← matrix_inv_neg]
    exact isStrictlyAccretive_inv_iff
  simp only [signDefinite_def, isStrictlyAccretive_inv_iff, hneg]

/-- The matrix modulus `|A| := sign(A) • A` for definite matrices `A`. -/
noncomputable def absMatrix (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  signDefinite A • A

/-- Definitional unfolding of `absMatrix`. -/
theorem absMatrix_def (A : Matrix ι ι ℝ) : absMatrix A = signDefinite A • A := by rfl

/-- Entrywise evaluation of `absMatrix`. -/
@[simp, grind =]
theorem absMatrix_apply (A : Matrix ι ι ℝ) (i j : ι) :
    absMatrix A i j = signDefinite A * A i j := by rfl

/-- If `A` is positive definite, then `|A| = A`. -/
theorem absMatrix_of_isStrictlyAccretive {A : Matrix ι ι ℝ} (hA : A.IsStrictlyAccretive) :
    absMatrix A = A := by
  rw [absMatrix_def, signDefinite_of_isStrictlyAccretive hA, one_smul]

/-- If `A` is negative definite on a nonempty index type, then `|A| = -A`. -/
theorem absMatrix_of_neg_isStrictlyAccretive [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : (-A).IsStrictlyAccretive) : absMatrix A = -A := by
  rw [absMatrix_def, signDefinite_of_neg_isStrictlyAccretive hA, neg_one_smul]

/-- If `A` is positive or negative definite on a nonempty index type, then `|A|` is positive
definite (`IsStrictlyAccretive`). -/
theorem absMatrix_isStrictlyAccretive [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsStrictlyAccretive ∨ (-A).IsStrictlyAccretive) :
    (absMatrix A).IsStrictlyAccretive := by
  rcases hA with hp | hn
  · rwa [absMatrix_of_isStrictlyAccretive hp]
  · rwa [absMatrix_of_neg_isStrictlyAccretive hn]

/-- For a positive or negative definite matrix on a nonempty index type, `|A|` is a unit. -/
theorem absMatrix_isUnit [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsStrictlyAccretive ∨ (-A).IsStrictlyAccretive) : IsUnit (absMatrix A) :=
  (absMatrix_isStrictlyAccretive hA).isUnit

/-- `|Aᵀ| = |A|ᵀ` for any square matrix `A`. -/
@[simp]
theorem absMatrix_transpose (A : Matrix ι ι ℝ) :
    absMatrix Aᵀ = (absMatrix A)ᵀ := by
  rw [absMatrix_def, absMatrix_def, signDefinite_transpose, Matrix.transpose_smul]

/-- `|A⁻¹| = |A|⁻¹` whenever `A` is positive or negative definite on a nonempty index type. -/
theorem absMatrix_inv [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsStrictlyAccretive ∨ (-A).IsStrictlyAccretive) :
    absMatrix A⁻¹ = (absMatrix A)⁻¹ := by
  rcases hA with hp | hn
  · have hpinv : A⁻¹.IsStrictlyAccretive := isStrictlyAccretive_inv_iff.mpr hp
    rw [absMatrix_of_isStrictlyAccretive hp, absMatrix_of_isStrictlyAccretive hpinv]
  · have hninv : (-A⁻¹).IsStrictlyAccretive := by
      rw [← matrix_inv_neg]
      exact isStrictlyAccretive_inv_iff.mpr hn
    rw [absMatrix_of_neg_isStrictlyAccretive hn, absMatrix_of_neg_isStrictlyAccretive hninv,
      matrix_inv_neg]

/-- Identity `|A⁻¹| * A = sign(A) • 1` for definite matrices. -/
theorem absMatrix_inv_mul {A : Matrix ι ι ℝ}
    (hA : A.IsStrictlyAccretive ∨ (-A).IsStrictlyAccretive) :
    absMatrix A⁻¹ * A = signDefinite A • 1 := by
  have hunit : IsUnit A := isUnit_of_isStrictlyAccretive_or_neg hA
  rw [absMatrix_def, signDefinite_inv, Matrix.smul_mul,
    Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hunit)]

/-- Identity `A * |A⁻¹| = sign(A) • 1` for definite matrices. -/
theorem mul_absMatrix_inv {A : Matrix ι ι ℝ}
    (hA : A.IsStrictlyAccretive ∨ (-A).IsStrictlyAccretive) :
    A * absMatrix A⁻¹ = signDefinite A • 1 := by
  have hunit : IsUnit A := isUnit_of_isStrictlyAccretive_or_neg hA
  rw [absMatrix_def, signDefinite_inv, Matrix.mul_smul,
    Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hunit)]

/-- Identity `sign(A) • |A| = A` for definite matrices on a nonempty index type. -/
theorem signDefinite_smul_absMatrix [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsStrictlyAccretive ∨ (-A).IsStrictlyAccretive) :
    signDefinite A • absMatrix A = A := by
  rw [absMatrix_def, smul_smul, ← sq, signDefinite_sq hA, one_smul]

/-- Every strictly accretive real matrix on a nonempty index type satisfies a uniform coercivity
lower bound `c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x)` with `0 < c`. -/
theorem exists_pos_mul_dotProduct_le_of_isStrictlyAccretive [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsStrictlyAccretive) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ι → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x) := by
  let c : ℝ := sInf (RCLike.re '' A.numericalRange)
  have hc_pos : 0 < c := Matrix.isStrictlyAccretive_iff_sInf_pos.mp hA
  have hK : IsCompact (RCLike.re '' A.numericalRange) :=
    A.isCompact_numericalRange.image RCLike.continuous_re
  refine ⟨c, hc_pos, fun x ↦ ?_⟩
  by_cases hx : x = 0
  · subst hx; simp
  · let ex : EuclideanSpace ℝ ι := WithLp.toLp 2 x
    have hex_ne : ex ≠ 0 := fun h0 ↦ hx (congrArg WithLp.ofLp h0)
    have hex_norm : 0 < ‖ex‖ := norm_pos_iff.mpr hex_ne
    let u : EuclideanSpace ℝ ι := ‖ex‖⁻¹ • ex
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg ex), inv_mul_cancel₀ hex_norm.ne']
    have hu_mem : inner ℝ u (A.toEuclideanLin u) ∈ RCLike.re '' A.numericalRange :=
      ⟨inner ℝ u (A.toEuclideanLin u), Matrix.mem_numericalRange_iff.mpr ⟨u, hu_norm, rfl⟩, rfl⟩
    have hc_le : c ≤ inner ℝ u (A.toEuclideanLin u) := csInf_le hK.bddBelow hu_mem
    have hu_quad : ‖ex‖ ^ 2 * inner ℝ u (A.toEuclideanLin u) = x ⬝ᵥ (A *ᵥ x) := by
      have hex_eq : ex = ‖ex‖ • u := by
        simp [u, smul_smul, mul_inv_cancel₀ hex_norm.ne']
      have hlin : inner ℝ ex (A.toEuclideanLin ex) =
          ‖ex‖ ^ 2 * inner ℝ u (A.toEuclideanLin u) := by
        nth_rw 1 [hex_eq]
        nth_rw 2 [hex_eq]
        rw [map_smul, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
        ring
      have hdot : inner ℝ ex (A.toEuclideanLin ex) = x ⬝ᵥ (A *ᵥ x) := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
          Matrix.toLpLin_apply, ex, dotProduct]
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      exact hlin.symm.trans hdot
    have hnorm_sq : ‖ex‖ ^ 2 = x ⬝ᵥ x := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [ex, dotProduct, sq, Real.norm_eq_abs]
    rw [← hnorm_sq, ← hu_quad, mul_comm c _]
    exact mul_le_mul_of_nonneg_left hc_le (sq_nonneg _)

end Definiteness

/-! ### 2. Repaired Complex Quadratic Hurwitz Criterion (Section 2.2, Lemma 1) -/

/-- **Repaired Bilharz–Frank criterion (Lemma 1 of `arXiv:2204.10723v1`, Section 2.2)**:
`Polynomial.complexQuadratic a b c d = s ^ 2 + (a + b * I) * s + (c + d * I)` is complex Hurwitz
stable (all roots have strictly negative real part) if and only if
`0 < a ∧ 0 < a * b * d + a ^ 2 * c - d ^ 2`. -/
theorem complexQuadratic_hurwitz_iff (a b c d : ℝ) :
    (Polynomial.complexQuadratic a b c d).IsComplexHurwitz ↔
      0 < a ∧ 0 < a * b * d + a ^ 2 * c - d ^ 2 :=
  Polynomial.isComplexHurwitz_complexQuadratic_iff a b c d

/-! ### 3. Block-Diagonal Agent Matrices on `V × Fin d` -/

section AgentBlkDiag

variable {V : Type*} [DecidableEq V] {d : ℕ}

/-- Block-diagonal matrix on `V × Fin d` (agent index first, coordinate index second) formed
from a family `S : V → Matrix (Fin d) (Fin d) ℝ`. -/
def agentBlkDiag (S : V → Matrix (Fin d) (Fin d) ℝ) : Matrix (V × Fin d) (V × Fin d) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then S p.1 p.2 q.2 else 0

/-- Definitional unfolding of `agentBlkDiag`. -/
theorem agentBlkDiag_def (S : V → Matrix (Fin d) (Fin d) ℝ) :
    agentBlkDiag S = Matrix.of fun p q : V × Fin d ↦ if p.1 = q.1 then S p.1 p.2 q.2 else 0 := by
  rfl

/-- Entrywise evaluation of `agentBlkDiag`. -/
@[simp, grind =]
theorem agentBlkDiag_apply (S : V → Matrix (Fin d) (Fin d) ℝ) (p q : V × Fin d) :
    agentBlkDiag S p q = if p.1 = q.1 then S p.1 p.2 q.2 else 0 := by rfl

/-- On-diagonal block entry of `agentBlkDiag`. -/
theorem agentBlkDiag_apply_eq (S : V → Matrix (Fin d) (Fin d) ℝ) (i : V) (a b : Fin d) :
    agentBlkDiag S (i, a) (i, b) = S i a b := by
  simp

/-- Off-diagonal block entry of `agentBlkDiag`. -/
theorem agentBlkDiag_apply_ne (S : V → Matrix (Fin d) (Fin d) ℝ) {i j : V} (hij : i ≠ j)
    (a b : Fin d) : agentBlkDiag S (i, a) (j, b) = 0 := by
  simp [hij]

/-- Reindexing `agentBlkDiag` by `Prod.swap` recovers Mathlib's `Matrix.blockDiagonal`. -/
theorem agentBlkDiag_submatrix_swap (S : V → Matrix (Fin d) (Fin d) ℝ) :
    (agentBlkDiag S).submatrix Prod.swap Prod.swap = Matrix.blockDiagonal S := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp [Matrix.blockDiagonal_apply]

/-- `agentBlkDiag` of the zero family is `0`. -/
@[simp]
theorem agentBlkDiag_zero : agentBlkDiag (0 : V → Matrix (Fin d) (Fin d) ℝ) = 0 := by
  ext p q; simp

/-- `agentBlkDiag` of the constant identity family is `1`. -/
@[simp]
theorem agentBlkDiag_one :
    agentBlkDiag (1 : V → Matrix (Fin d) (Fin d) ℝ) = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

/-- `agentBlkDiag` distributes over addition. -/
@[simp]
theorem agentBlkDiag_add (S T : V → Matrix (Fin d) (Fin d) ℝ) :
    agentBlkDiag (S + T) = agentBlkDiag S + agentBlkDiag T := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hij : i = j <;> simp [hij]

/-- `agentBlkDiag` distributes over negation. -/
@[simp]
theorem agentBlkDiag_neg (S : V → Matrix (Fin d) (Fin d) ℝ) :
    agentBlkDiag (-S) = -agentBlkDiag S := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hij : i = j <;> simp [hij]

/-- `agentBlkDiag` distributes over subtraction. -/
@[simp]
theorem agentBlkDiag_sub (S T : V → Matrix (Fin d) (Fin d) ℝ) :
    agentBlkDiag (S - T) = agentBlkDiag S - agentBlkDiag T := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hij : i = j <;> simp [hij]

/-- `agentBlkDiag` commutes with scalar multiplication. -/
@[simp]
theorem agentBlkDiag_smul (c : ℝ) (S : V → Matrix (Fin d) (Fin d) ℝ) :
    agentBlkDiag (c • S) = c • agentBlkDiag S := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hij : i = j <;> simp [hij]

/-- Transposing `agentBlkDiag` transposes each diagonal block. -/
@[simp]
theorem agentBlkDiag_transpose (S : V → Matrix (Fin d) (Fin d) ℝ) :
    (agentBlkDiag S)ᵀ = agentBlkDiag fun i ↦ (S i)ᵀ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

/-- Multiplying two block-diagonal agent matrices multiplies blockwise. -/
@[simp]
theorem agentBlkDiag_mul [Fintype V] (S T : V → Matrix (Fin d) (Fin d) ℝ) :
    agentBlkDiag S * agentBlkDiag T = agentBlkDiag fun i ↦ S i * T i := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, agentBlkDiag_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      simp [hki.symm]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ i))
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases hik : i = k
    · subst hik; simp [hij]
    · simp [hik]

/-- Blockwise action of `agentBlkDiag` on a vector `x : V × Fin d → ℝ`. -/
theorem agentBlkDiag_mulVec [Fintype V] (S : V → Matrix (Fin d) (Fin d) ℝ)
    (x : V × Fin d → ℝ) (i : V) (a : Fin d) :
    (agentBlkDiag S *ᵥ x) (i, a) = (S i *ᵥ fun b ↦ x (i, b)) a := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, agentBlkDiag_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hki
    exact Finset.sum_eq_zero fun b _ ↦ by simp [hki.symm]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ i))

/-- Blockwise action of `agentBlkDiag` on `Function.uncurry x`. -/
theorem agentBlkDiag_mulVec_uncurry [Fintype V] (S : V → Matrix (Fin d) (Fin d) ℝ)
    (x : V → Fin d → ℝ) :
    agentBlkDiag S *ᵥ Function.uncurry x = Function.uncurry fun i ↦ S i *ᵥ x i := by
  ext ⟨i, a⟩
  exact agentBlkDiag_mulVec S (Function.uncurry x) i a

/-- Right-multiplying `agentBlkDiag S` by `(Matrix.diagonal w) ⊗ₖ 1` scales block `i`
by `w i`. -/
theorem agentBlkDiag_mul_diagonal_kronecker_one [Fintype V]
    (S : V → Matrix (Fin d) (Fin d) ℝ) (w : V → ℝ) :
    agentBlkDiag S * (Matrix.diagonal w ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) =
      agentBlkDiag fun i ↦ w i • S i := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, agentBlkDiag_apply, Matrix.kronecker_apply,
    Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single b]
      · simp [mul_comm]
      · intro c _ hcb
        simp [hcb]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ b))
    · intro k _ hki
      exact Finset.sum_eq_zero fun c _ ↦ by simp [hki.symm]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ i))
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases hkj : k = j
    · subst hkj; simp [hij]
    · simp [hkj]

/-- Left-multiplying `agentBlkDiag S` by `(Matrix.diagonal w) ⊗ₖ 1` scales block `i`
by `w i`. -/
theorem diagonal_kronecker_one_mul_agentBlkDiag [Fintype V]
    (w : V → ℝ) (S : V → Matrix (Fin d) (Fin d) ℝ) :
    (Matrix.diagonal w ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) * agentBlkDiag S =
      agentBlkDiag fun i ↦ w i • S i := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, agentBlkDiag_apply, Matrix.kronecker_apply,
    Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single a]
      · simp
      · intro c _ hca
        simp [hca.symm]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ a))
    · intro k _ hki
      exact Finset.sum_eq_zero fun c _ ↦ by simp [hki]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ i))
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases hik : i = k
    · subst hik; simp [hij]
    · simp [hik]

/-- If every block `S i` is a unit, then `agentBlkDiag S` is a unit. -/
theorem agentBlkDiag_isUnit [Fintype V]
    {S : V → Matrix (Fin d) (Fin d) ℝ} (hS : ∀ i, IsUnit (S i)) :
    IsUnit (agentBlkDiag S) := by
  refine IsUnit.of_mul_eq_one (agentBlkDiag fun i ↦ (S i)⁻¹) ?_
  rw [agentBlkDiag_mul]
  have hone : (fun i ↦ S i * (S i)⁻¹) = 1 := funext fun i ↦
    Matrix.mul_nonsing_inv (S i) ((Matrix.isUnit_iff_isUnit_det (S i)).mp (hS i))
  rw [hone, agentBlkDiag_one]

/-- When every block `S i` is a unit, the inverse of `agentBlkDiag S` is blockwise
inversion. -/
theorem agentBlkDiag_inv [Fintype V]
    {S : V → Matrix (Fin d) (Fin d) ℝ} (hS : ∀ i, IsUnit (S i)) :
    (agentBlkDiag S)⁻¹ = agentBlkDiag fun i ↦ (S i)⁻¹ := by
  refine Matrix.inv_eq_right_inv (A := agentBlkDiag S) (B := agentBlkDiag fun i ↦ (S i)⁻¹) ?_
  rw [agentBlkDiag_mul]
  have hone : (fun i ↦ S i * (S i)⁻¹) = 1 := funext fun i ↦
    Matrix.mul_nonsing_inv (S i) ((Matrix.isUnit_iff_isUnit_det (S i)).mp (hS i))
  rw [hone, agentBlkDiag_one]

/-- `agentBlkDiag S` is strictly accretive if and only if every block `S i` is strictly
accretive. -/
theorem agentBlkDiag_isStrictlyAccretive_iff [Fintype V]
    {S : V → Matrix (Fin d) (Fin d) ℝ} :
    (agentBlkDiag S).IsStrictlyAccretive ↔ ∀ i, (S i).IsStrictlyAccretive := by
  rw [isStrictlyAccretive_iff_dotProduct_real]
  refine ⟨fun h i ↦ isStrictlyAccretive_iff_dotProduct_real.mpr fun y hy ↦ ?_,
    fun h x hx ↦ ?_⟩
  · let x : V × Fin d → ℝ := fun (j, a) ↦ if j = i then y a else 0
    have hx : x ≠ 0 := by
      obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp hy
      intro h0
      exact ha₀ (by simpa [x] using congrFun h0 (i, a₀))
    have hpos := h x hx
    have hquad : x ⬝ᵥ (agentBlkDiag S *ᵥ x) = y ⬝ᵥ (S i *ᵥ y) := by
      simp only [dotProduct, Fintype.sum_prod_type, agentBlkDiag_mulVec]
      rw [Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        simp [x, Matrix.mulVec, dotProduct]
      · intro j _ hji
        exact Finset.sum_eq_zero fun a _ ↦ by simp [x, hji]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ i))
    rwa [← hquad]
  · have hsum : x ⬝ᵥ (agentBlkDiag S *ᵥ x) =
        ∑ i : V, (fun a ↦ x (i, a)) ⬝ᵥ (S i *ᵥ fun a ↦ x (i, a)) := by
      simp only [dotProduct, Fintype.sum_prod_type, agentBlkDiag_mulVec]
    rw [hsum]
    obtain ⟨⟨i₀, a₀⟩, hi₀⟩ := Function.ne_iff.mp hx
    have hi₀_vec : (fun a ↦ x (i₀, a)) ≠ 0 := fun h0 ↦ hi₀ (congrFun h0 a₀)
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀,
      isStrictlyAccretive_iff_dotProduct_real.mp (h i₀) _ hi₀_vec⟩
    by_cases hxi : (fun a ↦ x (i, a)) = 0
    · simp [hxi]
    · exact (isStrictlyAccretive_iff_dotProduct_real.mp (h i) _ hxi).le

end AgentBlkDiag

/-! ### 4. Kronecker-Lifted Graph Laplacian Identities -/

section KroneckerLaplacian

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Column sums of `G.lapMatrix ℝ` vanish (`∑ i, G.lapMatrix ℝ i j = 0`). -/
theorem sum_lapMatrix_col (G : SimpleGraph V) [DecidableRel G.Adj] (j : V) :
    ∑ i : V, G.lapMatrix ℝ i j = 0 := by
  have h1 := congrFun (G.lapMatrix_mulVec_one_eq_zero ℝ) j
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Pi.zero_apply] at h1
  rw [← h1]
  exact Finset.sum_congr rfl fun i _ ↦ congrFun (congrFun (G.isSymm_lapMatrix ℝ).eq j) i

/-- Row sums of `G.lapMatrix ℝ` vanish (`∑ j, G.lapMatrix ℝ i j = 0`). -/
theorem sum_lapMatrix_row (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    ∑ j : V, G.lapMatrix ℝ i j = 0 := by
  have h1 := congrFun (G.lapMatrix_mulVec_one_eq_zero ℝ) i
  simpa [Matrix.mulVec, dotProduct] using h1

/-- Entrywise neighborhood-difference formula for `(G.lapMatrix ℝ ⊗ₖ 1) *ᵥ v`. -/
theorem lapMatrix_kronecker_one_mulVec_apply {d : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V × Fin d → ℝ) (i : V) (a : Fin d) :
    ((G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ v) (i, a) =
      (G.lapMatrix ℝ *ᵥ fun j ↦ v (j, a)) i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.one_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hba
    simp [hba.symm]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ a))

/-- Neighbor-sum expansion for `(G.lapMatrix ℝ ⊗ₖ 1) *ᵥ Function.uncurry x`. -/
theorem lapMatrix_kronecker_one_mulVec_uncurry {d : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin d → ℝ) (i : V) (a : Fin d) :
    ((G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ Function.uncurry x) (i, a) =
      ∑ j ∈ G.neighborFinset i, (x i a - x j a) := by
  rw [lapMatrix_kronecker_one_mulVec_apply, G.lapMatrix_mulVec_apply']
  rfl

/-- Quadratic form of `G.lapMatrix ℝ ⊗ₖ 1` splits into a coordinate sum of scalar Laplacian
quadratic forms. -/
theorem dotProduct_lapMatrix_kronecker_one_mulVec {d : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V × Fin d → ℝ) :
    v ⬝ᵥ ((G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ v) =
      ∑ a : Fin d, (fun i ↦ v (i, a)) ⬝ᵥ (G.lapMatrix ℝ *ᵥ fun i ↦ v (i, a)) := by
  simp only [dotProduct, Fintype.sum_prod_type, lapMatrix_kronecker_one_mulVec_apply]
  exact Finset.sum_comm

/-- The Kronecker-lifted graph Laplacian `G.lapMatrix ℝ ⊗ₖ 1` is positive semidefinite. -/
theorem lapMatrix_kronecker_one_posSemidef {d : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · ext ⟨i, a⟩ ⟨j, b⟩
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.kronecker_apply,
      Matrix.one_apply, eq_comm]
    congr 1
    exact congrFun (congrFun (G.isSymm_lapMatrix ℝ).eq j) i
  · rw [star_trivial, dotProduct_lapMatrix_kronecker_one_mulVec]
    exact Finset.sum_nonneg fun a _ ↦ by
      simpa using (G.posSemidef_lapMatrix ℝ).dotProduct_mulVec_nonneg (fun i ↦ v (i, a))

/-- Null quadratic form of `G.lapMatrix ℝ ⊗ₖ 1` characterizes its kernel. -/
theorem dotProduct_lapMatrix_kronecker_one_mulVec_eq_zero_iff {d : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V × Fin d → ℝ) :
    v ⬝ᵥ ((G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ v) = 0 ↔
      (G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ v = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hmul ↦ by rw [hmul, dotProduct_zero]⟩
  rw [dotProduct_lapMatrix_kronecker_one_mulVec] at h0
  have hcoord : ∀ a : Fin d, (fun i ↦ v (i, a)) ⬝ᵥ (G.lapMatrix ℝ *ᵥ fun i ↦ v (i, a)) = 0 :=
    fun a ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ by
        simpa using (G.posSemidef_lapMatrix ℝ).dotProduct_mulVec_nonneg
          (fun i ↦ v (i, b))).mp h0 a (Finset.mem_univ a)
  ext ⟨i, a⟩
  rw [lapMatrix_kronecker_one_mulVec_apply, Pi.zero_apply]
  have hbound := G.sum_sq_lapMatrix_mulVec_le_mul_dotProduct (fun j ↦ v (j, a))
  rw [hcoord a, mul_zero] at hbound
  have hsq : ∑ j : V, ((G.lapMatrix ℝ *ᵥ fun k ↦ v (k, a)) j) ^ 2 = 0 :=
    le_antisymm hbound (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsq i (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp hi

/-- Over a connected simple graph, `(G.lapMatrix ℝ ⊗ₖ 1) *ᵥ v = 0` if and only if `v` is
independent of the agent index `V`. -/
theorem lapMatrix_kronecker_one_mulVec_eq_zero_iff_const {d : ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (v : V × Fin d → ℝ) :
    (G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ v = 0 ↔
      ∀ i j : V, ∀ a : Fin d, v (i, a) = v (j, a) := by
  refine ⟨fun h i j a ↦ ?_, fun h ↦ ?_⟩
  · have ha : G.lapMatrix ℝ *ᵥ (fun k ↦ v (k, a)) = 0 := by
      ext k
      rw [← lapMatrix_kronecker_one_mulVec_apply, h, Pi.zero_apply, Pi.zero_apply]
    exact (G.lapMatrix_mulVec_eq_zero_iff_forall_reachable.mp ha) i j (hG i j)
  · ext ⟨i, a⟩
    rw [lapMatrix_kronecker_one_mulVec_apply, Pi.zero_apply]
    have hconst : (fun j ↦ v (j, a)) = v (i, a) • (1 : V → ℝ) := funext fun j ↦ by
      simp [h j i a]
    rw [hconst, Matrix.mulVec_smul, G.lapMatrix_mulVec_one_eq_zero ℝ]
    simp

/-- Splitting a complex vector `w` into real and imaginary parts expresses the Hermitian quadratic
form `star w ⬝ᵥ ((G.lapMatrix ℝ ⊗ₖ 1).map Complex.ofReal *ᵥ w)` as a nonnegative real sum. -/
theorem star_dotProduct_lapMatrix_kronecker_one_map_ofReal_mulVec {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V × Fin d → ℂ) :
    let Lbar : Matrix (V × Fin d) (V × Fin d) ℝ :=
      G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)
    let u : V × Fin d → ℝ := fun p ↦ (w p).re
    let v : V × Fin d → ℝ := fun p ↦ (w p).im
    star w ⬝ᵥ (Lbar.map Complex.ofReal *ᵥ w) =
      ((u ⬝ᵥ (Lbar *ᵥ u) + v ⬝ᵥ (Lbar *ᵥ v) : ℝ) : ℂ) := by
  intro Lbar u v
  have hLbar_symm : Lbarᵀ = Lbar :=
    (lapMatrix_kronecker_one_posSemidef (d := d) G).isHermitian.isSymm
  have hcross : u ⬝ᵥ (Lbar *ᵥ v) = v ⬝ᵥ (Lbar *ᵥ u) := by
    nth_rw 1 [← hLbar_symm]
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  have hw_split : w = Complex.ofReal ∘ u + Complex.I • (Complex.ofReal ∘ v) := by
    ext p
    simp [u, v, Complex.re_add_im, mul_comm Complex.I _]
  have hstar_split : star w = Complex.ofReal ∘ u - Complex.I • (Complex.ofReal ∘ v) := by
    ext p
    apply Complex.ext <;> simp [u, v]
  have hmul_real : ∀ y : V × Fin d → ℝ,
      Lbar.map Complex.ofReal *ᵥ (Complex.ofReal ∘ y) = Complex.ofReal ∘ (Lbar *ᵥ y) := fun y ↦ by
    ext p
    simp [Matrix.mulVec, dotProduct]
  have hdot_real : ∀ a b : V × Fin d → ℝ,
      (Complex.ofReal ∘ a) ⬝ᵥ (Complex.ofReal ∘ b) = ((a ⬝ᵥ b : ℝ) : ℂ) := fun a b ↦ by
    simp [dotProduct]
  have hLmul : Lbar.map Complex.ofReal *ᵥ w =
      Complex.ofReal ∘ (Lbar *ᵥ u) + Complex.I • (Complex.ofReal ∘ (Lbar *ᵥ v)) := by
    rw [hw_split, Matrix.mulVec_add, Matrix.mulVec_smul, hmul_real u, hmul_real v]
  rw [hstar_split, hLmul, sub_dotProduct, dotProduct_add, dotProduct_add,
    smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
    hdot_real u (Lbar *ᵥ u), hdot_real u (Lbar *ᵥ v),
    hdot_real v (Lbar *ᵥ u), hdot_real v (Lbar *ᵥ v), hcross]
  simp only [smul_eq_mul, Complex.ofReal_add]
  linear_combination -((v ⬝ᵥ Lbar *ᵥ v : ℝ) : ℂ) * Complex.I_sq

/-- Over `ℂ`, vanishing of `star w ⬝ᵥ ((G.lapMatrix ℝ ⊗ₖ 1).map Complex.ofReal *ᵥ w)` implies
`(G.lapMatrix ℝ ⊗ₖ 1).map Complex.ofReal *ᵥ w = 0`. -/
theorem lapMatrix_kronecker_one_map_ofReal_mulVec_eq_zero_of_dotProduct_eq_zero {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : V × Fin d → ℂ}
    (hw : star w ⬝ᵥ
      ((G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)).map Complex.ofReal *ᵥ w) = 0) :
    (G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)).map Complex.ofReal *ᵥ w = 0 := by
  let Lbar : Matrix (V × Fin d) (V × Fin d) ℝ :=
    G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)
  let u : V × Fin d → ℝ := fun p ↦ (w p).re
  let v : V × Fin d → ℝ := fun p ↦ (w p).im
  have hsplit := star_dotProduct_lapMatrix_kronecker_one_map_ofReal_mulVec G w
  dsimp only at hsplit
  rw [hw] at hsplit
  have hsum0 : u ⬝ᵥ (Lbar *ᵥ u) + v ⬝ᵥ (Lbar *ᵥ v) = 0 :=
    Complex.ofReal_injective hsplit.symm
  have hpsd : Lbar.PosSemidef := lapMatrix_kronecker_one_posSemidef G
  have hu_nn : 0 ≤ u ⬝ᵥ (Lbar *ᵥ u) := by
    simpa using hpsd.dotProduct_mulVec_nonneg u
  have hv_nn : 0 ≤ v ⬝ᵥ (Lbar *ᵥ v) := by
    simpa using hpsd.dotProduct_mulVec_nonneg v
  have hu_eq : Lbar *ᵥ u = 0 :=
    (dotProduct_lapMatrix_kronecker_one_mulVec_eq_zero_iff G u).mp (by linarith)
  have hv_eq : Lbar *ᵥ v = 0 :=
    (dotProduct_lapMatrix_kronecker_one_mulVec_eq_zero_iff G v).mp (by linarith)
  ext p
  have hre : (Lbar.map Complex.ofReal *ᵥ w) p =
      ((Lbar *ᵥ u) p : ℂ) + ((Lbar *ᵥ v) p : ℂ) * Complex.I := by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Lbar, u, v]
    apply Complex.ext
    · simp [Complex.re_sum]
    · simp [Complex.im_sum]
  rw [hre, hu_eq, hv_eq]
  simp

end KroneckerLaplacian

/-! ### 5. Consensus Subspaces, Normalization Matrix, and Spectral Projection -/

section ConsensusSetsBasic

variable {V : Type*} {d : ℕ}

/-- Single-integrator matrix-scaled consensus set:
`{x : V × Fin d → ℝ | ∃ xᵃ, ∀ i, S i *ᵥ x_i = xᵃ}`. -/
def mscConsensusSet (S : V → Matrix (Fin d) (Fin d) ℝ) : Set (V × Fin d → ℝ) :=
  {x | ∃ xa : Fin d → ℝ, ∀ i : V, S i *ᵥ (fun a ↦ x (i, a)) = xa}

/-- Definitional unfolding of `mscConsensusSet`. -/
theorem mscConsensusSet_def (S : V → Matrix (Fin d) (Fin d) ℝ) :
    mscConsensusSet S = {x | ∃ xa : Fin d → ℝ, ∀ i : V, S i *ᵥ (fun a ↦ x (i, a)) = xa} := by
  rfl

/-- Membership characterization for `mscConsensusSet`. -/
@[simp, grind =]
theorem mem_mscConsensusSet_iff (S : V → Matrix (Fin d) (Fin d) ℝ) (x : V × Fin d → ℝ) :
    x ∈ mscConsensusSet S ↔ ∃ xa : Fin d → ℝ, ∀ i : V, S i *ᵥ (fun a ↦ x (i, a)) = xa := by
  rfl

/-- Equivalent inverse-scaling characterization of `mscConsensusSet` when each `S i` is a
unit (`eq. (3)` of `arXiv:2204.10723v1`). -/
theorem mem_mscConsensusSet_iff_inv {S : V → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ i, IsUnit (S i)) (x : V × Fin d → ℝ) :
    x ∈ mscConsensusSet S ↔ ∃ xa : Fin d → ℝ, ∀ i : V, (fun a ↦ x (i, a)) = (S i)⁻¹ *ᵥ xa := by
  refine exists_congr fun xa ↦ forall_congr' fun i ↦ ?_
  have hunit : IsUnit (S i).det := (Matrix.isUnit_iff_isUnit_det (S i)).mp (hS i)
  constructor
  · intro h
    calc (fun a ↦ x (i, a)) = ((S i)⁻¹ * S i) *ᵥ (fun a ↦ x (i, a)) := by
          rw [Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
      _ = (S i)⁻¹ *ᵥ xa := by rw [← Matrix.mulVec_mulVec, h]
  · intro h
    calc S i *ᵥ (fun a ↦ x (i, a)) = (S i * (S i)⁻¹) *ᵥ xa := by rw [h, Matrix.mulVec_mulVec]
      _ = xa := by rw [Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]

/-- Pairwise characterization of `mscConsensusSet` on nonempty agent sets. -/
theorem mem_mscConsensusSet_iff_pairwise [Nonempty V] (S : V → Matrix (Fin d) (Fin d) ℝ)
    (x : V × Fin d → ℝ) :
    x ∈ mscConsensusSet S ↔
      ∀ i j : V, S i *ᵥ (fun a ↦ x (i, a)) = S j *ᵥ (fun a ↦ x (j, a)) := by
  refine ⟨fun ⟨xa, hx⟩ i j ↦ (hx i).trans (hx j).symm, fun h ↦ ?_⟩
  obtain ⟨i₀⟩ := ‹Nonempty V›
  exact ⟨S i₀ *ᵥ (fun a ↦ x (i₀, a)), fun i ↦ h i i₀⟩

/-- Equivalent pairwise inverse-scaling characterization of `mscConsensusSet` (`eq. (3)`):
`x_i = S_i⁻¹ *ᵥ (S_j *ᵥ x_j)` for all `i, j`. -/
theorem mem_mscConsensusSet_iff_pairwise_inv [Nonempty V] {S : V → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ i, IsUnit (S i)) (x : V × Fin d → ℝ) :
    x ∈ mscConsensusSet S ↔
      ∀ i j : V, (fun a ↦ x (i, a)) = (S i)⁻¹ *ᵥ (S j *ᵥ fun a ↦ x (j, a)) := by
  rw [mem_mscConsensusSet_iff_pairwise]
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ ?_
  have hunit : IsUnit (S i).det := (Matrix.isUnit_iff_isUnit_det (S i)).mp (hS i)
  constructor
  · intro h
    calc (fun a ↦ x (i, a)) = ((S i)⁻¹ * S i) *ᵥ (fun a ↦ x (i, a)) := by
          rw [Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
      _ = (S i)⁻¹ *ᵥ (S j *ᵥ fun a ↦ x (j, a)) := by rw [← Matrix.mulVec_mulVec, h]
  · intro h
    calc S i *ᵥ (fun a ↦ x (i, a)) = (S i * (S i)⁻¹) *ᵥ (S j *ᵥ fun a ↦ x (j, a)) := by
          rw [h, Matrix.mulVec_mulVec]
      _ = S j *ᵥ (fun a ↦ x (j, a)) := by rw [Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]

/-- Double-integrator matrix-scaled consensus set `\mathcal{A}'` (Section 4.1):
positions lie in `mscConsensusSet S` and all velocities vanish. -/
def mscDoubleConsensusSet (S : V → Matrix (Fin d) (Fin d) ℝ) :
    Set ((V × Fin d → ℝ) × (V × Fin d → ℝ)) :=
  {p | p.1 ∈ mscConsensusSet S ∧ p.2 = 0}

/-- Definitional unfolding of `mscDoubleConsensusSet`. -/
theorem mscDoubleConsensusSet_def (S : V → Matrix (Fin d) (Fin d) ℝ) :
    mscDoubleConsensusSet S = {p | p.1 ∈ mscConsensusSet S ∧ p.2 = 0} := by rfl

/-- Membership characterization for `mscDoubleConsensusSet`. -/
@[simp, grind =]
theorem mem_mscDoubleConsensusSet_iff (S : V → Matrix (Fin d) (Fin d) ℝ)
    (p : (V × Fin d → ℝ) × (V × Fin d → ℝ)) :
    p ∈ mscDoubleConsensusSet S ↔ p.1 ∈ mscConsensusSet S ∧ p.2 = 0 := by rfl

end ConsensusSetsBasic

section ConsensusSetsFintype

variable {V : Type*} [Fintype V] {d : ℕ}

/-- Normalization matrix `P := (∑ i, |S_i⁻¹|)⁻¹` (`P = (∑ i |S_i|⁻¹)⁻¹`) of the virtual
consensus point. -/
noncomputable def mscNormMatrixP (S : V → Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (∑ i : V, absMatrix (S i)⁻¹)⁻¹

/-- Definitional unfolding of `mscNormMatrixP`. -/
theorem mscNormMatrixP_def (S : V → Matrix (Fin d) (Fin d) ℝ) :
    mscNormMatrixP S = (∑ i : V, absMatrix (S i)⁻¹)⁻¹ := by rfl

/-- When `[Nonempty V]` and every `S i` is positive or negative definite, `∑ i, |S_i⁻¹|` is
strictly accretive. -/
theorem isStrictlyAccretive_sum_absMatrix_inv [Nonempty V]
    {S : V → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ i, (S i).IsStrictlyAccretive ∨ (-S i).IsStrictlyAccretive) :
    (∑ i : V, absMatrix (S i)⁻¹).IsStrictlyAccretive := by
  by_cases hd : 0 < d
  · have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
    refine isStrictlyAccretive_sum Finset.univ_nonempty fun i _ ↦ ?_
    rw [absMatrix_inv (hS i)]
    exact (absMatrix_isStrictlyAccretive (hS i)).inv
  · have : IsEmpty (Fin d) := by
      rw [Nat.not_lt, Nat.le_zero] at hd
      subst hd
      infer_instance
    rw [isStrictlyAccretive_iff_dotProduct_real]
    intro x hx
    exfalso
    exact hx (Subsingleton.elim x 0)

/-- `mscNormMatrixP S` is strictly accretive when `[Nonempty V]` and every `S i` is
positive or negative definite. -/
theorem mscNormMatrixP_isStrictlyAccretive [Nonempty V] {S : V → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ i, (S i).IsStrictlyAccretive ∨ (-S i).IsStrictlyAccretive) :
    (mscNormMatrixP S).IsStrictlyAccretive := by
  rw [mscNormMatrixP_def]
  exact (isStrictlyAccretive_sum_absMatrix_inv hS).inv

/-- `∑ i, |S_i⁻¹|` is a unit when `[Nonempty V]` and every `S i` is definite. -/
theorem isUnit_sum_absMatrix_inv [Nonempty V] {S : V → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ i, (S i).IsStrictlyAccretive ∨ (-S i).IsStrictlyAccretive) :
    IsUnit (∑ i : V, absMatrix (S i)⁻¹) :=
  (isStrictlyAccretive_sum_absMatrix_inv hS).isUnit

/-- `mscNormMatrixP S` is a unit when `[Nonempty V]` and every `S i` is definite. -/
theorem mscNormMatrixP_isUnit [Nonempty V] {S : V → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ i, (S i).IsStrictlyAccretive ∨ (-S i).IsStrictlyAccretive) :
    IsUnit (mscNormMatrixP S) :=
  (mscNormMatrixP_isStrictlyAccretive hS).isUnit

/-- Left cancellation `mscNormMatrixP S * ∑ i, |S_i⁻¹| = 1`. -/
theorem mscNormMatrixP_mul_sum [Nonempty V] {S : V → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ i, (S i).IsStrictlyAccretive ∨ (-S i).IsStrictlyAccretive) :
    mscNormMatrixP S * ∑ i : V, absMatrix (S i)⁻¹ = 1 := by
  rw [mscNormMatrixP_def]
  exact Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_sum_absMatrix_inv hS))

/-- Right cancellation `(∑ i, |S_i⁻¹|) * mscNormMatrixP S = 1`. -/
theorem sum_mul_mscNormMatrixP [Nonempty V] {S : V → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ i, (S i).IsStrictlyAccretive ∨ (-S i).IsStrictlyAccretive) :
    (∑ i : V, absMatrix (S i)⁻¹) * mscNormMatrixP S = 1 := by
  rw [mscNormMatrixP_def]
  exact Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_sum_absMatrix_inv hS))

/-- The virtual consensus point (`eq. (11)`,  of `arXiv:2204.10723v1`):
`xᵃ(x) := P *ᵥ ∑ i, sign(S_i) • x_i`. -/
noncomputable def virtualConsensusPoint (S : V → Matrix (Fin d) (Fin d) ℝ)
    (x : V × Fin d → ℝ) : Fin d → ℝ :=
  mscNormMatrixP S *ᵥ ∑ i : V, signDefinite (S i) • fun a ↦ x (i, a)

/-- Definitional unfolding of `virtualConsensusPoint`. -/
theorem virtualConsensusPoint_def (S : V → Matrix (Fin d) (Fin d) ℝ) (x : V × Fin d → ℝ) :
    virtualConsensusPoint S x =
      mscNormMatrixP S *ᵥ ∑ i : V, signDefinite (S i) • fun a ↦ x (i, a) := by
  rfl

/-- Evaluating `virtualConsensusPoint S` on any state `x ∈ mscConsensusSet S` with common
scaled value `xa` recovers `xa` whenever `[Nonempty V]` and all `S i` are definite. -/
theorem virtualConsensusPoint_eq_of_mem_mscConsensusSet [Nonempty V]
    {S : V → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ i, (S i).IsStrictlyAccretive ∨ (-S i).IsStrictlyAccretive)
    {x : V × Fin d → ℝ} {xa : Fin d → ℝ} (hx : ∀ i : V, S i *ᵥ (fun a ↦ x (i, a)) = xa) :
    virtualConsensusPoint S x = xa := by
  rw [virtualConsensusPoint_def]
  have hterm : ∀ i : V, signDefinite (S i) • (fun a ↦ x (i, a)) = absMatrix (S i)⁻¹ *ᵥ xa := by
    intro i
    calc signDefinite (S i) • (fun a ↦ x (i, a))
          = (signDefinite (S i) • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ (fun a ↦ x (i, a)) := by
            rw [Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = (absMatrix (S i)⁻¹ * S i) *ᵥ (fun a ↦ x (i, a)) := by
            rw [absMatrix_inv_mul (hS i)]
      _ = absMatrix (S i)⁻¹ *ᵥ (S i *ᵥ fun a ↦ x (i, a)) := by
            rw [← Matrix.mulVec_mulVec]
      _ = absMatrix (S i)⁻¹ *ᵥ xa := by rw [hx i]
  simp_rw [hterm, ← Matrix.sum_mulVec, Matrix.mulVec_mulVec, mscNormMatrixP_mul_sum hS,
    Matrix.one_mulVec]

/-- The consensus zero-eigenspace projection `P_Θ := (1_n ⊗ I_d) P (1_nᵀ ⊗ I_d) |S|⁻¹` with
block `(i, j)` given by `mscNormMatrixP S * |S_j⁻¹|`. -/
noncomputable def mscProj (S : V → Matrix (Fin d) (Fin d) ℝ) :
    Matrix (V × Fin d) (V × Fin d) ℝ :=
  Matrix.of fun p q ↦ (mscNormMatrixP S * absMatrix (S q.1)⁻¹) p.2 q.2

/-- Definitional unfolding of `mscProj`. -/
theorem mscProj_def (S : V → Matrix (Fin d) (Fin d) ℝ) :
    mscProj S = Matrix.of fun p q : V × Fin d ↦ (mscNormMatrixP S * absMatrix (S q.1)⁻¹) p.2 q.2 :=
  by rfl

/-- Entrywise evaluation of `mscProj`. -/
@[simp, grind =]
theorem mscProj_apply (S : V → Matrix (Fin d) (Fin d) ℝ) (p q : V × Fin d) :
    mscProj S p q = (mscNormMatrixP S * absMatrix (S q.1)⁻¹) p.2 q.2 := by rfl

/-- `mscProj S` is idempotent whenever `[Nonempty V]` and every `S i` is definite. -/
theorem isIdempotentElem_mscProj [Nonempty V] {S : V → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ i, (S i).IsStrictlyAccretive ∨ (-S i).IsStrictlyAccretive) :
    IsIdempotentElem (mscProj S) := by
  rw [IsIdempotentElem]
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [mscProj_apply]
  have hmul :
      (∑ k : V, mscNormMatrixP S * absMatrix (S k)⁻¹) * (mscNormMatrixP S * absMatrix (S j)⁻¹) =
        mscNormMatrixP S * absMatrix (S j)⁻¹ := by
    rw [← Matrix.mul_sum, mscNormMatrixP_mul_sum hS, Matrix.one_mul]
  calc ∑ k : V, ∑ c : Fin d,
        (mscNormMatrixP S * absMatrix (S k)⁻¹) a c * (mscNormMatrixP S * absMatrix (S j)⁻¹) c b
      = ∑ k : V, ((mscNormMatrixP S * absMatrix (S k)⁻¹) *
          (mscNormMatrixP S * absMatrix (S j)⁻¹)) a b := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Matrix.mul_apply]
    _ = (∑ k : V, (mscNormMatrixP S * absMatrix (S k)⁻¹) *
          (mscNormMatrixP S * absMatrix (S j)⁻¹)) a b := by
        simp only [Matrix.sum_apply]
    _ = ((∑ k : V, mscNormMatrixP S * absMatrix (S k)⁻¹) *
          (mscNormMatrixP S * absMatrix (S j)⁻¹)) a b := by
        rw [← Matrix.sum_mul]
    _ = (mscNormMatrixP S * absMatrix (S j)⁻¹) a b := by
        rw [hmul]

/-- Action of `mscProj S` on `agentBlkDiag S *ᵥ Function.uncurry x` yields the constant
agent profile equal to `virtualConsensusPoint S (Function.uncurry x)`. -/
theorem mscProj_mulVec_agentBlkDiag [DecidableEq V]
    {S : V → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ i, (S i).IsStrictlyAccretive ∨ (-S i).IsStrictlyAccretive)
    (x : V → Fin d → ℝ) (i : V) (a : Fin d) :
    (mscProj S *ᵥ (agentBlkDiag S *ᵥ Function.uncurry x)) (i, a) =
      virtualConsensusPoint S (Function.uncurry x) a := by
  rw [agentBlkDiag_mulVec_uncurry]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, mscProj_apply,
    Function.uncurry_apply_pair]
  calc ∑ j : V, ∑ b : Fin d, (mscNormMatrixP S * absMatrix (S j)⁻¹) a b * (S j *ᵥ x j) b
      = ∑ j : V, ((mscNormMatrixP S * absMatrix (S j)⁻¹) *ᵥ (S j *ᵥ x j)) a := rfl
    _ = ∑ j : V, (mscNormMatrixP S *ᵥ (signDefinite (S j) • x j)) a := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, absMatrix_inv_mul (hS j), Matrix.mul_smul,
          Matrix.mul_one, Matrix.smul_mulVec, Matrix.mulVec_smul]
    _ = (mscNormMatrixP S *ᵥ ∑ j : V, signDefinite (S j) • fun b ↦ x j b) a := by
        rw [Matrix.mulVec_sum, Finset.sum_apply]
    _ = virtualConsensusPoint S (Function.uncurry x) a := rfl

/-- When `G` / `V` is nonempty and every `S i` is definite, `mscProj S *ᵥ v = v` for any
agent-constant vector `v (i, a) = c a`. -/
theorem mscProj_mulVec_const [Nonempty V] {S : V → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ i, (S i).IsStrictlyAccretive ∨ (-S i).IsStrictlyAccretive)
    (c : Fin d → ℝ) (i : V) (a : Fin d) :
    (mscProj S *ᵥ fun p : V × Fin d ↦ c p.2) (i, a) = c a := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, mscProj_apply]
  calc ∑ j : V, ∑ b : Fin d, (mscNormMatrixP S * absMatrix (S j)⁻¹) a b * c b
      = ∑ j : V, ((mscNormMatrixP S * absMatrix (S j)⁻¹) *ᵥ c) a := rfl
    _ = ((∑ j : V, mscNormMatrixP S * absMatrix (S j)⁻¹) *ᵥ c) a := by
        rw [Matrix.sum_mulVec, Finset.sum_apply]
    _ = ((mscNormMatrixP S * ∑ j : V, absMatrix (S j)⁻¹) *ᵥ c) a := by
        rw [← Matrix.mul_sum]
    _ = c a := by
        rw [mscNormMatrixP_mul_sum hS, Matrix.one_mulVec]

/-- Every vector in `LinearMap.range (mscProj S).mulVecLin` is constant across agents `V`. -/
theorem mem_range_mscProj_mulVecLin_const {S : V → Matrix (Fin d) (Fin d) ℝ}
    {v : V × Fin d → ℝ} (hv : v ∈ LinearMap.range (mscProj S).mulVecLin) (i j : V) (a : Fin d) :
    v (i, a) = v (j, a) := by
  rcases hv with ⟨y, rfl⟩
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    mscProj_apply]

/-- Rank of the consensus projection:
`Module.finrank ℝ (LinearMap.range (mscProj S).mulVecLin) = d`
whenever `[Nonempty V]` and every `S i` is definite. -/
theorem finrank_range_mscProj_mulVecLin [Nonempty V] {S : V → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ i, (S i).IsStrictlyAccretive ∨ (-S i).IsStrictlyAccretive) :
    Module.finrank ℝ (LinearMap.range (mscProj S).mulVecLin) = d := by
  obtain ⟨i₀⟩ := ‹Nonempty V›
  let e : LinearMap.range (mscProj S).mulVecLin ≃ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun v a ↦ (v : V × Fin d → ℝ) (i₀, a)
      invFun := fun c ↦
        ⟨fun p ↦ c p.2, ⟨fun p ↦ c p.2, by
          ext ⟨i, a⟩
          exact mscProj_mulVec_const hS c i a⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun ⟨v, hv⟩ ↦ by
        apply Subtype.ext
        ext ⟨i, a⟩
        exact mem_range_mscProj_mulVecLin_const hv i₀ i a
      right_inv := fun _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

end ConsensusSetsFintype

end Papers.arxiv_2204_10723

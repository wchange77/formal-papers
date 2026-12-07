module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. T. Ma, K. C. Huang, X. K. Jiang, M. L.
   Wang, X. Yao, R. H. Chen, G. Zhang, Z. L. Shao, "CS-PQ: Cache-Friendly SIMD Product
   Quantization for Large-Scale ANNS Index Construction", arXiv:2605.25521,
   https://arxiv.org/abs/2605.25521. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Papers.arxiv_2605_25521.CentroidParallelSIMD
public import Papers.arxiv_2605_25521.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2605_25521.RankingReformulation

/-!
# Chunk-Centric Execution Organization and End-to-End CS-PQ Equivalence

This module formalizes the cache-friendly chunk-centric execution organization from Section 4.3
(`sec:stage3`) and end-to-end correctness of the full CS-PQ construction pipeline from Ma et al.,
*CS-PQ: Cache-Friendly SIMD Product Quantization for Large-Scale ANNS Index Construction*
(`arXiv:2605.25521`, Sections 1, 4.1–4.4), together with unconditional non-degenerate
intended-domain witnesses.

## Main definitions

* `Papers.arxiv_2605_25521.pqConstructBaseline`: conventional vector-major PQ index
  construction assigning every vector `i` and chunk `j` by baseline squared Euclidean distance
  (Section 2.1 Eqs. (3)–(4), Section 4.1).
* `Papers.arxiv_2605_25521.csPQProcessChunkInBlock`,
  `Papers.arxiv_2605_25521.csPQProcessBlock`,
  `Papers.arxiv_2605_25521.csPQConstruct`: chunk-centric blocked CS-PQ execution
  (outer loop over vector blocks of size `B`, middle loop over PQ chunks `j`, inner streaming loop
  over vectors in the block calling Algorithm 1 `simdCentroidParallel` against the fixed transposed
  codebook `C^(j)ᵀ` and bias vector `b^(j)`; Section 4.3 lines 609–631).
* `Papers.arxiv_2605_25521.csPQConstructMasked`: masked-tail CS-PQ construction valid for
  arbitrary SIMD widths `w > 0` without assuming `w ∣ K`.

## Main results

* `Papers.arxiv_2605_25521.csPQConstruct_eq_pqConstructBaseline`: end-to-end CS-PQ construction
  produces the exact same PQ code table as baseline squared-Euclidean PQ construction for every
  dataset, codebook family, positive vector block size `B`, and valid SIMD width `w`
  (Sections 1, 4.1–4.4).
* `Papers.arxiv_2605_25521.csPQConstruct_block_width_invariant`: output code table is invariant
  under both vector block size `B` and SIMD width `w`.
* `Papers.arxiv_2605_25521.csPQConstruct_minimizes_corpus_sqDist`: the CS-PQ code table
  globally minimizes total corpus squared quantization error over all PQ code tables.
* `Papers.arxiv_2605_25521.csPQ_workingSet_lt_distanceTable`: exact working-set footprint
  comparison showing that the per-chunk resident codebook plus bias size `(d_s + 1) * K` is
  strictly smaller than a materialized `B * K` intermediate distance table whenever `d_s + 1 < B`
  and `0 < K` (Section 4.3 lines 595–648).
* `Papers.arxiv_2605_25521.csPQ_nondegenerate_witness` and
  `Papers.arxiv_2605_25521.csPQ_masked_tail_witness`: unconditional non-degenerate concrete
  witnesses exercising nonzero norms, cross-block deterministic tie-breaking, second-block updates,
  trailing partial vector blocks, and non-divisible masked SIMD tails.
-/

public section

namespace Papers.arxiv_2605_25521

/-! ### Baseline and Chunk-Centric Blocked CS-PQ Construction (Section 4.3) -/

section ExecutionOrder

/-- Baseline vector-major PQ construction producing the `N × M` PQ code table under squared
Euclidean distance (Section 2.1 Eqs. (3)–(4), Section 4.1). -/
noncomputable def pqConstructBaseline {N M d_s K : ℕ} [NeZero K]
    (C : PQCodebook M d_s K) (V : Fin N → EuclideanSpace ℝ (Fin (M * d_s))) :
    Fin N → Fin M → Fin K :=
  fun i j ↦ subspaceEncode (C j) (subvector (V i) j)

/-- Entrywise evaluation of `pqConstructBaseline`. -/
theorem pqConstructBaseline_apply {N M d_s K : ℕ} [NeZero K]
    (C : PQCodebook M d_s K) (V : Fin N → EuclideanSpace ℝ (Fin (M * d_s)))
    (i : Fin N) (j : Fin M) :
    pqConstructBaseline C V i j = subspaceEncode (C j) (subvector (V i) j) := by
  rfl

/-- Each row of `pqConstructBaseline C V` equals `pqEncode C (V i)`. -/
theorem pqConstructBaseline_row {N M d_s K : ℕ} [NeZero K]
    (C : PQCodebook M d_s K) (V : Fin N → EuclideanSpace ℝ (Fin (M * d_s))) (i : Fin N) :
    pqConstructBaseline C V i = pqEncode C (V i) := by
  funext j
  rw [pqConstructBaseline_apply, pqEncode_apply]

/-- Inner streaming loop of Section 4.3 (lines 614–619): for a fixed PQ chunk `j`, streams all
input subvectors in vector block `[blkStart, min (blkStart + B) N)` through Algorithm 1
(`simdCentroidParallel`) while keeping chunk `j`'s transposed codebook and bias vector fixed. -/
noncomputable def csPQProcessChunkInBlock {N M d_s K : ℕ} [NeZero K]
    (CTs : Fin M → Matrix (Fin d_s) (Fin K) ℝ) (biases : Fin M → Fin K → ℝ)
    (V : Fin N → EuclideanSpace ℝ (Fin (M * d_s))) (B w : ℕ) (hw : 0 < w) (hdiv : w ∣ K)
    (blkStart : ℕ) (j : Fin M) (codes : Fin N → Fin M → Fin K) :
    Fin N → Fin M → Fin K :=
  Fin.foldl (min B (N - blkStart))
    (fun acc off ↦
      let hi : blkStart + off.val < N := by
        have hoff := off.isLt
        omega
      let i : Fin N := ⟨blkStart + off.val, hi⟩
      let z := simdCentroidParallel (CTs j) (biases j) (subvector (V i) j) w hw hdiv
      fun i' j' ↦ if i' = i ∧ j' = j then z else acc i' j')
    codes

/-- Middle chunk-centric loop of Section 4.3 (lines 614–620): within a fixed vector block starting
at `blkStart`, iterates over PQ chunks `j = 0, ..., M - 1` as the outer loop, finishing all
vectors in the block for chunk `j` before advancing to chunk `j + 1`. -/
noncomputable def csPQProcessBlock {N M d_s K : ℕ} [NeZero K]
    (CTs : Fin M → Matrix (Fin d_s) (Fin K) ℝ) (biases : Fin M → Fin K → ℝ)
    (V : Fin N → EuclideanSpace ℝ (Fin (M * d_s))) (B w : ℕ) (hw : 0 < w) (hdiv : w ∣ K)
    (blkStart : ℕ) (codes : Fin N → Fin M → Fin K) :
    Fin N → Fin M → Fin K :=
  Fin.foldl M
    (fun acc j ↦ csPQProcessChunkInBlock CTs biases V B w hw hdiv blkStart j acc)
    codes

/-- Full CS-PQ construction pipeline (Sections 4.1–4.4): offline precomputation of per-chunk
transposed SoA codebooks and centroid biases, followed by block-batched chunk-centric execution
invoking Algorithm 1 (`simdCentroidParallel`). -/
noncomputable def csPQConstruct {N M d_s K : ℕ} [NeZero K]
    (C : PQCodebook M d_s K) (V : Fin N → EuclideanSpace ℝ (Fin (M * d_s)))
    (B w : ℕ) (hw : 0 < w) (hdiv : w ∣ K) : Fin N → Fin M → Fin K :=
  let CTs : Fin M → Matrix (Fin d_s) (Fin K) ℝ := fun j ↦ transposedCodebook (C j)
  let biases : Fin M → Fin K → ℝ := fun j ↦ centroidBias (C j)
  Fin.foldl ((N + B - 1) / B)
    (fun acc blk ↦ csPQProcessBlock CTs biases V B w hw hdiv (blk.val * B) acc)
    (fun _ _ ↦ 0)

private theorem fin_foldl_eq_of_zero {n : ℕ} {α : Type*} (hn : n = 0)
    (f : α → Fin n → α) (init : α) : Fin.foldl n f init = init := by
  subst hn
  rfl

private theorem fin_foldl_update_range {N M K : ℕ} (start len : ℕ)
    (hlen : start + len ≤ N) (j : Fin M) (val : Fin N → Fin K)
    (init : Fin N → Fin M → Fin K) (i' : Fin N) (j' : Fin M) :
    Fin.foldl len
      (fun acc (off : Fin len) ↦
        let i : Fin N := ⟨start + off.val, by omega⟩
        fun x y ↦ if x = i ∧ y = j then val i else acc x y)
      init i' j' =
      if j' = j ∧ start ≤ i'.val ∧ i'.val < start + len then val i' else init i' j' := by
  induction len with
  | zero =>
    simp only [Fin.foldl_zero, add_zero]
    have hfalse : ¬ (j' = j ∧ start ≤ i'.val ∧ i'.val < start) := by omega
    simp only [hfalse, ↓reduceIte]
  | succ len ih =>
    rw [Fin.foldl_succ_last]
    have hlen' : start + len ≤ N := by omega
    have hprev := ih hlen'
    have hlast : (Fin.last len).val = len := Fin.val_last len
    dsimp only
    by_cases hhit : i' = ⟨start + len, by omega⟩ ∧ j' = j
    · rcases hhit with ⟨hi', hj'⟩
      have hieq : i' = ⟨start + (Fin.last len).val, by omega⟩ := by
        simpa only [hlast] using hi'
      have hveq : val ⟨start + (Fin.last len).val, by omega⟩ = val i' :=
        congrArg val hieq.symm
      have hv : i'.val = start + len := congrArg Fin.val hi'
      have hle1 : start ≤ i'.val := by omega
      have hlt2 : i'.val < start + (len + 1) := by omega
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨hieq, hj'⟩ hn),
        ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨hj', hle1, hlt2⟩ hn), hveq]
    · have hnot_last : ¬ (i' = ⟨start + (Fin.last len).val, by omega⟩ ∧ j' = j) := by
        simpa only [hlast] using hhit
      simp only [hnot_last, ↓reduceIte, Fin.val_castSucc]
      rw [hprev]
      have hiff : (j' = j ∧ start ≤ i'.val ∧ i'.val < start + len) ↔
          (j' = j ∧ start ≤ i'.val ∧ i'.val < start + (len + 1)) := by
        constructor
        · rintro ⟨rfl, h1, h2⟩
          exact ⟨rfl, h1, by omega⟩
        · rintro ⟨rfl, h1, h2⟩
          have hne : i'.val ≠ start + len := by
            intro heq
            exact hhit ⟨Fin.ext heq, rfl⟩
          exact ⟨rfl, h1, by omega⟩
      by_cases hc : j' = j ∧ start ≤ i'.val ∧ i'.val < start + len
      · have hc' := hiff.mp hc
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hc hn),
          ite_eq_left_iff.mpr (fun hn ↦ absurd hc' hn)]
      · have hc' := mt hiff.mpr hc
        simp only [hc, hc', ↓reduceIte]

private theorem fin_foldl_update_chunks {N M K : ℕ} (m : ℕ) (hm : m ≤ M)
    (P : Fin N → Prop) [DecidablePred P] (val : Fin N → Fin M → Fin K)
    (init : Fin N → Fin M → Fin K) (i' : Fin N) (j' : Fin M) :
    Fin.foldl m
      (fun acc (j : Fin m) ↦
        let jm : Fin M := ⟨j.val, by omega⟩
        fun x y ↦ if y = jm ∧ P x then val x jm else acc x y)
      init i' j' =
      if j'.val < m ∧ P i' then val i' j' else init i' j' := by
  induction m with
  | zero =>
    simp only [Fin.foldl_zero, Nat.not_lt_zero, false_and, ↓reduceIte]
  | succ m ih =>
    rw [Fin.foldl_succ_last]
    have hm' : m ≤ M := by omega
    have hprev := ih hm'
    have hlast : (Fin.last m).val = m := Fin.val_last m
    dsimp only
    by_cases hhit : j' = ⟨m, by omega⟩ ∧ P i'
    · rcases hhit with ⟨hj, hp⟩
      have hjval : j'.val = m := congrArg Fin.val hj
      have hcond : j'.val < m + 1 ∧ P i' := ⟨by omega, hp⟩
      have hjeq : j' = ⟨(Fin.last m).val, by omega⟩ := by simpa only [hlast] using hj
      have hveq : val i' ⟨(Fin.last m).val, by omega⟩ = val i' j' := congrArg (val i') hjeq.symm
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨hjeq, hp⟩ hn),
        ite_eq_left_iff.mpr (fun hn ↦ absurd hcond hn), hveq]
    · have hnot_last : ¬ (j' = ⟨(Fin.last m).val, by omega⟩ ∧ P i') := by
        simpa only [hlast] using hhit
      simp only [hnot_last, ↓reduceIte, Fin.val_castSucc]
      rw [hprev]
      have hiff : (j'.val < m ∧ P i') ↔ (j'.val < m + 1 ∧ P i') := by
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨by omega, h2⟩
        · rintro ⟨h1, h2⟩
          have hne : j'.val ≠ m := by
            intro heq
            exact hhit ⟨Fin.ext heq, h2⟩
          exact ⟨by omega, h2⟩
      by_cases hc : j'.val < m ∧ P i'
      · have hc' := hiff.mp hc
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hc hn),
          ite_eq_left_iff.mpr (fun hn ↦ absurd hc' hn)]
      · have hc' := mt hiff.mpr hc
        simp only [hc, hc', ↓reduceIte]

private theorem fin_foldl_update_blocks {N M K : ℕ} (B nBlks : ℕ)
    (val : Fin N → Fin M → Fin K) (init : Fin N → Fin M → Fin K)
    (i' : Fin N) (j' : Fin M) :
    Fin.foldl nBlks
      (fun acc (blk : Fin nBlks) ↦
        fun x y ↦ if blk.val * B ≤ x.val ∧ x.val < blk.val * B + B then val x y else acc x y)
      init i' j' =
      if i'.val < nBlks * B then val i' j' else init i' j' := by
  induction nBlks with
  | zero =>
    simp only [Fin.foldl_zero, zero_mul, Nat.not_lt_zero, ↓reduceIte]
  | succ nBlks ih =>
    rw [Fin.foldl_succ_last]
    have hlast : (Fin.last nBlks).val = nBlks := Fin.val_last nBlks
    by_cases hhit : nBlks * B ≤ i'.val ∧ i'.val < nBlks * B + B
    · have hhit' : (Fin.last nBlks).val * B ≤ i'.val ∧ i'.val < (Fin.last nBlks).val * B + B := by
        simpa only [hlast] using hhit
      have hlt : i'.val < (nBlks + 1) * B := by
        have hmul : (nBlks + 1) * B = nBlks * B + B := by ring
        omega
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hhit' hn),
        ite_eq_left_iff.mpr (fun hn ↦ absurd hlt hn)]
    · have hnot' : ¬ ((Fin.last nBlks).val * B ≤ i'.val ∧
          i'.val < (Fin.last nBlks).val * B + B) := by
        simpa only [hlast] using hhit
      simp only [hnot', ↓reduceIte, Fin.val_castSucc]
      rw [ih]
      have hmul : (nBlks + 1) * B = nBlks * B + B := by ring
      have hiff : i'.val < nBlks * B ↔ i'.val < (nBlks + 1) * B := by
        constructor <;> intro h <;> omega
      by_cases hc : i'.val < nBlks * B
      · have hc' := hiff.mp hc
        simp only [hc, hc', ↓reduceIte]
      · have hc' := mt hiff.mpr hc
        simp only [hc, hc', ↓reduceIte]

/-- Chunk-in-block invariant: `csPQProcessChunkInBlock` updates exactly column `j` on rows
`blkStart ≤ i' < blkStart + B` and leaves all other entries untouched. -/
theorem csPQProcessChunkInBlock_apply {N M d_s K : ℕ} [NeZero K]
    (CTs : Fin M → Matrix (Fin d_s) (Fin K) ℝ) (biases : Fin M → Fin K → ℝ)
    (V : Fin N → EuclideanSpace ℝ (Fin (M * d_s))) (B w : ℕ) (hw : 0 < w) (hdiv : w ∣ K)
    (blkStart : ℕ) (j : Fin M) (codes : Fin N → Fin M → Fin K) (i' : Fin N) (j' : Fin M) :
    csPQProcessChunkInBlock CTs biases V B w hw hdiv blkStart j codes i' j' =
      if j' = j ∧ blkStart ≤ i'.val ∧ i'.val < blkStart + B then
        simdCentroidParallel (CTs j) (biases j) (subvector (V i') j) w hw hdiv
      else
        codes i' j' := by
  by_cases hle : blkStart ≤ N
  · have hbound : blkStart + min B (N - blkStart) ≤ N := by omega
    have hfold := fin_foldl_update_range blkStart (min B (N - blkStart)) hbound j
      (fun i ↦ simdCentroidParallel (CTs j) (biases j) (subvector (V i) j) w hw hdiv)
      codes i' j'
    have hsame : csPQProcessChunkInBlock CTs biases V B w hw hdiv blkStart j codes i' j' =
        if j' = j ∧ blkStart ≤ i'.val ∧ i'.val < blkStart + min B (N - blkStart) then
          simdCentroidParallel (CTs j) (biases j) (subvector (V i') j) w hw hdiv
        else
          codes i' j' := hfold
    rw [hsame]
    have hiLt := i'.isLt
    have hiff : (j' = j ∧ blkStart ≤ i'.val ∧ i'.val < blkStart + min B (N - blkStart)) ↔
        (j' = j ∧ blkStart ≤ i'.val ∧ i'.val < blkStart + B) := by
      constructor <;> rintro ⟨rfl, h1, h2⟩ <;> exact ⟨rfl, h1, by omega⟩
    by_cases hc : j' = j ∧ blkStart ≤ i'.val ∧ i'.val < blkStart + min B (N - blkStart)
    · have hc' := hiff.mp hc
      simp only [hc, hc']
    · have hc' := mt hiff.mpr hc
      simp only [hc, hc', ↓reduceIte]
  · have hzero : min B (N - blkStart) = 0 := by omega
    have hfold : csPQProcessChunkInBlock CTs biases V B w hw hdiv blkStart j codes i' j' =
        codes i' j' := by
      unfold csPQProcessChunkInBlock
      rw [fin_foldl_eq_of_zero hzero]
    have hiLt := i'.isLt
    have hfalse : ¬ (j' = j ∧ blkStart ≤ i'.val ∧ i'.val < blkStart + B) := by omega
    simp only [hfold, hfalse, ↓reduceIte]

/-- Vector-block invariant: `csPQProcessBlock` updates all `M` chunks for rows
`blkStart ≤ i' < blkStart + B` and preserves all rows outside the block. -/
theorem csPQProcessBlock_apply {N M d_s K : ℕ} [NeZero K]
    (CTs : Fin M → Matrix (Fin d_s) (Fin K) ℝ) (biases : Fin M → Fin K → ℝ)
    (V : Fin N → EuclideanSpace ℝ (Fin (M * d_s))) (B w : ℕ) (hw : 0 < w) (hdiv : w ∣ K)
    (blkStart : ℕ) (codes : Fin N → Fin M → Fin K) (i' : Fin N) (j' : Fin M) :
    csPQProcessBlock CTs biases V B w hw hdiv blkStart codes i' j' =
      if blkStart ≤ i'.val ∧ i'.val < blkStart + B then
        simdCentroidParallel (CTs j') (biases j') (subvector (V i') j') w hw hdiv
      else
        codes i' j' := by
  have hstep : ∀ (acc : Fin N → Fin M → Fin K) (j : Fin M),
      csPQProcessChunkInBlock CTs biases V B w hw hdiv blkStart j acc =
        fun x y ↦ if y = j ∧ blkStart ≤ x.val ∧ x.val < blkStart + B then
          simdCentroidParallel (CTs j) (biases j) (subvector (V x) j) w hw hdiv
        else
          acc x y := by
    intro acc j
    funext x y
    exact csPQProcessChunkInBlock_apply CTs biases V B w hw hdiv blkStart j acc x y
  have hrew : csPQProcessBlock CTs biases V B w hw hdiv blkStart codes =
      Fin.foldl M
        (fun acc (j : Fin M) ↦
          fun x y ↦ if y = j ∧ blkStart ≤ x.val ∧ x.val < blkStart + B then
            simdCentroidParallel (CTs j) (biases j) (subvector (V x) j) w hw hdiv
          else
            acc x y)
        codes := by
    unfold csPQProcessBlock
    congr 1
    funext acc j
    exact hstep acc j
  rw [hrew]
  have hfold := fin_foldl_update_chunks M le_rfl
    (fun x : Fin N ↦ blkStart ≤ x.val ∧ x.val < blkStart + B)
    (fun x y ↦ simdCentroidParallel (CTs y) (biases y) (subvector (V x) y) w hw hdiv)
    codes i' j'
  have hlt : j'.val < M := j'.isLt
  simpa only [hlt, true_and] using hfold

/-- End-to-end CS-PQ correctness theorem (Sections 1, 4.1–4.4): the complete CS-PQ construction
pipeline (offline SoA transposition and bias precomputation, chunk-centric blocked execution
organization, and Algorithm 1 centroid-parallel SIMD computation) produces the exact same PQ code
table as baseline squared-Euclidean PQ construction for all datasets `V`, codebooks `C`, positive
block sizes `B`, and valid SIMD widths `w`. -/
theorem csPQConstruct_eq_pqConstructBaseline {N M d_s K : ℕ} [NeZero K]
    (C : PQCodebook M d_s K) (V : Fin N → EuclideanSpace ℝ (Fin (M * d_s)))
    (B : ℕ) (hB : 0 < B) (w : ℕ) (hw : 0 < w) (hdiv : w ∣ K) :
    csPQConstruct C V B w hw hdiv = pqConstructBaseline C V := by
  let CTs : Fin M → Matrix (Fin d_s) (Fin K) ℝ := fun j ↦ transposedCodebook (C j)
  let biases : Fin M → Fin K → ℝ := fun j ↦ centroidBias (C j)
  funext i' j'
  have hstep : ∀ (acc : Fin N → Fin M → Fin K) (blk : Fin ((N + B - 1) / B)),
      csPQProcessBlock CTs biases V B w hw hdiv (blk.val * B) acc =
        fun x y ↦ if blk.val * B ≤ x.val ∧ x.val < blk.val * B + B then
          simdCentroidParallel (CTs y) (biases y) (subvector (V x) y) w hw hdiv
        else
          acc x y := by
    intro acc blk
    funext x y
    exact csPQProcessBlock_apply CTs biases V B w hw hdiv (blk.val * B) acc x y
  have hrew : csPQConstruct C V B w hw hdiv =
      Fin.foldl ((N + B - 1) / B)
        (fun acc (blk : Fin ((N + B - 1) / B)) ↦
          fun x y ↦ if blk.val * B ≤ x.val ∧ x.val < blk.val * B + B then
            simdCentroidParallel (CTs y) (biases y) (subvector (V x) y) w hw hdiv
          else
            acc x y)
        (fun _ _ ↦ 0) := by
    unfold csPQConstruct
    refine congrArg (fun step ↦ Fin.foldl ((N + B - 1) / B) step (fun _ _ ↦ 0)) ?_
    funext acc blk
    exact hstep acc blk
  rw [hrew, fin_foldl_update_blocks]
  have hcover : N ≤ ((N + B - 1) / B) * B := by
    have hdivmod := Nat.div_add_mod (N + B - 1) B
    have hmodlt : (N + B - 1) % B < B := Nat.mod_lt _ hB
    have hcomm : B * ((N + B - 1) / B) = ((N + B - 1) / B) * B := Nat.mul_comm _ _
    omega
  have hi_lt : i'.val < ((N + B - 1) / B) * B := lt_of_lt_of_le i'.isLt hcover
  simp only [hi_lt, ↓reduceIte, CTs, biases, pqConstructBaseline_apply]
  exact simdCentroidParallel_eq_subspaceEncode (C j') (subvector (V i') j') w hw hdiv

/-- Block-size and SIMD-width invariance: CS-PQ construction output is completely invariant under
changes in vector block size `B` and SIMD register width `w`. -/
theorem csPQConstruct_block_width_invariant {N M d_s K : ℕ} [NeZero K]
    (C : PQCodebook M d_s K) (V : Fin N → EuclideanSpace ℝ (Fin (M * d_s)))
    {B₁ B₂ w₁ w₂ : ℕ} (hB₁ : 0 < B₁) (hB₂ : 0 < B₂)
    (hw₁ : 0 < w₁) (hdiv₁ : w₁ ∣ K) (hw₂ : 0 < w₂) (hdiv₂ : w₂ ∣ K) :
    csPQConstruct C V B₁ w₁ hw₁ hdiv₁ = csPQConstruct C V B₂ w₂ hw₂ hdiv₂ := by
  rw [csPQConstruct_eq_pqConstructBaseline C V B₁ hB₁ w₁ hw₁ hdiv₁,
    csPQConstruct_eq_pqConstructBaseline C V B₂ hB₂ w₂ hw₂ hdiv₂]

/-- Global corpus squared-quantization-error optimality of CS-PQ: for every alternative code table
`codes : Fin N → Fin M → Fin K`, CS-PQ achieves minimal squared reconstruction error both
per-vector and summed across the entire `N`-vector corpus. -/
theorem csPQConstruct_minimizes_corpus_sqDist {N M d_s K : ℕ} [NeZero K]
    (C : PQCodebook M d_s K) (V : Fin N → EuclideanSpace ℝ (Fin (M * d_s)))
    (B : ℕ) (hB : 0 < B) (w : ℕ) (hw : 0 < w) (hdiv : w ∣ K)
    (codes : Fin N → Fin M → Fin K) :
    ∑ i : Fin N, ‖V i - pqReconstruct C (csPQConstruct C V B w hw hdiv i)‖ ^ 2 ≤
      ∑ i : Fin N, ‖V i - pqReconstruct C (codes i)‖ ^ 2 := by
  rw [csPQConstruct_eq_pqConstructBaseline C V B hB w hw hdiv]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [pqConstructBaseline_row]
  exact pqEncode_minimizes_sqDist C (V i) (codes i)

/-- Working-set footprint comparison (Section 4.3, lines 595–648): for a fixed chunk, the resident
transposed codebook plus bias table occupies `(d_s + 1) * K` scalar entries (independent of block
size `B` and corpus size `N`), which is strictly smaller than a materialized `B * K` intermediate
distance table whenever `d_s + 1 < B` and `0 < K`. -/
theorem csPQ_workingSet_lt_distanceTable {d_s K B : ℕ} (hK : 0 < K) (hB : d_s + 1 < B) :
    (d_s + 1) * K < B * K :=
  Nat.mul_lt_mul_of_pos_right hB hK

end ExecutionOrder

/-! ### Masked-Tail Chunk-Centric CS-PQ Construction (Arbitrary `w > 0`) -/

section MaskedExecution

/-- Masked-tail CS-PQ construction using `simdCentroidParallelMasked` in the chunk-centric blocked
execution order, valid for any positive `B`, `w`, and `K` without requiring `w ∣ K`. -/
noncomputable def csPQConstructMasked {N M d_s K : ℕ} [NeZero K]
    (C : PQCodebook M d_s K) (V : Fin N → EuclideanSpace ℝ (Fin (M * d_s)))
    (B w : ℕ) (hw : 0 < w) : Fin N → Fin M → Fin K :=
  let CTs : Fin M → Matrix (Fin d_s) (Fin K) ℝ := fun j ↦ transposedCodebook (C j)
  let biases : Fin M → Fin K → ℝ := fun j ↦ centroidBias (C j)
  Fin.foldl ((N + B - 1) / B)
    (fun acc blk ↦
      Fin.foldl M
        (fun acc' j ↦
          Fin.foldl (min B (N - blk.val * B))
            (fun acc'' off ↦
              let hi : blk.val * B + off.val < N := by
                have hoff := off.isLt
                omega
              let i : Fin N := ⟨blk.val * B + off.val, hi⟩
              let z := simdCentroidParallelMasked (CTs j) (biases j) (subvector (V i) j) w hw
              fun i' j' ↦ if i' = i ∧ j' = j then z else acc'' i' j')
            acc')
        acc)
    (fun _ _ ↦ 0)

/-- End-to-end correctness of masked-tail CS-PQ construction for arbitrary `w > 0` and `K > 0`. -/
theorem csPQConstructMasked_eq_pqConstructBaseline {N M d_s K : ℕ} [NeZero K]
    (C : PQCodebook M d_s K) (V : Fin N → EuclideanSpace ℝ (Fin (M * d_s)))
    (B : ℕ) (hB : 0 < B) (w : ℕ) (hw : 0 < w) :
    csPQConstructMasked C V B w hw = pqConstructBaseline C V := by
  let CTs : Fin M → Matrix (Fin d_s) (Fin K) ℝ := fun j ↦ transposedCodebook (C j)
  let biases : Fin M → Fin K → ℝ := fun j ↦ centroidBias (C j)
  let enc : Fin N → Fin M → Fin K :=
    fun i j ↦ simdCentroidParallelMasked (CTs j) (biases j) (subvector (V i) j) w hw
  have hinner : ∀ (blkStart : ℕ) (j : Fin M) (acc : Fin N → Fin M → Fin K),
      Fin.foldl (min B (N - blkStart))
        (fun acc'' off ↦
          let hi : blkStart + off.val < N := by
            have hoff := off.isLt
            omega
          let i : Fin N := ⟨blkStart + off.val, hi⟩
          fun i' j' ↦ if i' = i ∧ j' = j then enc i j else acc'' i' j')
        acc =
      fun x y ↦ if y = j ∧ blkStart ≤ x.val ∧ x.val < blkStart + B then enc x j else acc x y := by
    intro blkStart j acc
    funext i' j'
    by_cases hle : blkStart ≤ N
    · have hbound : blkStart + min B (N - blkStart) ≤ N := by omega
      have hfold := fin_foldl_update_range blkStart (min B (N - blkStart)) hbound j
        (fun i ↦ enc i j) acc i' j'
      rw [hfold]
      have hiLt := i'.isLt
      have hiff : (j' = j ∧ blkStart ≤ i'.val ∧ i'.val < blkStart + min B (N - blkStart)) ↔
          (j' = j ∧ blkStart ≤ i'.val ∧ i'.val < blkStart + B) := by
        constructor <;> rintro ⟨rfl, h1, h2⟩ <;> exact ⟨rfl, h1, by omega⟩
      by_cases hc : j' = j ∧ blkStart ≤ i'.val ∧ i'.val < blkStart + min B (N - blkStart)
      · have hc' := hiff.mp hc
        simp only [hc, hc']
      · have hc' := mt hiff.mpr hc
        simp only [hc, hc', ↓reduceIte]
    · have hzero : min B (N - blkStart) = 0 := by omega
      have hiLt := i'.isLt
      have hfalse : ¬ (j' = j ∧ blkStart ≤ i'.val ∧ i'.val < blkStart + B) := by omega
      rw [fin_foldl_eq_of_zero hzero]
      simp only [hfalse, ↓reduceIte]
  have hmid : ∀ (blkStart : ℕ) (acc : Fin N → Fin M → Fin K),
      Fin.foldl M
        (fun acc' j ↦
          Fin.foldl (min B (N - blkStart))
            (fun acc'' off ↦
              let hi : blkStart + off.val < N := by
                have hoff := off.isLt
                omega
              let i : Fin N := ⟨blkStart + off.val, hi⟩
              fun i' j' ↦ if i' = i ∧ j' = j then enc i j else acc'' i' j')
            acc')
        acc =
      fun x y ↦ if blkStart ≤ x.val ∧ x.val < blkStart + B then enc x y else acc x y := by
    intro blkStart acc
    have hrew :
        Fin.foldl M
          (fun acc' j ↦
            Fin.foldl (min B (N - blkStart))
              (fun acc'' off ↦
                let hi : blkStart + off.val < N := by
                  have hoff := off.isLt
                  omega
                let i : Fin N := ⟨blkStart + off.val, hi⟩
                fun i' j' ↦ if i' = i ∧ j' = j then enc i j else acc'' i' j')
              acc')
          acc =
        Fin.foldl M
          (fun acc' (j : Fin M) ↦
            fun x y ↦ if y = j ∧ blkStart ≤ x.val ∧ x.val < blkStart + B then enc x j
              else acc' x y)
          acc := by
      congr 1
      funext acc' j
      exact hinner blkStart j acc'
    rw [hrew]
    funext i' j'
    have hfold := fin_foldl_update_chunks M le_rfl
      (fun x : Fin N ↦ blkStart ≤ x.val ∧ x.val < blkStart + B) enc acc i' j'
    have hlt : j'.val < M := j'.isLt
    simpa only [hlt, true_and] using hfold
  funext i' j'
  have hrew : csPQConstructMasked C V B w hw =
      Fin.foldl ((N + B - 1) / B)
        (fun acc (blk : Fin ((N + B - 1) / B)) ↦
          fun x y ↦ if blk.val * B ≤ x.val ∧ x.val < blk.val * B + B then enc x y else acc x y)
        (fun _ _ ↦ 0) := by
    unfold csPQConstructMasked
    refine congrArg (fun step ↦ Fin.foldl ((N + B - 1) / B) step (fun _ _ ↦ 0)) ?_
    funext acc blk
    exact hmid (blk.val * B) acc
  rw [hrew, fin_foldl_update_blocks]
  have hcover : N ≤ ((N + B - 1) / B) * B := by
    have hdivmod := Nat.div_add_mod (N + B - 1) B
    have hmodlt : (N + B - 1) % B < B := Nat.mod_lt _ hB
    have hcomm : B * ((N + B - 1) / B) = ((N + B - 1) / B) * B := Nat.mul_comm _ _
    omega
  have hi_lt : i'.val < ((N + B - 1) / B) * B := lt_of_lt_of_le i'.isLt hcover
  simp only [hi_lt, ↓reduceIte, enc, CTs, biases, pqConstructBaseline_apply]
  exact simdCentroidParallelMasked_eq_subspaceEncode (C j') (subvector (V i') j') w hw

end MaskedExecution

/-! ### Unconditional Non-Degenerate Intended-Domain Witnesses -/

section Witnesses

private def witnessCodebook0 : SubspaceCodebook 2 4
  | 0 => !₂[1, 0]
  | 1 => !₂[0, 2]
  | 2 => !₂[-2, 0]
  | 3 => !₂[3, 1]

private def witnessCodebook1 : SubspaceCodebook 2 4
  | 0 => !₂[2, 2]
  | 1 => !₂[1, 0]
  | 2 => !₂[0, 1]
  | 3 => !₂[-1, -2]

private def witnessCodebooks : PQCodebook 2 2 4
  | 0 => witnessCodebook0
  | 1 => witnessCodebook1

private def witnessDataset : Fin 3 → EuclideanSpace ℝ (Fin (2 * 2))
  | 0 => concatSubvectors (fun j : Fin 2 ↦ match j with | 0 => !₂[1, 1] | 1 => !₂[1, 1])
  | 1 => concatSubvectors (fun j : Fin 2 ↦ match j with | 0 => !₂[3, 1] | 1 => !₂[-1, -2])
  | 2 => concatSubvectors (fun j : Fin 2 ↦ match j with | 0 => !₂[-2, 0] | 1 => !₂[0, 2])

private theorem norm_sq_vec2 (x y : ℝ) :
    ‖(!₂[x, y] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rfl

private theorem norm_sub_sq_vec2 (x₁ y₁ x₂ y₂ : ℝ) :
    ‖(!₂[x₁, y₁] : EuclideanSpace ℝ (Fin 2)) - !₂[x₂, y₂]‖ ^ 2 =
      (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rfl

/-- Unconditional non-degenerate intended-domain witness (`N = 3`, `M = 2`, `d_s = 2`, `K = 4`,
vector block size `B = 2`, SIMD width `w = 2`): exhibits a concrete codebook family and 3-vector
dataset with nonzero vector norms, an exact cross-block distance tie between centroid `1` (SIMD
block 0) and centroid `2` (SIMD block 1) broken deterministically to `1`, a second-block winner
(`3`), a trailing partial vector block (vector `2`), and exact agreement of `csPQConstruct` with
`pqConstructBaseline`. -/
theorem csPQ_nondegenerate_witness :
    ∃ (C : PQCodebook 2 2 4) (V : Fin 3 → EuclideanSpace ℝ (Fin (2 * 2))),
      let codes := csPQConstruct C V 2 2 (by omega) ⟨2, rfl⟩
      ‖subvector (V 0) 0‖ ^ 2 = 2 ∧
        ‖subvector (V 0) 1 - C 1 1‖ ^ 2 = ‖subvector (V 0) 1 - C 1 2‖ ^ 2 ∧
        codes 0 0 = 0 ∧ codes 0 1 = 1 ∧
        codes 1 0 = 3 ∧ codes 1 1 = 3 ∧
        codes 2 0 = 2 ∧ codes 2 1 = 2 ∧
        codes = pqConstructBaseline C V := by
  refine ⟨witnessCodebooks, witnessDataset, ?_⟩
  have hmain :=
    csPQConstruct_eq_pqConstructBaseline witnessCodebooks witnessDataset 2 (by omega) 2
      (by omega) ⟨2, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hmain⟩
  · simp only [witnessDataset, subvector_concatSubvectors, norm_sq_vec2]
    norm_num
  · simp only [witnessDataset, witnessCodebooks, witnessCodebook1, subvector_concatSubvectors,
      norm_sub_sq_vec2]
    norm_num
  · rw [hmain, pqConstructBaseline_apply, subspaceEncode_eq_detArgMin, detArgMin_eq_iff]
    refine ⟨fun l ↦ ?_, fun l hle ↦ ?_⟩ <;>
      fin_cases l <;>
      simp only [witnessDataset, witnessCodebooks, witnessCodebook0, subvector_concatSubvectors,
        norm_sub_sq_vec2] at * <;>
      norm_num at *
  · rw [hmain, pqConstructBaseline_apply, subspaceEncode_eq_detArgMin, detArgMin_eq_iff]
    refine ⟨fun l ↦ ?_, fun l hle ↦ ?_⟩ <;>
      fin_cases l <;>
      simp only [witnessDataset, witnessCodebooks, witnessCodebook1, subvector_concatSubvectors,
        norm_sub_sq_vec2] at * <;>
      norm_num at *
  · rw [hmain, pqConstructBaseline_apply, subspaceEncode_eq_detArgMin, detArgMin_eq_iff]
    refine ⟨fun l ↦ ?_, fun l hle ↦ ?_⟩ <;>
      fin_cases l <;>
      simp only [witnessDataset, witnessCodebooks, witnessCodebook0, subvector_concatSubvectors,
        norm_sub_sq_vec2] at * <;>
      norm_num at *
  · rw [hmain, pqConstructBaseline_apply, subspaceEncode_eq_detArgMin, detArgMin_eq_iff]
    refine ⟨fun l ↦ ?_, fun l hle ↦ ?_⟩ <;>
      fin_cases l <;>
      simp only [witnessDataset, witnessCodebooks, witnessCodebook1, subvector_concatSubvectors,
        norm_sub_sq_vec2] at * <;>
      norm_num at *
  · rw [hmain, pqConstructBaseline_apply, subspaceEncode_eq_detArgMin, detArgMin_eq_iff]
    refine ⟨fun l ↦ ?_, fun l hle ↦ ?_⟩ <;>
      fin_cases l <;>
      simp only [witnessDataset, witnessCodebooks, witnessCodebook0, subvector_concatSubvectors,
        norm_sub_sq_vec2] at * <;>
      norm_num at *
  · rw [hmain, pqConstructBaseline_apply, subspaceEncode_eq_detArgMin, detArgMin_eq_iff]
    refine ⟨fun l ↦ ?_, fun l hle ↦ ?_⟩ <;>
      fin_cases l <;>
      simp only [witnessDataset, witnessCodebooks, witnessCodebook1, subvector_concatSubvectors,
        norm_sub_sq_vec2] at * <;>
      norm_num at *

private def maskedCodebook : SubspaceCodebook 2 3
  | 0 => !₂[1, 0]
  | 1 => !₂[0, 1]
  | 2 => !₂[-2, -2]

/-- Unconditional witness for masked-tail SIMD execution when `w = 2` does not divide `K = 3`:
exhibits a concrete codebook and subvector whose winning centroid `2` resides in the partial
trailing SIMD block where lane `1` is masked. -/
theorem csPQ_masked_tail_witness :
    ∃ (C : SubspaceCodebook 2 3) (v : EuclideanSpace ℝ (Fin 2)),
      ¬ (2 ∣ 3) ∧
        simdCentroidParallelMasked (transposedCodebook C) (centroidBias C) v 2 (by omega) = 2 ∧
        subspaceEncode C v = 2 := by
  refine ⟨maskedCodebook, !₂[-2, -1], by omega, ?_, ?_⟩
  · rw [simdCentroidParallelMasked_eq_subspaceEncode, subspaceEncode_eq_detArgMin, detArgMin_eq_iff]
    refine ⟨fun l ↦ ?_, fun l hle ↦ ?_⟩ <;>
      fin_cases l <;>
      simp only [maskedCodebook, norm_sub_sq_vec2] at * <;>
      norm_num at *
  · rw [subspaceEncode_eq_detArgMin, detArgMin_eq_iff]
    refine ⟨fun l ↦ ?_, fun l hle ↦ ?_⟩ <;>
      fin_cases l <;>
      simp only [maskedCodebook, norm_sub_sq_vec2] at * <;>
      norm_num at *

end Witnesses

end Papers.arxiv_2605_25521

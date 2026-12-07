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
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Order.WithBot
public import Papers.arxiv_2605_25521.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2605_25521.RankingReformulation

/-!
# Algorithm 1: Centroid-Parallel SIMD Computation

This module formalizes Algorithm 1 (`alg:simd-accum`, *Centroid-Parallel SIMD Computation*) and
Section 4.2 (`sec:stage2`) of Ma et al., *CS-PQ: Cache-Friendly SIMD Product Quantization for
Large-Scale ANNS Index Construction* (`arXiv:2605.25521`, lines 414–566).

## Main definitions

* `Papers.arxiv_2605_25521.SIMDReg`, `Papers.arxiv_2605_25521.vecZero`,
  `Papers.arxiv_2605_25521.vecBroadcast`, `Papers.arxiv_2605_25521.vecLoad`,
  `Papers.arxiv_2605_25521.vecFMA`, `Papers.arxiv_2605_25521.vecSub`,
  `Papers.arxiv_2605_25521.vecArgMin`: exact lane-level SIMD register primitives corresponding to
  Algorithm 1 lines 437–454.
* `Papers.arxiv_2605_25521.simdAccumBlock`, `Papers.arxiv_2605_25521.simdBlockScore`: inner
  dimension FMA accumulation loop and block score evaluation (Algorithm 1 lines 437–450).
* `Papers.arxiv_2605_25521.SIMDMinState`, `Papers.arxiv_2605_25521.simdCombineState`,
  `Papers.arxiv_2605_25521.simdUpdateState`: running minimum `(best_score, best_idx)` state and
  deterministic smallest-index tie-breaking update (Algorithm 1 lines 429–430, 456–460).
* `Papers.arxiv_2605_25521.simdCentroidParallel`: full Algorithm 1 centroid-parallel SIMD
  computation for SIMD width `w` dividing codebook size `K`.
* `Papers.arxiv_2605_25521.simdCentroidParallelMasked`: masked-tail generalization of
  Algorithm 1 valid for arbitrary `w > 0` and `K > 0` without assuming `w ∣ K`.

## Main results

* `Papers.arxiv_2605_25521.simdAccumBlock_eq_inner`: register-resident FMA accumulation produces
  exact inner products `⟨v, c_{base + r}⟩` for every SIMD lane `r` (Section 4.2).
* `Papers.arxiv_2605_25521.simdBlockScore_eq_rankingScore`: combining accumulated inner products
  with offline bias terms recovers `rankingScore` on every lane (Section 4.2).
* `Papers.arxiv_2605_25521.simdCombineState_comm` and
  `Papers.arxiv_2605_25521.simdCombineState_assoc`: the deterministic update operator coincides
  with `min` in `(WithTop ℝ) ×ₗ Fin K`, hence is associative and commutative across blocks.
* `Papers.arxiv_2605_25521.simdCentroidParallel_eq_subspaceEncode`: Algorithm 1 produces the
  exact same deterministic PQ code as baseline squared-Euclidean encoding (Algorithm 1 + Section
  4.4 Correctness).
* `Papers.arxiv_2605_25521.simdCentroidParallel_width_invariant`: output is invariant under the
  SIMD register width `w` (e.g. scalar `w = 1`, AVX2 `w = 8`, AVX-512 `w = 16`).
* `Papers.arxiv_2605_25521.simdCentroidParallelMasked_eq_subspaceEncode`: masked-tail
  correctness for arbitrary `w > 0` and `K > 0`.
-/

public section

namespace Papers.arxiv_2605_25521

/-! ### SIMD Register Primitives (Algorithm 1, lines 437–454) -/

section SIMDPrimitives

/-- A `w`-lane SIMD register storing real values (`w` centroids processed concurrently). -/
abbrev SIMDReg (w : ℕ) : Type :=
  Fin w → ℝ

/-- `VecZero(w)`: zero-initialized `w`-lane SIMD register (Algorithm 1, line 437). -/
def vecZero (w : ℕ) : SIMDReg w :=
  fun _ ↦ 0

/-- `VecBroadcast(a)`: broadcasts scalar `a` across all `w` SIMD lanes (Algorithm 1, line 443). -/
def vecBroadcast (w : ℕ) (a : ℝ) : SIMDReg w :=
  fun _ ↦ a

/-- `VecLoad(row[base : base + w - 1])`: contiguous `w`-lane SIMD load starting at `base`
(Algorithm 1, lines 442 and 449). -/
def vecLoad {K w : ℕ} (row : Fin K → ℝ) (base : ℕ) (hbase : base + w ≤ K) : SIMDReg w :=
  fun r ↦ row ⟨base + r.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left r.isLt base) hbase⟩

/-- `FMA(x, vt, acc)`: lane-wise fused multiply-add `x * vt + acc` (Algorithm 1, line 444). -/
def vecFMA {w : ℕ} (x vt acc : SIMDReg w) : SIMDReg w :=
  fun r ↦ x r * vt r + acc r

/-- Lane-wise vector subtraction `bias - acc` (Algorithm 1, line 450). -/
def vecSub {w : ℕ} (bias acc : SIMDReg w) : SIMDReg w :=
  fun r ↦ bias r - acc r

/-- `VecArgMin(score)`: block-level SIMD reduction returning `(blk_min, blk_arg)` with
smallest-lane tie-breaking (Algorithm 1, line 454). -/
noncomputable def vecArgMin {w : ℕ} [NeZero w] (score : SIMDReg w) : ℝ × Fin w :=
  (score (detArgMin score), detArgMin score)

/-- Lane-level evaluation of `vecZero`. -/
theorem vecZero_apply (w : ℕ) (r : Fin w) : vecZero w r = 0 := by
  rfl

/-- Lane-level evaluation of `vecBroadcast`. -/
theorem vecBroadcast_apply (w : ℕ) (a : ℝ) (r : Fin w) : vecBroadcast w a r = a := by
  rfl

/-- Lane-level evaluation of `vecLoad`. -/
theorem vecLoad_apply {K w : ℕ} (row : Fin K → ℝ) (base : ℕ) (hbase : base + w ≤ K) (r : Fin w) :
    vecLoad row base hbase r =
      row ⟨base + r.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left r.isLt base) hbase⟩ := by
  rfl

/-- Lane-level evaluation of `vecFMA`. -/
theorem vecFMA_apply {w : ℕ} (x vt acc : SIMDReg w) (r : Fin w) :
    vecFMA x vt acc r = x r * vt r + acc r := by
  rfl

/-- Lane-level evaluation of `vecSub`. -/
theorem vecSub_apply {w : ℕ} (bias acc : SIMDReg w) (r : Fin w) :
    vecSub bias acc r = bias r - acc r := by
  rfl

/-- Specification of `vecArgMin`: its first component equals `score` at its second component,
which is `detArgMin score`. -/
theorem vecArgMin_eq {w : ℕ} [NeZero w] (score : SIMDReg w) :
    vecArgMin score = (score (detArgMin score), detArgMin score) := by
  rfl

end SIMDPrimitives

/-! ### Inner Dimension FMA Accumulation and Block Scores (Algorithm 1, lines 437–450) -/

section BlockAccumulation

private theorem fin_foldl_fma {n w : ℕ} (g : Fin n → Fin w → ℝ) (init : Fin w → ℝ) (r : Fin w) :
    Fin.foldl n (fun acc t r' ↦ g t r' + acc r') init r = init r + ∑ t : Fin n, g t r := by
  induction n generalizing init with
  | zero => simp only [Fin.foldl_zero, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  | succ n ih =>
    rw [Fin.foldl_succ, Fin.sum_univ_succ]
    have hrec := ih (fun t r' ↦ g t.succ r') (fun r' ↦ g 0 r' + init r')
    rw [hrec]
    ring

/-- Inner dimension FMA accumulation loop of Algorithm 1 (lines 437–445): iterates `t` over the
`d_s` subvector dimensions, loading `Cᵀ[t][base : base + w - 1]`, broadcasting `v[t]`, and
accumulating via `FMA` in a register-resident `w`-lane accumulator. -/
def simdAccumBlock {d_s K w : ℕ} (CT : Matrix (Fin d_s) (Fin K) ℝ)
    (v : EuclideanSpace ℝ (Fin d_s)) (base : ℕ) (hbase : base + w ≤ K) : SIMDReg w :=
  Fin.foldl d_s
    (fun acc t ↦ vecFMA (vecLoad (fun l ↦ CT t l) base hbase) (vecBroadcast w (v t)) acc)
    (vecZero w)

/-- Evaluates one SIMD block's transformed scores `score = bias - acc`
(Algorithm 1, lines 449–450). -/
def simdBlockScore {d_s K w : ℕ} (CT : Matrix (Fin d_s) (Fin K) ℝ) (b : Fin K → ℝ)
    (v : EuclideanSpace ℝ (Fin d_s)) (base : ℕ) (hbase : base + w ≤ K) : SIMDReg w :=
  vecSub (vecLoad b base hbase) (simdAccumBlock CT v base hbase)

/-- Exact lane-wise sum computed by `simdAccumBlock` on any matrix `CT`. -/
theorem simdAccumBlock_apply {d_s K w : ℕ} (CT : Matrix (Fin d_s) (Fin K) ℝ)
    (v : EuclideanSpace ℝ (Fin d_s)) (base : ℕ) (hbase : base + w ≤ K) (r : Fin w) :
    simdAccumBlock CT v base hbase r =
      ∑ t : Fin d_s,
        CT t ⟨base + r.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left r.isLt base) hbase⟩ * v t := by
  have h := fin_foldl_fma
    (fun (t : Fin d_s) (r' : Fin w) ↦
      CT t ⟨base + r'.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left r'.isLt base) hbase⟩ * v t)
    (vecZero w) r
  change Fin.foldl d_s
    (fun acc t r' ↦
      CT t ⟨base + r'.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left r'.isLt base) hbase⟩ * v t +
        acc r') (vecZero w) r = _
  rw [h, vecZero_apply, zero_add]

/-- Register-resident accumulation correctness (Section 4.2, lines 521–536): after processing all
`d_s` dimensions on the transposed codebook `Cᵀ`, lane `r` holds the exact inner product
`⟨v, c_{base + r}⟩`. -/
theorem simdAccumBlock_eq_inner {d_s K w : ℕ} (C : SubspaceCodebook d_s K)
    (v : EuclideanSpace ℝ (Fin d_s)) (base : ℕ) (hbase : base + w ≤ K) (r : Fin w) :
    simdAccumBlock (transposedCodebook C) v base hbase r =
      inner ℝ v (C ⟨base + r.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left r.isLt base) hbase⟩) := by
  rw [simdAccumBlock_apply, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [transposedCodebook_apply, dotProduct, Pi.star_apply, star_trivial]

/-- Block score correctness (Section 4.2, lines 536–538): combining the register-resident inner
products with the offline bias vector yields `rankingScore v c_{base + r}` on every lane `r`. -/
theorem simdBlockScore_eq_rankingScore {d_s K w : ℕ} (C : SubspaceCodebook d_s K)
    (v : EuclideanSpace ℝ (Fin d_s)) (base : ℕ) (hbase : base + w ≤ K) (r : Fin w) :
    simdBlockScore (transposedCodebook C) (centroidBias C) v base hbase r =
      rankingScore v
        (C ⟨base + r.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left r.isLt base) hbase⟩) := by
  rw [simdBlockScore, vecSub_apply, vecLoad_apply, simdAccumBlock_eq_inner,
    rankingScore_eq_bias_sub_inner]

end BlockAccumulation

/-! ### Running Minimum State and Deterministic Reduction (Algorithm 1, lines 429–430, 456–460) -/

section MinState

/-- Running global minimum state `(best_score, best_idx)` maintained across SIMD centroid blocks
in Algorithm 1 (`alg:simd-accum`, lines 429–430 and 456–460). -/
@[ext]
structure SIMDMinState (K : ℕ) where
  /-- Current minimum score (`⊤` represents `+∞` before the first block). -/
  bestScore : WithTop ℝ
  /-- Global centroid index achieving `bestScore` (smallest index on ties). -/
  bestIdx : Fin K

/-- Initial running state `(best_score = +∞, best_idx = 0)` (Algorithm 1, lines 429–430,
0-indexed). -/
def SIMDMinState.init {K : ℕ} [NeZero K] : SIMDMinState K :=
  ⟨⊤, 0⟩

/-- Embeds `SIMDMinState K` into the lexicographic linear order `(WithTop ℝ) ×ₗ Fin K`. -/
def SIMDMinState.toLex {K : ℕ} (st : SIMDMinState K) : WithTop ℝ ×ₗ Fin K :=
  _root_.toLex (st.bestScore, st.bestIdx)

/-- `SIMDMinState.toLex` is injective. -/
theorem SIMDMinState.toLex_injective {K : ℕ} :
    Function.Injective (SIMDMinState.toLex (K := K)) := by
  intro a b h
  have h' := congrArg ofLex h
  cases a
  cases b
  simp only [SIMDMinState.toLex, ofLex_toLex, Prod.mk.injEq] at h'
  exact congrArg₂ SIMDMinState.mk h'.1 h'.2

/-- Deterministic tie-breaking combination of two running minimum states, selecting `st₂` iff
`st₂.bestScore < st₁.bestScore ∨ (st₂.bestScore = st₁.bestScore ∧ st₂.bestIdx < st₁.bestIdx)`. -/
noncomputable def simdCombineState {K : ℕ} (st₁ st₂ : SIMDMinState K) : SIMDMinState K :=
  if st₂.bestScore < st₁.bestScore ∨
      (st₂.bestScore = st₁.bestScore ∧ st₂.bestIdx < st₁.bestIdx) then
    st₂
  else
    st₁

/-- Algorithm 1 global update rule (lines 456–460): compares `(blk_min, candIdx)` against the
running global state `st`, resolving ties by smaller global index. -/
noncomputable def simdUpdateState {K : ℕ} (st : SIMDMinState K) (blkMin : ℝ)
    (candIdx : Fin K) : SIMDMinState K :=
  simdCombineState st ⟨(blkMin : WithTop ℝ), candIdx⟩

/-- Explicit conditional form of `simdUpdateState` matching Algorithm 1 lines 456–460. -/
theorem simdUpdateState_eq {K : ℕ} (st : SIMDMinState K) (blkMin : ℝ) (candIdx : Fin K) :
    simdUpdateState st blkMin candIdx =
      if (blkMin : WithTop ℝ) < st.bestScore ∨
          ((blkMin : WithTop ℝ) = st.bestScore ∧ candIdx < st.bestIdx) then
        ⟨(blkMin : WithTop ℝ), candIdx⟩
      else
        st := by
  rfl

/-- `simdCombineState` corresponds exactly to `min` in the lexicographic linear order
`(WithTop ℝ) ×ₗ Fin K`. -/
theorem simdCombineState_toLex {K : ℕ} (st₁ st₂ : SIMDMinState K) :
    (simdCombineState st₁ st₂).toLex = min st₁.toLex st₂.toLex := by
  have hlt :
      (st₂.bestScore < st₁.bestScore ∨
        (st₂.bestScore = st₁.bestScore ∧ st₂.bestIdx < st₁.bestIdx)) ↔
      st₂.toLex < st₁.toLex := by
    simpa only [SIMDMinState.toLex] using
      (Prod.Lex.toLex_lt_toLex (x := (st₂.bestScore, st₂.bestIdx))
        (y := (st₁.bestScore, st₁.bestIdx))).symm
  unfold simdCombineState
  by_cases h : st₂.toLex < st₁.toLex
  · have hc := hlt.mpr h
    simp only [hc, ↓reduceIte, min_eq_right h.le]
  · have hc := mt hlt.mp h
    simp only [hc, ↓reduceIte, min_eq_left (le_of_not_gt h)]

/-- `simdCombineState` is commutative. -/
theorem simdCombineState_comm {K : ℕ} (st₁ st₂ : SIMDMinState K) :
    simdCombineState st₁ st₂ = simdCombineState st₂ st₁ :=
  SIMDMinState.toLex_injective (by
    rw [simdCombineState_toLex, simdCombineState_toLex, min_comm])

/-- `simdCombineState` is associative. -/
theorem simdCombineState_assoc {K : ℕ} (st₁ st₂ st₃ : SIMDMinState K) :
    simdCombineState (simdCombineState st₁ st₂) st₃ =
      simdCombineState st₁ (simdCombineState st₂ st₃) :=
  SIMDMinState.toLex_injective (by
    simp only [simdCombineState_toLex, min_assoc])

/-- `simdCombineState` is idempotent. -/
theorem simdCombineState_idem {K : ℕ} (st : SIMDMinState K) :
    simdCombineState st st = st :=
  SIMDMinState.toLex_injective (by
    rw [simdCombineState_toLex, min_self])

/-- Combining the initial `(+∞, 0)` state with any finite-score state returns the finite-score
state. -/
theorem simdUpdateState_init {K : ℕ} [NeZero K] (blkMin : ℝ) (candIdx : Fin K) :
    simdUpdateState SIMDMinState.init blkMin candIdx = ⟨(blkMin : WithTop ℝ), candIdx⟩ := by
  rw [simdUpdateState_eq]
  have hlt : (blkMin : WithTop ℝ) < (SIMDMinState.init (K := K)).bestScore :=
    WithTop.coe_lt_top blkMin
  simp only [hlt, true_or, ↓reduceIte]

end MinState

/-! ### Full Algorithm 1 Execution and Correctness (Algorithm 1, lines 429–464) -/

section Algorithm1

private theorem fin_foldl_combine_toLex {n K : ℕ} (g : Fin n → SIMDMinState K)
    (init : SIMDMinState K) :
    (Fin.foldl n (fun st q ↦ simdCombineState st (g q)) init).toLex =
      Fin.foldl n (fun acc q ↦ min acc (g q).toLex) init.toLex := by
  induction n generalizing init with
  | zero => simp only [Fin.foldl_zero]
  | succ n ih =>
    rw [Fin.foldl_succ, Fin.foldl_succ, ih (fun q ↦ g q.succ) (simdCombineState init (g 0)),
      simdCombineState_toLex]

private theorem fin_foldl_min_le {n : ℕ} {α : Type*} [LinearOrder α] (g : Fin n → α) (init : α) :
    Fin.foldl n (fun acc q ↦ min acc (g q)) init ≤ init ∧
      ∀ q : Fin n, Fin.foldl n (fun acc q ↦ min acc (g q)) init ≤ g q := by
  induction n generalizing init with
  | zero => exact ⟨le_rfl, fun q ↦ Fin.elim0 q⟩
  | succ n ih =>
    rw [Fin.foldl_succ]
    obtain ⟨hinit, hrest⟩ := ih (fun q ↦ g q.succ) (min init (g 0))
    refine ⟨hinit.trans (min_le_left _ _), fun q ↦ ?_⟩
    refine Fin.cases ?_ (fun q' ↦ hrest q') q
    exact hinit.trans (min_le_right _ _)

private theorem fin_foldl_min_mem {n : ℕ} {α : Type*} [LinearOrder α] (g : Fin n → α) (init : α) :
    Fin.foldl n (fun acc q ↦ min acc (g q)) init = init ∨
      ∃ q : Fin n, Fin.foldl n (fun acc q ↦ min acc (g q)) init = g q := by
  induction n generalizing init with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rw [Fin.foldl_succ]
    rcases ih (fun q ↦ g q.succ) (min init (g 0)) with h | ⟨q', hq'⟩
    · rcases min_choice init (g 0) with hmin | hmin
      · exact Or.inl (h.trans hmin)
      · exact Or.inr ⟨0, h.trans hmin⟩
    · exact Or.inr ⟨q'.succ, hq'⟩

private theorem block_base_add_le {K w : ℕ} (hdiv : w ∣ K) (q : Fin (K / w)) :
    q.val * w + w ≤ K := by
  rcases hdiv with ⟨m, rfl⟩
  by_cases hw : w = 0
  · subst hw
    simp only [Nat.div_zero] at q
    exact Fin.elim0 q
  · have hq : q.val < m := by
      simpa only [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hw)] using q.isLt
    have hmul : (q.val + 1) * w ≤ m * w := Nat.mul_le_mul_right w (Nat.succ_le_of_lt hq)
    simpa only [Nat.add_mul, Nat.one_mul, Nat.mul_comm w m] using hmul

private theorem block_count_pos {K w : ℕ} [NeZero K] (hw : 0 < w) (hdiv : w ∣ K) :
    0 < K / w := by
  rcases hdiv with ⟨m, rfl⟩
  have hm : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
    subst hm0
    exact NeZero.ne 0 (by simp)
  simpa only [Nat.mul_div_cancel_left _ hw] using hm

/-- State-returning form of Algorithm 1 (`alg:simd-accum`): processes centroids in `K / w`
contiguous SIMD blocks of width `w`, keeping accumulation and block reduction register-resident
and maintaining the running `(best_score, best_idx)` state. -/
noncomputable def simdCentroidParallelState {d_s K : ℕ} [NeZero K]
    (CT : Matrix (Fin d_s) (Fin K) ℝ) (b : Fin K → ℝ) (v : EuclideanSpace ℝ (Fin d_s))
    (w : ℕ) (hw : 0 < w) (hdiv : w ∣ K) : SIMDMinState K :=
  have : NeZero w := ⟨Nat.ne_of_gt hw⟩
  Fin.foldl (K / w)
    (fun st q ↦
      let base := q.val * w
      let hbase : base + w ≤ K := block_base_add_le hdiv q
      let score := simdBlockScore CT b v base hbase
      let blk := vecArgMin score
      let candIdx : Fin K :=
        ⟨base + blk.2.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left blk.2.isLt base) hbase⟩
      simdUpdateState st blk.1 candIdx)
    SIMDMinState.init

/-- Algorithm 1 (`alg:simd-accum`, *Centroid-Parallel SIMD Computation*): returns the global
centroid index minimizing the transformed score with deterministic smallest-index tie-breaking. -/
noncomputable def simdCentroidParallel {d_s K : ℕ} [NeZero K]
    (CT : Matrix (Fin d_s) (Fin K) ℝ) (b : Fin K → ℝ) (v : EuclideanSpace ℝ (Fin d_s))
    (w : ℕ) (hw : 0 < w) (hdiv : w ∣ K) : Fin K :=
  (simdCentroidParallelState CT b v w hw hdiv).bestIdx

/-- Full invariant of `simdCentroidParallelState`: on the transposed codebook `Cᵀ` and offline
bias `centroidBias C`, the final running state holds `(rankingScore v (C z), z)` where
`z = subspaceEncodeReformulated C v`. -/
theorem simdCentroidParallelState_eq {d_s K : ℕ} [NeZero K] (C : SubspaceCodebook d_s K)
    (v : EuclideanSpace ℝ (Fin d_s)) (w : ℕ) (hw : 0 < w) (hdiv : w ∣ K) :
    simdCentroidParallelState (transposedCodebook C) (centroidBias C) v w hw hdiv =
      ⟨(rankingScore v (C (subspaceEncodeReformulated C v)) : WithTop ℝ),
        subspaceEncodeReformulated C v⟩ := by
  have hneW : NeZero w := ⟨Nat.ne_of_gt hw⟩
  let s : Fin K → ℝ := fun l ↦ rankingScore v (C l)
  let blkState : Fin (K / w) → SIMDMinState K := fun q ↦
    let base := q.val * w
    let hbase : base + w ≤ K := block_base_add_le hdiv q
    let score := simdBlockScore (transposedCodebook C) (centroidBias C) v base hbase
    let blk := vecArgMin score
    let candIdx : Fin K :=
      ⟨base + blk.2.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left blk.2.isLt base) hbase⟩
    ⟨(blk.1 : WithTop ℝ), candIdx⟩
  have hres_def :
      simdCentroidParallelState (transposedCodebook C) (centroidBias C) v w hw hdiv =
        Fin.foldl (K / w) (fun st q ↦ simdCombineState st (blkState q)) SIMDMinState.init := rfl
  set res := simdCentroidParallelState (transposedCodebook C) (centroidBias C) v w hw hdiv
  have htoLex : res.toLex =
      Fin.foldl (K / w) (fun acc q ↦ min acc (blkState q).toLex) SIMDMinState.init.toLex := by
    rw [hres_def, fin_foldl_combine_toLex]
  have hblk_score : ∀ q : Fin (K / w),
      (blkState q).bestScore = (s (blkState q).bestIdx : WithTop ℝ) := by
    intro q
    simp only [blkState, vecArgMin, s]
    exact congrArg (WithTop.some) (simdBlockScore_eq_rankingScore C v (q.val * w)
      (block_base_add_le hdiv q) _)
  have hblk_le_lane : ∀ (q : Fin (K / w)) (r : Fin w),
      (blkState q).toLex ≤
        _root_.toLex
          ((s ⟨q.val * w + r.val,
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left r.isLt (q.val * w))
              (block_base_add_le hdiv q)⟩ : WithTop ℝ),
          (⟨q.val * w + r.val,
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left r.isLt (q.val * w))
              (block_base_add_le hdiv q)⟩ : Fin K)) := by
    intro q r
    set base := q.val * w
    set hbase : base + w ≤ K := block_base_add_le hdiv q
    set score := simdBlockScore (transposedCodebook C) (centroidBias C) v base hbase
    have hle_score : score (detArgMin score) ≤ score r := detArgMin_le score r
    have hscore_min : score (detArgMin score) =
        s ⟨base + (detArgMin score).val,
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left (detArgMin score).isLt base) hbase⟩ :=
      simdBlockScore_eq_rankingScore C v base hbase (detArgMin score)
    have hscore_r : score r =
        s ⟨base + r.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left r.isLt base) hbase⟩ :=
      simdBlockScore_eq_rankingScore C v base hbase r
    rw [SIMDMinState.toLex, Prod.Lex.toLex_le_toLex, hblk_score q]
    change (s ⟨base + (detArgMin score).val,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left (detArgMin score).isLt base) hbase⟩ : WithTop ℝ) <
      (s ⟨base + r.val,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left r.isLt base) hbase⟩ : WithTop ℝ) ∨
      ((s ⟨base + (detArgMin score).val,
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left (detArgMin score).isLt base) hbase⟩ : WithTop ℝ) =
        (s ⟨base + r.val,
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left r.isLt base) hbase⟩ : WithTop ℝ) ∧
        (⟨base + (detArgMin score).val,
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left (detArgMin score).isLt base) hbase⟩ : Fin K) ≤
        ⟨base + r.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left r.isLt base) hbase⟩)
    rw [hscore_min, hscore_r] at hle_score
    rcases lt_or_eq_of_le hle_score with hlt | heq
    · exact Or.inl (WithTop.coe_lt_coe.mpr hlt)
    · refine Or.inr ⟨congrArg WithTop.some heq, ?_⟩
      have harg_le : detArgMin score ≤ r :=
        detArgMin_le_of_le score (by rw [hscore_min, hscore_r]; exact heq.ge)
      exact Fin.le_iff_val_le_val.mpr
        (Nat.add_le_add_left (Fin.le_iff_val_le_val.mp harg_le) base)
  -- Step 1: `res` equals some `blkState q`, so `res.bestScore` matches `s res.bestIdx`.
  have hpos : 0 < K / w := block_count_pos hw hdiv
  have hle_all := (fin_foldl_min_le (fun q ↦ (blkState q).toLex) SIMDMinState.init.toLex).2
  have hmem := fin_foldl_min_mem (fun q ↦ (blkState q).toLex) SIMDMinState.init.toLex
  have hne_init : res.toLex ≠ SIMDMinState.init.toLex := by
    intro heq
    have hle0 := hle_all ⟨0, hpos⟩
    rw [← htoLex, heq, SIMDMinState.toLex, SIMDMinState.toLex, Prod.Lex.toLex_le_toLex] at hle0
    have hsc0 := hblk_score ⟨0, hpos⟩
    rw [hsc0] at hle0
    rcases hle0 with hlt | ⟨heqtop, _⟩
    · exact not_lt_of_ge le_top hlt
    · exact WithTop.top_ne_coe heqtop
  obtain ⟨q0, hq0⟩ : ∃ q : Fin (K / w), res = blkState q := by
    rcases hmem with hinit | ⟨q0, hq0⟩
    · exact absurd (htoLex.trans hinit) hne_init
    · exact ⟨q0, SIMDMinState.toLex_injective (htoLex.trans hq0)⟩
  have hres_score : res.bestScore = (s res.bestIdx : WithTop ℝ) := by
    rw [hq0, hblk_score q0]
  -- Step 2: `res.toLex` is ≤ `(s l, l)` for every `l : Fin K`.
  have hres_le : ∀ l : Fin K, res.toLex ≤ _root_.toLex ((s l : WithTop ℝ), l) := by
    intro l
    have hq_lt : l.val / w < K / w := by
      rcases hdiv with ⟨m, rfl⟩
      rw [Nat.mul_div_cancel_left _ hw]
      exact Nat.div_lt_of_lt_mul l.isLt
    let q : Fin (K / w) := ⟨l.val / w, hq_lt⟩
    let r : Fin w := ⟨l.val % w, Nat.mod_lt l.val hw⟩
    have hdecomp : q.val * w + r.val = l.val := by
      simpa only [q, r, Nat.mul_comm] using Nat.div_add_mod l.val w
    have hl_eq :
        (⟨q.val * w + r.val,
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left r.isLt (q.val * w))
            (block_base_add_le hdiv q)⟩ : Fin K) = l :=
      Fin.ext hdecomp
    have h1 : res.toLex ≤ (blkState q).toLex := by
      rw [htoLex]
      exact hle_all q
    have h2 := hblk_le_lane q r
    rw [hl_eq] at h2
    exact h1.trans h2
  -- Step 3: Conclude `res.bestIdx = subspaceEncodeReformulated C v` via `detArgMin_eq_iff`.
  have hidx_eq : res.bestIdx = subspaceEncodeReformulated C v := by
    rw [subspaceEncodeReformulated_eq_detArgMin]
    symm
    rw [detArgMin_eq_iff]
    constructor
    · intro l
      have h := hres_le l
      rw [SIMDMinState.toLex, hres_score, Prod.Lex.toLex_le_toLex] at h
      rcases h with hlt | ⟨heq, _⟩
      · exact (WithTop.coe_lt_coe.mp hlt).le
      · exact (WithTop.coe_eq_coe.mp heq).le
    · intro l hle
      have h := hres_le l
      rw [SIMDMinState.toLex, hres_score, Prod.Lex.toLex_le_toLex] at h
      rcases h with hlt | ⟨_, hidx⟩
      · exact absurd (WithTop.coe_lt_coe.mp hlt) (not_lt_of_ge hle)
      · exact hidx
  exact SIMDMinState.ext (by rw [hres_score, hidx_eq]) hidx_eq

/-- Algorithm 1 computes the exact reformulated subspace PQ code (`alg:simd-accum`, Section 4.2). -/
theorem simdCentroidParallel_eq_subspaceEncodeReformulated {d_s K : ℕ} [NeZero K]
    (C : SubspaceCodebook d_s K) (v : EuclideanSpace ℝ (Fin d_s))
    (w : ℕ) (hw : 0 < w) (hdiv : w ∣ K) :
    simdCentroidParallel (transposedCodebook C) (centroidBias C) v w hw hdiv =
      subspaceEncodeReformulated C v :=
  congrArg SIMDMinState.bestIdx (simdCentroidParallelState_eq C v w hw hdiv)

/-- Main Algorithm 1 correctness theorem (`alg:simd-accum`, Sections 4.2 and 4.4): centroid-parallel
SIMD computation over the transposed codebook `Cᵀ` and offline bias `centroidBias C` returns the
exact same deterministic PQ code as baseline squared-Euclidean distance encoding. -/
theorem simdCentroidParallel_eq_subspaceEncode {d_s K : ℕ} [NeZero K]
    (C : SubspaceCodebook d_s K) (v : EuclideanSpace ℝ (Fin d_s))
    (w : ℕ) (hw : 0 < w) (hdiv : w ∣ K) :
    simdCentroidParallel (transposedCodebook C) (centroidBias C) v w hw hdiv =
      subspaceEncode C v := by
  rw [simdCentroidParallel_eq_subspaceEncodeReformulated,
    subspaceEncodeReformulated_eq_subspaceEncode]

/-- SIMD-width invariance (Section 4.2, deterministic reproducible PQ codes): Algorithm 1 yields
identical PQ codes for any two SIMD widths `w₁, w₂` dividing `K` (e.g., scalar `w = 1`, AVX2
`w = 8`, AVX-512 `w = 16`). -/
theorem simdCentroidParallel_width_invariant {d_s K : ℕ} [NeZero K]
    (C : SubspaceCodebook d_s K) (v : EuclideanSpace ℝ (Fin d_s))
    {w₁ w₂ : ℕ} (hw₁ : 0 < w₁) (hdiv₁ : w₁ ∣ K) (hw₂ : 0 < w₂) (hdiv₂ : w₂ ∣ K) :
    simdCentroidParallel (transposedCodebook C) (centroidBias C) v w₁ hw₁ hdiv₁ =
      simdCentroidParallel (transposedCodebook C) (centroidBias C) v w₂ hw₂ hdiv₂ := by
  rw [simdCentroidParallel_eq_subspaceEncode, simdCentroidParallel_eq_subspaceEncode]

/-- Exact block-count and vector-FMA operation count identities for Algorithm 1: the `K`
centroids partition into `K / w` blocks of width `w`, requiring `(K / w) * d_s` vector FMA
instructions whose `w` lanes cover all `K * d_s` scalar multiply-adds. -/
theorem simdCentroidParallel_fma_count {d_s K w : ℕ} (hdiv : w ∣ K) :
    (K / w) * w = K ∧ (K / w) * d_s * w = K * d_s := by
  have hKw : (K / w) * w = K := Nat.div_mul_cancel hdiv
  refine ⟨hKw, ?_⟩
  calc
    (K / w) * d_s * w = (K / w) * w * d_s := by ring
    _ = K * d_s := by rw [hKw]

end Algorithm1

/-! ### Masked-Tail Generalization for Arbitrary SIMD Width `w > 0` -/

section MaskedTail

/-- Masked `w`-lane SIMD load returning `0` on out-of-range lanes `base + r ≥ K`. -/
def vecLoadMasked {K w : ℕ} (row : Fin K → ℝ) (base : ℕ) : SIMDReg w :=
  fun r ↦ if h : base + r.val < K then row ⟨base + r.val, h⟩ else 0

/-- Masked inner dimension FMA accumulation loop for arbitrary `base` (no divisibility needed). -/
def simdAccumBlockMasked {d_s K w : ℕ} (CT : Matrix (Fin d_s) (Fin K) ℝ)
    (v : EuclideanSpace ℝ (Fin d_s)) (base : ℕ) : SIMDReg w :=
  Fin.foldl d_s
    (fun acc t ↦ vecFMA (vecLoadMasked (fun l ↦ CT t l) base) (vecBroadcast w (v t)) acc)
    (vecZero w)

/-- Masked block score vector in `WithTop ℝ`, assigning `⊤` (`+∞`) to out-of-range lanes
`base + r ≥ K` so they can never win `VecArgMin`. -/
def simdBlockScoreMasked {d_s K w : ℕ} (CT : Matrix (Fin d_s) (Fin K) ℝ) (b : Fin K → ℝ)
    (v : EuclideanSpace ℝ (Fin d_s)) (base : ℕ) : Fin w → WithTop ℝ :=
  let acc := simdAccumBlockMasked CT v base
  fun r ↦ if h : base + r.val < K then ((b ⟨base + r.val, h⟩ - acc r : ℝ) : WithTop ℝ) else ⊤

private theorem masked_block_base_lt {K w : ℕ} (hw : 0 < w) (q : Fin ((K + w - 1) / w)) :
    q.val * w < K := by
  by_contra hge
  push Not at hge
  have hcomm : w * q.val = q.val * w := Nat.mul_comm w q.val
  have h2 : (K + w - 1) / w ≤ q.val := by
    rw [Nat.div_le_iff_le_mul_add_pred hw]
    omega
  exact absurd q.isLt (not_lt_of_ge h2)

private theorem masked_block_count_pos {K w : ℕ} [NeZero K] (hw : 0 < w) :
    0 < (K + w - 1) / w := by
  have hK : 0 < K := NeZero.pos K
  rw [Nat.div_pos_iff]
  exact ⟨hw, by omega⟩

/-- Masked-tail generalization of Algorithm 1 (`alg:simd-accum`) valid for any codebook size
`K > 0` and any SIMD width `w > 0`, without requiring `w ∣ K`. -/
noncomputable def simdCentroidParallelMasked {d_s K : ℕ} [NeZero K]
    (CT : Matrix (Fin d_s) (Fin K) ℝ) (b : Fin K → ℝ) (v : EuclideanSpace ℝ (Fin d_s))
    (w : ℕ) (hw : 0 < w) : Fin K :=
  have : NeZero w := ⟨Nat.ne_of_gt hw⟩
  (Fin.foldl ((K + w - 1) / w)
    (fun st q ↦
      let base := q.val * w
      let score := simdBlockScoreMasked CT b v base
      let arg := detArgMin score
      let blkMin := score arg
      let hbase0 : base + 0 < K := by simpa only [add_zero] using masked_block_base_lt hw q
      let harg_lt : base + arg.val < K := by
        by_contra hge
        have htop : score arg = ⊤ := by simp only [score, simdBlockScoreMasked, hge, ↓reduceDIte]
        have hle0 : score arg ≤ score ⟨0, hw⟩ := detArgMin_le score ⟨0, hw⟩
        have hfin0 : score ⟨0, hw⟩ =
            ((b ⟨base + 0, hbase0⟩ - simdAccumBlockMasked CT v base ⟨0, hw⟩ : ℝ) : WithTop ℝ) := by
          simp only [score, simdBlockScoreMasked, hbase0, ↓reduceDIte]
        rw [htop, hfin0] at hle0
        exact not_lt_of_ge hle0 (WithTop.coe_lt_top _)
      simdCombineState st ⟨blkMin, ⟨base + arg.val, harg_lt⟩⟩)
    SIMDMinState.init).bestIdx

/-- Masked-tail inner-product correctness on every in-bounds lane `base + r < K`. -/
theorem simdAccumBlockMasked_eq_inner {d_s K w : ℕ} (C : SubspaceCodebook d_s K)
    (v : EuclideanSpace ℝ (Fin d_s)) (base : ℕ) (r : Fin w) (hr : base + r.val < K) :
    simdAccumBlockMasked (transposedCodebook C) v base r = inner ℝ v (C ⟨base + r.val, hr⟩) := by
  have h := fin_foldl_fma
    (fun (t : Fin d_s) (r' : Fin w) ↦
      (if h : base + r'.val < K then transposedCodebook C t ⟨base + r'.val, h⟩ else 0) * v t)
    (vecZero w) r
  have h' : simdAccumBlockMasked (transposedCodebook C) v base r =
      ∑ t : Fin d_s,
        (if h : base + r.val < K then transposedCodebook C t ⟨base + r.val, h⟩ else 0) * v t := by
    change Fin.foldl d_s
      (fun acc t r' ↦
        (if h : base + r'.val < K then transposedCodebook C t ⟨base + r'.val, h⟩ else 0) * v t +
          acc r') (vecZero w) r = _
    rw [h, vecZero_apply, zero_add]
  rw [h', EuclideanSpace.inner_eq_star_dotProduct]
  simp only [hr, dite_true, transposedCodebook_apply, dotProduct, Pi.star_apply, star_trivial]

/-- Masked-tail Algorithm 1 correctness: for any codebook size `K > 0` and any SIMD width `w > 0`
(even when `¬ (w ∣ K)`), `simdCentroidParallelMasked` returns the exact baseline PQ code. -/
theorem simdCentroidParallelMasked_eq_subspaceEncode {d_s K : ℕ} [NeZero K]
    (C : SubspaceCodebook d_s K) (v : EuclideanSpace ℝ (Fin d_s)) (w : ℕ) (hw : 0 < w) :
    simdCentroidParallelMasked (transposedCodebook C) (centroidBias C) v w hw =
      subspaceEncode C v := by
  have hneW : NeZero w := ⟨Nat.ne_of_gt hw⟩
  let s : Fin K → ℝ := fun l ↦ rankingScore v (C l)
  have hscore_in : ∀ (base : ℕ) (r : Fin w) (hr : base + r.val < K),
      simdBlockScoreMasked (transposedCodebook C) (centroidBias C) v base r =
        (s ⟨base + r.val, hr⟩ : WithTop ℝ) := by
    intro base r hr
    simp only [simdBlockScoreMasked, hr, dite_true, simdAccumBlockMasked_eq_inner C v base r hr,
      ← rankingScore_eq_bias_sub_inner, s]
  let blkState : Fin ((K + w - 1) / w) → SIMDMinState K := fun q ↦
    let base := q.val * w
    let score := simdBlockScoreMasked (transposedCodebook C) (centroidBias C) v base
    let arg := detArgMin score
    let hbase0 : base + 0 < K := by simpa only [add_zero] using masked_block_base_lt hw q
    let harg_lt : base + arg.val < K := by
      by_contra hge
      have htop : score arg = ⊤ := by simp only [score, simdBlockScoreMasked, hge, ↓reduceDIte]
      have hle0 : score arg ≤ score ⟨0, hw⟩ := detArgMin_le score ⟨0, hw⟩
      have hfin0 : score ⟨0, hw⟩ = (s ⟨base + 0, hbase0⟩ : WithTop ℝ) :=
        hscore_in base ⟨0, hw⟩ hbase0
      rw [htop, hfin0] at hle0
      exact not_lt_of_ge hle0 (WithTop.coe_lt_top _)
    ⟨score arg, ⟨base + arg.val, harg_lt⟩⟩
  set res := Fin.foldl ((K + w - 1) / w)
    (fun st q ↦ simdCombineState st (blkState q)) SIMDMinState.init
  have hres_idx : simdCentroidParallelMasked (transposedCodebook C) (centroidBias C) v w hw =
      res.bestIdx := rfl
  have htoLex : res.toLex =
      Fin.foldl ((K + w - 1) / w) (fun acc q ↦ min acc (blkState q).toLex)
        SIMDMinState.init.toLex :=
    fin_foldl_combine_toLex blkState SIMDMinState.init
  have hblk_score : ∀ q : Fin ((K + w - 1) / w),
      (blkState q).bestScore = (s (blkState q).bestIdx : WithTop ℝ) := by
    intro q
    exact hscore_in (q.val * w) _ _
  have hpos : 0 < (K + w - 1) / w := masked_block_count_pos hw
  have hle_all := (fin_foldl_min_le (fun q ↦ (blkState q).toLex) SIMDMinState.init.toLex).2
  have hmem := fin_foldl_min_mem (fun q ↦ (blkState q).toLex) SIMDMinState.init.toLex
  have hne_init : res.toLex ≠ SIMDMinState.init.toLex := by
    intro heq
    have hle0 := hle_all ⟨0, hpos⟩
    rw [← htoLex, heq, SIMDMinState.toLex, SIMDMinState.toLex, Prod.Lex.toLex_le_toLex,
      hblk_score ⟨0, hpos⟩] at hle0
    rcases hle0 with hlt | ⟨heqtop, _⟩
    · exact not_lt_of_ge le_top hlt
    · exact WithTop.top_ne_coe heqtop
  obtain ⟨q0, hq0⟩ : ∃ q : Fin ((K + w - 1) / w), res = blkState q := by
    rcases hmem with hinit | ⟨q0, hq0⟩
    · exact absurd (htoLex.trans hinit) hne_init
    · exact ⟨q0, SIMDMinState.toLex_injective (htoLex.trans hq0)⟩
  have hres_score : res.bestScore = (s res.bestIdx : WithTop ℝ) := by
    rw [hq0, hblk_score q0]
  have hres_le : ∀ l : Fin K, res.toLex ≤ _root_.toLex ((s l : WithTop ℝ), l) := by
    intro l
    have hq_lt : l.val / w < (K + w - 1) / w := by
      have hle : l.val ≤ K - 1 := Nat.le_sub_one_of_lt l.isLt
      have hdiv_le : l.val / w ≤ (K - 1) / w := Nat.div_le_div_right hle
      have hsucc : (K - 1) / w + 1 = (K + w - 1) / w := by
        have hK : 1 ≤ K := NeZero.one_le
        have hrew : K + w - 1 = (K - 1) + w := by omega
        rw [hrew, Nat.add_div_right _ hw]
      omega
    let q : Fin ((K + w - 1) / w) := ⟨l.val / w, hq_lt⟩
    let r : Fin w := ⟨l.val % w, Nat.mod_lt l.val hw⟩
    have hdecomp : q.val * w + r.val = l.val := by
      simpa only [q, r, Nat.mul_comm] using Nat.div_add_mod l.val w
    have hr_lt : q.val * w + r.val < K := hdecomp.symm ▸ l.isLt
    have h1 : res.toLex ≤ (blkState q).toLex := by
      rw [htoLex]
      exact hle_all q
    have h2 : (blkState q).toLex ≤ _root_.toLex ((s l : WithTop ℝ), l) := by
      set score := simdBlockScoreMasked (transposedCodebook C) (centroidBias C) v (q.val * w)
      have hle_sc : score (detArgMin score) ≤ score r := detArgMin_le score r
      have hsc_r : score r = (s l : WithTop ℝ) := by
        have hsr : score r = (s ⟨q.val * w + r.val, hr_lt⟩ : WithTop ℝ) :=
          hscore_in (q.val * w) r hr_lt
        rw [hsr]
        congr 1
        exact congrArg s (Fin.ext hdecomp)
      rw [SIMDMinState.toLex, Prod.Lex.toLex_le_toLex]
      change score (detArgMin score) < (s l : WithTop ℝ) ∨
        (score (detArgMin score) = (s l : WithTop ℝ) ∧
          (blkState q).bestIdx ≤ l)
      rw [hsc_r] at hle_sc
      rcases lt_or_eq_of_le hle_sc with hlt | heq
      · exact Or.inl hlt
      · refine Or.inr ⟨heq, ?_⟩
        have harg_le : detArgMin score ≤ r :=
          detArgMin_le_of_le score (by rw [hsc_r]; exact heq.ge)
        exact Fin.le_iff_val_le_val.mpr (by
          calc
            (blkState q).bestIdx.val = q.val * w + (detArgMin score).val := rfl
            _ ≤ q.val * w + r.val := Nat.add_le_add_left (Fin.le_iff_val_le_val.mp harg_le) _
            _ = l.val := hdecomp)
    exact h1.trans h2
  rw [hres_idx, ← subspaceEncodeReformulated_eq_subspaceEncode,
    subspaceEncodeReformulated_eq_detArgMin]
  symm
  rw [detArgMin_eq_iff]
  constructor
  · intro l
    have h := hres_le l
    rw [SIMDMinState.toLex, hres_score, Prod.Lex.toLex_le_toLex] at h
    rcases h with hlt | ⟨heq, _⟩
    · exact (WithTop.coe_lt_coe.mp hlt).le
    · exact (WithTop.coe_eq_coe.mp heq).le
  · intro l hle
    have h := hres_le l
    rw [SIMDMinState.toLex, hres_score, Prod.Lex.toLex_le_toLex] at h
    rcases h with hlt | ⟨_, hidx⟩
    · exact absurd (WithTop.coe_lt_coe.mp hlt) (not_lt_of_ge hle)
    · exact hidx

/-- Whenever `w ∣ K`, masked-tail Algorithm 1 agrees identically with unmasked Algorithm 1. -/
theorem simdCentroidParallelMasked_eq_simdCentroidParallel {d_s K : ℕ} [NeZero K]
    (C : SubspaceCodebook d_s K) (v : EuclideanSpace ℝ (Fin d_s))
    (w : ℕ) (hw : 0 < w) (hdiv : w ∣ K) :
    simdCentroidParallelMasked (transposedCodebook C) (centroidBias C) v w hw =
      simdCentroidParallel (transposedCodebook C) (centroidBias C) v w hw hdiv := by
  rw [simdCentroidParallelMasked_eq_subspaceEncode, simdCentroidParallel_eq_subspaceEncode]

end MaskedTail

end Papers.arxiv_2605_25521

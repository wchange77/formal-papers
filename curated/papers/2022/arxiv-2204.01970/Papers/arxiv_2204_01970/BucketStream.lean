module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Fu, Yumei Huo, Hairong Zhao, "Streaming
   Algorithms for Multitasking Scheduling with Shared Processing", arXiv:2204.01970,
   https://arxiv.org/abs/2204.01970. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_01970.Algorithm1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared Streaming Bucket Accumulator, Index Sort, and Post-Processing

Implements the shared streaming primitives reused across Sections 2.2–2.4 of `arXiv:2204.01970`:

* `BucketData`: per-group streaming summary `(n_k, P_k, JS_k)` (`main.tex:352`), with `O(1)`
  update `BucketData.addJob` and word-count `BucketData.spaceWords`.
* `sortByIdxT`: timed insertion sort aligning collected large jobs by arrival index in
  `≤ |JS|² + 1` ticks (absorbed into `t1Bound` for `m ≥ 2`).
* `BucketStreamState`, `bucketStreamStepT`, `bucketStreamWorkingSpace`, `bucketPostProcessT`:
  unified Pass-1 bucket engine and Step-2 post-processor for both exact $p_{\max}$ (Section 2.2)
  and estimated $p_{\max}^E$ (Section 2.3).
* `space_words_bound_with_shift`: algebraic bound matching
  $O(\tilde{n} + \frac{m^2}{\epsilon e_0 m_1} (\log \frac{2m}{\epsilon e_0} + \text{shift}))$.

## Main definitions

* `BucketData`, `insertByIdxT`, `sortByIdxT`.
* `BucketStreamState`, `initBucketStreamState`, `bucketStreamStepT`, `bucketStreamWorkingSpace`,
  `BucketStreamInv`, `bucketPostProcessT`.

## Main results

* `sortByIdxT_spec`, `bucketStreamStepT_time_le`, `bucketStreamInv_foldl`,
  `bucketStreamWorkingSpace_le`.
* `bucketPostProcessT_correct`: unified soundness, approximation, space, and time theorem.
* `space_words_bound_with_shift`.
-/

public section

namespace Papers.arxiv_2204_01970

open Finset
open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.Scheduling (load)

/-! ### Shared streaming bucket summary and index-sorting helpers -/

/-- Per-group streaming summary `(n_k, P_k, JS_k)` for an interval `IH_k` (`main.tex:352`).
Jobs are stored in reverse arrival order in `jobsRev` for `O(1)` insertion, and cleared once
`count ≥ N₀`. -/
@[ext]
structure BucketData where
  /-- Number of jobs `n_k` currently in group `H_k`. -/
  count : ℕ
  /-- Total processing time `P_k` of jobs in group `H_k`. -/
  totalTime : ℝ
  /-- Stored `(jobIdx, p_j)` pairs in reverse arrival order (`[]` once `count ≥ N₀`). -/
  jobsRev : List (ℕ × ℝ)

namespace BucketData

/-- Empty bucket summary `(0, 0, [])`. -/
def empty : BucketData := ⟨0, 0, []⟩

/-- Update a bucket with job `(idx, pj)` in `O(1)` time (`main.tex:386-391`). -/
def addJob (N₀ : ℕ) (b : BucketData) (idx : ℕ) (pj : ℝ) : BucketData :=
  let c' := b.count + 1
  { count := c'
    totalTime := b.totalTime + pj
    jobsRev := if c' < N₀ then (idx, pj) :: b.jobsRev else [] }

/-- Unfolding identity for `BucketData.empty`. -/
theorem empty_eq : empty = ⟨0, 0, []⟩ := by rfl

/-- Unfolding identity for `BucketData.addJob`. -/
theorem addJob_eq (N₀ : ℕ) (b : BucketData) (idx : ℕ) (pj : ℝ) :
    b.addJob N₀ idx pj =
      { count := b.count + 1
        totalTime := b.totalTime + pj
        jobsRev := if b.count + 1 < N₀ then (idx, pj) :: b.jobsRev else [] } := by rfl

/-- Working space (in words) of a single bucket summary: `3` header words + `2` per stored job. -/
def spaceWords (b : BucketData) : ℕ :=
  3 + 2 * b.jobsRev.length

/-- Unfolding identity for `BucketData.spaceWords`. -/
theorem spaceWords_eq (b : BucketData) : b.spaceWords = 3 + 2 * b.jobsRev.length := by rfl

/-- Adding a job preserves the size cap `jobsRev.length ≤ N₀` and `jobsRev.length ≤ count`. -/
theorem jobsRev_length_addJob_le (N₀ : ℕ) (b : BucketData) (idx : ℕ) (pj : ℝ)
    (hcap : b.jobsRev.length ≤ b.count) :
    (b.addJob N₀ idx pj).jobsRev.length ≤ N₀ ∧
      (b.addJob N₀ idx pj).jobsRev.length ≤ (b.addJob N₀ idx pj).count := by
  rw [addJob_eq]
  dsimp only
  split_ifs with hlt
  · simp only [List.length_cons]; omega
  · simp

end BucketData

/-- Insert `(idx, pj)` into a list sorted strictly by `Prod.fst` in `≤ l.length + 1` ticks. -/
def insertByIdxT (x : ℕ × ℝ) : List (ℕ × ℝ) → TimeM ℕ (List (ℕ × ℝ))
  | [] => ⟨[x], 1⟩
  | y :: ys =>
    if x.1 ≤ y.1 then
      ⟨x :: y :: ys, 1⟩
    else do
      let tl ← insertByIdxT x ys
      ⟨y :: tl, 1⟩

private theorem insertByIdxT_spec (x : ℕ × ℝ) (l : List (ℕ × ℝ)) :
    (insertByIdxT x l).ret.Perm (x :: l) ∧
    (insertByIdxT x l).time ≤ l.length + 1 ∧
    ((l.map Prod.fst).Pairwise (· < ·) → (∀ y ∈ l, x.1 ≠ y.1) →
      ((insertByIdxT x l).ret.map Prod.fst).Pairwise (· < ·)) := by
  induction l with
  | nil =>
    refine ⟨List.Perm.refl _, by simp [insertByIdxT], fun _ _ => List.pairwise_singleton _ _⟩
  | cons y ys ih =>
    rcases ih with ⟨hperm, htime, hpair⟩
    simp only [insertByIdxT, List.length_cons]
    by_cases hle : x.1 ≤ y.1
    · rw [ite_eq_left hle]
      refine ⟨List.Perm.refl _, by simp, fun hp hne => ?_⟩
      have hne_xy : x.1 ≠ y.1 := hne y (by simp)
      have hlt_xy : x.1 < y.1 := lt_of_le_of_ne hle hne_xy
      rw [List.map_cons, List.map_cons, List.pairwise_cons]
      refine ⟨fun a ha => ?_, hp⟩
      rw [List.mem_cons] at ha
      rcases ha with rfl | hys
      · exact hlt_xy
      · have hcons := hp
        rw [List.map_cons, List.pairwise_cons] at hcons
        exact lt_trans hlt_xy (hcons.1 a hys)
    · rw [ite_eq_right hle]
      simp only [TimeM.ret_bind, TimeM.time_bind]
      refine ⟨(hperm.cons y).trans (List.Perm.swap x y ys), by omega, fun hp hne => ?_⟩
      have hcons := hp
      rw [List.map_cons, List.pairwise_cons] at hcons
      have hrec := hpair hcons.2 (fun z hz => hne z (by simp [hz]))
      rw [List.map_cons, List.pairwise_cons]
      refine ⟨fun a ha => ?_, hrec⟩
      rw [List.mem_map] at ha
      obtain ⟨z, hz, rfl⟩ := ha
      have hz' : z ∈ x :: ys := hperm.subset hz
      rcases List.mem_cons.1 hz' with rfl | hzys
      · omega
      · exact hcons.1 z.1 (List.mem_map_of_mem hzys)

/-- Timed insertion sort by job arrival index (`Prod.fst`) in `≤ l.length ^ 2 + 1` ticks. -/
def sortByIdxT : List (ℕ × ℝ) → TimeM ℕ (List (ℕ × ℝ))
  | [] => ⟨[], 1⟩
  | x :: xs => do
    let s ← sortByIdxT xs
    insertByIdxT x s

/-- Full specification of `sortByIdxT`: preserves elements as a permutation, runs in
`≤ l.length * l.length + 1` ticks, and yields strictly increasing job indices when input indices
are duplicate-free. -/
theorem sortByIdxT_spec (l : List (ℕ × ℝ)) :
    (sortByIdxT l).ret.Perm l ∧
    (sortByIdxT l).time ≤ l.length * l.length + 1 ∧
    ((l.map Prod.fst).Nodup → ((sortByIdxT l).ret.map Prod.fst).Pairwise (· < ·)) := by
  induction l with
  | nil =>
    exact ⟨List.Perm.refl _, by simp [sortByIdxT], fun _ => List.Pairwise.nil⟩
  | cons x xs ih =>
    rcases ih with ⟨hperm, htime, hpair⟩
    have hins := insertByIdxT_spec x (sortByIdxT xs).ret
    simp only [sortByIdxT, TimeM.ret_bind, TimeM.time_bind, List.length_cons]
    refine ⟨hins.1.trans (hperm.cons x), ?_, fun hnd => ?_⟩
    · have hlen : (sortByIdxT xs).ret.length = xs.length := hperm.length_eq
      have ht2 : (insertByIdxT x (sortByIdxT xs).ret).time ≤ xs.length + 1 := by
        simpa [hlen] using hins.2.1
      have hsq : xs.length * xs.length + 1 + (xs.length + 1) ≤
          (xs.length + 1) * (xs.length + 1) + 1 := by
        nlinarith
      omega
    · have hnd_cons := hnd
      rw [List.map_cons, List.nodup_cons] at hnd_cons
      refine hins.2.2 (hpair hnd_cons.2) fun y hy heq => ?_
      have hyxs : y ∈ xs := hperm.subset hy
      exact hnd_cons.1 (heq ▸ List.mem_map_of_mem (f := Prod.fst) hyxs)

/-! ### Shared Pass-1 bucket streaming state and exact stream invariant -/

/-- Memory state of the Pass-1 bucket streaming algorithm (shared by Algorithm 2 and its Section 2.3
estimate variant). -/
@[ext]
structure BucketStreamState where
  /-- Number of jobs read so far (`0, 1, ..., n`). -/
  streamLen : ℕ
  /-- Largest job processing time seen so far (`0` initially). -/
  seenMax : ℝ
  /-- Running total processing time `P = ∑ p_j` of all streamed jobs. -/
  totalP : ℝ
  /-- Total processing time of jobs with `p_j ≤ 2 ^ baseQ`. -/
  pBelow : ℝ
  /-- Array of bucket summaries `(n_b, P_b, JS_b)` for `(2^(baseQ + b), 2^(baseQ + b + 1)]`. -/
  buckets : Array BucketData

/-- Initial `BucketStreamState` with `numBuckets` empty buckets. -/
def initBucketStreamState (numBuckets : ℕ) : BucketStreamState where
  streamLen := 0
  seenMax := 0
  totalP := 0
  pBelow := 0
  buckets := Array.replicate numBuckets BucketData.empty

/-- Timed per-job update of `BucketStreamState` (`main.tex:379-392`), running in at most `6` ticks
(`O(1)` worst-case time independent of `n, ñ, m, ε, e₀, α`). -/
noncomputable def bucketStreamStepT (N₀ : ℕ) (baseQ : ℤ) (st : BucketStreamState) (pj : ℝ) :
    TimeM ℕ BucketStreamState :=
  let k := groupIndex baseQ pj
  let seenMax' := max st.seenMax pj
  let totalP' := st.totalP + pj
  let len' := st.streamLen + 1
  if 0 ≤ k then
    if hlt : k.toNat < st.buckets.size then
      let b' := (st.buckets[k.toNat]'hlt).addJob N₀ st.streamLen pj
      ⟨{ streamLen := len'
         seenMax := seenMax'
         totalP := totalP'
         pBelow := st.pBelow
         buckets := st.buckets.set k.toNat b' hlt }, 6⟩
    else
      ⟨{ streamLen := len'
         seenMax := seenMax'
         totalP := totalP'
         pBelow := st.pBelow + pj
         buckets := st.buckets }, 4⟩
  else
    ⟨{ streamLen := len'
       seenMax := seenMax'
       totalP := totalP'
       pBelow := st.pBelow + pj
       buckets := st.buckets }, 4⟩

/-- Every single-job update of `bucketStreamStepT` takes at most `6` ticks (`O(1)` time). -/
theorem bucketStreamStepT_time_le (N₀ : ℕ) (baseQ : ℤ) (st : BucketStreamState) (pj : ℝ) :
    (bucketStreamStepT N₀ baseQ st pj).time ≤ 6 := by
  unfold bucketStreamStepT
  dsimp only
  split_ifs <;> simp

/-- Total working space (in words) of a `BucketStreamState` together with the `m` machine
sharing-ratio profiles (`ñ + m` words for intervals + `4` scalars + bucket summaries). -/
def bucketStreamWorkingSpace {m : ℕ} (cfg : MachineConfig m) (st : BucketStreamState) : ℕ :=
  cfg.totalIntervals + m + 4 + (st.buckets.toList.map BucketData.spaceWords).sum

/-- Exact invariant relating `BucketStreamState` to the streamed prefix `s : List ℝ`. -/
def BucketStreamInv (N₀ numBuckets : ℕ) (baseQ : ℤ) (s : List ℝ) (st : BucketStreamState) :
    Prop :=
  st.streamLen = s.length ∧
  st.seenMax = s.foldr max 0 ∧
  st.totalP = s.sum ∧
  st.buckets.size = numBuckets ∧
  ∀ (b : ℕ), b < numBuckets →
    let bJobs := (s.zipIdx 0).filter fun x => groupIndex baseQ x.1 == (b : ℤ)
    let bkt := st.buckets.getD b BucketData.empty
    bkt.count = bJobs.length ∧
    bkt.totalTime = (bJobs.map Prod.fst).sum ∧
    bkt.jobsRev = if bkt.count < N₀ then (bJobs.map Prod.swap).reverse else []

private theorem foldr_max_append (s : List ℝ) (x : ℝ) :
    (s ++ [x]).foldr max 0 = max (s.foldr max 0) x := by
  induction s with
  | nil => simp [max_comm]
  | cons a tl ih =>
    simp only [List.cons_append, List.foldr_cons, ih]
    rw [max_assoc, max_comm (tl.foldr max 0) x, ← max_assoc]

private theorem zipIdx_append_singleton {α : Type*} (s : List α) (x : α) (k : ℕ) :
    (s ++ [x]).zipIdx k = s.zipIdx k ++ [(x, k + s.length)] := by
  induction s generalizing k with
  | nil => simp
  | cons a tl ih =>
    simp only [List.cons_append, List.zipIdx_cons, List.length_cons, ih (k + 1)]
    rw [show k + 1 + tl.length = k + (tl.length + 1) by omega]

private theorem bucketStreamInv_init (N₀ numBuckets : ℕ) (baseQ : ℤ) :
    BucketStreamInv N₀ numBuckets baseQ [] (initBucketStreamState numBuckets) := by
  refine ⟨rfl, rfl, rfl, by simp [initBucketStreamState], fun b hb => ?_⟩
  simp [initBucketStreamState, Array.getD, hb, BucketData.empty_eq]

private theorem bucketStreamInv_step {N₀ numBuckets : ℕ} {baseQ : ℤ} {s : List ℝ}
    {st : BucketStreamState} (hinv : BucketStreamInv N₀ numBuckets baseQ s st) (pj : ℝ) :
    BucketStreamInv N₀ numBuckets baseQ (s ++ [pj])
      (bucketStreamStepT N₀ baseQ st pj).ret := by
  rcases hinv with ⟨hlen, hmax, hsum, hsz, hbkts⟩
  set st' := (bucketStreamStepT N₀ baseQ st pj).ret
  set k := groupIndex baseQ pj
  have hst'_len : st'.streamLen = s.length + 1 := by
    dsimp only [st', bucketStreamStepT]; split_ifs <;> simp [hlen]
  have hst'_max : st'.seenMax = max (s.foldr max 0) pj := by
    dsimp only [st', bucketStreamStepT]; split_ifs <;> simp [hmax]
  have hst'_sum : st'.totalP = s.sum + pj := by
    dsimp only [st', bucketStreamStepT]; split_ifs <;> simp [hsum]
  have hst'_sz : st'.buckets.size = numBuckets := by
    dsimp only [st', bucketStreamStepT]; split_ifs <;> simp [hsz]
  refine ⟨by simpa using hst'_len, by rw [foldr_max_append, hst'_max],
    by simpa using hst'_sum, hst'_sz, fun b hb => ?_⟩
  have hzip : ((s ++ [pj]).zipIdx 0) = s.zipIdx 0 ++ [(pj, s.length)] := by
    simpa using zipIdx_append_singleton s pj 0
  rcases hbkts b hb with ⟨hc, ht, hrev⟩
  have hb_sz : b < st.buckets.size := by omega
  have hb_sz' : b < st'.buckets.size := by omega
  have hgetD_st : st.buckets.getD b BucketData.empty = st.buckets[b]'hb_sz := by
    simp [Array.getD, hb_sz]
  have hfilt : (((s ++ [pj]).zipIdx 0).filter fun x => groupIndex baseQ x.1 == (b : ℤ)) =
      ((s.zipIdx 0).filter fun x => groupIndex baseQ x.1 == (b : ℤ)) ++
        if (k == (b : ℤ)) = true then [(pj, s.length)] else [] := by
    rw [hzip, List.filter_append, List.filter_cons, List.filter_nil]
  have hget : st'.buckets.getD b BucketData.empty =
      if (k == (b : ℤ)) = true then
        (st.buckets.getD b BucketData.empty).addJob N₀ s.length pj
      else st.buckets.getD b BucketData.empty := by
    rw [hgetD_st]
    dsimp only [st', bucketStreamStepT, k]
    by_cases h0 : 0 ≤ groupIndex baseQ pj
    · by_cases hlt : (groupIndex baseQ pj).toNat < st.buckets.size
      · by_cases heq : (groupIndex baseQ pj).toNat = b
        · have hk_eq : groupIndex baseQ pj = (b : ℤ) := by omega
          simp [hb_sz, hk_eq, hlen, Array.getD]
        · have hne : groupIndex baseQ pj ≠ (b : ℤ) := by omega
          simp [h0, hlt, heq, hb_sz, hne, Array.getD]
      · have hne : groupIndex baseQ pj ≠ (b : ℤ) := by omega
        simp [h0, hlt, hb_sz, hne, Array.getD]
    · have hne : groupIndex baseQ pj ≠ (b : ℤ) := by omega
      simp [h0, hb_sz, hne, Array.getD]
  rw [hget, hfilt]
  by_cases hkb : (k == (b : ℤ)) = true
  · simp only [hkb, ↓reduceIte, BucketData.addJob_eq, List.length_append, List.length_singleton,
      List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      List.reverse_append, List.reverse_singleton, List.singleton_append]
    refine ⟨by omega, by linarith, ?_⟩
    by_cases hltN : (st.buckets.getD b BucketData.empty).count + 1 < N₀
    · have hltN0 : (st.buckets.getD b BucketData.empty).count < N₀ := by omega
      rw [ite_eq_left hltN, ite_eq_left hltN, hrev, ite_eq_left hltN0]
      rfl
    · rw [ite_eq_right hltN, ite_eq_right hltN]
  · rw [ite_eq_right hkb, ite_eq_right hkb, List.append_nil]
    exact ⟨hc, ht, hrev⟩

/-- The `BucketStreamInv` holds after folding `bucketStreamStepT` over any stream `s : List ℝ`. -/
theorem bucketStreamInv_foldl (N₀ numBuckets : ℕ) (baseQ : ℤ) (s : List ℝ) :
    BucketStreamInv N₀ numBuckets baseQ s
      (s.foldl (fun st pj => (bucketStreamStepT N₀ baseQ st pj).ret)
        (initBucketStreamState numBuckets)) := by
  refine List.reverseRecOn s (bucketStreamInv_init N₀ numBuckets baseQ) ?_
  intro l a ih
  rw [List.foldl_concat]
  exact bucketStreamInv_step ih a

/-- Unpacked summary of `bucketStreamInv_foldl` for downstream modules. -/
theorem bucketStream_foldl_spec (N₀ numBuckets : ℕ) (baseQ : ℤ) (s : List ℝ) :
    let st := s.foldl (fun st pj => (bucketStreamStepT N₀ baseQ st pj).ret)
      (initBucketStreamState numBuckets)
    st.totalP = s.sum ∧
    st.buckets.size = numBuckets ∧
    ∀ (b : ℕ), b < numBuckets →
      let bJobs := (s.zipIdx 0).filter fun x => groupIndex baseQ x.1 == (b : ℤ)
      let bkt := st.buckets.getD b BucketData.empty
      bkt.count = bJobs.length ∧
      bkt.totalTime = (bJobs.map Prod.fst).sum ∧
      bkt.jobsRev = if bkt.count < N₀ then (bJobs.map Prod.swap).reverse else [] := by
  have h := bucketStreamInv_foldl N₀ numBuckets baseQ s
  exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- Every bucket state reachable after any stream prefix `s` has working space at most
`cfg.totalIntervals + m + 4 + numBuckets * (3 + 2 * N₀)`. -/
theorem bucketStreamWorkingSpace_le {m : ℕ} (cfg : MachineConfig m)
    (N₀ numBuckets : ℕ) (baseQ : ℤ) (s : List ℝ) :
    bucketStreamWorkingSpace cfg
      (s.foldl (fun st pj => (bucketStreamStepT N₀ baseQ st pj).ret)
        (initBucketStreamState numBuckets)) ≤
      cfg.totalIntervals + m + 4 + numBuckets * (3 + 2 * N₀) := by
  set st := s.foldl (fun st pj => (bucketStreamStepT N₀ baseQ st pj).ret)
    (initBucketStreamState numBuckets)
  have hinv := bucketStreamInv_foldl N₀ numBuckets baseQ s
  rcases hinv with ⟨_, _, _, hsz, hbkts⟩
  have hbound_each : ∀ b ∈ st.buckets.toList, b.spaceWords ≤ 3 + 2 * N₀ := by
    intro b hb
    rw [List.mem_iff_getElem] at hb
    obtain ⟨idx, hidx, rfl⟩ := hb
    have hidx_sz : idx < st.buckets.size := by rwa [Array.length_toList] at hidx
    have hidx' : idx < numBuckets := by dsimp only [st] at hidx_sz; omega
    rcases hbkts idx hidx' with ⟨hc, _, hrev⟩
    have hget_eq : st.buckets.toList[idx]'hidx = st.buckets.getD idx BucketData.empty := by
      simp [Array.getD, hidx_sz]
    rw [hget_eq, BucketData.spaceWords_eq, hrev]
    by_cases hlt : (st.buckets.getD idx BucketData.empty).count < N₀
    · rw [ite_eq_left hlt, List.length_reverse, List.length_map]
      dsimp only [st] at hlt
      omega
    · rw [ite_eq_right hlt]
      simp
  have hsum_le : ∀ (l : List BucketData), (∀ b ∈ l, b.spaceWords ≤ 3 + 2 * N₀) →
      (l.map BucketData.spaceWords).sum ≤ l.length * (3 + 2 * N₀) := by
    intro l hl
    induction l with
    | nil => simp
    | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h1 := hl a (by simp)
      have h2 := ih (fun x hx => hl x (by simp [hx]))
      nlinarith
  have hlen_eq : st.buckets.toList.length = numBuckets := by simpa using hsz
  have hsum_b : (st.buckets.toList.map BucketData.spaceWords).sum ≤ numBuckets * (3 + 2 * N₀) := by
    simpa [hlen_eq] using hsum_le st.buckets.toList hbound_each
  change cfg.totalIntervals + m + 4 + (st.buckets.toList.map BucketData.spaceWords).sum ≤ _
  omega

/-! ### Timed post-processing from `BucketStreamState` (`main.tex:394-400, 431-438, 458`) -/

/-- Timed scan of buckets `offset + 0 .. offset + M` to compute `k_L` in `≤ M + 1` ticks. -/
def findLargestIdxBucketsT (N₀ : ℕ) (buckets : Array BucketData) (offset : ℕ) :
    ℕ → TimeM ℕ ℤ
  | 0 => ⟨if N₀ ≤ (buckets.getD offset BucketData.empty).count then 0 else -1, 1⟩
  | k + 1 =>
    if N₀ ≤ (buckets.getD (offset + (k + 1)) BucketData.empty).count then
      ⟨(k + 1 : ℤ), 1⟩
    else do
      let r ← findLargestIdxBucketsT N₀ buckets offset k
      ⟨r, 1⟩

private theorem findLargestIdxBucketsT_spec (N₀ : ℕ) (buckets : Array BucketData)
    (offset M : ℕ) :
    (findLargestIdxBucketsT N₀ buckets offset M).ret =
      findLargestIdx N₀ (fun k => (buckets.getD (offset + k) BucketData.empty).count) M ∧
    (findLargestIdxBucketsT N₀ buckets offset M).time ≤ M + 1 := by
  induction M with
  | zero =>
    rw [findLargestIdx_zero]
    exact ⟨by simp [findLargestIdxBucketsT], by simp [findLargestIdxBucketsT]⟩
  | succ k ih =>
    simp only [findLargestIdxBucketsT]
    rw [findLargestIdx_succ]
    by_cases h : N₀ ≤ (buckets.getD (offset + (k + 1)) BucketData.empty).count
    · rw [ite_eq_left h, ite_eq_left h]; dsimp only; exact ⟨rfl, by omega⟩
    · rw [ite_eq_right h, ite_eq_right h]
      simp only [TimeM.ret_bind, TimeM.time_bind]
      exact ⟨ih.1, by omega⟩

/-- Collect stored jobs from buckets `offset + k` through `offset + k + fuel - 1` in
`ret.length + fuel + 1` ticks. -/
def collectBucketsRangeT (buckets : Array BucketData) (offset : ℕ) :
    ℕ → ℕ → TimeM ℕ (List (ℕ × ℝ))
  | _, 0 => ⟨[], 1⟩
  | k, fuel + 1 => do
    let tl ← collectBucketsRangeT buckets offset (k + 1) fuel
    let cur := (buckets.getD (offset + k) BucketData.empty).jobsRev
    ⟨cur ++ tl, cur.length + 1⟩

private theorem collectBucketsRangeT_time (buckets : Array BucketData) (offset k fuel : ℕ) :
    (collectBucketsRangeT buckets offset k fuel).time =
      (collectBucketsRangeT buckets offset k fuel).ret.length + fuel + 1 := by
  induction fuel generalizing k with
  | zero => simp [collectBucketsRangeT]
  | succ f ih =>
    simp only [collectBucketsRangeT, TimeM.ret_bind, TimeM.time_bind, List.length_append]
    rw [ih (k + 1)]
    omega

private theorem mem_collectBucketsRangeT_iff (buckets : Array BucketData) (offset k fuel : ℕ)
    (x : ℕ × ℝ) :
    x ∈ (collectBucketsRangeT buckets offset k fuel).ret ↔
      ∃ d < fuel, x ∈ (buckets.getD (offset + (k + d)) BucketData.empty).jobsRev := by
  induction fuel generalizing k with
  | zero => simp [collectBucketsRangeT]
  | succ f ih =>
    simp only [collectBucketsRangeT, TimeM.ret_bind, List.mem_append, ih (k + 1)]
    constructor
    · rintro (hcur | ⟨d, hd, hmem⟩)
      · exact ⟨0, Nat.zero_lt_succ f, by simpa using hcur⟩
      · exact ⟨d + 1, Nat.succ_lt_succ hd, by rwa [show k + (d + 1) = k + 1 + d by omega]⟩
    · rintro ⟨d, hd, hmem⟩
      cases d with
      | zero => left; simpa using hmem
      | succ d' =>
        right
        exact ⟨d', Nat.lt_of_succ_lt_succ hd, by rwa [show k + 1 + d' = k + (d' + 1) by omega]⟩

private theorem nodup_collectBucketsRangeT (buckets : Array BucketData) (offset k fuel : ℕ)
    (hnd : ∀ d < fuel,
      ((buckets.getD (offset + (k + d)) BucketData.empty).jobsRev.map Prod.fst).Nodup)
    (hdisj : ∀ d₁ < fuel, ∀ d₂ < fuel, d₁ ≠ d₂ →
      ∀ x ∈ (buckets.getD (offset + (k + d₁)) BucketData.empty).jobsRev,
      ∀ y ∈ (buckets.getD (offset + (k + d₂)) BucketData.empty).jobsRev,
      x.1 ≠ y.1) :
    ((collectBucketsRangeT buckets offset k fuel).ret.map Prod.fst).Nodup := by
  induction fuel generalizing k with
  | zero => simp [collectBucketsRangeT]
  | succ f ih =>
    simp only [collectBucketsRangeT, TimeM.ret_bind, List.map_append, List.nodup_append]
    refine ⟨by simpa using hnd 0 (Nat.zero_lt_succ f), ?_, ?_⟩
    · refine ih (k + 1)
        (fun d hd => by
          simpa [Nat.add_assoc, Nat.add_comm 1 d] using hnd (d + 1) (Nat.succ_lt_succ hd))
        (fun d₁ hd₁ d₂ hd₂ hne => by
          simpa [Nat.add_assoc, Nat.add_comm 1 d₁, Nat.add_comm 1 d₂] using
            hdisj (d₁ + 1) (Nat.succ_lt_succ hd₁) (d₂ + 1) (Nat.succ_lt_succ hd₂) (by omega))
    · intro a ha b hb heq
      rw [List.mem_map] at ha hb
      obtain ⟨x, hx, rfl⟩ := ha
      obtain ⟨y, hy, rfl⟩ := hb
      rw [mem_collectBucketsRangeT_iff] at hy
      obtain ⟨d, hd, hyd⟩ := hy
      exact hdisj 0 (Nat.zero_lt_succ f) (d + 1) (Nat.succ_lt_succ hd) (by omega)
        x (by simpa using hx) y (by rwa [show k + (d + 1) = k + 1 + d by omega]) heq

/-- Post-processing output from a Pass-1 `BucketStreamState`: returns both the one-pass approximate
makespan value and the initialized `SmallSchedState` for Pass 2 (`main.tex:394-400, 431-438`).
When `useSeenMax = false` (Algorithm 2), uses `baseQ` with `offset = 0`; when `useSeenMax = true`
(Section 2.3 estimate), shifts to `q₀ = qZero ... st.seenMax` with `offset = (q₀ - baseQ).toNat`. -/
noncomputable def bucketPostProcessT {m : ℕ} (cfg : MachineConfig m) (ε : ℝ)
    (baseQ : ℤ) (useSeenMax : Bool) (st : BucketStreamState) :
    TimeM ℕ (ℝ × SmallSchedState m) :=
  if m = 1 then do
    let tbls ← buildConfigTablesT cfg
    let X := gridMax m cfg.e₀ ε
    let ot ← binarySearchGridT tbls st.totalP (fun _ => 0) st.totalP ε X
    let t := ot.getD 0
    ⟨(t, { remLarge := [], openStack := [], ovfCount := 0 }), 1⟩
  else do
    let tbls ← buildConfigTablesT cfg
    let γ₀ := gammaZero m cfg.m₁ cfg.e₀ ε
    let N₀ := nZero m cfg.m₁ cfg.e₀ ε
    let q₀ := if useSeenMax then qZero m cfg.m₁ cfg.e₀ ε st.seenMax else baseQ
    let offset := if useSeenMax then (q₀ - baseQ).toNat else 0
    let kL ← findLargestIdxBucketsT N₀ st.buckets offset γ₀
    let startIdx := (kL + 1).toNat
    let rawLarge ← collectBucketsRangeT st.buckets offset startIdx (γ₀ + 1 - startIdx)
    let largeList ← sortByIdxT rawLarge
    let lb := st.totalP / (m : ℝ)
    let X := gridMax m cfg.e₀ ε
    let best ← searchLargeAssignmentsDFST tbls st.totalP lb ε X largeList (fun _ => 0)
    match best with
    | some (largeAssign, t) => do
      let largeLoads ← computeLargeLoadsT largeList largeAssign
      let st0 ← initSmallSchedStateT tbls t largeAssign largeLoads
      ⟨(approxFormula m cfg.m₁ cfg.e₀ t q₀ kL, st0), 1⟩
    | none =>
      ⟨(0, { remLarge := [], openStack := [], ovfCount := 0 }), 1⟩

/-- `bucketPostProcessT` with `useSeenMax = false` depends only on `totalP` and `buckets`. -/
theorem bucketPostProcessT_congr {m : ℕ} (cfg : MachineConfig m) (ε : ℝ) (baseQ : ℤ)
    {st1 st2 : BucketStreamState} (ht : st1.totalP = st2.totalP) (hb : st1.buckets = st2.buckets) :
    bucketPostProcessT cfg ε baseQ false st1 = bucketPostProcessT cfg ε baseQ false st2 := by
  unfold bucketPostProcessT
  simp only [ht, hb, Bool.false_eq_true, ↓reduceIte]

/-- When `m = 1`, `bucketPostProcessT` depends only on `totalP` (independent of `baseQ` and
`buckets`). -/
theorem bucketPostProcessT_congr_m1 {m : ℕ} (cfg : MachineConfig m) (hm1 : m = 1) (ε : ℝ)
    (q1 q2 : ℤ) {st1 st2 : BucketStreamState} (ht : st1.totalP = st2.totalP) :
    bucketPostProcessT cfg ε q1 false st1 = bucketPostProcessT cfg ε q2 false st2 := by
  unfold bucketPostProcessT
  simp only [hm1, ↓reduceIte, ht]

private theorem groupIndex_shift_iff {baseQ : ℤ} {offset k : ℕ} {x : ℝ} (hx : 0 < x) :
    groupIndex baseQ x = ((offset + k : ℕ) : ℤ) ↔
      groupIndex (baseQ + (offset : ℤ)) x = (k : ℤ) := by
  rw [groupIndex_eq_nat_iff hx (offset + k), groupIndex_eq_nat_iff hx k]
  have h1 : baseQ + ((offset + k : ℕ) : ℤ) = baseQ + (offset : ℤ) + (k : ℤ) := by
    push_cast; ring
  rw [h1]

/-- Core theorem for `bucketPostProcessT`: covers BOTH exact `pMax` (Theorems 4–5) and estimated
`pMaxE` (Corollary 6) in one unified proof. -/
theorem bucketPostProcessT_correct {m n : ℕ} [NeZero n] (cfg : MachineConfig m)
    (p : Fin n → ℝ) (hp : ∀ j, 0 < p j) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    {baseQ : ℤ} {numBuckets : ℕ} (useSeenMax : Bool)
    (hq_rel :
      let q₀ := qZero m cfg.m₁ cfg.e₀ ε (univ.sup' univ_nonempty p)
      (useSeenMax = false → baseQ = q₀) ∧
      (useSeenMax = true → m ≠ 1 → baseQ ≤ q₀ ∧
        (q₀ - baseQ).toNat + gammaZero m cfg.m₁ cfg.e₀ ε < numBuckets) ∧
      (useSeenMax = false → m ≠ 1 → gammaZero m cfg.m₁ cfg.e₀ ε < numBuckets)) :
    let jobs := List.ofFn p
    let N₀ := nZero m cfg.m₁ cfg.e₀ ε
    let st := jobs.foldl (fun s pj => (bucketStreamStepT N₀ baseQ s pj).ret)
      (initBucketStreamState numBuckets)
    let pp := bucketPostProcessT cfg ε baseQ useSeenMax st
    let outVal := pp.ret.1
    let st0 := pp.ret.2
    let pass2Assign : Fin n → Fin m :=
      if m = 1 then fun _ => ⟨0, cfg.m_pos⟩
      else fun j => (runSmallSchedAuxT cfg.m₁ cfg.m₁_pos cfg.m₁_le st0 0 jobs).ret.1[j.val]'(by
        rw [runSmallSchedAuxT_length, List.length_ofFn]; exact j.isLt)
    optMakespan cfg p ≤ outVal ∧
    outVal ≤ (1 + ε) * optMakespan cfg p ∧
    optMakespan cfg p ≤ assignmentMakespan cfg p pass2Assign ∧
    assignmentMakespan cfg p pass2Assign ≤ (1 + ε) * optMakespan cfg p ∧
    smallSchedSpaceWords st0 ≤ 2 * N₀ * (gammaZero m cfg.m₁ cfg.e₀ ε + 1) + 2 * m + 1 ∧
    (pp.time : ℝ) ≤ 24 * ((cfg.totalIntervals : ℝ) +
      t1Bound m cfg.m₁ (fun i => (cfg.machines i).segments.length) ε cfg.e₀ + 1) := by
  intro jobs N₀ st pp outVal st0 pass2Assign
  have hp_nn : ∀ j, 0 ≤ p j := fun j => le_of_lt (hp j)
  have hpos_jobs : ∀ x ∈ jobs, 0 < x := by
    intro x hx; rw [List.mem_ofFn] at hx; obtain ⟨j, rfl⟩ := hx; exact hp j
  have hinv := bucketStreamInv_foldl N₀ numBuckets baseQ jobs
  rcases hinv with ⟨hst_len, hst_max, hst_sum, hst_sz, hst_bkts⟩
  have hsum_eq : st.totalP = ∑ j : Fin n, p j := hst_sum.trans (sum_ofFn_eq p)
  have hmax_eq : st.seenMax = univ.sup' univ_nonempty p :=
    hst_max.trans (foldr_max_ofFn_eq_sup' p hp)
  have hopt_nn : 0 ≤ optMakespan cfg p := optMakespan_nonneg cfg p
  have ht1_m := mul_m_le_t1Bound cfg hε hε1
  have ht1_nn : 0 ≤ t1Bound m cfg.m₁ (fun i => (cfg.machines i).segments.length) ε cfg.e₀ := by
    have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _; linarith
  by_cases hm1 : m = 1
  · have hmR : (m : ℝ) = 1 := by exact_mod_cast hm1
    have htotalP_nn : 0 ≤ st.totalP := by
      rw [hsum_eq]; exact Finset.sum_nonneg fun j _ => hp_nn j
    have hbs := binarySearchGridT_spec cfg st.totalP (fun _ => 0) htotalP_nn hε
      (gridMax m cfg.e₀ ε)
    have hopt_ge_lb : st.totalP ≤ optMakespan cfg p := by
      have h1 := sum_le_mul_optMakespan cfg hp_nn
      rw [hmR, one_mul] at h1
      linarith
    have hopt_le_ub : optMakespan cfg p ≤ gridTime st.totalP ε (gridMax m cfg.e₀ ε) := by
      have h1 := optMakespan_le_div_e₀ cfg hp_nn
      have h2 := div_e₀_le_gridTime_gridMax cfg.m_pos cfg.e₀_pos hε htotalP_nn
      rw [hmR, div_one] at h2
      rw [← hsum_eq] at h1
      exact h1.trans h2
    have hA_opt : st.totalP ≤ cfg.totalCapacity (optMakespan cfg p) := by
      rw [hsum_eq]; exact sum_le_totalCapacity_optMakespan cfg hp_nn
    have hAi_opt : ∀ i : Fin m, (0 : ℝ) ≤ (cfg.machines i).capacity (optMakespan cfg p) :=
      fun i => (cfg.machines i).capacity_nonneg _
    obtain ⟨t, ht_ret, ht_le⟩ := hbs.2.1 (optMakespan cfg p) hopt_ge_lb hopt_le_ub hA_opt hAi_opt
    rcases hbs.1 t ht_ret with ⟨ht0, hAt, _⟩
    have hpp_ret : pp.ret = (t, { remLarge := [], openStack := [], ovfCount := 0 }) := by
      dsimp only [pp, bucketPostProcessT]
      rw [ite_eq_left hm1]
      simp only [TimeM.ret_bind, ht_ret, Option.getD_some]
    have hout_eq : outVal = t := congrArg Prod.fst hpp_ret
    have hst0_eq : st0 = { remLarge := [], openStack := [], ovfCount := 0 } :=
      congrArg Prod.snd hpp_ret
    have hopt_le_t : optMakespan cfg p ≤ t := by
      refine (optMakespan_le_assignmentMakespan cfg p (fun _ => ⟨0, cfg.m_pos⟩)).trans ?_
      rw [assignmentMakespan_le_iff]
      intro i
      have hi0 : i = ⟨0, cfg.m_pos⟩ := Fin.ext (by have := i.isLt; omega)
      subst hi0
      have hload_eq : load p (fun _ : Fin n => ⟨0, cfg.m_pos⟩) ⟨0, cfg.m_pos⟩ = st.totalP := by
        rw [Cslib.Algorithms.Lean.Scheduling.load_def, hsum_eq]
        simp
      have htot_eq : cfg.totalCapacity t = (cfg.machines ⟨0, cfg.m_pos⟩).capacity t := by
        rw [cfg.totalCapacity_eq]
        have huniv : (univ : Finset (Fin m)) = {⟨0, cfg.m_pos⟩} := by
          ext j; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          exact Fin.ext (by have := j.isLt; omega)
        rw [huniv, Finset.sum_singleton]
      rw [hload_eq]
      exact ((cfg.machines ⟨0, cfg.m_pos⟩).invCapacity_le_iff htotalP_nn ht0).2 (by linarith)
    have hassign_eq : pass2Assign = fun _ => ⟨0, cfg.m_pos⟩ := by
      dsimp only [pass2Assign]; rw [ite_eq_left hm1]
    have hmk_le_opt : assignmentMakespan cfg p (fun _ => ⟨0, cfg.m_pos⟩) ≤ optMakespan cfg p := by
      obtain ⟨Sopt, hSopt⟩ := exists_validSchedule_optMakespan cfg hp_nn
      have hS_eq : Sopt.assign = fun _ => ⟨0, cfg.m_pos⟩ := by
        funext j; exact Fin.ext (by have := (Sopt.assign j).isLt; omega)
      rw [← hSopt, ← hS_eq, assignmentMakespan_le_iff]
      intro i
      have hnn : 0 ≤ load p Sopt.assign i := by
        rw [Cslib.Algorithms.Lean.Scheduling.load_def]
        exact Finset.sum_nonneg fun j _ => hp_nn j
      exact ((cfg.machines i).invCapacity_le_iff hnn Sopt.makespan_nonneg).2
        (Sopt.load_le_capacity_makespan i)
    have htime_nat : pp.time ≤ (cfg.totalIntervals + 2 * m) +
        ((Nat.log 2 (gridMax m cfg.e₀ ε) + 4) *
          (∑ i : Fin m, (Nat.log 2 (cfg.machines i).segments.length + 6)) + 1) + 1 := by
      dsimp only [pp, bucketPostProcessT]
      rw [ite_eq_left hm1]
      simp only [TimeM.time_bind, buildConfigTablesT_time]
      have hbt := hbs.2.2
      omega
    have hstep2_bound :
        (((Nat.log 2 (gridMax m cfg.e₀ ε) + 4) *
          (∑ i : Fin m, (Nat.log 2 (cfg.machines i).segments.length + 6)) + 1 : ℕ) : ℝ) ≤
        7 * t1Bound m cfg.m₁ (fun i => (cfg.machines i).segments.length) ε cfg.e₀ := by
      have h := step2_time_le_t1Bound cfg hε hε1 (r := 0) (Nat.zero_le _)
        (time := (Nat.log 2 (gridMax m cfg.e₀ ε) + 4) *
          (∑ i : Fin m, (Nat.log 2 (cfg.machines i).segments.length + 6)) + 1)
        (by simp [hm1])
      simpa using h
    have htime_R : (pp.time : ℝ) ≤ ((cfg.totalIntervals : ℝ) + 2 * (m : ℝ)) +
        (((Nat.log 2 (gridMax m cfg.e₀ ε) + 4) *
          (∑ i : Fin m, (Nat.log 2 (cfg.machines i).segments.length + 6)) + 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast htime_nat
    refine ⟨by linarith, by nlinarith, optMakespan_le_assignmentMakespan cfg p _,
      by rw [hassign_eq]; nlinarith, ?_, ?_⟩
    · rw [hst0_eq, smallSchedSpaceWords_eq]; simp
    · have hI_nn : (0 : ℝ) ≤ (cfg.totalIntervals : ℝ) := Nat.cast_nonneg _
      linarith
  · -- Main case: `m ≥ 2`
    have hm2 : 2 ≤ m := by have := cfg.m_pos; omega
    set γ₀ := gammaZero m cfg.m₁ cfg.e₀ ε
    set q₀ := qZero m cfg.m₁ cfg.e₀ ε (univ.sup' univ_nonempty p)
    have hq_eff : (if useSeenMax then qZero m cfg.m₁ cfg.e₀ ε st.seenMax else baseQ) = q₀ := by
      cases useSeenMax with
      | false => simp [hq_rel.1 rfl]
      | true => simp [hmax_eq, q₀]
    set offset : ℕ := if useSeenMax then (q₀ - baseQ).toNat else 0
    have hq_offset : baseQ + (offset : ℤ) = q₀ := by
      cases useSeenMax with
      | false => simp [offset, hq_rel.1 rfl]
      | true =>
        have hle := (hq_rel.2.1 rfl hm1).1
        simp only [offset, ↓reduceIte]
        omega
    have hoffset_hi : offset + γ₀ < numBuckets := by
      cases useSeenMax with
      | false =>
        have hlt := hq_rel.2.2 rfl hm1
        simpa [offset] using hlt
      | true =>
        simpa [offset] using (hq_rel.2.1 rfl hm1).2
    have hgi_shift : ∀ (k : ℕ) (x : ℝ), 0 < x →
        (groupIndex baseQ x == ((offset + k : ℕ) : ℤ)) = (groupIndex q₀ x == (k : ℤ)) := by
      intro k x hx
      rw [Bool.eq_iff_iff]
      simp only [beq_iff_eq]
      rw [← hq_offset]
      exact groupIndex_shift_iff hx
    have hfilt_eq : ∀ k : ℕ,
        ((jobs.zipIdx 0).filter fun x => groupIndex baseQ x.1 == ((offset + k : ℕ) : ℤ)) =
        ((jobs.zipIdx 0).filter fun x => groupIndex q₀ x.1 == (k : ℤ)) := by
      intro k
      refine List.filter_congr fun x hx => ?_
      rcases List.mem_zipIdx hx with ⟨_, hlt_j, heq_j⟩
      have hmem : x.1 ∈ jobs := by
        rw [List.mem_iff_getElem]
        exact ⟨x.2, by omega, by simpa using heq_j.symm⟩
      exact hgi_shift k x.1 (hpos_jobs x.1 hmem)
    have hcount_eq : ∀ k ≤ γ₀,
        (st.buckets.getD (offset + k) BucketData.empty).count =
          (jobs.filter fun x => groupIndex q₀ x == (k : ℤ)).length := by
      intro k hk
      have hlt : offset + k < numBuckets := by omega
      have h1 := (hst_bkts (offset + k) hlt).1
      rw [h1, hfilt_eq k]
      have haux : ∀ (l : List ℝ) (s0 : ℕ) (P : ℝ → Bool),
          ((l.zipIdx s0).filter fun x => P x.1).length = (l.filter P).length := by
        intro l s0 P
        induction l generalizing s0 with
        | nil => simp
        | cons a tl ihl =>
          simp only [List.zipIdx_cons, List.filter_cons]
          cases P a <;> simp [ihl (s0 + 1)]
      exact haux jobs 0 (fun x => groupIndex q₀ x == (k : ℤ))
    set kL := (findLargestIdxBucketsT N₀ st.buckets offset γ₀).ret
    have hkL_spec_arr := findLargestIdxBucketsT_spec N₀ st.buckets offset γ₀
    have hkL_eq : kL = findLargestIdx N₀
        (fun k => (jobs.filter fun x => groupIndex q₀ x == (k : ℤ)).length) γ₀ := by
      have hcongr : ∀ M ≤ γ₀,
          findLargestIdx N₀ (fun k => (st.buckets.getD (offset + k) BucketData.empty).count) M =
          findLargestIdx N₀
            (fun k => (jobs.filter fun x => groupIndex q₀ x == (k : ℤ)).length) M := by
        intro M hM
        induction M with
        | zero =>
          rw [findLargestIdx_zero, findLargestIdx_zero, hcount_eq 0 (Nat.zero_le _)]
        | succ k ihk =>
          rw [findLargestIdx_succ, findLargestIdx_succ, hcount_eq (k + 1) hM, ihk (by omega)]
      exact hkL_spec_arr.1.trans (hcongr γ₀ le_rfl)
    have hkL_bounds := findLargestIdx_spec N₀
      (fun k => (jobs.filter fun x => groupIndex q₀ x == (k : ℤ)).length) γ₀
    rw [← hkL_eq] at hkL_bounds
    set startIdx : ℕ := (kL + 1).toNat
    have hstart_eq : (startIdx : ℤ) = kL + 1 := Int.toNat_of_nonneg (by omega)
    set rawLarge := (collectBucketsRangeT st.buckets offset startIdx (γ₀ + 1 - startIdx)).ret
    set largeList := (sortByIdxT rawLarge).ret
    have hsort := sortByIdxT_spec rawLarge
    have hjobs_hi : ∀ x ∈ jobs, x ≤ (2 : ℝ) ^ (q₀ + (γ₀ : ℤ) + 1) := by
      intro x hx
      rw [List.mem_ofFn] at hx; obtain ⟨j, rfl⟩ := hx
      have hpMax_pos : 0 < univ.sup' univ_nonempty p :=
        lt_of_lt_of_le (hp ⟨0, NeZero.pos n⟩) (le_sup' p (mem_univ _))
      exact (le_sup' p (mem_univ j)).trans (zpow_qZero_bounds m cfg.m₁ cfg.e₀ ε hpMax_pos).2
    have hraw_mem_iff : ∀ x : ℕ × ℝ, x ∈ rawLarge ↔
        ∃ h : x.1 < n, x.2 = p ⟨x.1, h⟩ ∧ (2 : ℝ) ^ (q₀ + kL + 1) < x.2 := by
      intro x
      rw [mem_collectBucketsRangeT_iff]
      constructor
      · rintro ⟨d, hd, hmem⟩
        have hk_le : startIdx + d ≤ γ₀ := by omega
        have hlt_num : offset + (startIdx + d) < numBuckets := by omega
        rcases hst_bkts (offset + (startIdx + d)) hlt_num with ⟨hc, _, hrev⟩
        rw [hrev] at hmem
        split_ifs at hmem with hltN
        · rw [List.mem_reverse, List.mem_map] at hmem
          obtain ⟨⟨pj, jidx⟩, hfilt_mem, hswap⟩ := hmem
          rw [hfilt_eq (startIdx + d), List.mem_filter] at hfilt_mem
          have hpair_eq : (jidx, pj) = x := hswap
          rcases List.mem_zipIdx hfilt_mem.1 with ⟨_, hlt_j, heq_j⟩
          have hlen_jobs : jobs.length = n := List.length_ofFn
          have hj_lt : jidx < n := by omega
          have hpj_eq : pj = p ⟨jidx, hj_lt⟩ := by
            have hget : jobs[jidx]'(by omega) = pj := by simpa using heq_j.symm
            have hof : jobs[jidx]'(by omega) = p ⟨jidx, hj_lt⟩ := List.getElem_ofFn _
            exact hget.symm.trans hof
          have hgi_eq : groupIndex q₀ pj = ((startIdx + d : ℕ) : ℤ) := beq_iff_eq.1 hfilt_mem.2
          have hgi_gt : kL < groupIndex q₀ pj := by omega
          have hgt : (2 : ℝ) ^ (q₀ + kL + 1) < pj :=
            (lt_groupIndex_iff hkL_bounds.1 (hpj_eq ▸ hp ⟨jidx, hj_lt⟩)).1 hgi_gt
          cases hpair_eq
          exact ⟨hj_lt, hpj_eq, hgt⟩
        · cases hmem
      · rintro ⟨hxlt, hx2, hxgt⟩
        have hxpos : 0 < x.2 := hx2 ▸ hp ⟨x.1, hxlt⟩
        have hxhi : x.2 ≤ (2 : ℝ) ^ (q₀ + (γ₀ : ℤ) + 1) := by
          have : x.2 ∈ jobs := by rw [hx2]; exact List.mem_ofFn.2 ⟨⟨x.1, hxlt⟩, rfl⟩
          exact hjobs_hi x.2 this
        have hgi_gt : kL < groupIndex q₀ x.2 := (lt_groupIndex_iff hkL_bounds.1 hxpos).2 hxgt
        have hgi_b := groupIndex_bounds hxpos hxhi
        set k_x : ℕ := (groupIndex q₀ x.2).toNat
        have hkx_eq : (k_x : ℤ) = groupIndex q₀ x.2 := Int.toNat_of_nonneg (by omega)
        have hkx_ge : startIdx ≤ k_x := by omega
        have hkx_le : k_x ≤ γ₀ := by omega
        refine ⟨k_x - startIdx, by omega, ?_⟩
        have hk_add : startIdx + (k_x - startIdx) = k_x := by omega
        rw [hk_add]
        have hlt_num : offset + k_x < numBuckets := by omega
        rcases hst_bkts (offset + k_x) hlt_num with ⟨hc, _, hrev⟩
        have hcnt_lt : (st.buckets.getD (offset + k_x) BucketData.empty).count < N₀ := by
          rw [hcount_eq k_x hkx_le]
          exact hkL_bounds.2.2.2 k_x (by omega) hkx_le
        rw [hrev, ite_eq_left hcnt_lt, List.mem_reverse, List.mem_map]
        refine ⟨(x.2, x.1), ?_, rfl⟩
        rw [hfilt_eq k_x, List.mem_filter]
        refine ⟨?_, beq_iff_eq.2 hkx_eq.symm⟩
        rw [List.mem_iff_getElem]
        have hlenZ : (jobs.zipIdx 0).length = n := by rw [List.length_zipIdx, List.length_ofFn]
        refine ⟨x.1, by omega, ?_⟩
        rw [List.getElem_zipIdx]
        have hget : jobs[x.1]'(by rw [List.length_ofFn]; exact hxlt) = p ⟨x.1, hxlt⟩ :=
          List.getElem_ofFn _
        simp [hget, hx2]
    have hraw_nd : (rawLarge.map Prod.fst).Nodup := by
      refine nodup_collectBucketsRangeT st.buckets offset startIdx (γ₀ + 1 - startIdx) ?_ ?_
      · intro d hd
        have hlt_num : offset + (startIdx + d) < numBuckets := by omega
        rcases hst_bkts (offset + (startIdx + d)) hlt_num with ⟨_, _, hrev⟩
        rw [hrev]
        split_ifs
        · rw [List.map_reverse, List.nodup_reverse, List.map_map]
          have hnd_zip : ((jobs.zipIdx 0).map Prod.snd).Nodup := by
            have haux : ∀ (l : List ℝ) (s0 : ℕ),
                ((l.zipIdx s0).map Prod.snd).Nodup := by
              intro l s0
              induction l generalizing s0 with
              | nil => simp
              | cons a tl ihl =>
                simp only [List.zipIdx_cons, List.map_cons, List.nodup_cons]
                refine ⟨fun hm => ?_, ihl (s0 + 1)⟩
                rw [List.mem_map] at hm
                obtain ⟨q, hq, hqs⟩ := hm
                rcases List.mem_zipIdx hq with ⟨hge_s, _, _⟩
                omega
            exact haux jobs 0
          have hcomp : (Prod.fst ∘ Prod.swap : ℝ × ℕ → ℕ) = Prod.snd := funext fun _ => rfl
          rw [hcomp]
          have hsub : ((jobs.zipIdx 0).filter
              fun x => groupIndex baseQ x.1 == ((offset + (startIdx + d) : ℕ) : ℤ)).Sublist
              (jobs.zipIdx 0) := List.filter_sublist
          exact hnd_zip.sublist (hsub.map Prod.snd)
        · exact List.nodup_nil
      · intro d₁ hd₁ d₂ hd₂ hne x hx y hy heq
        have hlt1 : offset + (startIdx + d₁) < numBuckets := by omega
        have hlt2 : offset + (startIdx + d₂) < numBuckets := by omega
        rcases hst_bkts (offset + (startIdx + d₁)) hlt1 with ⟨_, _, hrev1⟩
        rcases hst_bkts (offset + (startIdx + d₂)) hlt2 with ⟨_, _, hrev2⟩
        rw [hrev1] at hx; rw [hrev2] at hy
        split_ifs at hx with h1
        · split_ifs at hy with h2
          · rw [List.mem_reverse, List.mem_map] at hx hy
            obtain ⟨⟨px, jx⟩, hfx, hsx⟩ := hx
            obtain ⟨⟨py, jy⟩, hfy, hsy⟩ := hy
            rw [List.mem_filter] at hfx hfy
            rcases List.mem_zipIdx hfx.1 with ⟨_, hlt_x, heq_x⟩
            rcases List.mem_zipIdx hfy.1 with ⟨_, hlt_y, heq_y⟩
            have hjxy : jx = jy := by
              have h1' : x.1 = jx := congrArg Prod.fst hsx.symm
              have h2' : y.1 = jy := congrArg Prod.fst hsy.symm
              omega
            have hpxy : px = py := by
              have hgx : jobs[jx]'(by omega) = px := by simpa using heq_x.symm
              have hgy : jobs[jy]'(by omega) = py := by simpa using heq_y.symm
              subst hjxy; exact hgx.symm.trans hgy
            have hg1 := beq_iff_eq.1 hfx.2
            have hg2 := beq_iff_eq.1 hfy.2
            rw [hpxy] at hg1
            have hEq : ((offset + (startIdx + d₁) : ℕ) : ℤ) =
                ((offset + (startIdx + d₂) : ℕ) : ℤ) := hg1.symm.trans hg2
            omega
          · cases hy
        · cases hx
    have hsortedL : (largeList.map Prod.fst).Pairwise (· < ·) := hsort.2.2 hraw_nd
    have hmemL_iff : ∀ x : ℕ × ℝ, x ∈ largeList ↔
        ∃ h : x.1 < n, x.2 = p ⟨x.1, h⟩ ∧ (2 : ℝ) ^ (q₀ + kL + 1) < x.2 :=
      fun x => (hsort.1.mem_iff).trans (hraw_mem_iff x)
    have hmemL : ∀ x ∈ largeList, ∃ h : x.1 < n, x.2 = p ⟨x.1, h⟩ := fun x hx => by
      obtain ⟨h1, h2, _⟩ := (hmemL_iff x).1 hx; exact ⟨h1, h2⟩
    have hcard_large : largeList.length ≤ N₀ * (γ₀ + 1) := by
      have hlen_perm : largeList.length = rawLarge.length := hsort.1.length_eq
      have hlen_filt : rawLarge.length ≤
          (jobs.filter fun x => decide ((2 : ℝ) ^ (q₀ + kL + 1) < x)).length := by
        have hnd_ids : (rawLarge.map Prod.fst).Nodup := hraw_nd
        have hcard_eq : rawLarge.length = (rawLarge.map Prod.fst).toFinset.card := by
          rw [List.toFinset_card_of_nodup hnd_ids, List.length_map]
        have hfilt_card : (jobs.filter fun x => decide ((2 : ℝ) ^ (q₀ + kL + 1) < x)).length =
            (univ.filter fun j : Fin n => (2 : ℝ) ^ (q₀ + kL + 1) < p j).card := by
          clear hcard_eq hnd_ids hlen_perm hmemL hmemL_iff hsortedL hraw_nd hraw_mem_iff hsort
            hcount_eq hfilt_eq hgi_shift hoffset_hi hq_offset hq_eff hmax_eq hsum_eq hst_bkts
            hst_sz hst_sum hst_max hst_len hpos_jobs hkL_eq hkL_spec_arr hkL_bounds hjobs_hi
          have haux : ∀ (k : ℕ) (f : Fin k → ℝ),
              ((List.ofFn f).filter fun x => decide ((2 : ℝ) ^ (q₀ + kL + 1) < x)).length =
              (univ.filter fun j : Fin k => (2 : ℝ) ^ (q₀ + kL + 1) < f j).card := by
            intro k f
            induction k with
            | zero => simp
            | succ k' ihk =>
              rw [List.ofFn_succ, List.filter_cons]
              have hsucc : (univ.filter fun j : Fin (k' + 1) =>
                  (2 : ℝ) ^ (q₀ + kL + 1) < f j).card =
                (if (2 : ℝ) ^ (q₀ + kL + 1) < f 0 then 1 else 0) +
                (univ.filter fun j : Fin k' => (2 : ℝ) ^ (q₀ + kL + 1) < f j.succ).card := by
                rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_succ]
                rw [Finset.card_eq_sum_ones, Finset.sum_filter]
              rw [hsucc, ← ihk (fun j => f j.succ)]
              by_cases hc : (2 : ℝ) ^ (q₀ + kL + 1) < f 0
              · have hd : decide ((2 : ℝ) ^ (q₀ + kL + 1) < f 0) = true := decide_eq_true hc
                rw [ite_eq_left hc, hd]
                simp [Nat.add_comm]
              · have hd : decide ((2 : ℝ) ^ (q₀ + kL + 1) < f 0) = false := decide_eq_false hc
                rw [ite_eq_right hc, hd]
                simp
          exact haux n p
        rw [hcard_eq, hfilt_card]
        refine Finset.card_le_card_of_injOn
          (fun j : ℕ => if h : j < n then ⟨j, h⟩ else ⟨0, NeZero.pos n⟩) ?_ ?_
        · intro j hj
          simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map] at hj
          obtain ⟨x, hx, rfl⟩ := hj
          obtain ⟨hxlt, hx2, hxgt⟩ := (hraw_mem_iff x).1 hx
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, hxlt,
            ↓reduceDIte]
          rwa [← hx2]
        · intro a ha b hb hab
          simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map] at ha hb
          obtain ⟨xa, hxa, rfl⟩ := ha
          obtain ⟨xb, hxb, rfl⟩ := hb
          obtain ⟨halt, _, _⟩ := (hraw_mem_iff xa).1 hxa
          obtain ⟨hblt, _, _⟩ := (hraw_mem_iff xb).1 hxb
          simp only [halt, hblt, ↓reduceDIte, Fin.mk.injEq] at hab
          exact hab
      rw [hlen_perm]
      refine hlen_filt.trans ?_
      simp only [hkL_eq]
      exact largeJobs_filter_length_le N₀ γ₀ q₀ jobs hpos_jobs hjobs_hi
    obtain ⟨largeAssign, t, hdfs, hids, ht0, hAt, hAit, htle⟩ :=
      step2_dfs_correct cfg p hp hε largeList hsortedL hmemL
    have hpp_eq : pp.ret = (approxFormula m cfg.m₁ cfg.e₀ t q₀ kL,
        initSmallSchedState cfg t largeAssign (largeListLoad largeList largeAssign)) := by
      dsimp only [pp, bucketPostProcessT]
      simp only [hm1, ↓reduceIte, TimeM.ret_bind, hq_eff, hsum_eq]
      have hdfs' :
          (searchLargeAssignmentsDFST (buildConfigTablesT cfg).ret (∑ j, p j)
            ((∑ j, p j) / (m : ℝ)) ε (gridMax m cfg.e₀ ε) largeList (fun _ => 0)).ret =
          some (largeAssign, t) := hdfs
      dsimp only [γ₀, N₀, q₀, offset, kL, startIdx, rawLarge, largeList] at hdfs' ⊢
      rw [hdfs']
      simp only [TimeM.ret_bind, computeLargeLoadsT_ret, initSmallSchedStateT_ret]
    have hout_eq : outVal = approxFormula m cfg.m₁ cfg.e₀ t q₀ kL := congrArg Prod.fst hpp_eq
    have hst0_eq : st0 =
        initSmallSchedState cfg t largeAssign (largeListLoad largeList largeAssign) :=
      congrArg Prod.snd hpp_eq
    have hsortedLA : (largeAssign.map Prod.fst).Pairwise (· < ·) := by rwa [hids]
    have hltLA : ∀ x ∈ largeAssign, x.1 < jobs.length := by
      intro x hx
      have hmf : x.1 ∈ largeAssign.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) hx
      rw [hids, List.mem_map] at hmf
      obtain ⟨y, hy, hy1⟩ := hmf
      obtain ⟨hylt, _⟩ := hmemL y hy
      rw [List.length_ofFn]; omega
    have hsmallB : ∀ (j : ℕ) (hj : j < jobs.length),
        (∀ x ∈ largeAssign, x.1 ≠ j) → jobs[j] ≤ (2 : ℝ) ^ (q₀ + kL + 1) := by
      intro j hj hne
      by_contra hc
      push Not at hc
      have hj_n : j < n := by rwa [List.length_ofFn] at hj
      have hget : jobs[j]'hj = p ⟨j, hj_n⟩ := List.getElem_ofFn hj
      have hmem_l : (j, p ⟨j, hj_n⟩) ∈ largeList :=
        (hmemL_iff (j, p ⟨j, hj_n⟩)).2 ⟨hj_n, rfl, by rwa [← hget]⟩
      have hj_in : j ∈ largeAssign.map Prod.fst := by
        rw [hids]; exact List.mem_map_of_mem (f := Prod.fst) hmem_l
      rw [List.mem_map] at hj_in
      obtain ⟨x, hx, hxj⟩ := hj_in
      exact hne x hx hxj
    have hlargeLoads_eq : ∀ i : Fin m,
        largeListLoad largeList largeAssign i =
          ∑ j : Fin jobs.length with (j.val, i) ∈ largeAssign, jobs[j.val] := by
      intro i
      rw [largeListLoad_eq_filter_sum p largeList largeAssign hids hsortedL hmemL i]
      have hlen : jobs.length = n := List.length_ofFn
      refine Finset.sum_bij (fun j _ => ⟨j.val, hlen.symm ▸ j.isLt⟩)
        (fun j hj => by simpa using hj)
        (fun _ _ _ _ h => Fin.ext (by simpa using h))
        (fun b hb => ⟨⟨b.val, hlen ▸ b.isLt⟩, by simpa using hb, rfl⟩)
        (fun j _ => by simp [jobs])
    have hrun := runSmallSched_makespan_le cfg jobs hpos_jobs ht0 (by positivity)
      largeAssign hsortedLA hltLA hsmallB (largeListLoad largeList largeAssign) hlargeLoads_eq
      (by rwa [sum_ofFn_eq]) hAit
    have hmk_eq : assignmentMakespan cfg p pass2Assign =
        assignmentMakespan cfg (fun j : Fin jobs.length => jobs[j.val])
          (fun j : Fin jobs.length =>
            (runSmallSchedAuxT cfg.m₁ cfg.m₁_pos cfg.m₁_le
              (initSmallSchedState cfg t largeAssign (largeListLoad largeList largeAssign))
              0 jobs).ret.1[j.val]'(by
                rw [runSmallSchedAuxT_length]; exact j.isLt)) := by
      have hlen : jobs.length = n := List.length_ofFn
      have hp2 : pass2Assign = fun j : Fin n =>
          (runSmallSchedAuxT cfg.m₁ cfg.m₁_pos cfg.m₁_le
            (initSmallSchedState cfg t largeAssign (largeListLoad largeList largeAssign))
            0 jobs).ret.1[j.val]'(by
              rw [runSmallSchedAuxT_length, List.length_ofFn]; exact j.isLt) := by
        funext j
        simp only [pass2Assign, hm1, ↓reduceIte, hst0_eq]
      rw [hp2]
      have hload_eq : ∀ i : Fin m,
          load p (fun j : Fin n =>
            (runSmallSchedAuxT cfg.m₁ cfg.m₁_pos cfg.m₁_le
              (initSmallSchedState cfg t largeAssign (largeListLoad largeList largeAssign))
              0 jobs).ret.1[j.val]'(by
                rw [runSmallSchedAuxT_length, List.length_ofFn]; exact j.isLt)) i =
          load (fun j : Fin jobs.length => jobs[j.val])
            (fun j : Fin jobs.length =>
              (runSmallSchedAuxT cfg.m₁ cfg.m₁_pos cfg.m₁_le
                (initSmallSchedState cfg t largeAssign (largeListLoad largeList largeAssign))
                0 jobs).ret.1[j.val]'(by
                  rw [runSmallSchedAuxT_length]; exact j.isLt)) i := by
        intro i
        rw [Cslib.Algorithms.Lean.Scheduling.load_def, Cslib.Algorithms.Lean.Scheduling.load_def]
        refine Finset.sum_bij (fun j _ => ⟨j.val, hlen.symm ▸ j.isLt⟩)
          (fun j hj => by simpa using hj)
          (fun _ _ _ _ h => Fin.ext (by simpa using h))
          (fun b hb => ⟨⟨b.val, hlen ▸ b.isLt⟩, by simpa using hb, rfl⟩)
          (fun j _ => by simp [jobs])
      apply le_antisymm
      · rw [assignmentMakespan_le_iff]; intro i; rw [hload_eq i]
        exact invCapacity_load_le_assignmentMakespan cfg _ _ i
      · rw [assignmentMakespan_le_iff]; intro i; rw [← hload_eq i]
        exact invCapacity_load_le_assignmentMakespan cfg _ _ i
    have hmk_le_out : assignmentMakespan cfg p pass2Assign ≤ outVal := by
      rw [hmk_eq, hout_eq, approxFormula_eq]; exact hrun
    have hkL_pos_card : 0 ≤ kL →
        N₀ ≤ (univ.filter fun j : Fin n => groupIndex q₀ (p j) = kL).card := by
      intro h0
      have h1 := hkL_bounds.2.2.1 h0
      have hkn : (kL.toNat : ℤ) = kL := Int.toNat_of_nonneg h0
      have hcard_eq : (jobs.filter fun x => groupIndex q₀ x == (kL.toNat : ℤ)).length =
          (univ.filter fun j : Fin n => groupIndex q₀ (p j) = kL).card := by
        rw [hkn]
        clear h1 h0 hkn hmk_le_out hmk_eq hrun hlargeLoads_eq hsmallB hltLA hsortedLA
          hst0_eq hout_eq hpp_eq hdfs hids ht0 hAt hAit htle hcard_large hmemL hmemL_iff
          hsortedL hraw_nd hraw_mem_iff hsort hjobs_hi hcount_eq hfilt_eq hgi_shift hoffset_hi
          hq_offset hq_eff hmax_eq hsum_eq hst_bkts hst_sz hst_sum hst_max hst_len hpos_jobs
          hkL_eq hkL_spec_arr hkL_bounds
        have haux : ∀ (k : ℕ) (f : Fin k → ℝ),
            ((List.ofFn f).filter fun x => groupIndex q₀ x == kL).length =
            (univ.filter fun j : Fin k => groupIndex q₀ (f j) = kL).card := by
          intro k f
          induction k with
          | zero => simp
          | succ k' ihk =>
            rw [List.ofFn_succ, List.filter_cons]
            have hsucc : (univ.filter fun j : Fin (k' + 1) =>
                groupIndex q₀ (f j) = kL).card =
              (if groupIndex q₀ (f 0) = kL then 1 else 0) +
              (univ.filter fun j : Fin k' => groupIndex q₀ (f j.succ) = kL).card := by
              rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_succ]
              rw [Finset.card_eq_sum_ones, Finset.sum_filter]
            rw [hsucc, ← ihk (fun j => f j.succ)]
            by_cases hc : groupIndex q₀ (f 0) = kL
            · simp [hc, add_comm]
            · simp [hc]
        exact haux n p
      omega
    have hout_le : outVal ≤ (1 + ε) * optMakespan cfg p := by
      rw [hout_eq]
      exact approxFormula_le_one_add_eps cfg hp hε htle rfl hkL_bounds.1 hkL_pos_card
    have hopt_le_out : optMakespan cfg p ≤ outVal :=
      (optMakespan_le_assignmentMakespan cfg p pass2Assign).trans hmk_le_out
    have hsp_st0 : smallSchedSpaceWords st0 ≤ 2 * N₀ * (γ₀ + 1) + 2 * m + 1 := by
      rw [hst0_eq]
      have h1 := initSmallSchedState_space_le cfg t largeAssign
        (largeListLoad largeList largeAssign)
      have hlen_la : largeAssign.length = largeList.length := by
        have := congrArg List.length hids; simpa using this
      rw [hlen_la] at h1
      have hmul : 2 * largeList.length ≤ 2 * N₀ * (γ₀ + 1) := by
        have := Nat.mul_le_mul_left 2 hcard_large
        simpa [Nat.mul_assoc] using this
      omega
    have hlb_nn : 0 ≤ (∑ j : Fin n, p j) / (m : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun j _ => hp_nn j) (Nat.cast_nonneg m)
    have hdfs_spec := searchLargeAssignmentsDFST_spec cfg (∑ j : Fin n, p j)
      hlb_nn hε (gridMax m cfg.e₀ ε) largeList (fun _ => 0)
    set dfsRes := searchLargeAssignmentsDFST (buildConfigTablesT cfg).ret (∑ j : Fin n, p j)
      ((∑ j : Fin n, p j) / (m : ℝ)) ε (gridMax m cfg.e₀ ε) largeList (fun _ => 0)
    have hstep2_t : (dfsRes.time : ℝ) ≤
        7 * t1Bound m cfg.m₁ (fun i => (cfg.machines i).segments.length) ε cfg.e₀ +
          3 * (largeList.length : ℝ) :=
      step2_time_le_t1Bound cfg hε hε1 hcard_large hdfs_spec.2.2
    have hpp_time_nat : pp.time ≤
        (cfg.totalIntervals + 2 * m) + (γ₀ + 1) + (rawLarge.length + (γ₀ + 1) + 1) +
          (rawLarge.length * rawLarge.length + 1) + dfsRes.time +
          ((largeList.length + 1) +
            ((∑ i : Fin m, (Nat.log 2 (cfg.machines i).segments.length + 4)) + m + 1) + 1) := by
      have hpp_t_eq : pp.time =
          (cfg.totalIntervals + 2 * m) +
          ((findLargestIdxBucketsT N₀ st.buckets offset γ₀).time +
            ((collectBucketsRangeT st.buckets offset startIdx (γ₀ + 1 - startIdx)).time +
              ((sortByIdxT rawLarge).time +
                (dfsRes.time +
                  (match dfsRes.ret with
                    | some (la, tv) =>
                      (do
                        let largeLoads ← computeLargeLoadsT largeList la
                        let s0 ← initSmallSchedStateT (buildConfigTablesT cfg).ret
                          tv la largeLoads
                        ⟨(approxFormula m cfg.m₁ cfg.e₀ tv q₀ kL, s0), 1⟩ :
                          TimeM ℕ (ℝ × SmallSchedState m))
                    | none =>
                      ⟨(0, { remLarge := [], openStack := [], ovfCount := 0 }), 1⟩).time)))) := by
        dsimp only [pp, bucketPostProcessT]
        simp only [hm1, ↓reduceIte, TimeM.time_bind, buildConfigTablesT_time, hq_eff, hsum_eq]
        rfl
      have htail_t :
          (match dfsRes.ret with
            | some (la, tv) =>
              (do
                let largeLoads ← computeLargeLoadsT largeList la
                let s0 ← initSmallSchedStateT (buildConfigTablesT cfg).ret tv la largeLoads
                ⟨(approxFormula m cfg.m₁ cfg.e₀ tv q₀ kL, s0), 1⟩ :
                  TimeM ℕ (ℝ × SmallSchedState m))
            | none =>
              ⟨(0, { remLarge := [], openStack := [], ovfCount := 0 }), 1⟩).time ≤
          (largeList.length + 1) +
            ((∑ i : Fin m, (Nat.log 2 (cfg.machines i).segments.length + 4)) + m + 1) + 1 := by
        cases hopt : dfsRes.ret with
        | none => simp
        | some pair =>
          rcases pair with ⟨la, tv⟩
          simp only [TimeM.time_bind, computeLargeLoadsT_time, computeLargeLoadsT_ret]
          have hinit_t := initSmallSchedStateT_time_le cfg tv la (largeListLoad largeList la)
          omega
      have hc_t := collectBucketsRangeT_time st.buckets offset startIdx (γ₀ + 1 - startIdx)
      have hrl : (collectBucketsRangeT st.buckets offset startIdx (γ₀ + 1 - startIdx)).ret.length =
          rawLarge.length := rfl
      have h1 := hkL_spec_arr.2
      have h2 := hsort.2.1
      have hsub_le : γ₀ + 1 - startIdx ≤ γ₀ + 1 := Nat.sub_le _ _
      rw [hpp_t_eq]
      omega
    have hraw_len_eq : rawLarge.length = largeList.length := hsort.1.length_eq.symm
    have hpp_time_R : (pp.time : ℝ) ≤
        ((cfg.totalIntervals : ℝ) + 2 * (m : ℝ)) + ((γ₀ : ℝ) + 1) +
          ((largeList.length : ℝ) + ((γ₀ : ℝ) + 1) + 1) +
          ((largeList.length : ℝ) * (largeList.length : ℝ) + 1) + (dfsRes.time : ℝ) +
          (((largeList.length : ℝ) + 1) +
            ((∑ i : Fin m, ((Nat.log 2 (cfg.machines i).segments.length : ℝ) + 4)) + (m : ℝ) + 1) +
            1) := by
      rw [hraw_len_eq] at hpp_time_nat
      exact_mod_cast hpp_time_nat
    have hNG_le := nZero_gammaZero_le_t1Bound cfg hm2 hε hε1
    have hNG_sq_le := nZero_gammaZero_sq_le_t1Bound cfg hm2 hε hε1
    have hcard_R : (largeList.length : ℝ) ≤
        t1Bound m cfg.m₁ (fun i => (cfg.machines i).segments.length) ε cfg.e₀ := by
      have h1 : (largeList.length : ℝ) ≤ ((N₀ * (γ₀ + 1) : ℕ) : ℝ) := by exact_mod_cast hcard_large
      exact h1.trans hNG_le
    have hcard_sq_R : (largeList.length : ℝ) * (largeList.length : ℝ) ≤
        t1Bound m cfg.m₁ (fun i => (cfg.machines i).segments.length) ε cfg.e₀ := by
      have h1 : (largeList.length : ℝ) ≤ ((N₀ * (γ₀ + 1) : ℕ) : ℝ) := by exact_mod_cast hcard_large
      have h2 : (largeList.length : ℝ) * (largeList.length : ℝ) ≤
          ((N₀ * (γ₀ + 1) : ℕ) : ℝ) ^ 2 := by
        rw [sq]; exact mul_le_mul h1 h1 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      exact h2.trans hNG_sq_le
    have hγ_le : ((γ₀ : ℝ) + 1) ≤
        t1Bound m cfg.m₁ (fun i => (cfg.machines i).segments.length) ε cfg.e₀ := by
      have hN0_pos : 1 ≤ N₀ := by
        have h4 := four_le_nZero_mul_gammaZero_add_one hm2 cfg.m₁_pos
          cfg.e₀_pos cfg.e₀_le_one hε hε1
        by_contra hc; push Not at hc
        have h0 : N₀ = 0 := by omega
        simp [N₀, h0] at h4
      have h1 : γ₀ + 1 ≤ N₀ * (γ₀ + 1) := Nat.le_mul_of_pos_left _ hN0_pos
      have h1R : ((γ₀ : ℝ) + 1) ≤ ((N₀ * (γ₀ + 1) : ℕ) : ℝ) := by exact_mod_cast h1
      exact h1R.trans hNG_le
    have hlog_sum_le :
        ∑ i : Fin m, ((Nat.log 2 (cfg.machines i).segments.length : ℝ) + 4) ≤
          (cfg.totalIntervals : ℝ) + 7 * (m : ℝ) := by
      have h1 : ∑ i : Fin m, ((Nat.log 2 (cfg.machines i).segments.length : ℝ) + 4) ≤
          ∑ i : Fin m, (Real.logb 2 ((cfg.machines i).segments.length + 2 : ℝ) + 6) :=
        Finset.sum_le_sum fun i _ => by
          have h2 := natLog2_le_realLogb2_add_two (cfg.machines i).segments.length
          linarith
      exact h1.trans (sum_logb_le_totalIntervals cfg)
    have hI_nn : (0 : ℝ) ≤ (cfg.totalIntervals : ℝ) := Nat.cast_nonneg _
    refine ⟨hopt_le_out, hout_le, optMakespan_le_assignmentMakespan cfg p _,
      hmk_le_out.trans hout_le, hsp_st0, ?_⟩
    linarith

/-! ### Space bound helper matching `O(ñ + m² / (ε e₀ m₁) * log(m / (ε e₀)))` -/

/-- Space algebra bound: for `shift : ℕ`,
`ñ + 3m + 4 + (γ₀ + 1 + shift) * (3 + 2 * N₀) ≤ ñ + 100 * (m² / (ε e₀ m₁)) * (L + shift)`. -/
theorem space_words_bound_with_shift {m : ℕ} (cfg : MachineConfig m) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) (shift : ℕ) :
    ((cfg.totalIntervals + 3 * m + 4 +
        (gammaZero m cfg.m₁ cfg.e₀ ε + 1 + shift) *
          (3 + 2 * nZero m cfg.m₁ cfg.e₀ ε) : ℕ) : ℝ) ≤
      (cfg.totalIntervals : ℝ) +
        100 * ((m : ℝ) ^ 2 / (ε * cfg.e₀ * (cfg.m₁ : ℝ)) *
          (Real.logb 2 (2 * (m : ℝ) / (ε * cfg.e₀)) + (shift : ℝ))) := by
  have hm_pos : 0 < m := cfg.m_pos
  have hm_posR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
  have hm₁_posR : (0 : ℝ) < (cfg.m₁ : ℝ) := by exact_mod_cast cfg.m₁_pos
  have hm₁_ge1 : (1 : ℝ) ≤ (cfg.m₁ : ℝ) := by exact_mod_cast cfg.m₁_pos
  have hm₁_le : (cfg.m₁ : ℝ) ≤ (m : ℝ) := by exact_mod_cast cfg.m₁_le
  have he₀ : 0 < cfg.e₀ := cfg.e₀_pos
  have hεe : ε * cfg.e₀ ≤ 1 := by nlinarith [cfg.e₀_le_one]
  set R : ℝ := (m : ℝ) ^ 2 / (ε * cfg.e₀ * (cfg.m₁ : ℝ))
  set L : ℝ := Real.logb 2 (2 * (m : ℝ) / (ε * cfg.e₀))
  have hm_le_R : (m : ℝ) ≤ R := by
    dsimp only [R]
    rw [le_div_iff₀ (by positivity)]
    have h1 : ε * cfg.e₀ * (cfg.m₁ : ℝ) ≤ (m : ℝ) := by nlinarith
    nlinarith
  have h1_le_R : (1 : ℝ) ≤ R := hm_ge1.trans hm_le_R
  have h1_le_L : (1 : ℝ) ≤ L := by
    dsimp only [L]
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one,
      le_div_iff₀ (by positivity)]
    nlinarith
  have hN0_le : (nZero m cfg.m₁ cfg.e₀ ε : ℝ) ≤ 9 * R := by
    have h := nZero_le cfg.m₁_pos cfg.m₁_le cfg.e₀_pos cfg.e₀_le_one hε hε1
    dsimp only [R]
    rwa [← mul_div_assoc]
  have hG_le : ((gammaZero m cfg.m₁ cfg.e₀ ε : ℝ) + 1) ≤ 4 * L := by
    have h1 := gammaZero_add_one_le cfg.m₁_pos cfg.m₁_le cfg.e₀_pos cfg.e₀_le_one hε hε1
    have harg_le : 2 * (m : ℝ) / (ε * cfg.e₀ * (cfg.m₁ : ℝ)) ≤ 2 * (m : ℝ) / (ε * cfg.e₀) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hmε : 0 ≤ 2 * (m : ℝ) * (ε * cfg.e₀) := by positivity
      have hprod : 2 * (m : ℝ) * (ε * cfg.e₀) * 1 ≤ 2 * (m : ℝ) * (ε * cfg.e₀) * (cfg.m₁ : ℝ) :=
        mul_le_mul_of_nonneg_left hm₁_ge1 hmε
      linarith
    have hlog_le : Real.logb 2 (2 * (m : ℝ) / (ε * cfg.e₀ * (cfg.m₁ : ℝ))) ≤ L :=
      Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) harg_le
    nlinarith
  have hsh_nn : (0 : ℝ) ≤ (shift : ℝ) := Nat.cast_nonneg _
  have hprod : ((gammaZero m cfg.m₁ cfg.e₀ ε : ℝ) + 1 + (shift : ℝ)) *
      (3 + 2 * (nZero m cfg.m₁ cfg.e₀ ε : ℝ)) ≤
      (4 * L + (shift : ℝ)) * (21 * R) := by
    have hA : ((gammaZero m cfg.m₁ cfg.e₀ ε : ℝ) + 1 + (shift : ℝ)) ≤ 4 * L + (shift : ℝ) := by
      linarith
    have hB : (3 + 2 * (nZero m cfg.m₁ cfg.e₀ ε : ℝ)) ≤ 21 * R := by linarith
    exact mul_le_mul hA hB (by positivity) (by positivity)
  have hRL_ge : (1 : ℝ) ≤ R * L := by nlinarith
  have hR_le_RL : R ≤ R * L := by nlinarith
  push_cast
  nlinarith

end Papers.arxiv_2204_01970

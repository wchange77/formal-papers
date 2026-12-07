module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Szelogowski, "Chunk List: Concurrent
   Data Structures", arXiv:2101.00172, https://arxiv.org/abs/2101.00172. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Range
public import Papers.arxiv_2101_00172.Operations
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Positivity

/-!
# Chunk List: Complexity Bounds and Square-Root Chunking Tradeoff

Proves exact step counts, asymptotic `IsBigO` upper bounds for every valid complexity claim in
Sections 2.1, 3.1, 3.2, and the Appendix of `arXiv:2101.00172`, corrected complexity bounds for
operations whose published bounds are refuted in `Refutations.lean`, and the AM-GM optimality
of square-root chunk sizing.

## Main results

* `work_le_mul_parallelMakespan`: Brent-style parallel work-span lower bound
  `work ≤ P * parallelMakespan P work`.
* `ChunkList.time_sizeM`, `ChunkList.time_sizeM_isBigO`: `size()` takes exact `C = O(C)` steps
  (Table 3.2, line 416; Appendix, line 465).
* `ChunkList.time_getListM`, `ChunkList.time_getListM_isBigO_CN`,
  `ChunkList.time_getListM_isBigO_C2N`: `getList()` takes `C + size = O(C * N) ⊆ O(C^2 * N)`
  steps (Table 3.2, line 414; Appendix, line 463).
* `ChunkList.time_getRecM_of_packed`, `ChunkList.time_getRecM_le_worstCase`: recursive `get`
  takes `1 = O(1)` step when packed and at most `C * N - I` steps in the worst case (Table 3.1,
  line 404; Appendix, line 462), while repaired `getLogicalM`/`setLogicalM`/`removeAtLogicalM`
  take at most `C` steps.
* `ChunkList.time_addM_of_head_not_full`, `ChunkList.time_addM_of_uniformFull`,
  `ChunkList.time_addM_of_packed`: `add` takes `1 = O(1)` step when the first chunk has room
  and `C + 1 = Θ(C)` steps when all `C` chunks are full (Table 3.1, line 399; Appendix,
  line 455).
* `ChunkList.time_reflowM_mul`, `ChunkList.time_setChunkSizeM_of_lt`,
  `ChunkList.time_setChunkSizeM_shrink_isBigO`: `setChunkSize` takes `O(1)` when growing and
  exact `Θ(C^2 * N)` when shrinking/reflowing (Table 3.2, line 417; Appendix, line 466).
* `ChunkList.time_containsM_le_worstCase`, `ChunkList.time_containsM_isBigO_CN`: `contains`
  takes at most `C * N` steps in the worst case (Table 3.2, line 415; Appendix, line 464).
* `ChunkList.time_removeAllM_of_uniformFull`: `removeAll` inspects exact `C * N` elements.
* `ChunkList.chunkBinarySearchQ_countQueries_le`, `ChunkList.remove_total_binarySearch_work_le`:
  binary search uses `≤ Nat.log 2 N + 1` queries per chunk and `≤ C * (Nat.log 2 N + 1)` across
  `C` chunks, via `Cslib.Query.countQueries_lowerBoundQ_le`.
* `ChunkList.time_sortM_le`, `ChunkList.time_sortM_ge_reflow`: `sort` runs in
  `O(M log M + C^2 * N)` via `Cslib.Algorithms.Lean.TimeM.mergeSort_time` and requires at least
  `N * C * (C + 1) / 2` reflow steps.
* `sqrt_chunking_am_gm`, `sqrt_chunking_near_optimal`: `C + B ≥ 2 √M` for any chunk size `B > 0`,
  with `B = max 1 (Nat.sqrt M)` achieving `C + B ≤ 2 √M + 2` (Section 2.1, line 110).
-/

public section

namespace Papers.arxiv_2101_00172

open Asymptotics Filter
open Cslib.Algorithms.Lean (TimeM)
open Cslib.Query (ProbeQuery countQueries_lowerBoundQ_le)

/-! ### Parallel Makespan Bounds -/

/-- Work-span inequality: `P` processors running for `⌈work / P⌉` rounds perform at least `work`
total unit tasks. -/
theorem work_le_mul_parallelMakespan {P work : ℕ} (hP : 0 < P) :
    work ≤ P * parallelMakespan P work := by
  rw [parallelMakespan_eq]
  have hmod := Nat.div_add_mod (work + P - 1) P
  have hlt : (work + P - 1) % P < P := Nat.mod_lt _ hP
  omega

/-- On a single processor (`P = 1`), parallel makespan equals sequential work. -/
@[simp]
theorem parallelMakespan_one (work : ℕ) : parallelMakespan 1 work = work := by
  rw [parallelMakespan_eq]
  omega

/-- Ceiling-division upper bound: if `work ≤ P * k` and `0 < P`, then
`parallelMakespan P work ≤ k`. -/
theorem parallelMakespan_le_of_mul {P work k : ℕ} (hP : 0 < P) (h : work ≤ P * k) :
    parallelMakespan P work ≤ k := by
  rw [parallelMakespan_eq]
  have hlt : work + P - 1 < P * (k + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul hlt)

/-- Real lower bound `(work : ℝ) / P ≤ parallelMakespan P work` for `0 < P`. -/
theorem div_le_parallelMakespan_real {P work : ℕ} (hP : 0 < P) :
    (work : ℝ) / (P : ℝ) ≤ (parallelMakespan P work : ℝ) := by
  have hP' : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  rw [div_le_iff₀ hP']
  have hnat : (work : ℝ) ≤ (P * parallelMakespan P work : ℕ) :=
    Nat.cast_le.mpr (work_le_mul_parallelMakespan hP)
  simpa [Nat.cast_mul, mul_comm] using hnat

namespace ChunkList

variable {α : Type*}

/-! ### `Size` (`O(C)`) and `GetList` (`O(C * N) ⊆ O(C^2 * N)`) -/

private theorem time_sizeChunksM :
    ∀ cs : List (List α), (sizeChunksM cs).time = cs.length
  | [] => by simp
  | c :: cs => by
    rw [sizeChunksM_cons]
    simp [time_sizeChunksM cs]
    omega

/-- `sizeM` performs exactly `C = cl.numChunks` chunk-length lookups (Table 3.2, line 416;
Appendix, line 465). -/
@[simp]
theorem time_sizeM (cl : ChunkList α) : cl.sizeM.time = cl.numChunks := by
  rw [sizeM_eq, numChunks_eq_length]
  exact time_sizeChunksM cl.chunks

/-- Asymptotic `O(C)` complexity of `size()` (Table 3.2, line 416). -/
theorem time_sizeM_isBigO (N : ℕ) :
    (fun C : ℕ ↦ ((replicateFull N C (0 : ℕ)).sizeM.time : ℝ)) =O[atTop]
      (fun C : ℕ ↦ (C : ℝ)) := by
  rw [isBigO_iff]
  refine ⟨1, Eventually.of_forall fun C ↦ ?_⟩
  simp only [time_sizeM, numChunks_replicateFull, one_mul, le_refl]

private theorem time_getListChunksM :
    ∀ cs : List (List α), (getListChunksM cs).time = cs.length + cs.flatten.length
  | [] => by simp
  | c :: cs => by
    rw [getListChunksM_cons]
    simp [time_getListChunksM cs]
    omega

/-- `getListM` performs exact `C + size` steps (visiting every chunk and every element once). -/
@[simp]
theorem time_getListM (cl : ChunkList α) : cl.getListM.time = cl.numChunks + cl.size := by
  rw [getListM_eq, numChunks_eq_length, size_eq_length_getList, getList_eq_flatten]
  exact time_getListChunksM cl.chunks

/-- Tight `O(C * N)` upper bound on `getListM` for any well-formed Chunk List. -/
theorem time_getListM_le {cl : ChunkList α} (hw : cl.WellFormed) :
    cl.getListM.time ≤ cl.numChunks * (cl.chunkSize + 1) := by
  rw [time_getListM, Nat.mul_add, Nat.mul_one]
  have h := size_le_numChunks_mul_chunkSize hw
  omega

/-- The table's `O(C^2 * N)` bound for `getList()` (Table 3.2, line 414; Appendix, line 463)
holds as a loose upper bound whenever `1 ≤ C` and `cl.WellFormed`. -/
theorem time_getListM_le_sq_mul {cl : ChunkList α} (hw : cl.WellFormed) (hC : 1 ≤ cl.numChunks) :
    cl.getListM.time ≤ 2 * (cl.numChunks ^ 2 * cl.chunkSize) := by
  have hle := time_getListM_le hw
  rw [wellFormed_iff] at hw
  have h1 : cl.chunkSize + 1 ≤ 2 * cl.chunkSize := by omega
  have h2 : cl.numChunks * (cl.chunkSize + 1) ≤ cl.numChunks * (2 * cl.chunkSize) :=
    Nat.mul_le_mul_left _ h1
  have h3 : cl.numChunks ≤ cl.numChunks ^ 2 := by
    rw [sq]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have h4 : cl.numChunks * (2 * cl.chunkSize) ≤ cl.numChunks ^ 2 * (2 * cl.chunkSize) :=
    Nat.mul_le_mul_right _ h3
  calc
    cl.getListM.time ≤ cl.numChunks * (cl.chunkSize + 1) := hle
    _ ≤ cl.numChunks * (2 * cl.chunkSize) := h2
    _ ≤ cl.numChunks ^ 2 * (2 * cl.chunkSize) := h4
    _ = 2 * (cl.numChunks ^ 2 * cl.chunkSize) := by ring

/-- Asymptotic tight `O(C * N)` bound for `getList()`. -/
theorem time_getListM_isBigO_CN {N : ℕ} (hN : 0 < N) :
    (fun C : ℕ ↦ ((replicateFull N C (0 : ℕ)).getListM.time : ℝ)) =O[atTop]
      (fun C : ℕ ↦ (C : ℝ) * (N : ℝ)) := by
  rw [isBigO_iff]
  refine ⟨2, Eventually.of_forall fun C ↦ ?_⟩
  simp only [time_getListM, numChunks_replicateFull, size_replicateFull, Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  push_cast
  nlinarith

/-- Asymptotic `O(C^2 * N)` bound matching Table 3.2 (line 414) for `getList()`. -/
theorem time_getListM_isBigO_C2N {N : ℕ} (hN : 0 < N) :
    (fun C : ℕ ↦ ((replicateFull N C (0 : ℕ)).getListM.time : ℝ)) =O[atTop]
      (fun C : ℕ ↦ (C : ℝ) ^ 2 * (N : ℝ)) := by
  rw [isBigO_iff]
  refine ⟨2, eventually_atTop.mpr ⟨1, fun C hC ↦ ?_⟩⟩
  simp only [time_getListM, numChunks_replicateFull, size_replicateFull, Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hC1 : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
  have hCsq : (C : ℝ) ≤ (C : ℝ) ^ 2 := by nlinarith
  push_cast
  nlinarith

/-! ### Indexing Complexity (`getRecM` and Repaired `getLogicalM`/`setLogicalM`/`removeAtLogicalM`)
-/

/-- On a `Packed` Chunk List, `getRecM index` completes in exact `1 = O(1)` step for every valid
index `index < cl.size` (Table 3.1, line 404). -/
theorem time_getRecM_of_packed {cl : ChunkList α} (hp : cl.Packed) {index : ℕ}
    (hi : index < cl.size) : (cl.getRecM index).time = 1 := by
  have hlen : index < cl.getList.length := by rwa [← size_eq_length_getList]
  have hd : cl.getDirect index = some (cl.getList[index]'hlen) := by
    rw [getDirect_eq_getList_of_packed hp, List.getElem?_eq_getElem hlen]
  rw [getRecM_of_some cl hi hd]
  simp

private theorem time_getRecM_le_aux (cl : ChunkList α) :
    ∀ k index : ℕ, cl.size - index ≤ k → (cl.getRecM index).time ≤ cl.size - index
  | 0, index, hk => by
    have hge : cl.size ≤ index := by omega
    rw [getRecM_of_le cl hge]
    simp
  | k + 1, index, hk => by
    by_cases hlt : index < cl.size
    · cases hd : cl.getDirect index with
      | some x =>
        rw [getRecM_of_some cl hlt hd]
        simp
        omega
      | none =>
        rw [getRecM_of_none cl hlt hd]
        simp only [TimeM.time_bind, TimeM.time_tick]
        have ih := time_getRecM_le_aux cl k (index + 1) (by omega)
        omega
    · rw [getRecM_of_le cl (Nat.le_of_not_lt hlt)]
      simp

/-- Recursive `get(index)` performs at most `cl.size - index` attempts. -/
theorem time_getRecM_le_size_sub (cl : ChunkList α) (index : ℕ) :
    (cl.getRecM index).time ≤ cl.size - index :=
  time_getRecM_le_aux cl (cl.size - index) index (le_refl _)

/-- Worst-case `O(C * N - I)` step bound for recursive `get(index)` on any well-formed Chunk List
(validating Table 3.1, line 404; Appendix, line 462). -/
theorem time_getRecM_le_worstCase {cl : ChunkList α} (hw : cl.WellFormed) (index : ℕ) :
    (cl.getRecM index).time ≤ cl.numChunks * cl.chunkSize - index := by
  have h1 := time_getRecM_le_size_sub cl index
  have h2 := size_le_numChunks_mul_chunkSize hw
  omega

private theorem time_getLogicalChunksM_le :
    ∀ (cs : List (List α)) (index : ℕ), (getLogicalChunksM cs index).time ≤ cs.length
  | [], _ => by simp
  | c :: cs, index => by
    rw [getLogicalChunksM_cons]
    simp only [TimeM.time_bind, TimeM.time_tick, List.length_cons]
    split_ifs
    · simp
    · have ih := time_getLogicalChunksM_le cs (index - c.length)
      omega

/-- Repaired logical `getLogicalM` runs in `≤ C = O(C)` steps on ALL Chunk Lists. -/
theorem time_getLogicalM_le (cl : ChunkList α) (index : ℕ) :
    (cl.getLogicalM index).time ≤ cl.numChunks := by
  rw [getLogicalM_eq, numChunks_eq_length]
  exact time_getLogicalChunksM_le cl.chunks index

private theorem time_setLogicalChunksM_le (x : α) :
    ∀ (cs : List (List α)) (index : ℕ), (setLogicalChunksM x cs index).time ≤ cs.length
  | [], _ => by simp
  | c :: cs, index => by
    rw [setLogicalChunksM_cons]
    simp only [TimeM.time_bind, TimeM.time_tick, List.length_cons]
    split_ifs
    · simp
    · simp only [TimeM.time_bind, TimeM.time_pure, Nat.add_zero]
      have ih := time_setLogicalChunksM_le x cs (index - c.length)
      omega

/-- Repaired logical `setLogicalM` runs in `≤ C = O(C)` steps on ALL Chunk Lists. -/
theorem time_setLogicalM_le (cl : ChunkList α) (index : ℕ) (x : α) :
    (cl.setLogicalM index x).time ≤ cl.numChunks := by
  rw [time_setLogicalM, numChunks_eq_length]
  exact time_setLogicalChunksM_le x cl.chunks index

private theorem time_removeAtLogicalChunksM_le :
    ∀ (cs : List (List α)) (index : ℕ), (removeAtLogicalChunksM cs index).time ≤ cs.length
  | [], _ => by simp
  | c :: cs, index => by
    rw [removeAtLogicalChunksM_cons]
    simp only [TimeM.time_bind, TimeM.time_tick, List.length_cons]
    split_ifs
    · simp
    · simp only [TimeM.time_bind, TimeM.time_pure, Nat.add_zero]
      have ih := time_removeAtLogicalChunksM_le cs (index - c.length)
      omega

/-- Repaired logical `removeAtLogicalM` runs in `≤ C = O(C)` chunk lookups on ALL Chunk Lists. -/
theorem time_removeAtLogicalM_le (cl : ChunkList α) (index : ℕ) :
    (cl.removeAtLogicalM index).time ≤ cl.numChunks := by
  rw [time_removeAtLogicalM, numChunks_eq_length]
  exact time_removeAtLogicalChunksM_le cl.chunks index

/-! ### `Add`, `Reflow`, and `SetChunkSize` Complexity (Sections 2.3.2, 2.4.1, 3.1, 3.2) -/

/-- Best/average `O(1)` case of `add`: when the first chunk is not at capacity, `addM` finishes
in exact `1` step (Table 3.1, line 399). -/
theorem time_addM_of_head_not_full {cl : ChunkList α} {c : List α} {cs : List (List α)}
    (hcs : cl.chunks = c :: cs) (hne : c.length ≠ cl.chunkSize) (t : α) :
    (cl.addM t).time = 1 := by
  rw [time_addM, hcs, addChunksM_cons]
  simp [hne]

private theorem time_addChunksM_le (cap : ℕ) (t : α) :
    ∀ cs : List (List α), (addChunksM cap t cs).time ≤ cs.length + 1
  | [] => by
    rw [addChunksM_nil]
    simp
  | c :: cs => by
    rw [addChunksM_cons]
    simp only [TimeM.time_bind, TimeM.time_tick, List.length_cons]
    split_ifs
    · simp
    · simp only [TimeM.time_bind, TimeM.time_pure, Nat.add_zero]
      have ih := time_addChunksM_le cap t cs
      omega

/-- Upper bound for `addM`: at most `C + 1 = O(C)` steps (matching Appendix, line 455). -/
theorem time_addM_le (cl : ChunkList α) (t : α) :
    (cl.addM t).time ≤ cl.numChunks + 1 := by
  rw [time_addM, numChunks_eq_length]
  exact time_addChunksM_le cl.chunkSize t cl.chunks

private theorem time_addChunksM_of_all_full (cap : ℕ) (t : α) :
    ∀ cs : List (List α), (∀ c ∈ cs, c.length = cap) → (addChunksM cap t cs).time = cs.length + 1
  | [], _ => by
    rw [addChunksM_nil]
    simp
  | c :: cs, hfull => by
    have hc : c.length = cap := hfull c (List.mem_cons_self ..)
    rw [addChunksM_cons]
    simp only [TimeM.time_bind, TimeM.time_tick, ite_eq_right (not_not.mpr hc),
      TimeM.time_pure, Nat.add_zero, List.length_cons]
    have ih := time_addChunksM_of_all_full cap t cs fun d hd ↦ hfull d (List.mem_cons_of_mem c hd)
    omega

/-- Exact worst-case step count of `add`: when all `C` chunks are full (`UniformFull`), `addM`
performs exact `C + 1` steps (`C` full-chunk checks plus 1 new-chunk allocation). -/
theorem time_addM_of_uniformFull {cl : ChunkList α} (hu : cl.UniformFull) (t : α) :
    (cl.addM t).time = cl.numChunks + 1 := by
  rw [uniformFull_iff] at hu
  rw [time_addM, numChunks_eq_length]
  exact time_addChunksM_of_all_full cl.chunkSize t cl.chunks hu.2

private theorem time_addChunksM_of_packed {B : ℕ} (hB : 0 < B) (t : α) :
    ∀ cs : List (List α),
      (∀ c ∈ cs, c.length ≤ B) →
      (∀ i (hi : i + 1 < cs.length), cs[i].length = B) →
      (addChunksM B t cs).time = cs.flatten.length / B + 1
  | [], _, _ => by
    rw [addChunksM_nil]
    simp
  | [c], hle, _ => by
    have hc : c.length ≤ B := hle c (List.mem_singleton_self _)
    rw [addChunksM_cons]
    simp only [TimeM.time_bind, TimeM.time_tick, List.flatten_cons, List.flatten_nil,
      List.append_nil]
    split_ifs with hne
    · have hlt : c.length < B := by omega
      simp [Nat.div_eq_of_lt hlt]
    · have heq : c.length = B := Classical.not_not.mp hne
      rw [addChunksM_nil, heq, Nat.div_self hB]
      simp
  | c :: d :: ds, hle, hfull => by
    have hc : c.length = B := hfull 0 (by simp)
    have ih := time_addChunksM_of_packed hB t (d :: ds)
      (fun e he ↦ hle e (List.mem_cons_of_mem c he))
      (fun i hi ↦ by simpa using hfull (i + 1) (by simp at hi ⊢; omega))
    rw [addChunksM_cons]
    simp only [TimeM.time_bind, TimeM.time_tick, hc, ne_eq, not_true_eq_false, ite_false,
      TimeM.time_pure, Nat.add_zero]
    rw [ih]
    simp only [List.flatten_cons, List.length_append, hc]
    rw [Nat.add_comm B _, Nat.add_div_right _ hB]
    omega

/-- Exact step count of `addM` on ANY `Packed` Chunk List: `cl.size / cl.chunkSize + 1`. -/
theorem time_addM_of_packed {cl : ChunkList α} (hp : cl.Packed) (t : α) :
    (cl.addM t).time = cl.size / cl.chunkSize + 1 := by
  rw [packed_iff, wellFormed_iff] at hp
  rw [time_addM, size_eq_length_getList, getList_eq_flatten]
  exact time_addChunksM_of_packed hp.1.1 t cl.chunks hp.1.2 hp.2.1

private theorem time_addAllM_of_packed {cl : ChunkList α} (hp : cl.Packed) :
    ∀ items : List α,
      (addAllM cl items).time =
        ∑ i ∈ Finset.range items.length, ((cl.size + i) / cl.chunkSize + 1)
  | [] => by simp
  | x :: xs => by
    rw [addAllM_cons]
    simp only [TimeM.time_bind, List.length_cons, Finset.sum_range_succ']
    have hp1 : (cl.add x).Packed := packed_add hp x
    rw [← add_eq_ret cl x]
    have ih := time_addAllM_of_packed hp1 xs
    rw [ih, time_addM_of_packed hp x, size_add, chunkSize_add, Nat.add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have : cl.size + 1 + i = cl.size + (i + 1) := by omega
    rw [this]

/-- Exact closed-form step sum for reflowing `items` into capacity `B > 0`. -/
theorem time_reflowM {B : ℕ} (hB : 0 < B) (items : List α) :
    (reflowM B items).time = ∑ i ∈ Finset.range items.length, (i / B + 1) := by
  rw [reflowM_eq]
  simpa using time_addAllM_of_packed (packed_empty hB) items

private theorem sum_div_add_one_mul {N : ℕ} (hN : 0 < N) :
    ∀ C : ℕ, 2 * (∑ i ∈ Finset.range (C * N), (i / N + 1)) = N * C * (C + 1)
  | 0 => by simp
  | C + 1 => by
    have hsplit : (C + 1) * N = C * N + N := by ring
    rw [hsplit, Finset.sum_range_add]
    have hblock : ∑ x ∈ Finset.range N, ((C * N + x) / N + 1) = N * (C + 1) := by
      have hterm : ∀ x ∈ Finset.range N, (C * N + x) / N + 1 = C + 1 := by
        intro x hx
        rw [Finset.mem_range] at hx
        rw [Nat.add_comm (C * N) x, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt hx,
          Nat.zero_add]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]
    rw [hblock, Nat.mul_add, sum_div_add_one_mul hN C]
    ring

/-- Exact quadratic reflow formula for `C * N` elements with chunk capacity `N > 0`:
`2 * (reflowM N items).time = N * C * (C + 1)` (`Θ(C^2 * N)`, Section 2.3.2 & Table 3.2). -/
theorem two_mul_time_reflowM_mul {N : ℕ} (hN : 0 < N) (C : ℕ) {items : List α}
    (hlen : items.length = C * N) :
    2 * (reflowM N items).time = N * C * (C + 1) := by
  rw [time_reflowM hN, hlen]
  exact sum_div_add_one_mul hN C

/-- Exact reflow formula in natural division form: `(reflowM N items).time = N * C * (C + 1) / 2`.
-/
theorem time_reflowM_mul {N : ℕ} (hN : 0 < N) (C : ℕ) {items : List α}
    (hlen : items.length = C * N) :
    (reflowM N items).time = N * C * (C + 1) / 2 := by
  have h := two_mul_time_reflowM_mul hN C hlen
  omega

/-- Increasing `chunkSize` (`newB > cl.chunkSize`) completes in exact `1 = O(1)` step
(Table 3.2, line 417; Appendix, line 466). -/
theorem time_setChunkSizeM_of_lt (cl : ChunkList α) {newB : ℕ} (h : cl.chunkSize < newB) :
    (cl.setChunkSizeM newB).time = 1 := by
  rw [setChunkSizeM_of_lt cl h]
  simp

/-- Exact step count of shrinking/rebalancing `setChunkSizeM` (`newB ≤ cl.chunkSize`). -/
theorem time_setChunkSizeM_of_le (cl : ChunkList α) {newB : ℕ} (hnew : 0 < newB)
    (hle : newB ≤ cl.chunkSize) :
    (cl.setChunkSizeM newB).time =
      cl.numChunks + cl.size + ∑ i ∈ Finset.range cl.size, (i / newB + 1) := by
  rw [setChunkSizeM_of_le cl hle]
  simp only [TimeM.time_bind, time_getListM, ret_getListM, time_reflowM hnew,
    ← size_eq_length_getList]

/-- Worst-case `O(C^2 * N)` asymptotic complexity of `setChunkSize` when rebalancing `C` chunks
of size `N` (validating Table 3.2, line 417; Appendix, line 466). -/
theorem time_setChunkSizeM_shrink_isBigO {N : ℕ} (hN : 0 < N) :
    (fun C : ℕ ↦ (((replicateFull N C (0 : ℕ)).setChunkSizeM N).time : ℝ)) =O[atTop]
      (fun C : ℕ ↦ (C : ℝ) ^ 2 * (N : ℝ)) := by
  rw [isBigO_iff]
  refine ⟨3, eventually_atTop.mpr ⟨1, fun C hC ↦ ?_⟩⟩
  have hstep := time_setChunkSizeM_of_le (replicateFull N C (0 : ℕ)) hN
    (by rw [chunkSize_replicateFull])
  simp only [numChunks_replicateFull, size_replicateFull] at hstep
  have hsum := sum_div_add_one_mul hN C
  have hle_nat : ((replicateFull N C (0 : ℕ)).setChunkSizeM N).time ≤ 3 * (C ^ 2 * N) := by
    have hC1 : C ≤ C ^ 2 := by
      rw [sq]
      exact Nat.le_mul_of_pos_right _ (by omega)
    have hCN : C * N ≤ C ^ 2 * N := Nat.mul_le_mul_right _ hC1
    have hC_le_CN : C ≤ C * N := Nat.le_mul_of_pos_right _ hN
    have hquad : N * C * (C + 1) ≤ 2 * (C ^ 2 * N) := by
      have : C + 1 ≤ 2 * C := by omega
      calc
        N * C * (C + 1) ≤ N * C * (2 * C) := Nat.mul_le_mul_left _ this
        _ = 2 * (C ^ 2 * N) := by ring
    omega
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  have hcast : (((replicateFull N C (0 : ℕ)).setChunkSizeM N).time : ℝ) ≤
      ((3 * (C ^ 2 * N) : ℕ) : ℝ) := Nat.cast_le.mpr hle_nat
  simpa [Nat.cast_mul, Nat.cast_pow] using hcast

/-! ### `Contains`, `RemoveAll`, `Remove` (Binary Search), and `Sort` Bounds -/

private theorem time_containsChunkM_le [DecidableEq α] (t : α) :
    ∀ c : List α, (containsChunkM t c).time ≤ c.length
  | [] => by simp
  | x :: xs => by
    rw [containsChunkM_cons]
    simp only [TimeM.time_bind, TimeM.time_tick, List.length_cons]
    split_ifs
    · simp
    · have ih := time_containsChunkM_le t xs
      omega

private theorem time_containsChunksM_le [DecidableEq α] (t : α) :
    ∀ cs : List (List α), (containsChunksM t cs).time ≤ cs.flatten.length
  | [] => by simp
  | c :: cs => by
    rw [containsChunksM_cons]
    simp only [TimeM.time_bind, List.flatten_cons, List.length_append]
    split_ifs
    · simp only [TimeM.time_pure, Nat.add_zero]
      exact (time_containsChunkM_le t c).trans (Nat.le_add_right _ _)
    · exact Nat.add_le_add (time_containsChunkM_le t c) (time_containsChunksM_le t cs)

/-- `containsM` inspects at most `cl.size` elements. -/
theorem time_containsM_le_size [DecidableEq α] (cl : ChunkList α) (t : α) :
    (cl.containsM t).time ≤ cl.size := by
  rw [containsM_eq, size_eq_length_getList, getList_eq_flatten]
  exact time_containsChunksM_le t cl.chunks

/-- Worst-case `O(C * N)` bound for `contains` on any well-formed Chunk List (validating
Table 3.2, line 415; Appendix, line 464). -/
theorem time_containsM_le_worstCase [DecidableEq α] {cl : ChunkList α} (hw : cl.WellFormed)
    (t : α) : (cl.containsM t).time ≤ cl.numChunks * cl.chunkSize :=
  (time_containsM_le_size cl t).trans (size_le_numChunks_mul_chunkSize hw)

/-- Asymptotic `O(C * N)` worst-case complexity of `contains` (Table 3.2, line 415). -/
theorem time_containsM_isBigO_CN {N : ℕ} (hN : 0 < N) :
    (fun C : ℕ ↦ (((replicateFull N C (0 : ℕ)).containsM 1).time : ℝ)) =O[atTop]
      (fun C : ℕ ↦ (C : ℝ) * (N : ℝ)) := by
  rw [isBigO_iff]
  refine ⟨1, Eventually.of_forall fun C ↦ ?_⟩
  have hle := time_containsM_le_worstCase (uniformFull_replicateFull hN C (0 : ℕ)).wellFormed 1
  simp only [numChunks_replicateFull, chunkSize_replicateFull] at hle
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs,
    abs_of_nonneg (by positivity), one_mul]
  exact_mod_cast hle

private theorem time_removeAllChunkM [DecidableEq α] (t : α) :
    ∀ c : List α, (removeAllChunkM t c).time = c.length
  | [] => by simp
  | x :: xs => by
    rw [removeAllChunkM_cons]
    simp only [TimeM.time_bind, TimeM.time_tick, List.length_cons]
    split_ifs <;> simp [time_removeAllChunkM t xs] <;> omega

private theorem time_removeAllChunksM [DecidableEq α] (t : α) :
    ∀ cs : List (List α), (removeAllChunksM t cs).time = cs.flatten.length
  | [] => by simp
  | c :: cs => by
    rw [removeAllChunksM_cons]
    simp [time_removeAllChunkM, time_removeAllChunksM]

/-- `removeAllM` inspects every element across all chunks: exact work equals `cl.size`. -/
@[simp]
theorem time_removeAllM_eq_size [DecidableEq α] (cl : ChunkList α) (t : α) :
    (cl.removeAllM t).time = cl.size := by
  rw [time_removeAllM, size_eq_length_getList, getList_eq_flatten]
  exact time_removeAllChunksM t cl.chunks

/-- On a `UniformFull` Chunk List of `C` chunks of size `N`, `removeAllM` performs exact
`C * N` element comparisons (corrected work bound vs Table 3.1, line 401). -/
theorem time_removeAllM_of_uniformFull [DecidableEq α] {cl : ChunkList α} (hu : cl.UniformFull)
    (t : α) : (cl.removeAllM t).time = cl.numChunks * cl.chunkSize := by
  rw [time_removeAllM_eq_size, size_eq_numChunks_mul_chunkSize hu]

/-- Per-chunk binary search query bound via `Cslib.Query.countQueries_lowerBoundQ_le`:
searching a chunk of length `n` uses at most `Nat.log 2 n + 1` queries. -/
theorem chunkBinarySearchQ_countQueries_le (oracle : {ι : Type} → ProbeQuery ι → ι) (n : ℕ) :
    (chunkBinarySearchQ n).countQueries oracle ≤ Nat.log 2 n + 1 := by
  rw [chunkBinarySearchQ_eq]
  simpa using countQueries_lowerBoundQ_le oracle 0 n

/-- Total binary-search query work across all `C` chunks of a well-formed Chunk List is at most
`C * (Nat.log 2 N + 1)` (corrected work bound vs Table 3.1, line 400). -/
theorem remove_total_binarySearch_work_le {cl : ChunkList α} (hw : cl.WellFormed)
    (oracles : List ({ι : Type} → ProbeQuery ι → ι))
    (hlen : oracles.length = cl.chunks.length) :
    (List.zipWith (fun c o ↦ (chunkBinarySearchQ c.length).countQueries o)
      cl.chunks oracles).sum ≤ cl.numChunks * (Nat.log 2 cl.chunkSize + 1) := by
  rw [wellFormed_iff] at hw
  rw [numChunks_eq_length]
  have aux : ∀ (cs : List (List α)) (os : List ({ι : Type} → ProbeQuery ι → ι)),
      os.length = cs.length →
      (∀ c ∈ cs, c.length ≤ cl.chunkSize) →
      (List.zipWith (fun c o ↦ (chunkBinarySearchQ c.length).countQueries o) cs os).sum ≤
        cs.length * (Nat.log 2 cl.chunkSize + 1) := by
    intro cs
    induction cs with
    | nil =>
      intro os _ _
      simp
    | cons c cs ih =>
      intro os hos hle
      cases os with
      | nil => simp at hos
      | cons o os =>
        simp only [List.zipWith_cons_cons, List.sum_cons, List.length_cons]
        have h1 : (chunkBinarySearchQ c.length).countQueries o ≤ Nat.log 2 cl.chunkSize + 1 :=
          (chunkBinarySearchQ_countQueries_le o c.length).trans
            (Nat.add_le_add_right (Nat.log_mono_right (hle c (List.mem_cons_self ..))) 1)
        have h2 := ih os (by simpa using hos) (fun d hd ↦ hle d (List.mem_cons_of_mem c hd))
        rw [Nat.add_mul, Nat.one_mul]
        omega
  exact aux cl.chunks oracles hlen hw.2

/-- True upper bound on `sortM`: flattening (`C + M`), comparison sorting via
`Cslib.Algorithms.Lean.TimeM.mergeSort` (`≤ M * ⌈log₂ M⌉`), plus reflow (`∑ (i / B + 1)`),
correcting Table 3.2 (line 418). -/
theorem time_sortM_le {β : Type} [LinearOrder β] {cl : ChunkList β} (hw : cl.WellFormed) :
    cl.sortM.time ≤
      cl.numChunks + cl.size + cl.size * Nat.clog 2 cl.size +
        ∑ i ∈ Finset.range cl.size, (i / cl.chunkSize + 1) := by
  rw [wellFormed_iff] at hw
  rw [sortM_eq]
  simp only [TimeM.time_bind, time_getListM, ret_getListM, time_reflowM hw.1,
    TimeM.mergeSort_same_length, ← size_eq_length_getList]
  have hms := TimeM.mergeSort_time cl.getList
  rw [← size_eq_length_getList] at hms
  omega

/-- Lower bound on `sortM` from the reflow loop alone: on any `UniformFull` Chunk List of `C`
chunks of size `N`, `sortM` executes at least `N * C * (C + 1) / 2` reflow steps (`Θ(C^2 * N)`).
-/
theorem time_sortM_ge_reflow {β : Type} [LinearOrder β] {cl : ChunkList β} (hu : cl.UniformFull) :
    cl.chunkSize * cl.numChunks * (cl.numChunks + 1) / 2 ≤ cl.sortM.time := by
  have hB : 0 < cl.chunkSize := ((wellFormed_iff cl).mp hu.wellFormed).1
  rw [sortM_eq]
  simp only [TimeM.time_bind, ret_getListM]
  have hlen : (TimeM.mergeSort cl.getList).ret.length = cl.numChunks * cl.chunkSize := by
    rw [TimeM.mergeSort_same_length, ← size_eq_length_getList,
      size_eq_numChunks_mul_chunkSize hu]
  have href := time_reflowM_mul hB cl.numChunks hlen
  omega

end ChunkList

/-! ### Square-Root Chunking Tradeoff (Section 2.1, line 110) -/

/-- AM-GM tradeoff between chunk count `C = ⌈M / B⌉` and chunk capacity `B > 0`:
`C + B ≥ 2 √M` for every total element count `M` and positive chunk size `B`. -/
theorem sqrt_chunking_am_gm (M B : ℕ) (hB : 0 < B) :
    2 * Real.sqrt (M : ℝ) ≤ (((M + B - 1) / B : ℕ) : ℝ) + (B : ℝ) := by
  have hC : (M : ℝ) ≤ (((M + B - 1) / B : ℕ) : ℝ) * (B : ℝ) := by
    have hnat : M ≤ B * ((M + B - 1) / B) := by
      have h := work_le_mul_parallelMakespan (P := B) (work := M) hB
      simpa [parallelMakespan_eq] using h
    have hcast : (M : ℝ) ≤ ((B * ((M + B - 1) / B) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    simpa [Nat.cast_mul, mul_comm] using hcast
  set x : ℝ := (((M + B - 1) / B : ℕ) : ℝ)
  set y : ℝ := (B : ℝ)
  have hx : 0 ≤ x := Nat.cast_nonneg _
  have hy : 0 ≤ y := Nat.cast_nonneg _
  have hsq : (2 * Real.sqrt (M : ℝ)) ^ 2 ≤ (x + y) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg M)]
    nlinarith [sq_nonneg (x - y)]
  nlinarith [Real.sqrt_nonneg (M : ℝ)]

/-- Choosing `B = max 1 (Nat.sqrt M)` achieves the optimal `Θ(√M)` tradeoff `C + B ≤ 2 √M + 2`
(Section 2.1, line 110). -/
theorem sqrt_chunking_near_optimal (M : ℕ) :
    let B := max 1 (Nat.sqrt M)
    (((M + B - 1) / B : ℕ) : ℝ) + (B : ℝ) ≤ 2 * Real.sqrt (M : ℝ) + 2 := by
  intro B
  by_cases hM : M = 0
  · subst hM
    simp [B]
  · have hpos : 0 < Nat.sqrt M := Nat.sqrt_pos.mpr (Nat.pos_of_ne_zero hM)
    have hB_eq : B = Nat.sqrt M := max_eq_right hpos
    rw [hB_eq]
    set s := Nat.sqrt M
    have hs_le_M : s ^ 2 ≤ M := Nat.sqrt_le' M
    have hM_le : M ≤ s * s + s + s := Nat.sqrt_le_add M
    have hdiv_le : (M + s - 1) / s ≤ s + 2 := by
      have hlt : M + s - 1 < s * (s + 3) := by
        rw [Nat.mul_add]
        omega
      exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul hlt)
    have hs_real : (s : ℝ) ≤ Real.sqrt (M : ℝ) := by
      rw [Real.le_sqrt (Nat.cast_nonneg s) (Nat.cast_nonneg M)]
      exact_mod_cast hs_le_M
    have hdiv_real : (((M + s - 1) / s : ℕ) : ℝ) ≤ (s : ℝ) + 2 := by
      exact_mod_cast hdiv_le
    linarith

end Papers.arxiv_2101_00172

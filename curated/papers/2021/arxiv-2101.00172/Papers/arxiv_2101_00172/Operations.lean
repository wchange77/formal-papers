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

public import Papers.arxiv_2101_00172.Defs
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Range

/-!
# Chunk List: Functional Correctness, Invariants, and Concurrency

Proves functional correctness, structural invariants, binary-search soundness/completeness on
sorted chunks, chunk-parallel schedule independence, and repaired logical indexing for the
Chunk List data structure (`arXiv:2101.00172`, Sections 1.1 and 2.1–2.4.4).

## Main results

* `ChunkList.getList_ofList`, `ChunkList.wellFormed_ofList`: `ofList` built on
  `CslibFrontier`'s `List.toChunks` preserves elements and capacity bounds.
* `ChunkList.getDirect_eq_getList_of_packed`, `ChunkList.getRec_eq_getList_of_packed`:
  direct and recursive indexing match `getList[index]?` on packed chunk lists (Section 2.3).
* `ChunkList.getLogical_eq_getList`, `ChunkList.getList_setLogical`,
  `ChunkList.getList_removeAtLogical`: repaired logical indexing matches `getList` for all
  chunk lists, including after hole-creating removals (Section 2.3.1 repair).
* `ChunkList.wellFormed_add`, `ChunkList.getList_add_perm`, `ChunkList.packed_add`,
  `ChunkList.getList_reflow`, `ChunkList.packed_reflow`: `add` and `reflow` preserve
  well-formedness, multiset contents, and packedness (Section 2.4.1).
* `ChunkList.getList_setChunkSize`, `ChunkList.wellFormed_setChunkSize`: resizing preserves
  element order and capacity bounds, and shrinking restores `Packed` (Section 2.3.2).
* `ChunkList.chunkBinarySearch_isSome_iff_mem`: binary search via
  `Cslib.Algorithms.Lean.lowerBound` is exact on sorted chunks (Section 2.4.2).
* `ChunkList.getList_removeAll`, `ChunkList.runChunkSchedule_perm_range`: `removeAll` filters
  the flattened list and is invariant under arbitrary parallel thread schedules (Sections 2.2,
  2.4.2).
* `ChunkList.contains_eq_true_iff_mem_getList`: `contains` decides membership unconditionally
  (Section 2.4.3).
* `ChunkList.sort_getList_perm`, `ChunkList.sort_globallySorted`, `ChunkList.sort_chunkSorted`,
  `ChunkList.sort_packed`: `sort` via `Cslib.Algorithms.Lean.TimeM.mergeSort` sorts globally,
  sorts every chunk, and restores `Packed` (Section 2.4.4).
-/

public section

namespace Papers.arxiv_2101_00172

open Cslib.Algorithms.Lean (TimeM lowerBound lowerBound_spec)
open Cslib.Query (ProbeQuery eval_lowerBoundQ)

namespace ChunkList

variable {α : Type*}

/-! ### Basic Construction and Size Invariants (Sections 1.1 and 2.1) -/

/-- `empty B` is well-formed whenever `0 < B`. -/
theorem wellFormed_empty {B : ℕ} (hB : 0 < B) : (empty B : ChunkList α).WellFormed := by
  rw [wellFormed_iff]
  simp [hB]

/-- `empty B` is packed whenever `0 < B`. -/
theorem packed_empty {B : ℕ} (hB : 0 < B) : (empty B : ChunkList α).Packed := by
  rw [packed_iff]
  exact ⟨wellFormed_empty hB, fun _ hi ↦ by simp at hi, fun _ hc ↦ by simp at hc⟩

/-- `emptyWithSingleChunk B` is well-formed whenever `0 < B`. -/
theorem wellFormed_emptyWithSingleChunk {B : ℕ} (hB : 0 < B) :
    (emptyWithSingleChunk B : ChunkList α).WellFormed := by
  rw [wellFormed_iff]
  simp [hB]

/-- `ofList B xs` flattens back to `xs`, via `CslibFrontier`'s `List.flatten_toChunks`. -/
@[simp]
theorem getList_ofList (B : ℕ) (xs : List α) : (ofList B xs).getList = xs := by
  rw [getList_eq_flatten, chunks_ofList]
  exact List.flatten_toChunks B xs

/-- Size of `ofList B xs` equals `xs.length`. -/
@[simp]
theorem size_ofList (B : ℕ) (xs : List α) : (ofList B xs).size = xs.length := by
  rw [size_eq_length_getList, getList_ofList]

/-- `ofList B xs` is well-formed whenever `0 < B`, via `List.length_pos_and_le_of_mem_toChunks`. -/
theorem wellFormed_ofList {B : ℕ} (hB : 0 < B) (xs : List α) : (ofList B xs).WellFormed := by
  rw [wellFormed_iff, chunkSize_ofList, chunks_ofList]
  exact ⟨hB, fun c hc ↦ (List.length_pos_and_le_of_mem_toChunks hB hc).2⟩

private theorem sum_map_length_le {cs : List (List α)} {B : ℕ}
    (h : ∀ c ∈ cs, c.length ≤ B) :
    (cs.map List.length).sum ≤ cs.length * B := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hc : c.length ≤ B := h c (List.mem_cons_self ..)
    have hcs : (cs.map List.length).sum ≤ cs.length * B :=
      ih fun d hd ↦ h d (List.mem_cons_of_mem c hd)
    rw [Nat.add_mul, Nat.one_mul]
    omega

private theorem sum_map_length_eq {cs : List (List α)} {B : ℕ}
    (h : ∀ c ∈ cs, c.length = B) :
    (cs.map List.length).sum = cs.length * B := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hc : c.length = B := h c (List.mem_cons_self ..)
    have hcs : (cs.map List.length).sum = cs.length * B :=
      ih fun d hd ↦ h d (List.mem_cons_of_mem c hd)
    rw [hc, hcs, Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- Any well-formed Chunk List stores at most `C * N` elements (`size ≤ numChunks * chunkSize`). -/
theorem size_le_numChunks_mul_chunkSize {cl : ChunkList α} (hw : cl.WellFormed) :
    cl.size ≤ cl.numChunks * cl.chunkSize := by
  rw [wellFormed_iff] at hw
  rw [size_eq_length_getList, getList_eq_flatten, List.length_flatten, numChunks_eq_length]
  exact sum_map_length_le hw.2

/-- A `UniformFull` Chunk List stores exactly `C * N` elements. -/
theorem size_eq_numChunks_mul_chunkSize {cl : ChunkList α} (hu : cl.UniformFull) :
    cl.size = cl.numChunks * cl.chunkSize := by
  rw [uniformFull_iff] at hu
  rw [size_eq_length_getList, getList_eq_flatten, List.length_flatten, numChunks_eq_length]
  exact sum_map_length_eq hu.2

/-- Exact chunk count of any `Packed` Chunk List: `C = ⌈size / chunkSize⌉`. -/
theorem numChunks_eq_ceil_of_packed {cl : ChunkList α} (hp : cl.Packed) :
    cl.numChunks = (cl.size + cl.chunkSize - 1) / cl.chunkSize := by
  rw [packed_iff, wellFormed_iff] at hp
  rcases hp with ⟨⟨hB, hle⟩, hfull, hpos⟩
  rw [numChunks_eq_length, size_eq_length_getList, getList_eq_flatten, List.length_flatten]
  cases hcs : cl.chunks using List.reverseRecOn with
  | nil =>
    simp only [List.length_nil, List.map_nil, List.sum_nil, Nat.zero_add]
    exact (Nat.div_eq_of_lt (by omega)).symm
  | append_singleton init last =>
    have hinit : ∀ c ∈ init, c.length = cl.chunkSize := by
      intro c hc
      rw [List.mem_iff_getElem] at hc
      rcases hc with ⟨i, hi, rfl⟩
      have hi' : i + 1 < cl.chunks.length := by rw [hcs]; simp; omega
      have hlen := hfull i hi'
      have hget : cl.chunks[i]'(by omega) = init[i]'hi := by
        simp [hcs, List.getElem_append_left hi]
      rwa [hget] at hlen
    have hlast_pos : 0 < last.length := by
      apply hpos last
      rw [hcs]
      exact List.mem_append_right _ (List.mem_singleton_self _)
    have hlast_le : last.length ≤ cl.chunkSize := by
      apply hle last
      rw [hcs]
      exact List.mem_append_right _ (List.mem_singleton_self _)
    have hsum : ((init ++ [last]).map List.length).sum =
        init.length * cl.chunkSize + last.length := by
      rw [List.map_append, List.sum_append, sum_map_length_eq hinit]
      simp
    rw [hsum, List.length_append, List.length_singleton]
    have hdiv : (init.length * cl.chunkSize + last.length + cl.chunkSize - 1) / cl.chunkSize =
        init.length + (last.length + cl.chunkSize - 1) / cl.chunkSize := by
      have heq : init.length * cl.chunkSize + last.length + cl.chunkSize - 1 =
          (last.length + cl.chunkSize - 1) + init.length * cl.chunkSize := by omega
      rw [heq, Nat.add_mul_div_right _ _ hB, Nat.add_comm]
    have hlast_div : (last.length + cl.chunkSize - 1) / cl.chunkSize = 1 := by
      have hlo : cl.chunkSize ≤ last.length + cl.chunkSize - 1 := by omega
      have hhi : last.length + cl.chunkSize - 1 < 2 * cl.chunkSize := by omega
      exact Nat.le_antisymm (Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega)))
        (Nat.le_div_iff_mul_le hB |>.mpr (by omega))
    omega

/-! ### Direct and Recursive Indexing on Packed Chunk Lists (Section 2.3 and Figure 2) -/

private theorem flatten_getElem?_eq_div_mod {B : ℕ} (hB : 0 < B) :
    ∀ (cs : List (List α)),
      (∀ c ∈ cs, c.length ≤ B) →
      (∀ i (hi : i + 1 < cs.length), cs[i].length = B) →
      ∀ index : ℕ,
        cs.flatten[index]? = (cs[index / B]?).bind (fun c ↦ c[index % B]?)
  | [], _, _, _ => by simp
  | [c], hle, _, index => by
    have hc : c.length ≤ B := hle c (List.mem_singleton_self _)
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
    by_cases hlt : index < B
    · rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
      simp
    · have hge : B ≤ index := Nat.le_of_not_lt hlt
      have hq : 1 ≤ index / B := Nat.le_div_iff_mul_le hB |>.mpr (by omega)
      have hnone1 : c[index]? = none := List.getElem?_eq_none (by omega)
      have hnone2 : ([c] : List (List α))[index / B]? = none :=
        List.getElem?_eq_none (by simp; omega)
      rw [hnone1, hnone2]
      rfl
  | c :: d :: ds, hle, hfull, index => by
    have hc_eq : c.length = B := hfull 0 (by simp)
    simp only [List.flatten_cons]
    by_cases hlt : index < B
    · rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
      simp only [List.getElem?_cons_zero, Option.bind_some]
      rw [List.getElem?_append_left (by omega)]
    · have hge : B ≤ index := Nat.le_of_not_lt hlt
      rw [List.getElem?_append_right (by omega), hc_eq]
      have hdiv : index / B = (index - B) / B + 1 := by
        have hsub : index = (index - B) + B := by omega
        conv_lhs => rw [hsub]
        exact Nat.add_div_right (index - B) hB
      have hmod : index % B = (index - B) % B := by
        have hsub : index = (index - B) + B := by omega
        conv_lhs => rw [hsub]
        exact Nat.add_mod_right (index - B) B
      rw [hdiv, hmod, List.getElem?_cons_succ]
      exact flatten_getElem?_eq_div_mod hB (d :: ds)
        (fun e he ↦ hle e (List.mem_cons_of_mem c he))
        (fun i hi ↦ by
          have := hfull (i + 1) (by simp at hi ⊢; omega)
          simpa using this)
        (index - B)

/-- Exactness of direct indexing (`convertIndexToChunk` / `convertIndexToChunkPos`) on any
`Packed` Chunk List (Section 2.3, lines 149–163). -/
theorem getDirect_eq_getList_of_packed {cl : ChunkList α} (hp : cl.Packed) (index : ℕ) :
    cl.getDirect index = cl.getList[index]? := by
  rw [packed_iff, wellFormed_iff] at hp
  rw [getDirect_eq, getList_eq_flatten]
  exact (flatten_getElem?_eq_div_mod hp.1.1 cl.chunks hp.1.2 hp.2.1 index).symm

/-- On any `Packed` Chunk List, recursive `get(index)` matches `getList[index]?` for every index
with zero fallback retries (Sections 2.3 and 2.3.1). -/
theorem getRec_eq_getList_of_packed {cl : ChunkList α} (hp : cl.Packed) (index : ℕ) :
    cl.getRec index = cl.getList[index]? := by
  rw [getRec_eq_ret]
  by_cases hlt : index < cl.size
  · have hlen : index < cl.getList.length := by rwa [← size_eq_length_getList]
    have hd : cl.getDirect index = some (cl.getList[index]'hlen) := by
      rw [getDirect_eq_getList_of_packed hp, List.getElem?_eq_getElem hlen]
    rw [getRecM_of_some cl hlt hd]
    simp [List.getElem?_eq_getElem hlen]
  · have hge : cl.size ≤ index := Nat.le_of_not_lt hlt
    rw [getRecM_of_le cl hge]
    have hlen : cl.getList.length ≤ index := by rwa [← size_eq_length_getList]
    simp [List.getElem?_eq_none hlen]

/-- Concrete verification of Figure 2 (Section 2.3, lines 165–185): with `chunkSize = 5` and
elements `0..10` stored in chunks `[0, 1, 2, 3, 4]`, `[5, 6, 7, 8, 9]`, `[10]`, index `8` maps to
chunk `1`, position `3`, and element `8`. -/
theorem figure2_index_example :
    let cl : ChunkList ℕ := ⟨[[0, 1, 2, 3, 4], [5, 6, 7, 8, 9], [10]], 5⟩
    cl.convertIndexToChunk 8 = 1 ∧
      cl.convertIndexToChunkPos 8 = 3 ∧
      cl.getDirect 8 = some 8 ∧
      cl.getRec 8 = some 8 := by
  let cl : ChunkList ℕ := ⟨[[0, 1, 2, 3, 4], [5, 6, 7, 8, 9], [10]], 5⟩
  have hd : cl.getDirect 8 = some 8 := by
    rw [getDirect_eq]
    decide
  refine ⟨?_, ?_, hd, ?_⟩
  · rw [convertIndexToChunk_eq]
    rfl
  · rw [convertIndexToChunkPos_eq]
    rfl
  · rw [getRec_eq_ret]
    have hlt : 8 < cl.size := by
      rw [size_eq_length_getList, getList_eq_flatten]
      decide
    rw [getRecM_of_some cl hlt hd]
    simp

/-! ### Repaired Logical Indexing (Section 2.3.1 Repair) -/

private theorem ret_getLogicalChunksM :
    ∀ (cs : List (List α)) (index : ℕ),
      (getLogicalChunksM cs index).ret = cs.flatten[index]?
  | [], _ => by simp
  | c :: cs, index => by
    rw [getLogicalChunksM_cons]
    simp only [TimeM.ret_bind, List.flatten_cons]
    split_ifs with hlt
    · simp [List.getElem?_append_left hlt]
    · rw [ret_getLogicalChunksM cs (index - c.length),
        List.getElem?_append_right (Nat.le_of_not_lt hlt)]

/-- Repaired logical indexing `getLogical` matches `cl.getList[index]?` for EVERY Chunk List,
even when arbitrary holes exist after removals. -/
theorem getLogical_eq_getList (cl : ChunkList α) (index : ℕ) :
    cl.getLogical index = cl.getList[index]? := by
  rw [getLogical_eq_ret, getLogicalM_eq, getList_eq_flatten]
  exact ret_getLogicalChunksM cl.chunks index

private theorem flatten_ret_setLogicalChunksM (x : α) :
    ∀ (cs : List (List α)) (index : ℕ),
      (setLogicalChunksM x cs index).ret.flatten = cs.flatten.set index x
  | [], _ => by simp
  | c :: cs, index => by
    rw [setLogicalChunksM_cons]
    simp only [TimeM.ret_bind, List.flatten_cons]
    split_ifs with hlt
    · simp [hlt]
    · simp only [TimeM.ret_bind, TimeM.ret_pure, List.flatten_cons]
      rw [flatten_ret_setLogicalChunksM x cs (index - c.length), List.set_append,
        ite_eq_right hlt]

/-- Repaired logical `setLogical` updates the exact logical position `index` in `cl.getList`. -/
theorem getList_setLogical (cl : ChunkList α) (index : ℕ) (x : α) :
    (cl.setLogical index x).getList = cl.getList.set index x := by
  rw [getList_eq_flatten, chunks_setLogical, getList_eq_flatten]
  exact flatten_ret_setLogicalChunksM x cl.chunks index

private theorem length_mem_setLogicalChunksM (x : α) {B : ℕ} :
    ∀ (cs : List (List α)) (index : ℕ),
      (∀ c ∈ cs, c.length ≤ B) →
      ∀ c ∈ (setLogicalChunksM x cs index).ret, c.length ≤ B
  | [], _, _, _, hc => by simp at hc
  | c :: cs, index, hle, d, hd => by
    rw [setLogicalChunksM_cons] at hd
    simp only [TimeM.ret_bind] at hd
    split_ifs at hd with hlt
    · simp only [TimeM.ret_pure, List.mem_cons] at hd
      rcases hd with rfl | hd
      · simpa using hle c (List.mem_cons_self ..)
      · exact hle d (List.mem_cons_of_mem c hd)
    · simp only [TimeM.ret_bind, TimeM.ret_pure, List.mem_cons] at hd
      rcases hd with rfl | hd
      · exact hle d (List.mem_cons_self ..)
      · exact length_mem_setLogicalChunksM x cs (index - c.length)
          (fun e he ↦ hle e (List.mem_cons_of_mem c he)) d hd

/-- `setLogical` preserves `WellFormed`. -/
theorem wellFormed_setLogical {cl : ChunkList α} (hw : cl.WellFormed) (index : ℕ) (x : α) :
    (cl.setLogical index x).WellFormed := by
  rw [wellFormed_iff] at hw ⊢
  rw [chunkSize_setLogical, chunks_setLogical]
  exact ⟨hw.1, length_mem_setLogicalChunksM x cl.chunks index hw.2⟩

private theorem flatten_ret_removeAtLogicalChunksM :
    ∀ (cs : List (List α)) (index : ℕ),
      (removeAtLogicalChunksM cs index).ret.flatten = cs.flatten.eraseIdx index
  | [], _ => by simp
  | c :: cs, index => by
    rw [removeAtLogicalChunksM_cons]
    simp only [TimeM.ret_bind, List.flatten_cons]
    split_ifs with hlt
    · simp [List.eraseIdx_append_of_lt_length hlt]
    · simp only [TimeM.ret_bind, TimeM.ret_pure, List.flatten_cons]
      rw [flatten_ret_removeAtLogicalChunksM cs (index - c.length),
        List.eraseIdx_append_of_length_le (Nat.le_of_not_lt hlt)]

/-- Repaired logical `removeAtLogical` removes the exact logical position `index` from `getList`. -/
theorem getList_removeAtLogical (cl : ChunkList α) (index : ℕ) :
    (cl.removeAtLogical index).getList = cl.getList.eraseIdx index := by
  rw [getList_eq_flatten, chunks_removeAtLogical, getList_eq_flatten]
  exact flatten_ret_removeAtLogicalChunksM cl.chunks index

private theorem length_mem_removeAtLogicalChunksM {B : ℕ} :
    ∀ (cs : List (List α)) (index : ℕ),
      (∀ c ∈ cs, c.length ≤ B) →
      ∀ c ∈ (removeAtLogicalChunksM cs index).ret, c.length ≤ B
  | [], _, _, _, hc => by simp at hc
  | c :: cs, index, hle, d, hd => by
    rw [removeAtLogicalChunksM_cons] at hd
    simp only [TimeM.ret_bind] at hd
    split_ifs at hd with hlt
    · simp only [TimeM.ret_pure, List.mem_cons] at hd
      rcases hd with rfl | hd
      · have := hle c (List.mem_cons_self ..)
        rw [List.length_eraseIdx_of_lt hlt]
        omega
      · exact hle d (List.mem_cons_of_mem c hd)
    · simp only [TimeM.ret_bind, TimeM.ret_pure, List.mem_cons] at hd
      rcases hd with rfl | hd
      · exact hle d (List.mem_cons_self ..)
      · exact length_mem_removeAtLogicalChunksM cs (index - c.length)
          (fun e he ↦ hle e (List.mem_cons_of_mem c he)) d hd

/-- `removeAtLogical` preserves `WellFormed`. -/
theorem wellFormed_removeAtLogical {cl : ChunkList α} (hw : cl.WellFormed) (index : ℕ) :
    (cl.removeAtLogical index).WellFormed := by
  rw [wellFormed_iff] at hw ⊢
  rw [chunkSize_removeAtLogical, chunks_removeAtLogical]
  exact ⟨hw.1, length_mem_removeAtLogicalChunksM cl.chunks index hw.2⟩

/-! ### Traversal Correctness (`sizeM` and `getListM`, Sections 2.3.2 and 3.2) -/

private theorem ret_sizeChunksM :
    ∀ cs : List (List α), (sizeChunksM cs).ret = (cs.map List.length).sum
  | [] => by simp
  | c :: cs => by
    rw [sizeChunksM_cons]
    simp [ret_sizeChunksM cs]

/-- `sizeM` computes `cl.size`. -/
@[simp]
theorem ret_sizeM (cl : ChunkList α) : cl.sizeM.ret = cl.size := by
  rw [sizeM_eq, size_eq_length_getList, getList_eq_flatten, List.length_flatten]
  exact ret_sizeChunksM cl.chunks

private theorem ret_getListChunksM :
    ∀ cs : List (List α), (getListChunksM cs).ret = cs.flatten
  | [] => by simp
  | c :: cs => by
    rw [getListChunksM_cons]
    simp [ret_getListChunksM cs]

/-- `getListM` computes `cl.getList`. -/
@[simp]
theorem ret_getListM (cl : ChunkList α) : cl.getListM.ret = cl.getList := by
  rw [getListM_eq, getList_eq_flatten]
  exact ret_getListChunksM cl.chunks

/-! ### Element Insertion and Reflow (Sections 2.4.1 and 2.3.2) -/

private theorem length_mem_addChunksM {cap : ℕ} (hcap : 0 < cap) (t : α) :
    ∀ (cs : List (List α)),
      (∀ c ∈ cs, c.length ≤ cap) →
      ∀ c ∈ (addChunksM cap t cs).ret, c.length ≤ cap
  | [], _, d, hd => by
    rw [addChunksM_nil] at hd
    simp only [TimeM.ret_bind, TimeM.ret_pure, List.mem_singleton] at hd
    subst hd
    simp only [List.length_singleton]
    omega
  | c :: cs, hle, d, hd => by
    rw [addChunksM_cons] at hd
    simp only [TimeM.ret_bind] at hd
    split_ifs at hd with hne
    · simp only [TimeM.ret_pure, List.mem_cons] at hd
      rcases hd with rfl | hd
      · have hc : c.length ≤ cap := hle c (List.mem_cons_self ..)
        simp only [List.length_append, List.length_singleton]
        omega
      · exact hle d (List.mem_cons_of_mem c hd)
    · simp only [TimeM.ret_bind, TimeM.ret_pure, List.mem_cons] at hd
      rcases hd with rfl | hd
      · exact hle d (List.mem_cons_self ..)
      · exact length_mem_addChunksM hcap t cs (fun e he ↦ hle e (List.mem_cons_of_mem c he)) d hd

/-- `add` preserves the capacity invariant `WellFormed` (Section 2.4.1). -/
theorem wellFormed_add {cl : ChunkList α} (hw : cl.WellFormed) (t : α) :
    (cl.add t).WellFormed := by
  rw [wellFormed_iff] at hw ⊢
  rw [chunkSize_add, chunks_add]
  exact ⟨hw.1, length_mem_addChunksM hw.1 t cl.chunks hw.2⟩

private theorem perm_flatten_addChunksM (cap : ℕ) (t : α) :
    ∀ cs : List (List α),
      (addChunksM cap t cs).ret.flatten.Perm (t :: cs.flatten)
  | [] => by
    rw [addChunksM_nil]
    simp
  | c :: cs => by
    rw [addChunksM_cons]
    simp only [TimeM.ret_bind, List.flatten_cons]
    split_ifs
    · simp only [TimeM.ret_pure, List.flatten_cons, List.append_assoc, List.singleton_append]
      exact List.perm_middle
    · simp only [TimeM.ret_bind, TimeM.ret_pure, List.flatten_cons]
      exact (List.Perm.append_left c (perm_flatten_addChunksM cap t cs)).trans List.perm_middle

/-- For any Chunk List (even with underfull chunks / holes), `(cl.add t).getList` is a permutation
of `t :: cl.getList` (Section 2.4.1). -/
theorem getList_add_perm (cl : ChunkList α) (t : α) :
    (cl.add t).getList.Perm (t :: cl.getList) := by
  rw [getList_eq_flatten, chunks_add, getList_eq_flatten]
  exact perm_flatten_addChunksM cl.chunkSize t cl.chunks

/-- Adding an element increases `size` by exactly 1. -/
@[simp]
theorem size_add (cl : ChunkList α) (t : α) : (cl.add t).size = cl.size + 1 := by
  rw [size_eq_length_getList, size_eq_length_getList]
  exact (getList_add_perm cl t).length_eq

private theorem addChunksM_packed_aux {B : ℕ} (hB : 0 < B) (t : α) :
    ∀ (cs : List (List α)),
      (∀ c ∈ cs, c.length ≤ B) →
      (∀ i (hi : i + 1 < cs.length), cs[i].length = B) →
      (∀ c ∈ cs, 0 < c.length) →
      (addChunksM B t cs).ret.flatten = cs.flatten ++ [t] ∧
        (∀ i (hi : i + 1 < (addChunksM B t cs).ret.length),
          ((addChunksM B t cs).ret)[i].length = B) ∧
        ∀ c ∈ (addChunksM B t cs).ret, 0 < c.length
  | [], _, _, _ => by
    simp only [addChunksM_nil]
    simp
  | [c], hle, _, hpos => by
    by_cases hne : c.length ≠ B
    · have hstep : (addChunksM B t [c]).ret = [c ++ [t]] := by
        rw [addChunksM_cons]
        simp [hne]
      simp only [hstep, List.flatten_cons, List.flatten_nil, List.append_nil]
      refine ⟨trivial, fun _ hi ↦ by simp at hi, fun d hd ↦ ?_⟩
      simp only [List.mem_singleton] at hd
      subst hd
      simp
    · have hc_eq : c.length = B := Classical.not_not.mp hne
      have hstep : (addChunksM B t [c]).ret = [c, [t]] := by
        rw [addChunksM_cons]
        simp [hc_eq, addChunksM_nil]
      simp only [hstep, List.flatten_cons, List.flatten_nil, List.append_nil]
      refine ⟨trivial, fun i hi ↦ ?_, fun d hd ↦ ?_⟩
      · have hi0 : i = 0 := by simp at hi; omega
        subst hi0
        simpa using hc_eq
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl
        · exact hpos d (List.mem_singleton_self _)
        · simp
  | c :: d :: ds, hle, hfull, hpos => by
    have hc_eq : c.length = B := hfull 0 (by simp)
    have hstep : (addChunksM B t (c :: d :: ds)).ret = c :: (addChunksM B t (d :: ds)).ret := by
      rw [addChunksM_cons]
      simp [hc_eq]
    have ih := addChunksM_packed_aux hB t (d :: ds)
      (fun e he ↦ hle e (List.mem_cons_of_mem c he))
      (fun i hi ↦ by
        have := hfull (i + 1) (by simp at hi ⊢; omega)
        simpa using this)
      (fun e he ↦ hpos e (List.mem_cons_of_mem c he))
    simp only [hstep]
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.flatten_cons, ih.1, List.append_assoc]
    · intro i hi
      cases i with
      | zero => simpa using hc_eq
      | succ j =>
        exact ih.2.1 j (by simp at hi ⊢; omega)
    · intro e he
      simp only [List.mem_cons] at he
      rcases he with rfl | he
      · exact hpos e (List.mem_cons_self ..)
      · exact ih.2.2 e he

/-- `add` preserves `Packed` (Section 2.4.1). -/
theorem packed_add {cl : ChunkList α} (hp : cl.Packed) (t : α) : (cl.add t).Packed := by
  have hw' : (cl.add t).WellFormed := wellFormed_add hp.wellFormed t
  rw [packed_iff, wellFormed_iff] at hp
  have haux := addChunksM_packed_aux hp.1.1 t cl.chunks hp.1.2 hp.2.1 hp.2.2
  simp only [packed_iff, chunks_add, chunkSize_add]
  exact ⟨hw', haux.2.1, haux.2.2⟩

/-- On any `Packed` Chunk List, `add t` appends `t` to the end of `getList`. -/
theorem getList_add_of_packed {cl : ChunkList α} (hp : cl.Packed) (t : α) :
    (cl.add t).getList = cl.getList ++ [t] := by
  rw [packed_iff, wellFormed_iff] at hp
  rw [getList_eq_flatten, chunks_add, getList_eq_flatten]
  exact (addChunksM_packed_aux hp.1.1 t cl.chunks hp.1.2 hp.2.1 hp.2.2).1

private theorem addAllM_packed_and_getList {cl : ChunkList α} (hp : cl.Packed) :
    ∀ items : List α,
      (addAllM cl items).ret.Packed ∧
        (addAllM cl items).ret.getList = cl.getList ++ items ∧
        (addAllM cl items).ret.chunkSize = cl.chunkSize
  | [] => by simp [hp]
  | x :: xs => by
    rw [addAllM_cons]
    simp only [TimeM.ret_bind]
    have hp1 : (cl.add x).Packed := packed_add hp x
    rw [← add_eq_ret cl x]
    have ih := addAllM_packed_and_getList hp1 xs
    refine ⟨ih.1, ?_, ?_⟩
    · rw [ih.2.1, getList_add_of_packed hp x, List.append_assoc, List.singleton_append]
    · rw [ih.2.2, chunkSize_add]

/-- Reflowing any list `items` into capacity `B > 0` yields a `Packed` Chunk List. -/
theorem packed_reflow {B : ℕ} (hB : 0 < B) (items : List α) : (reflow B items).Packed := by
  rw [reflow_eq_ret, reflowM_eq]
  exact (addAllM_packed_and_getList (packed_empty hB) items).1

/-- Reflowing `items` into capacity `B > 0` preserves exact element order (`getList = items`). -/
@[simp]
theorem getList_reflow {B : ℕ} (hB : 0 < B) (items : List α) :
    (reflow B items).getList = items := by
  rw [reflow_eq_ret, reflowM_eq]
  simpa using (addAllM_packed_and_getList (packed_empty hB) items).2.1

/-- Chunk size of `reflow B items` is `B`. -/
@[simp]
theorem chunkSize_reflow {B : ℕ} (hB : 0 < B) (items : List α) :
    (reflow B items).chunkSize = B := by
  rw [reflow_eq_ret, reflowM_eq]
  simpa using (addAllM_packed_and_getList (packed_empty hB) items).2.2

/-- Two `Packed` Chunk Lists with the same `chunkSize` and the same `getList` are identical. -/
theorem eq_of_packed_of_getList_eq {cl₁ cl₂ : ChunkList α} (hp₁ : cl₁.Packed) (hp₂ : cl₂.Packed)
    (hB : cl₁.chunkSize = cl₂.chunkSize) (hl : cl₁.getList = cl₂.getList) :
    cl₁ = cl₂ := by
  ext1
  · rw [packed_iff, wellFormed_iff] at hp₁ hp₂
    rw [getList_eq_flatten, getList_eq_flatten] at hl
    have aux : ∀ (B : ℕ) (cs₁ cs₂ : List (List α)),
        (∀ c ∈ cs₁, c.length ≤ B) →
        (∀ i (hi : i + 1 < cs₁.length), cs₁[i].length = B) →
        (∀ c ∈ cs₁, 0 < c.length) →
        (∀ c ∈ cs₂, c.length ≤ B) →
        (∀ i (hi : i + 1 < cs₂.length), cs₂[i].length = B) →
        (∀ c ∈ cs₂, 0 < c.length) →
        cs₁.flatten = cs₂.flatten →
        cs₁ = cs₂ := by
      intro B cs₁
      induction cs₁ with
      | nil =>
        intro cs₂ _ _ _ _ _ hpos₂ hfl
        cases cs₂ with
        | nil => rfl
        | cons c₂ rest₂ =>
          have hpos := hpos₂ c₂ (List.mem_cons_self ..)
          have hlen := congrArg List.length hfl
          simp only [List.flatten_nil, List.flatten_cons, List.length_nil, List.length_append]
            at hlen
          omega
      | cons c₁ rest₁ ih =>
        intro cs₂ hle₁ hfull₁ hpos₁ hle₂ hfull₂ hpos₂ hfl
        cases cs₂ with
        | nil =>
          have hpos := hpos₁ c₁ (List.mem_cons_self ..)
          have hlen := congrArg List.length hfl
          simp only [List.flatten_nil, List.flatten_cons, List.length_nil, List.length_append]
            at hlen
          omega
        | cons c₂ rest₂ =>
          cases rest₁ with
          | nil =>
            cases rest₂ with
            | nil => simpa using hfl
            | cons d₂ ds₂ =>
              have hc₁ : c₁.length ≤ B := hle₁ c₁ (List.mem_singleton_self _)
              have hc₂ : c₂.length = B := hfull₂ 0 (by simp)
              have hd₂ : 0 < d₂.length :=
                hpos₂ d₂ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
              have hlen := congrArg List.length hfl
              simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append]
                at hlen
              omega
          | cons d₁ ds₁ =>
            cases rest₂ with
            | nil =>
              have hc₂ : c₂.length ≤ B := hle₂ c₂ (List.mem_singleton_self _)
              have hc₁ : c₁.length = B := hfull₁ 0 (by simp)
              have hd₁ : 0 < d₁.length :=
                hpos₁ d₁ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
              have hlen := congrArg List.length hfl
              simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append]
                at hlen
              omega
            | cons d₂ ds₂ =>
              have hc₁ : c₁.length = B := hfull₁ 0 (by simp)
              have hc₂ : c₂.length = B := hfull₂ 0 (by simp)
              simp only [List.flatten_cons] at hfl
              have hpair := List.append_inj hfl (by omega)
              rw [hpair.1]
              congr 1
              exact ih (d₂ :: ds₂)
                (fun e he ↦ hle₁ e (List.mem_cons_of_mem _ he))
                (fun i hi ↦ by simpa using hfull₁ (i + 1) (by simp at hi ⊢; omega))
                (fun e he ↦ hpos₁ e (List.mem_cons_of_mem _ he))
                (fun e he ↦ hle₂ e (List.mem_cons_of_mem _ he))
                (fun i hi ↦ by simpa using hfull₂ (i + 1) (by simp at hi ⊢; omega))
                (fun e he ↦ hpos₂ e (List.mem_cons_of_mem _ he))
                hpair.2
    exact aux cl₁.chunkSize cl₁.chunks cl₂.chunks hp₁.1.2 hp₁.2.1 hp₁.2.2
      (hB ▸ hp₂.1.2) (hB ▸ hp₂.2.1) hp₂.2.2 hl
  · exact hB

/-! ### Chunk Resizing (`setChunkSize`, Section 2.3.2) -/

/-- `setChunkSize` preserves the exact element list `getList` for every `newB > 0`
(Section 2.3.2, lines 222–239). -/
theorem getList_setChunkSize (cl : ChunkList α) {newB : ℕ} (hnew : 0 < newB) :
    (cl.setChunkSize newB).getList = cl.getList := by
  rw [setChunkSize_eq_ret]
  by_cases hlt : cl.chunkSize < newB
  · rw [setChunkSizeM_of_lt cl hlt]
    simp [getList_eq_flatten]
  · rw [setChunkSizeM_of_le cl (Nat.le_of_not_lt hlt)]
    simp only [TimeM.ret_bind, ret_getListM, ← reflow_eq_ret]
    exact getList_reflow hnew cl.getList

/-- `setChunkSize` sets `chunkSize` to `newB` whenever `0 < newB`. -/
theorem chunkSize_setChunkSize (cl : ChunkList α) {newB : ℕ} (hnew : 0 < newB) :
    (cl.setChunkSize newB).chunkSize = newB := by
  rw [setChunkSize_eq_ret]
  by_cases hlt : cl.chunkSize < newB
  · rw [setChunkSizeM_of_lt cl hlt]
    simp
  · rw [setChunkSizeM_of_le cl (Nat.le_of_not_lt hlt)]
    simp only [TimeM.ret_bind, ret_getListM, ← reflow_eq_ret]
    exact chunkSize_reflow hnew cl.getList

/-- `setChunkSize` preserves `WellFormed` for any `newB > 0` (Section 2.3.2). -/
theorem wellFormed_setChunkSize {cl : ChunkList α} (hw : cl.WellFormed) {newB : ℕ}
    (hnew : 0 < newB) : (cl.setChunkSize newB).WellFormed := by
  rw [setChunkSize_eq_ret]
  by_cases hlt : cl.chunkSize < newB
  · rw [setChunkSizeM_of_lt cl hlt]
    rw [wellFormed_iff] at hw ⊢
    simp only [TimeM.ret_bind, TimeM.ret_pure]
    exact ⟨hnew, fun c hc ↦ (hw.2 c hc).trans (Nat.le_of_lt hlt)⟩
  · rw [setChunkSizeM_of_le cl (Nat.le_of_not_lt hlt)]
    simp only [TimeM.ret_bind, ret_getListM, ← reflow_eq_ret]
    exact (packed_reflow hnew cl.getList).wellFormed

/-- Shrinking (or maintaining) `chunkSize` rebalances the Chunk List into a `Packed` state
(Section 2.3.2, lines 215–238). -/
theorem packed_setChunkSize_of_le (cl : ChunkList α) {newB : ℕ} (hnew : 0 < newB)
    (hle : newB ≤ cl.chunkSize) : (cl.setChunkSize newB).Packed := by
  rw [setChunkSize_eq_ret, setChunkSizeM_of_le cl hle]
  simp only [TimeM.ret_bind, ret_getListM, ← reflow_eq_ret]
  exact packed_reflow hnew cl.getList

/-! ### Binary Search and Removal (Section 2.4.2) -/

/-- Unconditional soundness of `chunkBinarySearch`: if it returns `some idx`, then
`c[idx]? = some t` (hence `t ∈ c`). -/
theorem chunkBinarySearch_sound [LinearOrder α] {c : List α} {t : α} {idx : ℕ}
    (h : chunkBinarySearch c t = some idx) :
    idx < c.length ∧ c[idx]? = some t := by
  rw [chunkBinarySearch_eq] at h
  dsimp only at h
  generalize hk : lowerBound (chunkLtTarget c t) 0 c.length = k at h
  cases hget : c[k]? with
  | none => simp [hget] at h
  | some x =>
    simp only [hget] at h
    split_ifs at h with hxt
    · injection h with hki
      subst hki
      subst hxt
      have hlt : k < c.length := by
        by_contra hge
        rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
        cases hget
      exact ⟨hlt, hget⟩

/-- On any sorted chunk `c`, `chunkBinarySearch c t` succeeds iff `t ∈ c` (built directly on
`Cslib.Algorithms.Lean.lowerBound_spec`, Section 2.4.2, line 306). -/
theorem chunkBinarySearch_isSome_iff_mem [LinearOrder α] {c : List α}
    (hsort : c.Pairwise (· ≤ ·)) (t : α) :
    (chunkBinarySearch c t).isSome ↔ t ∈ c := by
  constructor
  · intro h
    cases hres : chunkBinarySearch c t with
    | none => simp [hres] at h
    | some idx =>
      have ⟨_, hget⟩ := chunkBinarySearch_sound hres
      exact List.mem_of_getElem? hget
  · intro hmem
    have hmono : ∀ m m', 0 ≤ m → m ≤ m' → m' < c.length →
        chunkLtTarget c t m' = true → chunkLtTarget c t m = true := by
      intro m m' _ hmm' hm' htm'
      have hm : m < c.length := Nat.lt_of_le_of_lt hmm' hm'
      rw [chunkLtTarget_of_lt c t hm'] at htm'
      rw [chunkLtTarget_of_lt c t hm]
      simp only [decide_eq_true_eq] at htm' ⊢
      rcases Nat.eq_or_lt_of_le hmm' with rfl | hlt
      · exact htm'
      · exact lt_of_le_of_lt ((List.pairwise_iff_getElem.mp hsort) m m' hm hm' hlt) htm'
    obtain ⟨_, hle_max, hlt_true, hge_false⟩ := lowerBound_spec (chunkLtTarget c t) hmono
    set k := lowerBound (chunkLtTarget c t) 0 c.length
    have hk_le : k ≤ c.length := by simpa using hle_max
    rw [List.mem_iff_getElem] at hmem
    rcases hmem with ⟨j, hj, hcj⟩
    have hkj : k ≤ j := by
      by_contra hjk
      have hlt_j : j < k := Nat.lt_of_not_ge hjk
      have htrue := hlt_true j (Nat.zero_le j) hlt_j
      rw [chunkLtTarget_of_lt c t hj] at htrue
      simp only [decide_eq_true_eq] at htrue
      rw [hcj] at htrue
      exact lt_irrefl t htrue
    have hk_lt : k < c.length := Nat.lt_of_le_of_lt hkj hj
    have hfalse := hge_false k (le_refl k) hk_lt
    rw [chunkLtTarget_of_lt c t hk_lt] at hfalse
    simp only [decide_eq_false_iff_not, not_lt] at hfalse
    have hck_le : c[k]'hk_lt ≤ t := by
      rcases Nat.eq_or_lt_of_le hkj with rfl | hlt
      · exact le_of_eq hcj
      · rw [← hcj]
        exact (List.pairwise_iff_getElem.mp hsort) k j hk_lt hj hlt
    have hck_eq : c[k]'hk_lt = t := le_antisymm hck_le hfalse
    rw [chunkBinarySearch_eq]
    dsimp only
    rw [List.getElem?_eq_getElem hk_lt]
    simp [hck_eq]

/-- Query-model binary search `chunkBinarySearchQ` evaluates to the exact index computed by
`Cslib.Algorithms.Lean.lowerBound` (`Cslib.Query.eval_lowerBoundQ`). -/
theorem chunkBinarySearchQ_eval [LinearOrder α] (c : List α) (t : α) :
    (chunkBinarySearchQ c.length).eval (ProbeQuery.oracleOf (chunkLtTarget c t)) =
      lowerBound (chunkLtTarget c t) 0 c.length := by
  rw [chunkBinarySearchQ_eq, eval_lowerBoundQ]
  rfl

private theorem pairwise_eraseIdx [LinearOrder α] {c : List α} (h : c.Pairwise (· ≤ ·))
    (idx : ℕ) : (c.eraseIdx idx).Pairwise (· ≤ ·) :=
  h.sublist (List.eraseIdx_sublist c idx)

private theorem length_eraseIdx_le (c : List α) (idx : ℕ) : (c.eraseIdx idx).length ≤ c.length :=
  (List.eraseIdx_sublist c idx).length_le

private theorem removeSeqChunks_wellFormed [LinearOrder α] {B : ℕ} (t : α) :
    ∀ cs : List (List α),
      (∀ c ∈ cs, c.length ≤ B) →
      ∀ c ∈ removeSeqChunks t cs, c.length ≤ B
  | [], _, _, hc => by simp at hc
  | c :: cs, hle, d, hd => by
    rw [removeSeqChunks_cons] at hd
    cases hbs : chunkBinarySearch c t with
    | some idx =>
      rw [hbs] at hd
      simp only [List.mem_cons] at hd
      rcases hd with rfl | hd
      · exact (length_eraseIdx_le c idx).trans (hle c (List.mem_cons_self ..))
      · exact hle d (List.mem_cons_of_mem c hd)
    | none =>
      rw [hbs] at hd
      simp only [List.mem_cons] at hd
      rcases hd with rfl | hd
      · exact hle d (List.mem_cons_self ..)
      · exact removeSeqChunks_wellFormed t cs (fun e he ↦ hle e (List.mem_cons_of_mem c he)) d hd

/-- Sequential `removeSeq` preserves `WellFormed`. -/
theorem wellFormed_removeSeq [LinearOrder α] {cl : ChunkList α} (hw : cl.WellFormed) (t : α) :
    (cl.removeSeq t).WellFormed := by
  rw [wellFormed_iff] at hw ⊢
  rw [chunkSize_removeSeq, chunks_removeSeq]
  exact ⟨hw.1, removeSeqChunks_wellFormed t cl.chunks hw.2⟩

private theorem removeSeqChunks_sorted [LinearOrder α] (t : α) :
    ∀ cs : List (List α),
      (∀ c ∈ cs, c.Pairwise (· ≤ ·)) →
      ∀ c ∈ removeSeqChunks t cs, c.Pairwise (· ≤ ·)
  | [], _, _, hc => by simp at hc
  | c :: cs, hs, d, hd => by
    rw [removeSeqChunks_cons] at hd
    cases hbs : chunkBinarySearch c t with
    | some idx =>
      rw [hbs] at hd
      simp only [List.mem_cons] at hd
      rcases hd with rfl | hd
      · exact pairwise_eraseIdx (hs c (List.mem_cons_self ..)) idx
      · exact hs d (List.mem_cons_of_mem c hd)
    | none =>
      rw [hbs] at hd
      simp only [List.mem_cons] at hd
      rcases hd with rfl | hd
      · exact hs d (List.mem_cons_self ..)
      · exact removeSeqChunks_sorted t cs (fun e he ↦ hs e (List.mem_cons_of_mem c he)) d hd

/-- Sequential `removeSeq` preserves `ChunkSorted`. -/
theorem chunkSorted_removeSeq [LinearOrder α] {cl : ChunkList α} (hs : cl.ChunkSorted) (t : α) :
    (cl.removeSeq t).ChunkSorted := by
  rw [chunkSorted_iff] at hs ⊢
  rw [chunks_removeSeq]
  exact removeSeqChunks_sorted t cl.chunks hs

private theorem removeSeqChunks_size_of_exists [LinearOrder α] (t : α) :
    ∀ cs : List (List α),
      (∃ c ∈ cs, (chunkBinarySearch c t).isSome) →
      ((removeSeqChunks t cs).map List.length).sum + 1 = (cs.map List.length).sum
  | [], ⟨_, hc, _⟩ => nomatch hc
  | c :: cs, hex => by
    rw [removeSeqChunks_cons]
    cases hbs : chunkBinarySearch c t with
    | some idx =>
      have hlt : idx < c.length := (chunkBinarySearch_sound hbs).1
      simp only [List.map_cons, List.sum_cons, List.length_eraseIdx_of_lt hlt]
      omega
    | none =>
      have hex' : ∃ d ∈ cs, (chunkBinarySearch d t).isSome := by
        rcases hex with ⟨d, hd, hsome⟩
        simp only [List.mem_cons] at hd
        rcases hd with rfl | hd
        · simp [hbs] at hsome
        · exact ⟨d, hd, hsome⟩
      have ih := removeSeqChunks_size_of_exists t cs hex'
      simp only [List.map_cons, List.sum_cons]
      omega

/-- When every chunk is sorted and `t ∈ cl.getList`, sequential `removeSeq` removes exactly one
element (`(cl.removeSeq t).size + 1 = cl.size`, Section 2.4.2). -/
theorem size_removeSeq_of_mem_of_chunkSorted [LinearOrder α] {cl : ChunkList α}
    (hs : cl.ChunkSorted) {t : α} (hmem : t ∈ cl.getList) :
    (cl.removeSeq t).size + 1 = cl.size := by
  rw [getList_eq_flatten, List.mem_flatten] at hmem
  rcases hmem with ⟨c, hc, htc⟩
  rw [chunkSorted_iff] at hs
  have hsome : (chunkBinarySearch c t).isSome :=
    (chunkBinarySearch_isSome_iff_mem (hs c hc) t).mpr htc
  rw [size_eq_length_getList, size_eq_length_getList, getList_eq_flatten, getList_eq_flatten,
    List.length_flatten, List.length_flatten, chunks_removeSeq]
  exact removeSeqChunks_size_of_exists t cl.chunks ⟨c, hc, hsome⟩

/-- Every `ConcurrentRemoveOutcome` preserves `WellFormed`. -/
theorem wellFormed_of_concurrentRemoveOutcome [LinearOrder α] {cl cl' : ChunkList α} {t : α}
    (hw : cl.WellFormed) (hout : ConcurrentRemoveOutcome cl t cl') :
    cl'.WellFormed := by
  rw [wellFormed_iff] at hw ⊢
  rw [concurrentRemoveOutcome_iff] at hout
  rcases hout with ⟨hcs, hlen, mask, hmlen, hmask, _⟩
  refine ⟨hcs ▸ hw.1, fun c hc ↦ ?_⟩
  rw [List.mem_iff_getElem] at hc
  rcases hc with ⟨i, hi, rfl⟩
  have hi' : i < cl.chunks.length := hlen ▸ hi
  have hm_lt : i < mask.length := hmlen.symm ▸ hi'
  have hget : cl'.chunks[i]? = some (cl'.chunks[i]'hi) := List.getElem?_eq_getElem hi
  cases hmi : mask[i]'hm_lt with
  | true =>
    have hmget : mask[i]? = some true := by rw [List.getElem?_eq_getElem hm_lt, hmi]
    obtain ⟨idx, _, heq⟩ := (hmask i hi').1 hmget
    rw [hget] at heq
    injection heq with hceq
    rw [hceq, hcs]
    exact (length_eraseIdx_le _ idx).trans (hw.2 _ (List.getElem_mem hi'))
  | false =>
    have hmget : mask[i]? = some false := by rw [List.getElem?_eq_getElem hm_lt, hmi]
    have heq := (hmask i hi').2 hmget
    rw [hget] at heq
    injection heq with hceq
    rw [hceq, hcs]
    exact hw.2 _ (List.getElem_mem hi')

/-- Every `ConcurrentRemoveOutcome` preserves `ChunkSorted`. -/
theorem chunkSorted_of_concurrentRemoveOutcome [LinearOrder α] {cl cl' : ChunkList α} {t : α}
    (hs : cl.ChunkSorted) (hout : ConcurrentRemoveOutcome cl t cl') :
    cl'.ChunkSorted := by
  rw [chunkSorted_iff] at hs ⊢
  rw [concurrentRemoveOutcome_iff] at hout
  rcases hout with ⟨_, hlen, mask, hmlen, hmask, _⟩
  intro c hc
  rw [List.mem_iff_getElem] at hc
  rcases hc with ⟨i, hi, rfl⟩
  have hi' : i < cl.chunks.length := hlen ▸ hi
  have hm_lt : i < mask.length := hmlen.symm ▸ hi'
  have hget : cl'.chunks[i]? = some (cl'.chunks[i]'hi) := List.getElem?_eq_getElem hi
  cases hmi : mask[i]'hm_lt with
  | true =>
    have hmget : mask[i]? = some true := by rw [List.getElem?_eq_getElem hm_lt, hmi]
    obtain ⟨idx, _, heq⟩ := (hmask i hi').1 hmget
    rw [hget] at heq
    injection heq with hceq
    rw [hceq]
    exact pairwise_eraseIdx (hs _ (List.getElem_mem hi')) idx
  | false =>
    have hmget : mask[i]? = some false := by rw [List.getElem?_eq_getElem hm_lt, hmi]
    have heq := (hmask i hi').2 hmget
    rw [hget] at heq
    injection heq with hceq
    rw [hceq]
    exact hs _ (List.getElem_mem hi')

private theorem ret_removeAllChunkM [DecidableEq α] (t : α) :
    ∀ c : List α, (removeAllChunkM t c).ret = c.filter (fun x ↦ decide (x ≠ t))
  | [] => by simp
  | x :: xs => by
    rw [removeAllChunkM_cons]
    simp only [TimeM.ret_bind, List.filter_cons]
    rw [ret_removeAllChunkM t xs]
    by_cases hxt : x = t
    · simp [hxt]
    · simp [hxt]

private theorem ret_removeAllChunksM [DecidableEq α] (t : α) :
    ∀ cs : List (List α),
      (removeAllChunksM t cs).ret = cs.map (fun c ↦ c.filter (fun x ↦ decide (x ≠ t)))
  | [] => by simp
  | c :: cs => by
    rw [removeAllChunksM_cons]
    simp [ret_removeAllChunkM, ret_removeAllChunksM]

/-- Exact chunk map of `removeAll`. -/
theorem chunks_removeAll_eq_map_filter [DecidableEq α] (cl : ChunkList α) (t : α) :
    (cl.removeAll t).chunks = cl.chunks.map (fun c ↦ c.filter (fun x ↦ decide (x ≠ t))) := by
  rw [chunks_removeAll]
  exact ret_removeAllChunksM t cl.chunks

/-- `removeAll t` removes every occurrence of `t` from the flattened list (Section 2.4.2). -/
theorem getList_removeAll [DecidableEq α] (cl : ChunkList α) (t : α) :
    (cl.removeAll t).getList = cl.getList.filter (fun x ↦ decide (x ≠ t)) := by
  rw [getList_eq_flatten, chunks_removeAll_eq_map_filter, getList_eq_flatten, List.filter_flatten]

/-- After `removeAll t`, `t` no longer occurs anywhere in the Chunk List. -/
theorem not_mem_getList_removeAll [DecidableEq α] (cl : ChunkList α) (t : α) :
    t ∉ (cl.removeAll t).getList := by
  rw [getList_removeAll, List.mem_filter]
  simp

/-- `removeAll` preserves `WellFormed`. -/
theorem wellFormed_removeAll [DecidableEq α] {cl : ChunkList α} (hw : cl.WellFormed) (t : α) :
    (cl.removeAll t).WellFormed := by
  rw [wellFormed_iff] at hw ⊢
  rw [chunkSize_removeAll, chunks_removeAll_eq_map_filter]
  refine ⟨hw.1, fun c hc ↦ ?_⟩
  rw [List.mem_map] at hc
  rcases hc with ⟨d, hd, rfl⟩
  exact (List.length_filter_le _ d).trans (hw.2 d hd)

/-- `removeAll` preserves `ChunkSorted`. -/
theorem chunkSorted_removeAll [LinearOrder α] {cl : ChunkList α} (hs : cl.ChunkSorted) (t : α) :
    (cl.removeAll t).ChunkSorted := by
  rw [chunkSorted_iff] at hs ⊢
  rw [chunks_removeAll_eq_map_filter]
  intro c hc
  rw [List.mem_map] at hc
  rcases hc with ⟨d, hd, rfl⟩
  exact (hs d hd).filter _

/-- `removeAll` preserves the number of chunks `C`. -/
@[simp]
theorem numChunks_removeAll [DecidableEq α] (cl : ChunkList α) (t : α) :
    (cl.removeAll t).numChunks = cl.numChunks := by
  rw [numChunks_eq_length, numChunks_eq_length, chunks_removeAll_eq_map_filter, List.length_map]

/-- `clear` preserves `WellFormed` and establishes `Packed`. -/
theorem packed_clear {cl : ChunkList α} (hw : cl.WellFormed) : cl.clear.Packed := by
  rw [wellFormed_iff] at hw
  rw [clear_eq_empty]
  exact packed_empty hw.1

/-! ### Concurrency: Commutativity and Schedule-Independence Across Chunks (Section 2.2) -/

private theorem getElem_applyChunkAt (f : List α → List α) (ds : List (List α)) (m k : ℕ)
    (hk : k < ds.length) :
    (applyChunkAt f ds m)[k]'(by simp [hk]) =
      if k = m then f (ds[k]'hk) else ds[k]'hk := by
  by_cases hm : m < ds.length
  · simp only [applyChunkAt_of_lt f ds hm]
    by_cases hkm : k = m
    · subst hkm
      simp
    · simp [List.getElem_set_ne (Ne.symm hkm), hkm]
  · have hkm : k ≠ m := by omega
    have hge : ds.length ≤ m := Nat.le_of_not_lt hm
    simp [applyChunkAt_of_ge f ds hge, hkm]

/-- Chunk-local operations on distinct chunks `i ≠ j` commute without synchronization
(formalizing Section 2.2, line 144). -/
theorem applyChunkAt_comm (f : List α → List α) (cs : List (List α)) {i j : ℕ} (hij : i ≠ j) :
    applyChunkAt f (applyChunkAt f cs i) j = applyChunkAt f (applyChunkAt f cs j) i := by
  apply List.ext_getElem
  · simp
  · intro k hk₁ hk₂
    simp only [length_applyChunkAt] at hk₁
    rw [getElem_applyChunkAt f (applyChunkAt f cs i) j k (by simp [hk₁])]
    rw [getElem_applyChunkAt f (applyChunkAt f cs j) i k (by simp [hk₁])]
    rw [getElem_applyChunkAt f cs i k hk₁, getElem_applyChunkAt f cs j k hk₁]
    by_cases hkj : k = j
    · subst hkj
      simp [hij.symm]
    · by_cases hki : k = i
      · subst hki
        simp [hij]
      · simp [hkj, hki]

private theorem runChunkSchedule_perm (f : List α → List α) {o₁ o₂ : List ℕ}
    (hp : o₁.Perm o₂) (hnd : o₁.Nodup) :
    ∀ cs : List (List α), runChunkSchedule f cs o₁ = runChunkSchedule f cs o₂ := by
  induction hp with
  | nil => intro cs; rfl
  | cons x _ ih =>
    intro cs
    rw [List.nodup_cons] at hnd
    rw [runChunkSchedule_cons, runChunkSchedule_cons]
    exact ih hnd.2 (applyChunkAt f cs x)
  | swap x y l =>
    intro cs
    rw [List.nodup_cons] at hnd
    have hxy : y ≠ x := fun h ↦ hnd.1 (by simp [h])
    rw [runChunkSchedule_cons, runChunkSchedule_cons, runChunkSchedule_cons, runChunkSchedule_cons,
      applyChunkAt_comm f cs hxy]
  | trans hp₁ _ ih₁ ih₂ =>
    intro cs
    exact (ih₁ hnd cs).trans (ih₂ (hp₁.nodup_iff.mp hnd) cs)

private theorem length_runChunkSchedule (f : List α → List α) (cs : List (List α))
    (order : List ℕ) : (runChunkSchedule f cs order).length = cs.length := by
  induction order generalizing cs with
  | nil => simp
  | cons x xs ih =>
    rw [runChunkSchedule_cons, ih (applyChunkAt f cs x), length_applyChunkAt]

private theorem runChunkSchedule_range_aux (f : List α → List α) (cs : List (List α)) :
    ∀ k ≤ cs.length,
      ∀ i (hi : i < cs.length),
        (runChunkSchedule f cs (List.range k))[i]'(by rw [length_runChunkSchedule]; exact hi) =
          if i < k then f (cs[i]'hi) else cs[i]'hi := by
  intro k hk
  induction k with
  | zero =>
    intro i hi
    simp
  | succ k ih =>
    have hk' : k ≤ cs.length := Nat.le_of_succ_le hk
    have hfold : runChunkSchedule f cs (List.range (k + 1)) =
        applyChunkAt f (runChunkSchedule f cs (List.range k)) k := by
      rw [List.range_succ, runChunkSchedule_append, runChunkSchedule_cons, runChunkSchedule_nil]
    intro i hi
    have hi_prev : i < (runChunkSchedule f cs (List.range k)).length := by
      rw [length_runChunkSchedule]
      exact hi
    have hstep := getElem_applyChunkAt f (runChunkSchedule f cs (List.range k)) k i hi_prev
    have hlhs : (runChunkSchedule f cs (List.range (k + 1)))[i]'(by
        rw [length_runChunkSchedule]; exact hi) =
        (applyChunkAt f (runChunkSchedule f cs (List.range k)) k)[i]'(by
          rw [length_applyChunkAt]; exact hi_prev) := by
      simp only [hfold]
    rw [hlhs, hstep]
    by_cases hik : i = k
    · subst hik
      have hprev := ih hk' i hi
      simp only [Nat.lt_irrefl, ite_false] at hprev
      simp [hprev]
    · have hiff : (i < k + 1) ↔ (i < k) := by omega
      simp only [hik, ite_false, hiff]
      exact ih hk' i hi

/-- Executing a chunk-local operation `f` across ALL chunks in ANY parallel completion order
(any permutation `order` of `List.range cs.length`) yields `cs.map f` deterministically. -/
theorem runChunkSchedule_perm_range (f : List α → List α) (cs : List (List α))
    {order : List ℕ} (hp : order.Perm (List.range cs.length)) :
    runChunkSchedule f cs order = cs.map f := by
  have hnd : order.Nodup := hp.nodup_iff.mpr List.nodup_range
  rw [runChunkSchedule_perm f hp hnd cs]
  apply List.ext_getElem
  · rw [length_runChunkSchedule, List.length_map]
  · intro i hi₁ _
    have hi : i < cs.length := by rwa [length_runChunkSchedule] at hi₁
    simpa [hi] using runChunkSchedule_range_aux f cs cs.length (le_refl _) i hi

/-- Schedule independence of parallel `removeAll`: filtering chunks in any thread completion
permutation produces the exact chunks of `cl.removeAll t` (Sections 2.2 and 2.4.2). -/
theorem removeAll_schedule_independent [DecidableEq α] (cl : ChunkList α) (t : α)
    {order : List ℕ} (hp : order.Perm (List.range cl.chunks.length)) :
    runChunkSchedule (fun c ↦ c.filter (fun x ↦ decide (x ≠ t))) cl.chunks order =
      (cl.removeAll t).chunks := by
  rw [runChunkSchedule_perm_range _ cl.chunks hp, chunks_removeAll_eq_map_filter]

/-! ### Searching (`contains`, Section 2.4.3) -/

private theorem ret_containsChunkM [DecidableEq α] (t : α) :
    ∀ c : List α, (containsChunkM t c).ret = c.any (fun x ↦ decide (x = t))
  | [] => by simp
  | x :: xs => by
    rw [containsChunkM_cons]
    simp only [TimeM.ret_bind, List.any_cons]
    by_cases hxt : x = t
    · simp [hxt]
    · simp [hxt, ret_containsChunkM t xs]

private theorem ret_containsChunksM [DecidableEq α] (t : α) :
    ∀ cs : List (List α),
      (containsChunksM t cs).ret = cs.any (fun c ↦ c.any (fun x ↦ decide (x = t)))
  | [] => by simp
  | c :: cs => by
    rw [containsChunksM_cons]
    simp only [TimeM.ret_bind, ret_containsChunkM, List.any_cons]
    cases h : c.any (fun x ↦ decide (x = t)) <;> simp [ret_containsChunksM t cs]

/-- `contains` equals the parallel chunk-wise Boolean OR reduction across chunks (Section 2.4.3). -/
theorem contains_eq_any_chunks [DecidableEq α] (cl : ChunkList α) (t : α) :
    cl.contains t = cl.chunks.any (fun c ↦ c.any (fun x ↦ decide (x = t))) := by
  rw [contains_eq_ret, containsM_eq]
  exact ret_containsChunksM t cl.chunks

/-- `contains` decides membership in `getList` unconditionally, even on unsorted chunks
(Section 2.4.3, lines 341–358). -/
theorem contains_eq_true_iff_mem_getList [DecidableEq α] (cl : ChunkList α) (t : α) :
    cl.contains t = true ↔ t ∈ cl.getList := by
  rw [contains_eq_any_chunks, getList_eq_flatten, List.any_eq_true]
  simp only [List.any_eq_true, decide_eq_true_eq, List.mem_flatten]
  constructor
  · rintro ⟨c, hc, x, hx, rfl⟩
    exact ⟨c, hc, hx⟩
  · rintro ⟨c, hc, htc⟩
    exact ⟨c, hc, t, htc, rfl⟩

/-! ### Sorting (`sort`, Section 2.4.4) -/

private theorem getList_sort_eq {β : Type} [LinearOrder β] {cl : ChunkList β}
    (hw : cl.WellFormed) :
    (cl.sort).getList = (TimeM.mergeSort cl.getList).ret := by
  rw [wellFormed_iff] at hw
  rw [sort_eq_ret, sortM_eq]
  simp only [TimeM.ret_bind, ret_getListM, ← reflow_eq_ret]
  exact getList_reflow hw.1 (TimeM.mergeSort cl.getList).ret

/-- `sort` preserves the multiset of elements (`Perm`), via `Cslib.Algorithms.Lean.TimeM.mergeSort`
(Section 2.4.4). -/
theorem sort_getList_perm {β : Type} [LinearOrder β] {cl : ChunkList β} (hw : cl.WellFormed) :
    (cl.sort).getList.Perm cl.getList := by
  rw [getList_sort_eq hw]
  exact TimeM.mergeSort_perm cl.getList

/-- `sort` produces a globally sorted flattened list (`GloballySorted`, Section 2.4.4). -/
theorem sort_globallySorted {β : Type} [LinearOrder β] {cl : ChunkList β} (hw : cl.WellFormed) :
    (cl.sort).GloballySorted := by
  rw [globallySorted_iff, getList_sort_eq hw]
  exact TimeM.mergeSort_sorted cl.getList

/-- `sort` restores the `Packed` invariant (hence direct `O(1)` indexing is exact after `sort`). -/
theorem sort_packed {β : Type} [LinearOrder β] {cl : ChunkList β} (hw : cl.WellFormed) :
    (cl.sort).Packed := by
  rw [wellFormed_iff] at hw
  rw [sort_eq_ret, sortM_eq]
  simp only [TimeM.ret_bind, ret_getListM, ← reflow_eq_ret]
  exact packed_reflow hw.1 (TimeM.mergeSort cl.getList).ret

/-- `sort` preserves `WellFormed`. -/
theorem sort_wellFormed {β : Type} [LinearOrder β] {cl : ChunkList β} (hw : cl.WellFormed) :
    (cl.sort).WellFormed :=
  (sort_packed hw).wellFormed

private theorem pairwise_mem_of_pairwise_flatten [LinearOrder α] :
    ∀ {cs : List (List α)}, cs.flatten.Pairwise (· ≤ ·) → ∀ c ∈ cs, c.Pairwise (· ≤ ·)
  | [], _, _, hc => nomatch hc
  | c :: cs, hp, d, hd => by
    simp only [List.flatten_cons, List.pairwise_append] at hp
    simp only [List.mem_cons] at hd
    rcases hd with rfl | hd
    · exact hp.1
    · exact pairwise_mem_of_pairwise_flatten hp.2.1 d hd

/-- Every `GloballySorted` Chunk List is `ChunkSorted`. -/
theorem GloballySorted.chunkSorted [LinearOrder α] {cl : ChunkList α} (h : cl.GloballySorted) :
    cl.ChunkSorted := by
  rw [globallySorted_iff, getList_eq_flatten] at h
  rw [chunkSorted_iff]
  exact pairwise_mem_of_pairwise_flatten h

/-- `sort` ensures every individual chunk is sorted (enabling `chunkBinarySearch`, Section 2.4.4).
-/
theorem sort_chunkSorted {β : Type} [LinearOrder β] {cl : ChunkList β} (hw : cl.WellFormed) :
    (cl.sort).ChunkSorted :=
  (sort_globallySorted hw).chunkSorted

private theorem pairwise_flatten_inter_chunk [LinearOrder α] :
    ∀ {cs : List (List α)},
      cs.flatten.Pairwise (· ≤ ·) →
      ∀ {i j : ℕ} (hi : i < cs.length) (hj : j < cs.length), i < j →
        ∀ {x y : α}, x ∈ cs[i]'hi → y ∈ cs[j]'hj → x ≤ y
  | [], _, _, _, hi, _, _, _, _, _, _ => nomatch hi
  | c :: cs, hp, 0, j + 1, _, hj, _, x, y, hx, hy => by
    simp only [List.flatten_cons, List.pairwise_append] at hp
    have hy' : y ∈ cs.flatten := List.mem_flatten.mpr ⟨cs[j]'(by simp at hj; omega),
      List.getElem_mem _, by simpa using hy⟩
    exact hp.2.2 x (by simpa using hx) y hy'
  | c :: cs, hp, i + 1, j + 1, hi, hj, hij, x, y, hx, hy => by
    simp only [List.flatten_cons, List.pairwise_append] at hp
    exact pairwise_flatten_inter_chunk hp.2.1 (by simp at hi; omega) (by simp at hj; omega)
      (Nat.lt_of_succ_lt_succ hij) (by simpa using hx) (by simpa using hy)

/-- After `sort`, chunks are globally ordered: every element in chunk `i` is `≤` every element in
any later chunk `j > i` (Section 2.4.4, line 364). -/
theorem sort_interChunk_le {β : Type} [LinearOrder β] {cl : ChunkList β} (hw : cl.WellFormed)
    {i j : ℕ} (hi : i < (cl.sort).chunks.length) (hj : j < (cl.sort).chunks.length)
    (hij : i < j) {x y : β} (hx : x ∈ (cl.sort).chunks[i]'hi)
    (hy : y ∈ (cl.sort).chunks[j]'hj) : x ≤ y := by
  have hgs := sort_globallySorted hw
  rw [globallySorted_iff, getList_eq_flatten] at hgs
  exact pairwise_flatten_inter_chunk hgs hi hj hij hx hy

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witness -/

/-- Unconditional non-degenerate intended-domain witness: a 2-chunk, 10-element `ChunkList ℕ`
with `chunkSize = 5` simultaneously satisfying `WellFormed`, `Packed`, `UniformFull`,
`ChunkSorted`, and `GloballySorted`. -/
theorem nondegenerate_chunkList_witness :
    ∃ cl : ChunkList ℕ,
      cl.WellFormed ∧ cl.Packed ∧ cl.UniformFull ∧ cl.ChunkSorted ∧ cl.GloballySorted ∧
        cl.chunkSize = 5 ∧ cl.numChunks = 2 ∧ cl.size = 10 := by
  let cl : ChunkList ℕ := ⟨[[0, 1, 2, 3, 4], [5, 6, 7, 8, 9]], 5⟩
  have hu : cl.UniformFull := by
    rw [uniformFull_iff]
    refine ⟨show 0 < 5 by omega, fun c hc ↦ ?_⟩
    simp only [cl, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> simp [cl]
  refine ⟨cl, hu.wellFormed, hu.packed, hu, ?_, ?_, rfl, ?_, ?_⟩
  · rw [chunkSorted_iff]
    intro c hc
    simp only [cl, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> decide
  · rw [globallySorted_iff, getList_eq_flatten]
    decide
  · rw [numChunks_eq_length]
    rfl
  · rw [size_eq_length_getList, getList_eq_flatten]
    rfl

end ChunkList

end Papers.arxiv_2101_00172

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

public import Batteries.Data.List.Basic
public import Cslib.Algorithms.Lean.MergeSort.MergeSort
public import Cslib.Algorithms.Lean.Query.FreeM
public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.Algorithms.Lean.Query.BinarySearch
public import CslibFrontier.Foundations.Data.List.ToChunks

/-!
# Chunk List: Core Definitions and Cost-Tracked Operations

Formalization of the Chunk List data structure and its operations from Daniel Szelogowski,
*Chunk List: Concurrent Data Structures* (`arXiv:2101.00172`, Sections 1–3 and Appendix).

## Main definitions

* `ChunkList`: dynamic list of inner chunks bounded by capacity `chunkSize` (Sections 1.1, 2.1).
* `ChunkList.WellFormed`, `ChunkList.Packed`, `ChunkList.UniformFull`,
  `ChunkList.ChunkSorted`, `ChunkList.GloballySorted`: structural and ordering invariants.
* `ChunkList.convertIndexToChunk`, `ChunkList.convertIndexToChunkPos`, `ChunkList.getDirect`,
  `ChunkList.getRecM`, `ChunkList.getRec`: direct and recursive indexing (Sections 2.3, 2.3.1).
* `ChunkList.getLogicalM`, `ChunkList.setLogicalM`, `ChunkList.removeAtLogicalM`: repaired
  logical-index operations matching `getList` even when chunks contain holes.
* `ChunkList.addM`, `ChunkList.reflowM`, `ChunkList.setChunkSizeM`, `ChunkList.getListM`,
  `ChunkList.sizeM`: element insertion, reflow, resizing, and traversal (Sections 2.3.2, 2.4.1).
* `chunkBinarySearch`, `chunkBinarySearchQ`, `ChunkList.removeSeq`, `ConcurrentRemoveOutcome`,
  `ChunkList.removeAllM`, `ChunkList.containsM`, `ChunkList.sortM`: search, removal, concurrent
  chunk operations, and sorting built on `Cslib` and `CslibFrontier` (Sections 2.4.2–2.4.4).
* `parallelMakespan`, `chunkParallelMakespan`, `ChunkProbeQuery`: parallel scheduling and
  chunk-probe query models for complexity analysis and lower bounds (Section 3, Appendix).
-/

public section

namespace Papers.arxiv_2101_00172

open Cslib (FreeM)
open Cslib.Algorithms.Lean (TimeM lowerBound)
open Cslib.Query (ProbeQuery lowerBoundQ)

/-- The default chunk capacity `DEFAULT_SIZE = 1000` (Section 2.1, lines 122–123). -/
def defaultChunkSize : ℕ := 1000

/-- Value of `defaultChunkSize`. -/
@[simp]
theorem defaultChunkSize_eq : defaultChunkSize = 1000 := by rfl

/-- A Chunk List storing elements in inner lists ("chunks") bounded by capacity `chunkSize`
(Sections 1.1 and 2.1, lines 118–136). -/
@[ext]
structure ChunkList (α : Type*) where
  /-- The outer list of inner chunks (`myList` in Section 2.1). -/
  chunks : List (List α)
  /-- The maximum capacity of each inner chunk (`chunkSize` in Section 2.1). -/
  chunkSize : ℕ
  deriving DecidableEq

namespace ChunkList

variable {α : Type*}

/-- Empty Chunk List constructor `ChunkList(chunkSize)` initializing `myList` to `[]`
(Section 2.1, lines 131–135). -/
def empty (chunkSize : ℕ := defaultChunkSize) : ChunkList α :=
  ⟨[], chunkSize⟩

/-- Empty Chunk List initialized with a single empty inner chunk, matching the prose description
"This inner list will start out with a single list on the inside" (Section 2.1, line 109). -/
def emptyWithSingleChunk (chunkSize : ℕ := defaultChunkSize) : ChunkList α :=
  ⟨[[]], chunkSize⟩

/-- Construct a packed Chunk List from a flat list via `List.toChunks` (`CslibFrontier`). -/
def ofList (chunkSize : ℕ) (xs : List α) : ChunkList α :=
  ⟨xs.toChunks chunkSize, chunkSize⟩

/-- Number of chunks `C` currently stored in the Chunk List (Section 3.1, line 391). -/
def numChunks (cl : ChunkList α) : ℕ :=
  cl.chunks.length

/-- Total number of elements stored across all chunks (`size()` / `Count`, Section 3.2). -/
def size (cl : ChunkList α) : ℕ :=
  (cl.chunks.map List.length).sum

/-- Flatten all chunks in order (`getList()`, Section 2.3.2, lines 240–251). -/
def getList (cl : ChunkList α) : List α :=
  cl.chunks.flatten

/-- Clear all chunks while preserving `chunkSize` (`clear()`, Section 2.4.2, line 297). -/
def clear (cl : ChunkList α) : ChunkList α :=
  ⟨[], cl.chunkSize⟩

/-- Chunks of `empty`. -/
@[simp]
theorem chunks_empty (B : ℕ) : (empty B : ChunkList α).chunks = [] := by rfl

/-- Chunk size of `empty`. -/
@[simp]
theorem chunkSize_empty (B : ℕ) : (empty B : ChunkList α).chunkSize = B := by rfl

/-- Chunks of `emptyWithSingleChunk`. -/
@[simp]
theorem chunks_emptyWithSingleChunk (B : ℕ) :
    (emptyWithSingleChunk B : ChunkList α).chunks = [[]] := by rfl

/-- Chunk size of `emptyWithSingleChunk`. -/
@[simp]
theorem chunkSize_emptyWithSingleChunk (B : ℕ) :
    (emptyWithSingleChunk B : ChunkList α).chunkSize = B := by rfl

/-- Chunks of `ofList`. -/
@[simp]
theorem chunks_ofList (B : ℕ) (xs : List α) : (ofList B xs).chunks = xs.toChunks B := by rfl

/-- Chunk size of `ofList`. -/
@[simp]
theorem chunkSize_ofList (B : ℕ) (xs : List α) : (ofList B xs).chunkSize = B := by rfl

/-- Number of chunks formula. -/
theorem numChunks_eq_length (cl : ChunkList α) : cl.numChunks = cl.chunks.length := by rfl

/-- Number of chunks of `empty`. -/
@[simp]
theorem numChunks_empty (B : ℕ) : (empty B : ChunkList α).numChunks = 0 := by rfl

/-- Flattened list formula. -/
theorem getList_eq_flatten (cl : ChunkList α) : cl.getList = cl.chunks.flatten := by rfl

/-- Flattened list of `empty`. -/
@[simp]
theorem getList_empty (B : ℕ) : (empty B : ChunkList α).getList = [] := by rfl

/-- Size equals the length of the flattened list `getList`. -/
theorem size_eq_length_getList (cl : ChunkList α) : cl.size = cl.getList.length := by
  exact (List.length_flatten (L := cl.chunks)).symm

/-- Size of `empty`. -/
@[simp]
theorem size_empty (B : ℕ) : (empty B : ChunkList α).size = 0 := by rfl

/-- Chunks of `clear`. -/
@[simp]
theorem chunks_clear (cl : ChunkList α) : cl.clear.chunks = [] := by rfl

/-- Chunk size of `clear`. -/
@[simp]
theorem chunkSize_clear (cl : ChunkList α) : cl.clear.chunkSize = cl.chunkSize := by rfl

/-- Flattened list of `clear`. -/
@[simp]
theorem getList_clear (cl : ChunkList α) : cl.clear.getList = [] := by rfl

/-- Size of `clear`. -/
@[simp]
theorem size_clear (cl : ChunkList α) : cl.clear.size = 0 := by rfl

/-- `clear` equals `empty cl.chunkSize`. -/
theorem clear_eq_empty (cl : ChunkList α) : cl.clear = empty cl.chunkSize := by rfl

/-- Capacity invariant: `chunkSize > 0` and no chunk exceeds `chunkSize` (Section 1.1, line 59). -/
def WellFormed (cl : ChunkList α) : Prop :=
  0 < cl.chunkSize ∧ ∀ c ∈ cl.chunks, c.length ≤ cl.chunkSize

/-- Characterization of `WellFormed`. -/
theorem wellFormed_iff (cl : ChunkList α) :
    cl.WellFormed ↔ 0 < cl.chunkSize ∧ ∀ c ∈ cl.chunks, c.length ≤ cl.chunkSize := by rfl

/-- Packed invariant: well-formed, every chunk is nonempty, and every chunk strictly before the
last is filled to full capacity `chunkSize` (established by `ofList`, `add`-only construction,
`sort`, and shrinking `setChunkSize`). -/
def Packed (cl : ChunkList α) : Prop :=
  cl.WellFormed ∧
    (∀ i (hi : i + 1 < cl.chunks.length), cl.chunks[i].length = cl.chunkSize) ∧
    ∀ c ∈ cl.chunks, 0 < c.length

/-- Characterization of `Packed`. -/
theorem packed_iff (cl : ChunkList α) :
    cl.Packed ↔ cl.WellFormed ∧
      (∀ i (hi : i + 1 < cl.chunks.length), cl.chunks[i].length = cl.chunkSize) ∧
      ∀ c ∈ cl.chunks, 0 < c.length := by rfl

/-- Every `Packed` Chunk List is `WellFormed`. -/
theorem Packed.wellFormed {cl : ChunkList α} (h : cl.Packed) : cl.WellFormed := h.1

/-- Uniform full-chunk invariant: `chunkSize > 0` and every chunk has exact capacity `chunkSize`
(modeling the complexity-table regime of `C` chunks each holding `N = chunkSize` elements,
Section 3.1, lines 391–392). -/
def UniformFull (cl : ChunkList α) : Prop :=
  0 < cl.chunkSize ∧ ∀ c ∈ cl.chunks, c.length = cl.chunkSize

/-- Characterization of `UniformFull`. -/
theorem uniformFull_iff (cl : ChunkList α) :
    cl.UniformFull ↔ 0 < cl.chunkSize ∧ ∀ c ∈ cl.chunks, c.length = cl.chunkSize := by rfl

/-- Every `UniformFull` Chunk List is `Packed`. -/
theorem UniformFull.packed {cl : ChunkList α} (h : cl.UniformFull) : cl.Packed := by
  refine ⟨⟨h.1, fun c hc ↦ (h.2 c hc).le⟩, fun i hi ↦ ?_, fun c hc ↦ ?_⟩
  · exact h.2 _ (List.getElem_mem _)
  · rw [h.2 c hc]
    exact h.1

/-- Every `UniformFull` Chunk List is `WellFormed`. -/
theorem UniformFull.wellFormed {cl : ChunkList α} (h : cl.UniformFull) : cl.WellFormed :=
  h.packed.wellFormed

/-- Every chunk is individually sorted in nondecreasing order (required by `BinarySearch` in
`remove`, Section 2.4.2, line 306). -/
def ChunkSorted [LinearOrder α] (cl : ChunkList α) : Prop :=
  ∀ c ∈ cl.chunks, c.Pairwise (· ≤ ·)

/-- Characterization of `ChunkSorted`. -/
theorem chunkSorted_iff [LinearOrder α] (cl : ChunkList α) :
    cl.ChunkSorted ↔ ∀ c ∈ cl.chunks, c.Pairwise (· ≤ ·) := by rfl

/-- The flattened list `getList` is globally sorted in nondecreasing order (Section 2.4.4). -/
def GloballySorted [LinearOrder α] (cl : ChunkList α) : Prop :=
  cl.getList.Pairwise (· ≤ ·)

/-- Characterization of `GloballySorted`. -/
theorem globallySorted_iff [LinearOrder α] (cl : ChunkList α) :
    cl.GloballySorted ↔ cl.getList.Pairwise (· ≤ ·) := by rfl

/-- Construct a `UniformFull` Chunk List of `C` chunks each of length `N` filled with `x`. -/
def replicateFull (N C : ℕ) (x : α) : ChunkList α :=
  ⟨List.replicate C (List.replicate N x), N⟩

/-- Chunk count of `replicateFull`. -/
@[simp]
theorem numChunks_replicateFull (N C : ℕ) (x : α) :
    (replicateFull N C x).numChunks = C := by
  simp [replicateFull, numChunks]

/-- Chunk size of `replicateFull`. -/
@[simp]
theorem chunkSize_replicateFull (N C : ℕ) (x : α) :
    (replicateFull N C x).chunkSize = N := by rfl

/-- `replicateFull N C x` is `UniformFull` whenever `0 < N`. -/
theorem uniformFull_replicateFull {N : ℕ} (hN : 0 < N) (C : ℕ) (x : α) :
    (replicateFull N C x).UniformFull := by
  refine ⟨hN, fun c hc ↦ ?_⟩
  simp only [replicateFull, List.mem_replicate] at hc
  rw [hc.2, List.length_replicate]
  rfl

/-- Size of `replicateFull N C x` is `C * N`. -/
@[simp]
theorem size_replicateFull (N C : ℕ) (x : α) :
    (replicateFull N C x).size = C * N := by
  simp [replicateFull, size, List.map_replicate, List.sum_replicate, smul_eq_mul]

/-! ### Index-Based Operations (Sections 2.3 and 2.3.1) -/

/-- `convertIndexToChunk(index) = index / chunkSize` (Section 2.3, lines 156–159). -/
def convertIndexToChunk (cl : ChunkList α) (index : ℕ) : ℕ :=
  index / cl.chunkSize

/-- `convertIndexToChunkPos(index) = index % chunkSize` (Section 2.3, lines 160–163). -/
def convertIndexToChunkPos (cl : ChunkList α) (index : ℕ) : ℕ :=
  index % cl.chunkSize

/-- Formula for `convertIndexToChunk`. -/
theorem convertIndexToChunk_eq (cl : ChunkList α) (index : ℕ) :
    cl.convertIndexToChunk index = index / cl.chunkSize := by rfl

/-- Formula for `convertIndexToChunkPos`. -/
theorem convertIndexToChunkPos_eq (cl : ChunkList α) (index : ℕ) :
    cl.convertIndexToChunkPos index = index % cl.chunkSize := by rfl

/-- Direct slot lookup `myList[index / chunkSize][index % chunkSize]` (Section 2.3, line 153). -/
def getDirect (cl : ChunkList α) (index : ℕ) : Option α :=
  (cl.chunks[cl.convertIndexToChunk index]?).bind
    (fun c ↦ c[cl.convertIndexToChunkPos index]?)

/-- Formula for `getDirect`. -/
theorem getDirect_eq (cl : ChunkList α) (index : ℕ) :
    cl.getDirect index =
      (cl.chunks[index / cl.chunkSize]?).bind (fun c ↦ c[index % cl.chunkSize]?) := by rfl

/-- Cost-tracked translation of the recursive `get(index)` algorithm of Section 2.3.1
(lines 195–209): throws (`none`) if `index ≥ size()`, otherwise tries `getDirect index` and on
out-of-range recurses to `get(index + 1)`. Each slot lookup attempt costs 1 tick. -/
def getRecM (cl : ChunkList α) (index : ℕ) : TimeM ℕ (Option α) :=
  if _ : index < cl.size then
    match cl.getDirect index with
    | some x => do
      TimeM.tick 1
      return some x
    | none => do
      TimeM.tick 1
      getRecM cl (index + 1)
  else
    pure none
termination_by cl.size - index

/-- Value returned by `getRecM` (Section 2.3.1, lines 195–209). -/
def getRec (cl : ChunkList α) (index : ℕ) : Option α :=
  (cl.getRecM index).ret

/-- Unfolding equation for `getRecM` when `index ≥ cl.size`. -/
theorem getRecM_of_le (cl : ChunkList α) {index : ℕ} (h : cl.size ≤ index) :
    cl.getRecM index = pure none := by
  rw [getRecM, dite_eq_right (Nat.not_lt.mpr h)]

/-- Unfolding equation for `getRecM` when `index < cl.size` and `getDirect` succeeds. -/
theorem getRecM_of_some (cl : ChunkList α) {index : ℕ} (h : index < cl.size) {x : α}
    (hd : cl.getDirect index = some x) :
    cl.getRecM index = (do TimeM.tick 1; return some x) := by
  rw [getRecM, dite_eq_left h, hd]

/-- Unfolding equation for `getRecM` when `index < cl.size` and `getDirect` misses. -/
theorem getRecM_of_none (cl : ChunkList α) {index : ℕ} (h : index < cl.size)
    (hd : cl.getDirect index = none) :
    cl.getRecM index = (do TimeM.tick 1; cl.getRecM (index + 1)) := by
  rw [getRecM, dite_eq_left h, hd]

/-- Relation between `getRec` and `getRecM`. -/
theorem getRec_eq_ret (cl : ChunkList α) (index : ℕ) :
    cl.getRec index = (cl.getRecM index).ret := by rfl

/-- Repaired logical indexing over a list of chunks: walks chunks by length in `O(C)` time
(1 tick per chunk visited) and always matches `chunks.flatten[index]?`. -/
def getLogicalChunksM : List (List α) → ℕ → TimeM ℕ (Option α)
  | [], _ => pure none
  | c :: cs, index => do
    TimeM.tick 1
    if index < c.length then
      return c[index]?
    else
      getLogicalChunksM cs (index - c.length)

/-- Repaired logical `get` on a `ChunkList`, matching `cl.getList[index]?` in `O(C)` time. -/
def getLogicalM (cl : ChunkList α) (index : ℕ) : TimeM ℕ (Option α) :=
  getLogicalChunksM cl.chunks index

/-- Pure result of `getLogicalM`. -/
def getLogical (cl : ChunkList α) (index : ℕ) : Option α :=
  (cl.getLogicalM index).ret

/-- Repaired logical `set` over a list of chunks, updating logical position `index` in `O(C)`. -/
def setLogicalChunksM (x : α) : List (List α) → ℕ → TimeM ℕ (List (List α))
  | [], _ => pure []
  | c :: cs, index => do
    TimeM.tick 1
    if index < c.length then
      return c.set index x :: cs
    else
      let cs' ← setLogicalChunksM x cs (index - c.length)
      return c :: cs'

/-- Cost-tracked repaired logical `set` on a `ChunkList`. -/
def setLogicalM (cl : ChunkList α) (index : ℕ) (x : α) : TimeM ℕ (ChunkList α) := do
  let cs' ← setLogicalChunksM x cl.chunks index
  return ⟨cs', cl.chunkSize⟩

/-- Pure result of `setLogicalM`. -/
def setLogical (cl : ChunkList α) (index : ℕ) (x : α) : ChunkList α :=
  (cl.setLogicalM index x).ret

/-- Repaired logical `removeAt` over a list of chunks, deleting logical position `index`. -/
def removeAtLogicalChunksM : List (List α) → ℕ → TimeM ℕ (List (List α))
  | [], _ => pure []
  | c :: cs, index => do
    TimeM.tick 1
    if index < c.length then
      return c.eraseIdx index :: cs
    else
      let cs' ← removeAtLogicalChunksM cs (index - c.length)
      return c :: cs'

/-- Cost-tracked repaired logical `removeAt` on a `ChunkList`. -/
def removeAtLogicalM (cl : ChunkList α) (index : ℕ) : TimeM ℕ (ChunkList α) := do
  let cs' ← removeAtLogicalChunksM cl.chunks index
  return ⟨cs', cl.chunkSize⟩

/-- Pure result of `removeAtLogicalM`. -/
def removeAtLogical (cl : ChunkList α) (index : ℕ) : ChunkList α :=
  (cl.removeAtLogicalM index).ret

/-- `getLogicalChunksM` on `[]`. -/
@[simp]
theorem getLogicalChunksM_nil (index : ℕ) :
    (getLogicalChunksM ([] : List (List α)) index) = pure none := by rfl

/-- `getLogicalChunksM` on `c :: cs`. -/
theorem getLogicalChunksM_cons (c : List α) (cs : List (List α)) (index : ℕ) :
    getLogicalChunksM (c :: cs) index =
      (do TimeM.tick 1
          if index < c.length then return c[index]?
          else getLogicalChunksM cs (index - c.length)) := by rfl

/-- Relation between `getLogicalM` and `getLogicalChunksM`. -/
theorem getLogicalM_eq (cl : ChunkList α) (index : ℕ) :
    cl.getLogicalM index = getLogicalChunksM cl.chunks index := by rfl

/-- Relation between `getLogical` and `getLogicalM`. -/
theorem getLogical_eq_ret (cl : ChunkList α) (index : ℕ) :
    cl.getLogical index = (cl.getLogicalM index).ret := by rfl

/-- `setLogicalChunksM` on `[]`. -/
@[simp]
theorem setLogicalChunksM_nil (x : α) (index : ℕ) :
    setLogicalChunksM x ([] : List (List α)) index = pure [] := by rfl

/-- `setLogicalChunksM` on `c :: cs`. -/
theorem setLogicalChunksM_cons (x : α) (c : List α) (cs : List (List α)) (index : ℕ) :
    setLogicalChunksM x (c :: cs) index =
      (do TimeM.tick 1
          if index < c.length then return c.set index x :: cs
          else do
            let cs' ← setLogicalChunksM x cs (index - c.length)
            return c :: cs') := by rfl

/-- Chunks of `setLogical`. -/
theorem chunks_setLogical (cl : ChunkList α) (index : ℕ) (x : α) :
    (cl.setLogical index x).chunks = (setLogicalChunksM x cl.chunks index).ret := by
  simp [setLogical, setLogicalM]

/-- Chunk size of `setLogical`. -/
@[simp]
theorem chunkSize_setLogical (cl : ChunkList α) (index : ℕ) (x : α) :
    (cl.setLogical index x).chunkSize = cl.chunkSize := by
  simp [setLogical, setLogicalM]

/-- Time of `setLogicalM`. -/
theorem time_setLogicalM (cl : ChunkList α) (index : ℕ) (x : α) :
    (cl.setLogicalM index x).time = (setLogicalChunksM x cl.chunks index).time := by
  simp [setLogicalM]

/-- `removeAtLogicalChunksM` on `[]`. -/
@[simp]
theorem removeAtLogicalChunksM_nil (index : ℕ) :
    removeAtLogicalChunksM ([] : List (List α)) index = pure [] := by rfl

/-- `removeAtLogicalChunksM` on `c :: cs`. -/
theorem removeAtLogicalChunksM_cons (c : List α) (cs : List (List α)) (index : ℕ) :
    removeAtLogicalChunksM (c :: cs) index =
      (do TimeM.tick 1
          if index < c.length then return c.eraseIdx index :: cs
          else do
            let cs' ← removeAtLogicalChunksM cs (index - c.length)
            return c :: cs') := by rfl

/-- Chunks of `removeAtLogical`. -/
theorem chunks_removeAtLogical (cl : ChunkList α) (index : ℕ) :
    (cl.removeAtLogical index).chunks = (removeAtLogicalChunksM cl.chunks index).ret := by
  simp [removeAtLogical, removeAtLogicalM]

/-- Chunk size of `removeAtLogical`. -/
@[simp]
theorem chunkSize_removeAtLogical (cl : ChunkList α) (index : ℕ) :
    (cl.removeAtLogical index).chunkSize = cl.chunkSize := by
  simp [removeAtLogical, removeAtLogicalM]

/-- Time of `removeAtLogicalM`. -/
theorem time_removeAtLogicalM (cl : ChunkList α) (index : ℕ) :
    (cl.removeAtLogicalM index).time = (removeAtLogicalChunksM cl.chunks index).time := by
  simp [removeAtLogicalM]

/-! ### Traversal, Insertion, Reflow, and Resizing (Sections 2.3.2, 2.4.1, and 3.2) -/

/-- Cost-tracked `size()` / `Count` traversal (Section 3.2, line 416): sums lengths across all
`C` chunks at 1 tick per chunk. -/
def sizeChunksM : List (List α) → TimeM ℕ ℕ
  | [] => pure 0
  | c :: cs => do
    TimeM.tick 1
    let rest ← sizeChunksM cs
    return c.length + rest

/-- Cost-tracked `size()` operation on a `ChunkList`. -/
def sizeM (cl : ChunkList α) : TimeM ℕ ℕ :=
  sizeChunksM cl.chunks

/-- `sizeChunksM` on `[]`. -/
@[simp]
theorem sizeChunksM_nil : sizeChunksM ([] : List (List α)) = pure 0 := by rfl

/-- `sizeChunksM` on `c :: cs`. -/
theorem sizeChunksM_cons (c : List α) (cs : List (List α)) :
    sizeChunksM (c :: cs) = (do TimeM.tick 1; let rest ← sizeChunksM cs; return c.length + rest) :=
  by rfl

/-- `sizeM` equals `sizeChunksM`. -/
theorem sizeM_eq (cl : ChunkList α) : cl.sizeM = sizeChunksM cl.chunks := by rfl

/-- Cost-tracked `getList()` traversal (Section 2.3.2, lines 240–251): visits every chunk
(1 tick per chunk) and every element within it (1 tick per element). -/
def getListChunksM : List (List α) → TimeM ℕ (List α)
  | [] => pure []
  | c :: cs => do
    TimeM.tick (1 + c.length)
    let rest ← getListChunksM cs
    return c ++ rest

/-- Cost-tracked `getList()` operation on a `ChunkList`. -/
def getListM (cl : ChunkList α) : TimeM ℕ (List α) :=
  getListChunksM cl.chunks

/-- `getListChunksM` on `[]`. -/
@[simp]
theorem getListChunksM_nil : getListChunksM ([] : List (List α)) = pure [] := by rfl

/-- `getListChunksM` on `c :: cs`. -/
theorem getListChunksM_cons (c : List α) (cs : List (List α)) :
    getListChunksM (c :: cs) =
      (do TimeM.tick (1 + c.length); let rest ← getListChunksM cs; return c ++ rest) := by rfl

/-- `getListM` equals `getListChunksM`. -/
theorem getListM_eq (cl : ChunkList α) : cl.getListM = getListChunksM cl.chunks := by rfl

/-- Cost-tracked insertion loop of `add(t)` (Section 2.4.1, lines 273–285): scans chunks
sequentially, appending `t` to the first chunk with `c.length ≠ cap`, or appending a new chunk
`[t]` if all chunks have length `cap`. Counts 1 tick per capacity check and 1 tick to create a
new chunk. -/
def addChunksM (cap : ℕ) (t : α) : List (List α) → TimeM ℕ (List (List α))
  | [] => do
    TimeM.tick 1
    return [[t]]
  | c :: cs => do
    TimeM.tick 1
    if c.length ≠ cap then
      return (c ++ [t]) :: cs
    else
      let cs' ← addChunksM cap t cs
      return c :: cs'

/-- Cost-tracked `add(t)` operation on a `ChunkList` (Section 2.4.1, lines 273–285). -/
def addM (cl : ChunkList α) (t : α) : TimeM ℕ (ChunkList α) := do
  let cs' ← addChunksM cl.chunkSize t cl.chunks
  return ⟨cs', cl.chunkSize⟩

/-- Pure result of `addM` (Section 2.4.1). -/
def add (cl : ChunkList α) (t : α) : ChunkList α :=
  (cl.addM t).ret

/-- `addChunksM` on `[]`. -/
theorem addChunksM_nil (cap : ℕ) (t : α) :
    addChunksM cap t [] = (do TimeM.tick 1; return [[t]]) := by rfl

/-- `addChunksM` on `c :: cs`. -/
theorem addChunksM_cons (cap : ℕ) (t : α) (c : List α) (cs : List (List α)) :
    addChunksM cap t (c :: cs) =
      (do TimeM.tick 1
          if c.length ≠ cap then return (c ++ [t]) :: cs
          else do
            let cs' ← addChunksM cap t cs
            return c :: cs') := by rfl

/-- Relation between `add` and `addM`. -/
theorem add_eq_ret (cl : ChunkList α) (t : α) : cl.add t = (cl.addM t).ret := by rfl

/-- Chunks of `add`. -/
theorem chunks_add (cl : ChunkList α) (t : α) :
    (cl.add t).chunks = (addChunksM cl.chunkSize t cl.chunks).ret := by
  simp [add, addM]

/-- Chunk size of `add`. -/
@[simp]
theorem chunkSize_add (cl : ChunkList α) (t : α) :
    (cl.add t).chunkSize = cl.chunkSize := by
  simp [add, addM]

/-- Time of `addM`. -/
theorem time_addM (cl : ChunkList α) (t : α) :
    (cl.addM t).time = (addChunksM cl.chunkSize t cl.chunks).time := by
  simp [addM]

/-- Cost-tracked iterative insertion helper (`foreach (var item in items) add(item)`), used in
both `setChunkSize` (Section 2.3.2, lines 234–237) and `sort` (Section 2.4.4, lines 377–379). -/
def addAllM : ChunkList α → List α → TimeM ℕ (ChunkList α)
  | cl, [] => pure cl
  | cl, x :: xs => do
    let cl' ← cl.addM x
    addAllM cl' xs

/-- Cost-tracked reflow of `items` into an initially empty Chunk List of capacity `cap`. -/
def reflowM (cap : ℕ) (items : List α) : TimeM ℕ (ChunkList α) :=
  addAllM (empty cap) items

/-- Pure result of `reflowM`. -/
def reflow (cap : ℕ) (items : List α) : ChunkList α :=
  (reflowM cap items).ret

/-- `addAllM` on `[]`. -/
@[simp]
theorem addAllM_nil (cl : ChunkList α) : addAllM cl [] = pure cl := by rfl

/-- `addAllM` on `x :: xs`. -/
theorem addAllM_cons (cl : ChunkList α) (x : α) (xs : List α) :
    addAllM cl (x :: xs) = (do let cl' ← cl.addM x; addAllM cl' xs) := by rfl

/-- Relation between `reflowM` and `addAllM`. -/
theorem reflowM_eq (cap : ℕ) (items : List α) :
    reflowM cap items = addAllM (empty cap) items := by rfl

/-- Relation between `reflow` and `reflowM`. -/
theorem reflow_eq_ret (cap : ℕ) (items : List α) :
    reflow cap items = (reflowM cap items).ret := by rfl

/-- Cost-tracked `setChunkSize(newChunkSize)` (Section 2.3.2, lines 222–239): if
`newChunkSize > chunkSize`, updates `chunkSize` in 1 step; otherwise extracts `getList()`,
clears, and reflows all elements into capacity `newChunkSize`. -/
def setChunkSizeM (cl : ChunkList α) (newChunkSize : ℕ) : TimeM ℕ (ChunkList α) :=
  if cl.chunkSize < newChunkSize then do
    TimeM.tick 1
    return ⟨cl.chunks, newChunkSize⟩
  else do
    let items ← cl.getListM
    reflowM newChunkSize items

/-- Pure result of `setChunkSizeM` (Section 2.3.2). -/
def setChunkSize (cl : ChunkList α) (newChunkSize : ℕ) : ChunkList α :=
  (cl.setChunkSizeM newChunkSize).ret

/-- `setChunkSizeM` when growing (`cl.chunkSize < newChunkSize`). -/
theorem setChunkSizeM_of_lt (cl : ChunkList α) {newChunkSize : ℕ}
    (h : cl.chunkSize < newChunkSize) :
    cl.setChunkSizeM newChunkSize = (do TimeM.tick 1; return ⟨cl.chunks, newChunkSize⟩) := by
  rw [setChunkSizeM, ite_eq_left h]

/-- `setChunkSizeM` when shrinking or keeping size (`newChunkSize ≤ cl.chunkSize`). -/
theorem setChunkSizeM_of_le (cl : ChunkList α) {newChunkSize : ℕ}
    (h : newChunkSize ≤ cl.chunkSize) :
    cl.setChunkSizeM newChunkSize = (do let items ← cl.getListM; reflowM newChunkSize items) := by
  rw [setChunkSizeM, ite_eq_right (Nat.not_lt.mpr h)]

/-- Relation between `setChunkSize` and `setChunkSizeM`. -/
theorem setChunkSize_eq_ret (cl : ChunkList α) (newChunkSize : ℕ) :
    cl.setChunkSize newChunkSize = (cl.setChunkSizeM newChunkSize).ret := by rfl

/-! ### Binary Search, Removal, Concurrency, Searching, and Sorting (Sections 2.4.2–2.4.4) -/

/-- Threshold predicate `c[m] < t` on a chunk `c`, antitone on `[0, c.length)` when sorted. -/
def chunkLtTarget [LinearOrder α] (c : List α) (t : α) (m : ℕ) : Bool :=
  match c[m]? with
  | some x => decide (x < t)
  | none => false

/-- Equation for `chunkLtTarget` at an in-bounds index. -/
theorem chunkLtTarget_of_lt [LinearOrder α] (c : List α) (t : α) {m : ℕ} (hm : m < c.length) :
    chunkLtTarget c t m = decide (c[m] < t) := by
  simp [chunkLtTarget, List.getElem?_eq_getElem hm]

/-- Binary search within a single chunk built on `Cslib.Algorithms.Lean.lowerBound`
(modeling `currentList.BinarySearch(t)` in Section 2.4.2, line 306). -/
def chunkBinarySearch [LinearOrder α] (c : List α) (t : α) : Option ℕ :=
  let k := lowerBound (chunkLtTarget c t) 0 c.length
  match c[k]? with
  | some x => if x = t then some k else none
  | none => none

/-- Formula for `chunkBinarySearch`. -/
theorem chunkBinarySearch_eq [LinearOrder α] (c : List α) (t : α) :
    chunkBinarySearch c t =
      let k := lowerBound (chunkLtTarget c t) 0 c.length
      match c[k]? with
      | some x => if x = t then some k else none
      | none => none := by rfl

/-- Query-model binary search on a chunk of length `n` via `Cslib.Query.lowerBoundQ`
(`CslibFrontier.Algorithms.Lean.Query.BinarySearch`). -/
def chunkBinarySearchQ (n : ℕ) : FreeM ProbeQuery ℕ :=
  lowerBoundQ 0 n

/-- `chunkBinarySearchQ` delegates directly to `Cslib.Query.lowerBoundQ 0 n`. -/
theorem chunkBinarySearchQ_eq (n : ℕ) : chunkBinarySearchQ n = lowerBoundQ 0 n := by rfl

/-- Sequential / atomic-break chunk-list helper for `remove(t)` (Section 2.4.2, lines 301–313):
runs `chunkBinarySearch` on each chunk and deletes the first match found. -/
def removeSeqChunks [LinearOrder α] (t : α) : List (List α) → List (List α)
  | [] => []
  | c :: cs =>
    match chunkBinarySearch c t with
    | some idx => c.eraseIdx idx :: cs
    | none => c :: removeSeqChunks t cs

/-- Sequential / atomic-break semantics of `remove(t)` (Section 2.4.2, lines 301–313). -/
def removeSeq [LinearOrder α] (cl : ChunkList α) (t : α) : ChunkList α :=
  ⟨removeSeqChunks t cl.chunks, cl.chunkSize⟩

/-- `removeSeqChunks` on `[]`. -/
@[simp]
theorem removeSeqChunks_nil [LinearOrder α] (t : α) :
    removeSeqChunks t ([] : List (List α)) = [] := by rfl

/-- `removeSeqChunks` on `c :: cs`. -/
theorem removeSeqChunks_cons [LinearOrder α] (t : α) (c : List α) (cs : List (List α)) :
    removeSeqChunks t (c :: cs) =
      match chunkBinarySearch c t with
      | some idx => c.eraseIdx idx :: cs
      | none => c :: removeSeqChunks t cs := by rfl

/-- Chunks of `removeSeq`. -/
theorem chunks_removeSeq [LinearOrder α] (cl : ChunkList α) (t : α) :
    (cl.removeSeq t).chunks = removeSeqChunks t cl.chunks := by rfl

/-- Chunk size of `removeSeq`. -/
@[simp]
theorem chunkSize_removeSeq [LinearOrder α] (cl : ChunkList α) (t : α) :
    (cl.removeSeq t).chunkSize = cl.chunkSize := by rfl

/-- Non-deterministic concurrent semantics of `Parallel.ForEach` + `state.Break()` in `remove(t)`
(Section 2.4.2, lines 301–313). Without cross-thread mutual exclusion, if at least one chunk
matches `t` under `chunkBinarySearch`, any nonempty subset of matching chunks may execute
`RemoveAt` before `state.Break()` halts remaining threads; if no chunk matches, the list is
unchanged. -/
def ConcurrentRemoveOutcome [LinearOrder α] (cl : ChunkList α) (t : α)
    (cl' : ChunkList α) : Prop :=
  cl'.chunkSize = cl.chunkSize ∧
    cl'.chunks.length = cl.chunks.length ∧
    ∃ mask : List Bool,
      mask.length = cl.chunks.length ∧
      (∀ i (hi : i < cl.chunks.length),
        (mask[i]? = some true →
          ∃ idx, chunkBinarySearch (cl.chunks[i]'hi) t = some idx ∧
            cl'.chunks[i]? = some ((cl.chunks[i]'hi).eraseIdx idx)) ∧
        (mask[i]? = some false → cl'.chunks[i]? = some (cl.chunks[i]'hi))) ∧
      ((∃ c ∈ cl.chunks, (chunkBinarySearch c t).isSome) → true ∈ mask)

/-- Characterization of `ConcurrentRemoveOutcome`. -/
theorem concurrentRemoveOutcome_iff [LinearOrder α] (cl : ChunkList α) (t : α)
    (cl' : ChunkList α) :
    ConcurrentRemoveOutcome cl t cl' ↔
      cl'.chunkSize = cl.chunkSize ∧
      cl'.chunks.length = cl.chunks.length ∧
      ∃ mask : List Bool,
        mask.length = cl.chunks.length ∧
        (∀ i (hi : i < cl.chunks.length),
          (mask[i]? = some true →
            ∃ idx, chunkBinarySearch (cl.chunks[i]'hi) t = some idx ∧
              cl'.chunks[i]? = some ((cl.chunks[i]'hi).eraseIdx idx)) ∧
          (mask[i]? = some false → cl'.chunks[i]? = some (cl.chunks[i]'hi))) ∧
        ((∃ c ∈ cl.chunks, (chunkBinarySearch c t).isSome) → true ∈ mask) := by rfl

/-- Cost-tracked single-chunk removal of all occurrences of `t` (Section 2.4.2, lines 317–330),
inspecting every element in the chunk (1 tick per equality test). -/
def removeAllChunkM [DecidableEq α] (t : α) : List α → TimeM ℕ (List α)
  | [] => pure []
  | x :: xs => do
    TimeM.tick 1
    let rest ← removeAllChunkM t xs
    if x = t then return rest else return x :: rest

/-- Cost-tracked `removeAll` across all chunks (Section 2.4.2, lines 317–330). -/
def removeAllChunksM [DecidableEq α] (t : α) : List (List α) → TimeM ℕ (List (List α))
  | [] => pure []
  | c :: cs => do
    let c' ← removeAllChunkM t c
    let cs' ← removeAllChunksM t cs
    return c' :: cs'

/-- Cost-tracked `removeAll(t)` operation on a `ChunkList` (Section 2.4.2, lines 317–330). -/
def removeAllM [DecidableEq α] (cl : ChunkList α) (t : α) : TimeM ℕ (ChunkList α) := do
  let cs' ← removeAllChunksM t cl.chunks
  return ⟨cs', cl.chunkSize⟩

/-- Pure result of `removeAllM` (Section 2.4.2). -/
def removeAll [DecidableEq α] (cl : ChunkList α) (t : α) : ChunkList α :=
  (cl.removeAllM t).ret

/-- `removeAllChunkM` on `[]`. -/
@[simp]
theorem removeAllChunkM_nil [DecidableEq α] (t : α) :
    removeAllChunkM t ([] : List α) = pure [] := by rfl

/-- `removeAllChunkM` on `x :: xs`. -/
theorem removeAllChunkM_cons [DecidableEq α] (t x : α) (xs : List α) :
    removeAllChunkM t (x :: xs) =
      (do TimeM.tick 1
          let rest ← removeAllChunkM t xs
          if x = t then return rest else return x :: rest) := by rfl

/-- `removeAllChunksM` on `[]`. -/
@[simp]
theorem removeAllChunksM_nil [DecidableEq α] (t : α) :
    removeAllChunksM t ([] : List (List α)) = pure [] := by rfl

/-- `removeAllChunksM` on `c :: cs`. -/
theorem removeAllChunksM_cons [DecidableEq α] (t : α) (c : List α) (cs : List (List α)) :
    removeAllChunksM t (c :: cs) =
      (do let c' ← removeAllChunkM t c
          let cs' ← removeAllChunksM t cs
          return c' :: cs') := by rfl

/-- Chunks of `removeAll`. -/
theorem chunks_removeAll [DecidableEq α] (cl : ChunkList α) (t : α) :
    (cl.removeAll t).chunks = (removeAllChunksM t cl.chunks).ret := by
  simp [removeAll, removeAllM]

/-- Chunk size of `removeAll`. -/
@[simp]
theorem chunkSize_removeAll [DecidableEq α] (cl : ChunkList α) (t : α) :
    (cl.removeAll t).chunkSize = cl.chunkSize := by
  simp [removeAll, removeAllM]

/-- Time of `removeAllM`. -/
theorem time_removeAllM [DecidableEq α] (cl : ChunkList α) (t : α) :
    (cl.removeAllM t).time = (removeAllChunksM t cl.chunks).time := by
  simp [removeAllM]

/-- Apply a chunk-local transformation `f` to chunk index `i` (modeling a single worker thread
operating on chunk `i` in `Parallel.ForEach`, Section 2.2, line 144). -/
def applyChunkAt (f : List α → List α) (cs : List (List α)) (i : ℕ) : List (List α) :=
  match cs[i]? with
  | some c => cs.set i (f c)
  | none => cs

/-- Apply `applyChunkAt f` along an arbitrary thread schedule `order : List ℕ`. -/
def runChunkSchedule (f : List α → List α) (cs : List (List α)) (order : List ℕ) :
    List (List α) :=
  order.foldl (applyChunkAt f) cs

/-- Equation for `applyChunkAt` at an in-bounds index. -/
theorem applyChunkAt_of_lt (f : List α → List α) (cs : List (List α)) {i : ℕ}
    (hi : i < cs.length) :
    applyChunkAt f cs i = cs.set i (f (cs[i]'hi)) := by
  simp [applyChunkAt, List.getElem?_eq_getElem hi]

/-- `applyChunkAt` is a no-op at an out-of-bounds index. -/
theorem applyChunkAt_of_ge (f : List α → List α) (cs : List (List α)) {i : ℕ}
    (hi : cs.length ≤ i) :
    applyChunkAt f cs i = cs := by
  simp [applyChunkAt, List.getElem?_eq_none hi]

/-- Length is preserved by `applyChunkAt`. -/
@[simp]
theorem length_applyChunkAt (f : List α → List α) (cs : List (List α)) (i : ℕ) :
    (applyChunkAt f cs i).length = cs.length := by
  unfold applyChunkAt
  cases h : cs[i]? <;> simp

/-- `runChunkSchedule` on `[]`. -/
@[simp]
theorem runChunkSchedule_nil (f : List α → List α) (cs : List (List α)) :
    runChunkSchedule f cs [] = cs := by rfl

/-- `runChunkSchedule` on `i :: is`. -/
theorem runChunkSchedule_cons (f : List α → List α) (cs : List (List α)) (i : ℕ)
    (is : List ℕ) :
    runChunkSchedule f cs (i :: is) = runChunkSchedule f (applyChunkAt f cs i) is := by rfl

/-- `runChunkSchedule` distributes over list append. -/
theorem runChunkSchedule_append (f : List α → List α) (cs : List (List α)) (o₁ o₂ : List ℕ) :
    runChunkSchedule f cs (o₁ ++ o₂) = runChunkSchedule f (runChunkSchedule f cs o₁) o₂ := by
  simp [runChunkSchedule, List.foldl_append]

/-- Cost-tracked element search within a single chunk (Section 2.4.3, lines 341–358): checks
elements sequentially, ticking 1 per equality comparison and stopping upon match. -/
def containsChunkM [DecidableEq α] (t : α) : List α → TimeM ℕ Bool
  | [] => pure false
  | x :: xs => do
    TimeM.tick 1
    if x = t then
      return true
    else
      containsChunkM t xs

/-- Cost-tracked search across chunks (Section 2.4.3, lines 341–358). -/
def containsChunksM [DecidableEq α] (t : α) : List (List α) → TimeM ℕ Bool
  | [] => pure false
  | c :: cs => do
    let found ← containsChunkM t c
    if found then
      return true
    else
      containsChunksM t cs

/-- Cost-tracked `contains(t)` operation on a `ChunkList` (Section 2.4.3, lines 341–358). -/
def containsM [DecidableEq α] (cl : ChunkList α) (t : α) : TimeM ℕ Bool :=
  containsChunksM t cl.chunks

/-- Pure Boolean result of `containsM` (Section 2.4.3). -/
def contains [DecidableEq α] (cl : ChunkList α) (t : α) : Bool :=
  (cl.containsM t).ret

/-- `containsChunkM` on `[]`. -/
@[simp]
theorem containsChunkM_nil [DecidableEq α] (t : α) :
    containsChunkM t ([] : List α) = pure false := by rfl

/-- `containsChunkM` on `x :: xs`. -/
theorem containsChunkM_cons [DecidableEq α] (t x : α) (xs : List α) :
    containsChunkM t (x :: xs) =
      (do TimeM.tick 1; if x = t then return true else containsChunkM t xs) := by rfl

/-- `containsChunksM` on `[]`. -/
@[simp]
theorem containsChunksM_nil [DecidableEq α] (t : α) :
    containsChunksM t ([] : List (List α)) = pure false := by rfl

/-- `containsChunksM` on `c :: cs`. -/
theorem containsChunksM_cons [DecidableEq α] (t : α) (c : List α) (cs : List (List α)) :
    containsChunksM t (c :: cs) =
      (do let found ← containsChunkM t c
          if found then return true else containsChunksM t cs) := by rfl

/-- Relation between `containsM` and `containsChunksM`. -/
theorem containsM_eq [DecidableEq α] (cl : ChunkList α) (t : α) :
    cl.containsM t = containsChunksM t cl.chunks := by rfl

/-- Relation between `contains` and `containsM`. -/
theorem contains_eq_ret [DecidableEq α] (cl : ChunkList α) (t : α) :
    cl.contains t = (cl.containsM t).ret := by rfl

/-- Cost-tracked `sort()` operation (Section 2.4.4, lines 373–380): flattens chunks via
`getListM`, sorts via `Cslib.Algorithms.Lean.TimeM.mergeSort` (an `O(M log M)` comparison sort
modeling C#'s IntroSort), clears the structure, and reflows all items via `reflowM`. -/
def sortM {β : Type} [LinearOrder β] (cl : ChunkList β) : TimeM ℕ (ChunkList β) := do
  let items ← cl.getListM
  let sorted ← TimeM.mergeSort items
  reflowM cl.chunkSize sorted

/-- Pure result of `sortM` (Section 2.4.4). -/
def sort {β : Type} [LinearOrder β] (cl : ChunkList β) : ChunkList β :=
  (cl.sortM).ret

/-- Equation for `sortM`. -/
theorem sortM_eq {β : Type} [LinearOrder β] (cl : ChunkList β) :
    cl.sortM =
      (do let items ← cl.getListM
          let sorted ← TimeM.mergeSort items
          reflowM cl.chunkSize sorted) := by rfl

/-- Relation between `sort` and `sortM`. -/
theorem sort_eq_ret {β : Type} [LinearOrder β] (cl : ChunkList β) :
    cl.sort = (cl.sortM).ret := by rfl

end ChunkList

/-! ### Parallel Makespan and Chunk-Probe Query Models (Section 3 & Appendix) -/

/-- Ceiling-division parallel makespan `⌈work / P⌉` for scheduling `work` unit tasks across `P`
processors (Section 3.1, line 393). -/
def parallelMakespan (P work : ℕ) : ℕ :=
  (work + P - 1) / P

/-- Formula for `parallelMakespan`. -/
theorem parallelMakespan_eq (P work : ℕ) : parallelMakespan P work = (work + P - 1) / P := by rfl

/-- Parallel makespan for `C` chunks each taking `perChunkCost` steps across `P` processors:
`⌈C / P⌉ * perChunkCost`. -/
def chunkParallelMakespan (P C perChunkCost : ℕ) : ℕ :=
  parallelMakespan P C * perChunkCost

/-- Formula for `chunkParallelMakespan`. -/
theorem chunkParallelMakespan_eq (P C perChunkCost : ℕ) :
    chunkParallelMakespan P C perChunkCost = parallelMakespan P C * perChunkCost := by rfl

/-- Chunk-probe query signature for modeling any deterministic algorithm that searches `C`
independently sorted chunks by querying whether chunk `j` contains the target element. -/
inductive ChunkProbeQuery : Type → Type where
  /-- Query whether chunk `j` contains the target element. -/
  | probeChunk (j : ℕ) : ChunkProbeQuery Bool

/-- Build a `ChunkProbeQuery` oracle from a Boolean indicator `f : ℕ → Bool`. -/
def ChunkProbeQuery.oracleOf (f : ℕ → Bool) : {ι : Type} → ChunkProbeQuery ι → ι
  | _, .probeChunk j => f j

/-- Evaluation of `ChunkProbeQuery.oracleOf`. -/
@[simp]
theorem ChunkProbeQuery.oracleOf_probeChunk (f : ℕ → Bool) (j : ℕ) :
    ChunkProbeQuery.oracleOf f (.probeChunk j) = f j := by rfl

/-- An algorithm `alg : FreeM ChunkProbeQuery Bool` decides membership across `C` unordered chunks
if it returns `true` iff at least one chunk index `j < C` tests `true`. -/
def DecidesChunkMembership (C : ℕ) (alg : FreeM ChunkProbeQuery Bool) : Prop :=
  ∀ f : ℕ → Bool,
    alg.eval (ChunkProbeQuery.oracleOf f) = true ↔ ∃ j < C, f j = true

/-- Characterization of `DecidesChunkMembership`. -/
theorem decidesChunkMembership_iff (C : ℕ) (alg : FreeM ChunkProbeQuery Bool) :
    DecidesChunkMembership C alg ↔
      ∀ f : ℕ → Bool, alg.eval (ChunkProbeQuery.oracleOf f) = true ↔ ∃ j < C, f j = true := by
  rfl

end Papers.arxiv_2101_00172

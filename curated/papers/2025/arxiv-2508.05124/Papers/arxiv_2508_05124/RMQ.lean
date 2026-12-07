module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Solon P. Pissis, "Text Indexing and Pattern
   Matching with Ephemeral Edits", arXiv:2508.05124, https://arxiv.org/abs/2508.05124. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_05124.RMQMicro

/-!
# Linear-Space `O(1)`-Query Range Minimum / Maximum Queries and 3-Sided Reporting

Self-contained deterministic `O(n)`-preprocessing, `O(n)`-space, `O(1)`-query Range Minimum Query
(RmQ) and Range Maximum Query (RMQ) data structures via Fischer–Heun monotone-stack Cartesian
signatures (`RMQMicro`) and block sparse tables, together with recursive `O(1 + Occ)` 3-sided range
reporting (`reportLe`, `reportGe`) used for Type 1 and Type 2 occurrences in `arXiv:2508.05124`.

## Main definitions

* `RMQIndex`, `buildRMQ`, `queryRMQ`: `O(n)`-space/build, `O(1)`-query RmQ on `Array ℕ`.
* `RMaxQIndex`, `buildRMaxQ`, `queryRMaxQ`: symmetric `O(n)`-space/build, `O(1)`-query RMQ.
* `reportLe`, `reportGe`: 3-sided range reporting returning all indices `k ∈ [l, r]` with
  `A[k] ≤ bound` or `bound ≤ A[k]` in `O(1 + Occ)` worst-case steps.

## Main results

* `buildRMQ_spec`, `queryRMQ_spec`: exact argmin correctness, `O(n)` space/build, `O(1)` query.
* `buildRMaxQ_spec`, `queryRMaxQ_spec`: symmetric argmax correctness and bounds.
* `reportLe_spec`, `reportGe_spec`: exact duplicate-free reporting in `O(1 + Occ)` steps.
-/

public section

namespace Papers.arxiv_2508_05124

/-! ## Log2 Table & Block Sparse Table (`O(n)` Steps & Space) -/

/-- Build `log2Tbl` of size `m + 1` where `log2Tbl[k] = Nat.log 2 k` in `O(m)` steps. -/
private def buildLog2Loop (m k : ℕ) (acc : Array ℕ) : CostM (Array ℕ) :=
  if k ≤ m then
    let v := if k ≤ 1 then 0 else acc.getD (k / 2) 0 + 1
    (buildLog2Loop m (k + 1) (acc.push v)).bind fun out => CostM.charge 3 out
  else
    CostM.charge 1 acc
termination_by m + 1 - k

private def buildLog2Tbl (m : ℕ) : CostM (Array ℕ) :=
  buildLog2Loop m 0 #[]

private theorem buildLog2Loop_spec (m : ℕ) :
    ∀ (k : ℕ) (acc : Array ℕ), k ≤ m + 1 → acc.size = k →
      (∀ j < k, acc.getD j 0 = Nat.log 2 j) →
      let res := buildLog2Loop m k acc
      res.val.size = m + 1 ∧
      res.cost ≤ 3 * (m + 1 - k) + 1 ∧
      ∀ j ≤ m, res.val.getD j 0 = Nat.log 2 j := by
  intro k
  induction hrem : m + 1 - k generalizing k with
  | zero =>
    intro acc hk hsz hprev
    have hkeq : k = m + 1 := by omega
    subst hkeq
    rw [buildLog2Loop]
    simp only [show ¬(m + 1 ≤ m) by omega, ↓reduceIte, CostM.val_charge, CostM.cost_charge]
    exact ⟨hsz, by omega, fun j hj => hprev j (by omega)⟩
  | succ r ih =>
    intro acc hk hsz hprev
    have hkle : k ≤ m := by omega
    rw [buildLog2Loop]
    simp only [hkle, ↓reduceIte, CostM.val_bind, CostM.val_charge,
      CostM.cost_bind, CostM.cost_charge]
    set v := if k ≤ 1 then 0 else acc.getD (k / 2) 0 + 1
    have hv : v = Nat.log 2 k := by
      by_cases hk1 : k ≤ 1
      · simp only [v, hk1, ↓reduceIte]
        rcases k with _ | _ | k
        · simp
        · simp
        · omega
      · simp only [v, hk1, ↓reduceIte]
        rw [hprev (k / 2) (by omega), ← Nat.log_of_one_lt_of_le (by omega) (show 2 ≤ k by omega)]
    have hprev' : ∀ j < k + 1, (acc.push v).getD j 0 = Nat.log 2 j := by
      intro j hj
      by_cases hjk : j < k
      · rw [array_getD_push_lt acc v 0 (by omega)]; exact hprev j hjk
      · have hjeq : j = k := by omega
        subst hjeq
        rw [array_getD_push_eq acc v 0 hsz.symm, hv]
    obtain ⟨hsz', hcost', hval'⟩ :=
      ih (k + 1) (by omega) (acc.push v) (by omega) (by rw [Array.size_push, hsz]) hprev'
    exact ⟨hsz', by omega, hval'⟩

/-- Pick the index with smaller value in `A` (ties broken left). -/
@[expose] def minIdx (A : Array ℕ) (i j : ℕ) : ℕ :=
  if A.getD i 0 ≤ A.getD j 0 then i else j

private theorem minIdx_spec (A : Array ℕ) (i j : ℕ) :
    (minIdx A i j = i ∨ minIdx A i j = j) ∧
    A.getD (minIdx A i j) 0 ≤ A.getD i 0 ∧
    A.getD (minIdx A i j) 0 ≤ A.getD j 0 := by
  unfold minIdx
  split_ifs with h
  · exact ⟨Or.inl rfl, le_rfl, h⟩
  · exact ⟨Or.inr rfl, by omega, le_rfl⟩

/-- Build one row of the sparse table from the previous row in `O(nb)` steps. -/
private def buildSparseRow (A : Array ℕ) (prev : Array ℕ) (nb step bi : ℕ) (acc : Array ℕ) :
    CostM (Array ℕ) :=
  if bi < nb then
    let v :=
      if bi + step < nb then minIdx A (prev.getD bi 0) (prev.getD (bi + step) 0)
      else prev.getD bi 0
    (buildSparseRow A prev nb step (bi + 1) (acc.push v)).bind fun out => CostM.charge 4 out
  else
    CostM.charge 1 acc
termination_by nb - bi

private theorem buildSparseRow_spec (A : Array ℕ) (prev : Array ℕ) (nb step : ℕ) :
    ∀ (bi : ℕ) (acc : Array ℕ), bi ≤ nb → acc.size = bi →
      (∀ j < bi, acc.getD j 0 =
        if j + step < nb then minIdx A (prev.getD j 0) (prev.getD (j + step) 0)
        else prev.getD j 0) →
      let res := buildSparseRow A prev nb step bi acc
      res.val.size = nb ∧
      res.cost ≤ 4 * (nb - bi) + 1 ∧
      ∀ j < nb, res.val.getD j 0 =
        if j + step < nb then minIdx A (prev.getD j 0) (prev.getD (j + step) 0)
        else prev.getD j 0 := by
  intro bi
  induction hrem : nb - bi generalizing bi with
  | zero =>
    intro acc hbi hsz hprev
    have heq : bi = nb := by omega
    subst heq
    rw [buildSparseRow]
    simp only [lt_irrefl, ↓reduceIte, CostM.val_charge, CostM.cost_charge]
    exact ⟨hsz, by omega, hprev⟩
  | succ r ih =>
    intro acc hbi hsz hprev
    have hilt : bi < nb := by omega
    rw [buildSparseRow]
    simp only [hilt, ↓reduceIte, CostM.val_bind, CostM.val_charge,
      CostM.cost_bind, CostM.cost_charge]
    set v :=
      if bi + step < nb then minIdx A (prev.getD bi 0) (prev.getD (bi + step) 0)
      else prev.getD bi 0
    have hprev' : ∀ j < bi + 1, (acc.push v).getD j 0 =
        if j + step < nb then minIdx A (prev.getD j 0) (prev.getD (j + step) 0)
        else prev.getD j 0 := by
      intro j hj
      by_cases hjb : j < bi
      · rw [array_getD_push_lt acc v 0 (by omega)]; exact hprev j hjb
      · have hjeq : j = bi := by omega
        subst hjeq
        rw [array_getD_push_eq acc v 0 hsz.symm]
    obtain ⟨hsz', hcost', hval'⟩ :=
      ih (bi + 1) (by omega) (acc.push v) (by omega) (by rw [Array.size_push, hsz]) hprev'
    exact ⟨hsz', by omega, hval'⟩

/-- Build all `levels` rows of the block sparse table starting from `row0 = blockArgmin`. -/
private def buildSparseLoop (A : Array ℕ) (nb levels k : ℕ) (prev : Array ℕ)
    (acc : Array (Array ℕ)) : CostM (Array (Array ℕ)) :=
  if k < levels then
    (buildSparseRow A prev nb (2 ^ (k - 1)) 0 #[]).bind fun row =>
      (buildSparseLoop A nb levels (k + 1) row (acc.push row)).bind fun out => CostM.charge 2 out
  else
    CostM.charge 1 acc
termination_by levels - k

/-- Invariant for sparse table row `k`. -/
private def SparseRowInv (A : Array ℕ) (b nb k : ℕ) (row : Array ℕ) : Prop :=
  row.size = nb ∧
  ∀ bi, bi + 2 ^ k ≤ nb →
    let m := row.getD bi 0
    bi * b ≤ m ∧ m < min A.size ((bi + 2 ^ k) * b) ∧
    ∀ t, bi * b ≤ t → t < min A.size ((bi + 2 ^ k) * b) → A.getD m 0 ≤ A.getD t 0

private theorem buildSparseLoop_spec (A : Array ℕ) (b nb levels : ℕ) :
    ∀ (k : ℕ) (prev : Array ℕ) (acc : Array (Array ℕ)),
      1 ≤ k → k ≤ levels → acc.size = k →
      SparseRowInv A b nb (k - 1) prev →
      (∀ r < k, SparseRowInv A b nb r (acc.getD r #[])) →
      let res := buildSparseLoop A nb levels k prev acc
      res.val.size = levels ∧
      res.cost ≤ (4 * nb + 3) * (levels - k) + 1 ∧
      ∀ r < levels, SparseRowInv A b nb r (res.val.getD r #[]) := by
  intro k
  induction hrem : levels - k generalizing k with
  | zero =>
    intro prev acc _ _ hsz _ hall
    have hkeq : k = levels := by omega
    subst hkeq
    rw [buildSparseLoop]
    simp only [lt_irrefl, ↓reduceIte, CostM.val_charge, CostM.cost_charge]
    exact ⟨hsz, by omega, hall⟩
  | succ rem ih =>
    intro prev acc hk1 hkle hsz hprev hall
    have hklt : k < levels := by omega
    rw [buildSparseLoop]
    simp only [hklt, ↓reduceIte, CostM.val_bind, CostM.val_charge,
      CostM.cost_bind, CostM.cost_charge]
    set rowRes := buildSparseRow A prev nb (2 ^ (k - 1)) 0 #[]
    obtain ⟨hrow_sz, hrow_cost, hrow_val⟩ :=
      buildSparseRow_spec A prev nb (2 ^ (k - 1)) 0 #[] (Nat.zero_le _) rfl (fun _ h => by omega)
    have hrow_inv : SparseRowInv A b nb k rowRes.val := by
      refine ⟨hrow_sz, fun bi hbi => ?_⟩
      have hpow : 2 ^ k = 2 ^ (k - 1) + 2 ^ (k - 1) := by
        have hk' : k = (k - 1) + 1 := by omega
        conv_lhs => rw [hk', Nat.pow_succ]
        omega
      have h2pos : 0 < 2 ^ (k - 1) := Nat.pow_pos (by omega)
      have hbi_lt : bi < nb := by omega
      have hmid_lt : bi + 2 ^ (k - 1) < nb := by omega
      have hget := hrow_val bi hbi_lt
      simp only [hmid_lt, ↓reduceIte] at hget
      dsimp only
      rw [hget]
      obtain ⟨hL1, hL2, hL3⟩ := hprev.2 bi (by omega)
      obtain ⟨hR1, hR2, hR3⟩ := hprev.2 (bi + 2 ^ (k - 1)) (by omega)
      obtain ⟨hpick, hleL, hleR⟩ :=
        minIdx_spec A (prev.getD bi 0) (prev.getD (bi + 2 ^ (k - 1)) 0)
      have hbound_le : (bi + 2 ^ (k - 1)) * b ≤ (bi + 2 ^ k) * b :=
        Nat.mul_le_mul_right b (by omega)
      have hbound_eq : (bi + 2 ^ (k - 1) + 2 ^ (k - 1)) * b = (bi + 2 ^ k) * b := by
        congr 1; omega
      refine ⟨?_, ?_, ?_⟩
      · rcases hpick with h | h <;> rw [h]
        · exact hL1
        · have : bi * b ≤ (bi + 2 ^ (k - 1)) * b := Nat.mul_le_mul_right b (by omega)
          omega
      · rcases hpick with h | h <;> rw [h]
        · omega
        · rw [hbound_eq] at hR2; exact hR2
      · intro t ht1 ht2
        by_cases htmid : t < (bi + 2 ^ (k - 1)) * b
        · exact le_trans hleL (hL3 t ht1 (by omega))
        · rw [hbound_eq] at hR3
          exact le_trans hleR (hR3 t (by omega) ht2)
    have hall' : ∀ r < k + 1, SparseRowInv A b nb r ((acc.push rowRes.val).getD r #[]) := by
      intro r hr
      by_cases hrk : r < k
      · rw [array_getD_push_lt acc rowRes.val #[] (by omega)]; exact hall r hrk
      · have hreq : r = k := by omega
        subst hreq
        rw [array_getD_push_eq acc rowRes.val #[] hsz.symm]; exact hrow_inv
    obtain ⟨hsz', hcost', hall_out⟩ :=
      ih (k + 1) (by omega) rowRes.val (acc.push rowRes.val) (by omega) (by omega)
        (by rw [Array.size_push, hsz]) (by simpa only [Nat.add_sub_cancel] using hrow_inv)
        hall'
    have hmul : (4 * nb + 3) * (rem + 1) = (4 * nb + 3) + (4 * nb + 3) * rem := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    refine ⟨hsz', ?_, hall_out⟩
    simp only [Nat.sub_zero] at hrow_cost
    change (buildSparseRow A prev nb (2 ^ (k - 1)) 0 #[]).cost +
      ((buildSparseLoop A nb levels (k + 1) rowRes.val
        (acc.push rowRes.val)).cost + 2) ≤ (4 * nb + 3) * (rem + 1) + 1
    omega

/-! ## `RMQIndex`: Linear-Space `O(1)`-Query Range Minimum Query Structure -/

/-- Linear-space (`O(n)` words), constant-query (`O(1)` worst-case steps) Range Minimum Query
data structure over `Array ℕ`. -/
@[ext] structure RMQIndex where
  /-- Underlying input array `A`. -/
  arr : Array ℕ
  /-- Micro-block size `b = max 1 (⌊log₂(n+2)/4⌋)`. -/
  blockSize : ℕ
  /-- Number of blocks `⌈n / b⌉`. -/
  numBlocks : ℕ
  /-- Cartesian signature `blockSig[bi] < 4^b` of each block `bi`. -/
  blockSig : Array ℕ
  /-- Global argmin index `blockArgmin[bi]` within each block `bi`. -/
  blockArgmin : Array ℕ
  /-- Precomputed Four-Russians table `microTbl[sig][i * b + j]` for `sig < 4^b`. -/
  microTbl : Array (Array ℕ)
  /-- Block-level sparse table `sparseTbl[k][bi]` covering `2^k` consecutive blocks. -/
  sparseTbl : Array (Array ℕ)
  /-- Precomputed floor-log₂ table `log2Tbl[k] = ⌊log₂ k⌋` for `k ≤ numBlocks`. -/
  log2Tbl : Array ℕ
  deriving Repr

/-- Total word-space consumption of an `RMQIndex`. -/
@[expose] def RMQIndex.wordSpace (idx : RMQIndex) : ℕ :=
  idx.arr.size + idx.blockSig.size + idx.blockArgmin.size +
  idx.microTbl.foldl (fun acc a => acc + a.size + 1) 0 +
  idx.sparseTbl.foldl (fun acc a => acc + a.size + 1) 0 +
  idx.log2Tbl.size + 4

/-- Validity invariant of an `RMQIndex` for input array `A`. -/
def RMQIndex.Valid (idx : RMQIndex) (A : Array ℕ) : Prop :=
  idx.arr = A ∧
  0 < idx.blockSize ∧
  idx.numBlocks = (A.size + idx.blockSize - 1) / idx.blockSize ∧
  idx.blockSig.size = idx.numBlocks ∧
  idx.blockArgmin.size = idx.numBlocks ∧
  idx.sparseTbl.size = Nat.log 2 (idx.numBlocks + 1) + 1 ∧
  idx.log2Tbl.size = idx.numBlocks + 1 ∧
  (∀ j ≤ idx.numBlocks, idx.log2Tbl.getD j 0 = Nat.log 2 j) ∧
  (∀ bi < idx.numBlocks,
    BlockInv A idx.blockSize idx.microTbl (idx.blockSig.getD bi 0)
      (idx.blockArgmin.getD bi 0) bi) ∧
  (∀ k < idx.sparseTbl.size,
    SparseRowInv A idx.blockSize idx.numBlocks k (idx.sparseTbl.getD k #[]))

/-- Build an `RMQIndex` on `A` in deterministic `O(A.size)` steps and `O(A.size)` space. -/
def buildRMQ (A : Array ℕ) : CostM RMQIndex :=
  let n := A.size
  let b := rmqBlockSize n
  let nb := (n + b - 1) / b
  (buildAllMicroLoop b (4 ^ b) 0 #[]).bind fun microTbl =>
    (buildBlocksLoop A b nb 0 microTbl #[] #[]).bind fun ⟨sigs, argmins⟩ =>
      (buildLog2Tbl nb).bind fun log2Tbl =>
        let levels := Nat.log 2 (nb + 1) + 1
        (buildSparseLoop A nb levels 1 argmins #[argmins]).bind fun sparseTbl =>
          CostM.charge 8
            { arr := A
              blockSize := b
              numBlocks := nb
              blockSig := sigs
              blockArgmin := argmins
              microTbl := microTbl
              sparseTbl := sparseTbl
              log2Tbl := log2Tbl }

/-- Answer a Range Minimum Query on `[l, r]` in worst-case `O(1)` (`≤ 24`) primitive steps. -/
def queryRMQ (idx : RMQIndex) (l r : ℕ) : CostM ℕ :=
  let b := idx.blockSize
  if b = 0 then CostM.charge 2 l
  else
    let bl := l / b
    let br := r / b
    let il := l % b
    let ir := r % b
    if bl = br then
      let sig := idx.blockSig.getD bl 0
      let off := (idx.microTbl.getD sig #[]).getD (il * b + ir) 0
      CostM.charge 10 (bl * b + off)
    else
      let sigL := idx.blockSig.getD bl 0
      let lIdx := bl * b + (idx.microTbl.getD sigL #[]).getD (il * b + (b - 1)) 0
      let sigR := idx.blockSig.getD br 0
      let rIdx := br * b + (idx.microTbl.getD sigR #[]).getD ir 0
      let best := minIdx idx.arr lIdx rIdx
      if bl + 1 < br then
        let span := br - (bl + 1)
        let k := idx.log2Tbl.getD span 0
        let step := 1 <<< k
        let row := idx.sparseTbl.getD k #[]
        let m1 := row.getD (bl + 1) 0
        let m2 := row.getD (br - step) 0
        CostM.charge 24 (minIdx idx.arr best (minIdx idx.arr m1 m2))
      else
        CostM.charge 16 best

private theorem foldl_size_le_of_all_eq {α : Type*} (arr : Array (Array α)) (c : ℕ)
    (h : ∀ i < arr.size, (arr.getD i #[]).size = c) :
    arr.foldl (fun acc a => acc + a.size + 1) 0 = arr.size * (c + 1) := by
  have hgen : ∀ (l : List (Array α)) (init : ℕ),
      (∀ a ∈ l, a.size = c) →
      l.foldl (fun acc a => acc + a.size + 1) init = init + l.length * (c + 1) := by
    intro l
    induction l with
    | nil => intro init _; simp
    | cons a rest ih =>
      intro init ha
      simp only [List.foldl_cons, List.length_cons]
      have ha0 : a.size = c := ha a List.mem_cons_self
      rw [ih (init + a.size + 1) (fun x hx => ha x (List.mem_cons_of_mem _ hx)), ha0,
        Nat.add_mul, Nat.one_mul]
      omega
  rw [← Array.foldl_toList]
  have hall : ∀ a ∈ arr.toList, a.size = c := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    have hi' : i < arr.size := by simpa using hi
    have h1 := h i hi'
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi', Option.getD_some] at h1
    simpa [Array.getElem_toList] using h1
  simpa using hgen arr.toList 0 hall

/-- `buildRMQ A` builds a valid `RMQIndex` in deterministic `O(A.size)` steps and `O(A.size)`
words of space. -/
theorem buildRMQ_spec (A : Array ℕ) :
    let res := buildRMQ A
    res.val.Valid A ∧
    res.val.arr = A ∧
    res.val.wordSpace ≤ 26 * A.size + 72 ∧
    res.cost ≤ 200 * A.size + 600 := by
  unfold buildRMQ
  set n := A.size
  set b := rmqBlockSize n
  set nb := (n + b - 1) / b
  set levels := Nat.log 2 (nb + 1) + 1
  have hb : 0 < b := rmqBlockSize_pos n
  obtain ⟨hmicro_sz, hmicro_cost, hmicro_val⟩ :=
    buildAllMicroLoop_spec b 0 #[] (Nat.zero_le _) rfl (fun _ h => by omega)
  set microTbl := (buildAllMicroLoop b (4 ^ b) 0 #[]).val
  obtain ⟨hsig_sz, harg_sz, hblk_cost, hblk_val⟩ :=
    buildBlocksLoop_spec A b nb microTbl (fun s hs => (hmicro_val s hs).2)
      0 #[] #[] (Nat.zero_le _) rfl rfl (fun _ h => by omega)
  set blkRes := buildBlocksLoop A b nb 0 microTbl #[] #[]
  set sigs := blkRes.val.1
  set argmins := blkRes.val.2
  obtain ⟨hlog_sz, hlog_cost, hlog_val⟩ :=
    buildLog2Loop_spec nb 0 #[] (Nat.zero_le _) rfl (fun _ h => by omega)
  have hrow0 : SparseRowInv A b nb 0 argmins := by
    refine ⟨harg_sz, fun bi hbi => ?_⟩
    have hbi_lt : bi < nb := by simp at hbi; omega
    have hbase_lt : bi * b < n := by
      by_contra hge
      have hle : n ≤ bi * b := Nat.le_of_not_lt hge
      have hnb_le : nb ≤ bi := by
        have h1 : n + b - 1 < (bi + 1) * b := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        have h2 := (Nat.div_lt_iff_lt_mul hb).mpr h1
        omega
      omega
    obtain ⟨_, _, harg_ok⟩ := hblk_val bi hbi_lt
    have hlen_pos : 0 < min b (n - bi * b) := by omega
    obtain ⟨h1, h2, h3⟩ := harg_ok hlen_pos
    have hmin_eq : bi * b + min b (n - bi * b) = min n ((bi + 1) * b) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    simp only [Nat.pow_zero]
    rw [← hmin_eq]
    exact ⟨h1, h2, h3⟩
  have hall0 : ∀ r < 1, SparseRowInv A b nb r ((#[argmins]).getD r #[]) := by
    intro r hr
    have hr0 : r = 0 := by omega
    subst hr0
    simpa [Array.getD_eq_getD_getElem?] using hrow0
  obtain ⟨hsp_sz, hsp_cost, hsp_val⟩ :=
    buildSparseLoop_spec A b nb levels 1 argmins #[argmins] le_rfl (by omega) rfl hrow0 hall0
  simp only [CostM.val_bind, CostM.val_charge, CostM.cost_bind, CostM.cost_charge,
    Nat.sub_zero] at hmicro_cost hblk_cost hlog_cost hsp_cost ⊢
  have hnb_le : nb ≤ n + 1 := by
    exact Nat.div_le_of_le_mul (show n + b - 1 ≤ b * (n + 1) by
      have : 1 * n ≤ b * n := Nat.mul_le_mul_right n hb
      rw [Nat.mul_add, Nat.mul_one]; omega)
  have hnb_b : nb * b ≤ n + b := by
    have hdiv := Nat.div_mul_le_self (n + b - 1) b
    change nb * b ≤ n + b - 1 at hdiv
    omega
  have hb_le : b ≤ n + 1 := rmqBlockSize_le_add_one n
  have h4cube : 4 ^ b * (b * b * b) ≤ 4 * n + 16 := four_pow_block_mul_cube_le n
  have h4sq : 4 ^ b * (b * b) ≤ 4 * n + 16 := four_pow_block_mul_sq_le n
  have h4b : 4 ^ b ≤ 4 * n + 16 := four_pow_block_le n
  have h4lin : 4 ^ b * b ≤ 4 * n + 16 := by
    have : b ≤ b * b := Nat.le_mul_of_pos_right b hb
    exact le_trans (Nat.mul_le_mul_left _ this) h4sq
  have hsp_cells : nb * levels ≤ 10 * n + 10 := sparse_table_cells_le n
  have hlevels_le : levels ≤ n + 2 := by
    have hlog := Nat.log_lt_self 2 (show nb + 1 ≠ 0 by omega)
    omega
  refine ⟨⟨rfl, hb, rfl, hsig_sz, harg_sz, hsp_sz, hlog_sz, hlog_val, hblk_val,
    fun k hk => hsp_val k (by rw [hsp_sz] at hk; exact hk)⟩, trivial, ?_, ?_⟩
  · unfold RMQIndex.wordSpace buildLog2Tbl
    dsimp only
    have hm_fold : microTbl.foldl (fun acc a => acc + a.size + 1) 0 = 4 ^ b * (b * b + 1) := by
      rw [foldl_size_le_of_all_eq microTbl (b * b) (fun i hi => (hmicro_val i (by omega)).1),
        hmicro_sz]
    have hs_fold :
        (buildSparseLoop A nb levels 1 argmins #[argmins]).val.foldl
          (fun acc a => acc + a.size + 1) 0 = levels * (nb + 1) := by
      rw [foldl_size_le_of_all_eq _ nb (fun i hi => (hsp_val i (by omega)).1), hsp_sz]
    rw [hm_fold, hs_fold, hsig_sz, harg_sz, hlog_sz]
    have h1 : 4 ^ b * (b * b + 1) = 4 ^ b * (b * b) + 4 ^ b := by
      rw [Nat.mul_add, Nat.mul_one]
    have h2 : levels * (nb + 1) = nb * levels + levels := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm]
    omega
  · have hmc : (2 * (b * b * b) + 6 * (b * b) + 8 * b + 12) * 4 ^ b ≤ 112 * n + 448 := by
      rw [Nat.mul_comm, Nat.mul_add, Nat.mul_add, Nat.mul_add]
      have e1 : 4 ^ b * (2 * (b * b * b)) = 2 * (4 ^ b * (b * b * b)) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (4 ^ b) 2, Nat.mul_assoc]
      have e2 : 4 ^ b * (6 * (b * b)) = 6 * (4 ^ b * (b * b)) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (4 ^ b) 6, Nat.mul_assoc]
      have e3 : 4 ^ b * (8 * b) = 8 * (4 ^ b * b) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (4 ^ b) 8, Nat.mul_assoc]
      have e4 : 4 ^ b * 12 = 12 * 4 ^ b := Nat.mul_comm _ _
      rw [e1, e2, e3, e4]
      omega
    have hbc : (6 * b + 5) * nb ≤ 17 * n + 11 := by
      rw [Nat.add_mul, Nat.mul_assoc 6 b nb, Nat.mul_comm b nb, Nat.mul_comm 5 nb]
      omega
    have hsc : (4 * nb + 3) * (levels - 1) ≤ 43 * n + 46 := by
      have h1 : (4 * nb + 3) * (levels - 1) ≤ (4 * nb + 3) * levels :=
        Nat.mul_le_mul_left _ (by omega)
      rw [Nat.add_mul (4 * nb) 3 levels, Nat.mul_assoc 4 nb levels] at h1
      omega
    change (buildAllMicroLoop b (4 ^ b) 0 #[]).cost +
      (blkRes.cost +
        ((buildLog2Loop nb 0 #[]).cost +
          ((buildSparseLoop A nb levels 1 argmins #[argmins]).cost + 8))) ≤ _
    omega

/-- `queryRMQ idx l r` returns an exact argmin of `A[l .. r]` in worst-case `O(1)` (`≤ 24`)
steps. -/
theorem queryRMQ_spec {idx : RMQIndex} {A : Array ℕ} (hval : idx.Valid A)
    {l r : ℕ} (hlr : l ≤ r) (hr : r < A.size) :
    let res := queryRMQ idx l r
    l ≤ res.val ∧ res.val ≤ r ∧
    (∀ k (hk : k < A.size), l ≤ k → k ≤ r → A.getD res.val 0 ≤ A[k]'hk) ∧
    res.cost ≤ 24 := by
  obtain ⟨harr, hb, hnb, hsig_sz, harg_sz, hsp_sz, hlog_sz, hlog_val, hblk_val, hsp_val⟩ := hval
  set b := idx.blockSize
  set bl := l / b
  set br := r / b
  set il := l % b
  set ir := r % b
  have hb0 : b ≠ 0 := Nat.ne_of_gt hb
  have hl_eq : bl * b + il = l := by rw [Nat.mul_comm]; exact Nat.div_add_mod l b
  have hr_eq : br * b + ir = r := by rw [Nat.mul_comm]; exact Nat.div_add_mod r b
  have hil : il < b := Nat.mod_lt l hb
  have hir : ir < b := Nat.mod_lt r hb
  have hbl_le_br : bl ≤ br := Nat.div_le_div_right hlr
  have hbr_lt_nb : br < idx.numBlocks := by
    rw [hnb]
    have h1 : br * b + b ≤ A.size + b - 1 := by omega
    have h2 : (br + 1) * b ≤ A.size + b - 1 := by rw [Nat.add_mul, Nat.one_mul]; omega
    have h3 : br + 1 ≤ (A.size + b - 1) / b := (Nat.le_div_iff_mul_le hb).mpr h2
    omega
  have hbl_lt_nb : bl < idx.numBlocks := Nat.lt_of_le_of_lt hbl_le_br hbr_lt_nb
  have getD_eq : ∀ i (hi : i < A.size), A.getD i 0 = A[i]'hi := by
    intro i hi
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]
  unfold queryRMQ
  simp only [show idx.blockSize ≠ 0 from hb0, ↓reduceIte, harr]
  by_cases hsame : bl = br
  · simp only [show l / idx.blockSize = r / idx.blockSize from hsame, ↓reduceIte,
      CostM.val_charge, CostM.cost_charge]
    have hbr_eq_bl : r / idx.blockSize = bl := hsame.symm
    simp only [hbr_eq_bl]
    obtain ⟨_, hmicro_ok, _⟩ := hblk_val bl hbl_lt_nb
    have hir_lt_len : ir < min b (A.size - bl * b) := by
      have : bl * b + ir = r := by rw [hsame]; exact hr_eq
      omega
    have hil_le_ir : il ≤ ir := by
      have : bl * b + ir = r := by rw [hsame]; exact hr_eq
      omega
    obtain ⟨ho1, ho2, ho3⟩ := hmicro_ok il ir hil_le_ir hir_lt_len
    have hr_same : bl * b + ir = r := by rw [hsame]; exact hr_eq
    refine ⟨le_trans (by omega : l ≤ bl * b + il) (Nat.add_le_add_left ho1 _),
      le_trans (Nat.add_le_add_left ho2 _) (by omega : bl * b + ir ≤ r),
      fun k hk hlk hkr => ?_, by omega⟩
    rw [← getD_eq k hk]
    have h1 := ho3 (k - bl * b) (by omega) (by omega)
    have hadd : bl * b + (k - bl * b) = k := by omega
    rw [hadd] at h1
    exact h1
  · simp only [show l / idx.blockSize ≠ r / idx.blockSize from hsame, ↓reduceIte]
    have hbl_lt_br : bl < br := by omega
    have hbl_full : (bl + 1) * b ≤ A.size := by
      have : (bl + 1) * b ≤ br * b := Nat.mul_le_mul_right b (by omega)
      omega
    have hlen_bl : min b (A.size - bl * b) = b := by
      rw [Nat.add_mul, Nat.one_mul] at hbl_full; omega
    obtain ⟨_, hmicroL, _⟩ := hblk_val bl hbl_lt_nb
    obtain ⟨hoL1, hoL2, hoL3⟩ := hmicroL il (b - 1) (by omega) (by omega)
    set lIdx :=
      bl * b + (idx.microTbl.getD (idx.blockSig.getD bl 0) #[]).getD (il * b + (b - 1)) 0
    have hlIdx_lo : l ≤ lIdx := by omega
    have hlIdx_hi : lIdx < (bl + 1) * b := by rw [Nat.add_mul, Nat.one_mul]; omega
    have hlIdx_min : ∀ t, l ≤ t → t < (bl + 1) * b → A.getD lIdx 0 ≤ A.getD t 0 := by
      intro t ht1 ht2
      rw [Nat.add_mul, Nat.one_mul] at ht2
      have h1 := hoL3 (t - bl * b) (by omega) (by omega)
      have hadd : bl * b + (t - bl * b) = t := by omega
      rwa [hadd] at h1
    obtain ⟨_, hmicroR, _⟩ := hblk_val br hbr_lt_nb
    have hir_lt_lenR : ir < min b (A.size - br * b) := by omega
    obtain ⟨hoR1, hoR2, hoR3⟩ := hmicroR 0 ir (Nat.zero_le _) hir_lt_lenR
    simp only [Nat.zero_mul, Nat.zero_add] at hoR1 hoR2 hoR3
    set rIdx := br * b + (idx.microTbl.getD (idx.blockSig.getD br 0) #[]).getD ir 0
    have hrIdx_lo : br * b ≤ rIdx := by omega
    have hrIdx_hi : rIdx ≤ r := by omega
    have hrIdx_min : ∀ t, br * b ≤ t → t ≤ r → A.getD rIdx 0 ≤ A.getD t 0 := by
      intro t ht1 ht2
      have h1 := hoR3 (t - br * b) (Nat.zero_le _) (by omega)
      have hadd : br * b + (t - br * b) = t := by omega
      rwa [hadd] at h1
    set best := minIdx A lIdx rIdx
    obtain ⟨hbest_pick, hbest_leL, hbest_leR⟩ := minIdx_spec A lIdx rIdx
    have hbest_bounds : l ≤ best ∧ best ≤ r := by
      rcases hbest_pick with h | h <;> rw [show best = _ from h]
      · exact ⟨hlIdx_lo, by
          have : (bl + 1) * b ≤ br * b := Nat.mul_le_mul_right b (by omega); omega⟩
      · exact ⟨by
          have : (bl + 1) * b ≤ br * b := Nat.mul_le_mul_right b (by omega); omega, hrIdx_hi⟩
    by_cases hmid : bl + 1 < br
    · simp only [show l / idx.blockSize + 1 < r / idx.blockSize from hmid, ↓reduceIte,
        CostM.val_charge, CostM.cost_charge]
      set span := br - (bl + 1)
      have hspan_pos : 0 < span := Nat.sub_pos_of_lt hmid
      have hspan_le : span ≤ idx.numBlocks :=
        le_trans (Nat.sub_le br (bl + 1)) (Nat.le_of_lt hbr_lt_nb)
      set k := idx.log2Tbl.getD span 0
      have hk_eq : k = Nat.log 2 span := hlog_val span hspan_le
      have hk_lt : k < idx.sparseTbl.size := by
        rw [hsp_sz, hk_eq]
        have := Nat.log_mono_right (b := 2) (show span ≤ idx.numBlocks + 1 by omega)
        omega
      have hshift : 1 <<< k = 2 ^ k := by rw [Nat.shiftLeft_eq, Nat.one_mul]
      have h2k_le : 2 ^ k ≤ span := by rw [hk_eq]; exact Nat.pow_log_le_self 2 (by omega)
      have h2k_le' : 2 ^ k ≤ br - (bl + 1) := h2k_le
      have hspan_lt : span < 2 ^ (k + 1) := by
        rw [hk_eq]; exact Nat.lt_pow_succ_log_self (by omega) span
      have h2k_cov : br - 2 ^ k ≤ bl + 1 + 2 ^ k := by
        have hlt1 : br - (bl + 1) < 2 ^ k * 2 := by
          simpa only [span, Nat.pow_succ] using hspan_lt
        have hlt2 : br < 2 ^ k * 2 + (bl + 1) :=
          (Nat.sub_lt_iff_lt_add (Nat.le_of_lt hmid)).mp hlt1
        exact Nat.sub_le_iff_le_add.mpr (by omega)
      set row := idx.sparseTbl.getD k #[]
      have hrow_inv := hsp_val k hk_lt
      obtain ⟨hm1_lo, hm1_hi, hm1_min⟩ := hrow_inv.2 (bl + 1) (by omega)
      obtain ⟨hm2_lo, hm2_hi, hm2_min⟩ := hrow_inv.2 (br - 2 ^ k) (by omega)
      set m1 := row.getD (bl + 1) 0
      set m2 := row.getD (br - (1 <<< k)) 0
      have hm2_eq : m2 = row.getD (br - 2 ^ k) 0 := by simp only [m2, hshift]
      set mid := minIdx A m1 m2
      obtain ⟨hmid_pick, hmid_le1, hmid_le2⟩ := minIdx_spec A m1 m2
      set ans := minIdx A best mid
      obtain ⟨hans_pick, hans_leB, hans_leM⟩ := minIdx_spec A best mid
      have h2k_le_br : 2 ^ k ≤ br := le_trans h2k_le' (Nat.sub_le br (bl + 1))
      have hbl1_le_br2k : (bl + 1) * b ≤ (br - 2 ^ k) * b :=
        Nat.mul_le_mul_right b (Nat.le_sub_of_add_le (by
          have := Nat.add_le_of_le_sub (Nat.le_of_lt hmid) h2k_le'; omega))
      have hbr_le_n : br * b ≤ A.size := by omega
      have hm1_hi' : m1 < br * b := by
        have hle1 : bl + 1 + 2 ^ k ≤ br := by
          have := Nat.add_le_of_le_sub (Nat.le_of_lt hmid) h2k_le'; omega
        have : (bl + 1 + 2 ^ k) * b ≤ br * b := Nat.mul_le_mul_right b hle1
        exact lt_of_lt_of_le hm1_hi (le_trans (Nat.min_le_right _ _) this)
      have hbr_eq : (br - 2 ^ k + 2 ^ k) * b = br * b := by
        rw [Nat.sub_add_cancel h2k_le_br]
      have hm2_hi' : m2 < br * b := by
        rw [hm2_eq]
        rw [hbr_eq] at hm2_hi
        exact lt_of_lt_of_le hm2_hi (Nat.min_le_right _ _)
      have hmid_bounds : (bl + 1) * b ≤ mid ∧ mid < br * b := by
        rcases hmid_pick with h | h <;> rw [show mid = _ from h]
        · exact ⟨hm1_lo, hm1_hi'⟩
        · exact ⟨by rw [hm2_eq]; exact le_trans hbl1_le_br2k hm2_lo, hm2_hi'⟩
      have hans_bounds : l ≤ ans ∧ ans ≤ r := by
        rcases hans_pick with h | h <;> rw [show ans = _ from h]
        · exact hbest_bounds
        · have : l < (bl + 1) * b := by rw [Nat.add_mul, Nat.one_mul]; omega
          omega
      refine ⟨hans_bounds.1, hans_bounds.2, fun t ht hlt htr => ?_, by omega⟩
      rw [← getD_eq t ht]
      by_cases ht1 : t < (bl + 1) * b
      · exact le_trans hans_leB (le_trans hbest_leL (hlIdx_min t hlt ht1))
      · by_cases ht2 : br * b ≤ t
        · exact le_trans hans_leB (le_trans hbest_leR (hrIdx_min t ht2 htr))
        · by_cases ht3 : t < (bl + 1 + 2 ^ k) * b
          · exact le_trans hans_leM (le_trans hmid_le1 (hm1_min t (by omega) (by omega)))
          · have ht4 : (br - 2 ^ k) * b ≤ t := by
              have : (br - 2 ^ k) * b ≤ (bl + 1 + 2 ^ k) * b := Nat.mul_le_mul_right b h2k_cov
              omega
            have hmid_le2' : A.getD mid 0 ≤ A.getD (row.getD (br - 2 ^ k) 0) 0 := by
              rwa [← hm2_eq]
            exact le_trans hans_leM (le_trans hmid_le2' (hm2_min t ht4 (by rw [hbr_eq]; omega)))
    · simp only [show ¬(l / idx.blockSize + 1 < r / idx.blockSize) from hmid, ↓reduceIte,
        CostM.val_charge, CostM.cost_charge]
      have hbr_eq_bl1 : br = bl + 1 := by omega
      refine ⟨hbest_bounds.1, hbest_bounds.2, fun t ht hlt htr => ?_, by omega⟩
      rw [← getD_eq t ht]
      by_cases ht1 : t < (bl + 1) * b
      · exact le_trans hbest_leL (hlIdx_min t hlt ht1)
      · rw [← hbr_eq_bl1] at ht1
        exact le_trans hbest_leR (hrIdx_min t (by omega) htr)

/-! ## `RMaxQIndex`: Linear-Space `O(1)`-Query Range Maximum Query Structure -/

private def arrayMaxLoop (A : Array ℕ) (i cur : ℕ) : CostM ℕ :=
  if h : i < A.size then
    (arrayMaxLoop A (i + 1) (max cur (A[i]'h))).bind fun out => CostM.charge 2 out
  else
    CostM.charge 1 cur
termination_by A.size - i

private theorem arrayMaxLoop_spec (A : Array ℕ) :
    ∀ (i cur : ℕ), i ≤ A.size → (∀ j < i, A.getD j 0 ≤ cur) →
      let res := arrayMaxLoop A i cur
      (∀ j < A.size, A.getD j 0 ≤ res.val) ∧
      res.cost ≤ 2 * (A.size - i) + 1 := by
  intro i
  induction hrem : A.size - i generalizing i with
  | zero =>
    intro cur hi hprev
    have heq : i = A.size := by omega
    subst heq
    rw [arrayMaxLoop]
    simp only [lt_irrefl, ↓reduceDIte, CostM.val_charge, CostM.cost_charge]
    exact ⟨hprev, by omega⟩
  | succ rem ih =>
    intro cur hi hprev
    have hilt : i < A.size := by omega
    rw [arrayMaxLoop]
    simp only [hilt, ↓reduceDIte, CostM.val_bind, CostM.val_charge,
      CostM.cost_bind, CostM.cost_charge]
    have hprev' : ∀ j < i + 1, A.getD j 0 ≤ max cur (A[i]'hilt) := by
      intro j hj
      by_cases hji : j < i
      · exact le_trans (hprev j hji) (Nat.le_max_left _ _)
      · have hjeq : j = i := by omega
        subst hjeq
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hilt, Option.getD_some]
        exact Nat.le_max_right _ _
    obtain ⟨hv, hc⟩ := ih (i + 1) (by omega) (max cur (A[i]'hilt)) (by omega) hprev'
    exact ⟨hv, by omega⟩

private def flipArrayLoop (A : Array ℕ) (maxVal i : ℕ) (acc : Array ℕ) : CostM (Array ℕ) :=
  if h : i < A.size then
    (flipArrayLoop A maxVal (i + 1) (acc.push (maxVal - A[i]'h))).bind fun out =>
      CostM.charge 2 out
  else
    CostM.charge 1 acc
termination_by A.size - i

private theorem flipArrayLoop_spec (A : Array ℕ) (maxVal : ℕ) :
    ∀ (i : ℕ) (acc : Array ℕ), i ≤ A.size → acc.size = i →
      (∀ j < i, acc.getD j 0 = maxVal - A.getD j 0) →
      let res := flipArrayLoop A maxVal i acc
      res.val.size = A.size ∧
      res.cost ≤ 2 * (A.size - i) + 1 ∧
      ∀ j < A.size, res.val.getD j 0 = maxVal - A.getD j 0 := by
  intro i
  induction hrem : A.size - i generalizing i with
  | zero =>
    intro acc hi hsz hprev
    have heq : i = A.size := by omega
    subst heq
    rw [flipArrayLoop]
    simp only [lt_irrefl, ↓reduceDIte, CostM.val_charge, CostM.cost_charge]
    exact ⟨hsz, by omega, hprev⟩
  | succ rem ih =>
    intro acc hi hsz hprev
    have hilt : i < A.size := by omega
    rw [flipArrayLoop]
    simp only [hilt, ↓reduceDIte, CostM.val_bind, CostM.val_charge,
      CostM.cost_bind, CostM.cost_charge]
    have hprev' : ∀ j < i + 1,
        (acc.push (maxVal - A[i]'hilt)).getD j 0 = maxVal - A.getD j 0 := by
      intro j hj
      by_cases hji : j < i
      · rw [array_getD_push_lt acc _ 0 (by omega)]
        exact hprev j hji
      · have hjeq : j = i := by omega
        subst hjeq
        rw [array_getD_push_eq acc _ 0 hsz.symm, Array.getD_eq_getD_getElem?,
          Array.getElem?_eq_getElem hilt, Option.getD_some]
    obtain ⟨hsz', hcost', hval'⟩ :=
      ih (i + 1) (by omega) (acc.push (maxVal - A[i]'hilt)) (by omega)
        (by rw [Array.size_push, hsz]) hprev'
    exact ⟨hsz', by omega, hval'⟩

/-- Linear-space (`O(n)` words), constant-query (`O(1)` worst-case steps) Range Maximum Query
data structure over `Array ℕ`, built by complementing `A` into `maxVal - A[i]` and delegating to
`RMQIndex`. -/
@[ext] structure RMaxQIndex where
  /-- Underlying input array `A`. -/
  arr : Array ℕ
  /-- Upper bound `maxVal ≥ max_i A[i]`. -/
  maxVal : ℕ
  /-- Underlying `RMQIndex` on the complemented array `i ↦ maxVal - A[i]`. -/
  rmq : RMQIndex
  deriving Repr

/-- Total word-space consumption of an `RMaxQIndex`. -/
@[expose] def RMaxQIndex.wordSpace (idx : RMaxQIndex) : ℕ :=
  idx.arr.size + idx.rmq.wordSpace + 2

/-- Validity invariant of an `RMaxQIndex` for input array `A`. -/
def RMaxQIndex.Valid (idx : RMaxQIndex) (A : Array ℕ) : Prop :=
  idx.arr = A ∧
  (∀ i < A.size, A.getD i 0 ≤ idx.maxVal) ∧
  idx.rmq.arr.size = A.size ∧
  (∀ i < A.size, idx.rmq.arr.getD i 0 = idx.maxVal - A.getD i 0) ∧
  idx.rmq.Valid idx.rmq.arr

/-- Build an `RMaxQIndex` on `A` in deterministic `O(A.size)` steps and `O(A.size)` space. -/
def buildRMaxQ (A : Array ℕ) : CostM RMaxQIndex :=
  (arrayMaxLoop A 0 0).bind fun maxVal =>
    (flipArrayLoop A maxVal 0 #[]).bind fun B =>
      (buildRMQ B).bind fun rmq =>
        CostM.charge 2 ⟨A, maxVal, rmq⟩

/-- Answer a Range Maximum Query on `[l, r]` in worst-case `O(1)` (`≤ 25`) primitive steps. -/
def queryRMaxQ (idx : RMaxQIndex) (l r : ℕ) : CostM ℕ :=
  (queryRMQ idx.rmq l r).bind fun m => CostM.charge 1 m

/-- `buildRMaxQ A` builds a valid `RMaxQIndex` in deterministic `O(A.size)` steps and `O(A.size)`
words of space. -/
theorem buildRMaxQ_spec (A : Array ℕ) :
    let res := buildRMaxQ A
    res.val.Valid A ∧
    res.val.arr = A ∧
    res.val.wordSpace ≤ 27 * A.size + 74 ∧
    res.cost ≤ 204 * A.size + 604 := by
  unfold buildRMaxQ
  obtain ⟨hmax, hmax_cost⟩ := arrayMaxLoop_spec A 0 0 (Nat.zero_le _) (fun _ h => by omega)
  set maxVal := (arrayMaxLoop A 0 0).val
  obtain ⟨hflip_sz, hflip_cost, hflip_val⟩ :=
    flipArrayLoop_spec A maxVal 0 #[] (Nat.zero_le _) rfl (fun _ h => by omega)
  set B := (flipArrayLoop A maxVal 0 #[]).val
  obtain ⟨hrmq_val, hrmq_arr, hrmq_sp, hrmq_cost⟩ := buildRMQ_spec B
  simp only [CostM.val_bind, CostM.val_charge, CostM.cost_bind, CostM.cost_charge,
    Nat.sub_zero] at hmax_cost hflip_cost ⊢
  refine ⟨⟨rfl, hmax, by rw [hrmq_arr]; exact hflip_sz, fun i hi => ?_,
    by rw [hrmq_arr]; exact hrmq_val⟩, trivial, ?_, ?_⟩
  · rw [hrmq_arr]; exact hflip_val i hi
  · unfold RMaxQIndex.wordSpace
    dsimp only
    rw [hflip_sz] at hrmq_sp
    change A.size + (buildRMQ B).val.wordSpace + 2 ≤ _
    omega
  · rw [hflip_sz] at hrmq_cost
    change (arrayMaxLoop A 0 0).cost +
      ((flipArrayLoop A maxVal 0 #[]).cost + ((buildRMQ B).cost + 2)) ≤ _
    omega

/-- `queryRMaxQ idx l r` returns an exact argmax of `A[l .. r]` in worst-case `O(1)` (`≤ 25`)
steps. -/
theorem queryRMaxQ_spec {idx : RMaxQIndex} {A : Array ℕ} (hval : idx.Valid A)
    {l r : ℕ} (hlr : l ≤ r) (hr : r < A.size) :
    let res := queryRMaxQ idx l r
    l ≤ res.val ∧ res.val ≤ r ∧
    (∀ k (hk : k < A.size), l ≤ k → k ≤ r → A[k]'hk ≤ A.getD res.val 0) ∧
    res.cost ≤ 25 := by
  obtain ⟨_, hmax, hBsz, hBval, hrmq_val⟩ := hval
  obtain ⟨hm1, hm2, hm3, hm_cost⟩ :=
    queryRMQ_spec hrmq_val hlr (by rw [hBsz]; exact hr)
  unfold queryRMaxQ
  simp only [CostM.val_bind, CostM.val_charge, CostM.cost_bind, CostM.cost_charge]
  set m := (queryRMQ idx.rmq l r).val
  refine ⟨hm1, hm2, fun k hk hlk hkr => ?_, by omega⟩
  have h1 := hm3 k (by rw [hBsz]; exact hk) hlk hkr
  have hBm := hBval m (by omega)
  have hBk := hBval k hk
  have hBk_eq : idx.rmq.arr.getD k 0 = idx.rmq.arr[k]'(by rw [hBsz]; exact hk) := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [hBsz]; exact hk),
      Option.getD_some]
  have hAk_eq : A.getD k 0 = A[k]'hk := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk, Option.getD_some]
  have hle_m := hmax m (by omega)
  have hle_k := hmax k hk
  omega

/-! ## 3-Sided Range Reporting (`O(1 + Occ)` Worst-Case Steps) -/

/-- Recursive accumulator-based 3-sided range reporting: prepends all indices `k ∈ [l, r]` with
`A[k] ≤ bound` (in strictly increasing order) onto `acc`. -/
private def reportLeAux (idx : RMQIndex) (l r bound : ℕ) (acc : List ℕ) : CostM (List ℕ) :=
  if hlr : l ≤ r ∧ r < idx.arr.size then
    (queryRMQ idx l r).bind fun m =>
      if hm : l ≤ m ∧ m ≤ r ∧ idx.arr.getD m 0 ≤ bound then
        let rightM :=
          if m < r then reportLeAux idx (m + 1) r bound acc else CostM.charge 1 acc
        rightM.bind fun acc1 =>
          let acc2 := m :: acc1
          let leftM :=
            if l < m then reportLeAux idx l (m - 1) bound acc2 else CostM.charge 1 acc2
          leftM.bind fun out => CostM.charge 4 out
      else
        CostM.charge 2 acc
  else
    CostM.charge 1 acc
termination_by r - l + 1
decreasing_by
  · omega
  · omega

/-- Report all indices `k ∈ [l, r]` (`k < idx.arr.size`) satisfying `A[k] ≤ bound` in strictly
increasing order and `O(1 + Occ)` worst-case steps. -/
def reportLe (idx : RMQIndex) (l r bound : ℕ) : CostM (List ℕ) :=
  if idx.arr.size = 0 ∨ r < l then
    CostM.charge 1 []
  else
    reportLeAux idx l (min r (idx.arr.size - 1)) bound []

private theorem reportLeAux_spec {idx : RMQIndex} {A : Array ℕ} (hval : idx.Valid A) (bound : ℕ) :
    ∀ (len l r : ℕ) (acc : List ℕ), r - l ≤ len → l ≤ r → r < A.size →
      let res := reportLeAux idx l r bound acc
      ∃ elems : List ℕ,
        res.val = elems ++ acc ∧
        elems.Pairwise (· < ·) ∧
        (∀ k, k ∈ elems ↔ ∃ hk : k < A.size, l ≤ k ∧ k ≤ r ∧ A[k]'hk ≤ bound) ∧
        res.cost ≤ 60 * elems.length + 30 := by
  intro len
  induction len with
  | zero =>
    intro l r acc hlen hlr hr
    have hlr_eq : l = r := by omega
    subst hlr_eq
    have harr := hval.1
    rw [reportLeAux]
    simp only [harr, le_rfl, hr, and_self, ↓reduceDIte, CostM.val_bind, CostM.cost_bind]
    obtain ⟨hm1, hm2, hm3, hqc⟩ := queryRMQ_spec hval le_rfl hr
    set m := (queryRMQ idx l l).val
    have hml : m = l := by omega
    have hget : A.getD m 0 = A[l]'hr := by
      rw [hml, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hr, Option.getD_some]
    by_cases hbd : A[l]'hr ≤ bound
    · have hcond : l ≤ m ∧ m ≤ l ∧ A.getD m 0 ≤ bound := ⟨hm1, hm2, by rw [hget]; exact hbd⟩
      simp only [hcond.1, hcond.2.1, hcond.2.2, and_self, ↓reduceDIte,
        show ¬(m < l) by omega, show ¬(l < m) by omega, ↓reduceIte,
        CostM.val_bind, CostM.val_charge, CostM.cost_bind, CostM.cost_charge]
      refine ⟨[m], rfl, List.pairwise_singleton _ _, fun k => ?_, by omega⟩
      simp only [List.mem_singleton, hml]
      constructor
      · rintro rfl; exact ⟨hr, le_rfl, le_rfl, hbd⟩
      · rintro ⟨_, h1, h2, _⟩; omega
    · have hcond : ¬(l ≤ m ∧ m ≤ l ∧ A.getD m 0 ≤ bound) := by rw [hget]; omega
      simp only [hcond, ↓reduceDIte, CostM.val_charge, CostM.cost_charge]
      refine ⟨[], rfl, List.Pairwise.nil, fun k => ?_, by omega⟩
      simp only [List.not_mem_nil, false_iff, not_exists]
      intro hk ⟨h1, h2, h3⟩
      have : k = l := by omega
      subst this; exact hbd h3
  | succ len ih =>
    intro l r acc hlen hlr hr
    have harr := hval.1
    rw [reportLeAux]
    simp only [harr, hlr, hr, and_self, ↓reduceDIte, CostM.val_bind, CostM.cost_bind]
    obtain ⟨hm1, hm2, hm3, hqc⟩ := queryRMQ_spec hval hlr hr
    set m := (queryRMQ idx l r).val
    have hm_lt : m < A.size := by omega
    have hget : A.getD m 0 = A[m]'hm_lt := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hm_lt, Option.getD_some]
    by_cases hbd : A[m]'hm_lt ≤ bound
    · have hcond : l ≤ m ∧ m ≤ r ∧ A.getD m 0 ≤ bound := ⟨hm1, hm2, by rw [hget]; exact hbd⟩
      simp only [hcond.1, hcond.2.1, hcond.2.2, and_self, ↓reduceDIte]
      have hright : ∃ elemsR : List ℕ,
          (if m < r then reportLeAux idx (m + 1) r bound acc else CostM.charge 1 acc).val =
            elemsR ++ acc ∧
          elemsR.Pairwise (· < ·) ∧
          (∀ k, k ∈ elemsR ↔ ∃ hk : k < A.size, m + 1 ≤ k ∧ k ≤ r ∧ A[k]'hk ≤ bound) ∧
          (if m < r then reportLeAux idx (m + 1) r bound acc else CostM.charge 1 acc).cost ≤
            60 * elemsR.length + 30 := by
        by_cases hmr : m < r
        · simp only [hmr, ↓reduceIte]
          exact ih (m + 1) r acc (by omega) (by omega) hr
        · simp only [hmr, ↓reduceIte, CostM.val_charge, CostM.cost_charge]
          exact ⟨[], rfl, List.Pairwise.nil, fun k => ⟨fun h => by simp at h,
            fun ⟨_, h1, h2, _⟩ => by omega⟩, by omega⟩
      obtain ⟨elemsR, hR_val, hR_pw, hR_mem, hR_cost⟩ := hright
      set acc1 := (if m < r then reportLeAux idx (m + 1) r bound acc else CostM.charge 1 acc).val
      have hleft : ∃ elemsL : List ℕ,
          (if l < m then reportLeAux idx l (m - 1) bound (m :: acc1)
            else CostM.charge 1 (m :: acc1)).val = elemsL ++ (m :: acc1) ∧
          elemsL.Pairwise (· < ·) ∧
          (∀ k, k ∈ elemsL ↔ ∃ hk : k < A.size, l ≤ k ∧ k < m ∧ A[k]'hk ≤ bound) ∧
          (if l < m then reportLeAux idx l (m - 1) bound (m :: acc1)
            else CostM.charge 1 (m :: acc1)).cost ≤ 60 * elemsL.length + 30 := by
        by_cases hlm : l < m
        · simp only [hlm, ↓reduceIte]
          obtain ⟨eL, h1, h2, h3, h4⟩ := ih l (m - 1) (m :: acc1) (by omega) (by omega) (by omega)
          refine ⟨eL, h1, h2, fun k => ?_, h4⟩
          rw [h3]
          exact ⟨fun ⟨hk, a, b, c⟩ => ⟨hk, a, by omega, c⟩,
            fun ⟨hk, a, b, c⟩ => ⟨hk, a, by omega, c⟩⟩
        · simp only [hlm, ↓reduceIte, CostM.val_charge, CostM.cost_charge]
          exact ⟨[], rfl, List.Pairwise.nil, fun k => ⟨fun h => by simp at h,
            fun ⟨_, h1, h2, _⟩ => by omega⟩, by omega⟩
      obtain ⟨elemsL, hL_val, hL_pw, hL_mem, hL_cost⟩ := hleft
      simp only [CostM.val_bind, CostM.val_charge, CostM.cost_bind, CostM.cost_charge]
      refine ⟨elemsL ++ (m :: elemsR), ?_, ?_, ?_, ?_⟩
      · rw [hL_val, hR_val, List.append_assoc, List.cons_append]
      · rw [List.pairwise_append]
        refine ⟨hL_pw, List.pairwise_cons.mpr ⟨fun y hy => ?_, hR_pw⟩, fun x hx y hy => ?_⟩
        · obtain ⟨_, h1, _, _⟩ := (hR_mem y).mp hy; omega
        · obtain ⟨_, _, h2, _⟩ := (hL_mem x).mp hx
          rcases List.mem_cons.mp hy with rfl | hyR
          · omega
          · obtain ⟨_, h1, _, _⟩ := (hR_mem y).mp hyR; omega
      · intro k
        simp only [List.mem_append, List.mem_cons, hL_mem, hR_mem]
        constructor
        · rintro (⟨hk, h1, h2, h3⟩ | rfl | ⟨hk, h1, h2, h3⟩)
          · exact ⟨hk, h1, by omega, h3⟩
          · exact ⟨hm_lt, hm1, hm2, hbd⟩
          · exact ⟨hk, by omega, h2, h3⟩
        · rintro ⟨hk, h1, h2, h3⟩
          by_cases hkm : k < m
          · exact Or.inl ⟨hk, h1, by omega, h3⟩
          · by_cases hkeq : k = m
            · exact Or.inr (Or.inl hkeq)
            · exact Or.inr (Or.inr ⟨hk, by omega, h2, h3⟩)
      · simp only [List.length_append, List.length_cons]
        dsimp only [acc1] at hL_cost
        omega
    · have hcond : ¬(l ≤ m ∧ m ≤ r ∧ A.getD m 0 ≤ bound) := by rw [hget]; omega
      simp only [hcond, ↓reduceDIte, CostM.val_charge, CostM.cost_charge]
      refine ⟨[], rfl, List.Pairwise.nil, fun k => ?_, by omega⟩
      simp only [List.not_mem_nil, false_iff, not_exists]
      intro hk ⟨h1, h2, h3⟩
      have hmin := hm3 k hk h1 h2
      omega

/-- Exactness, duplicate-freeness, and `O(1 + Occ)` worst-case step bound for `reportLe`. -/
theorem reportLe_spec {idx : RMQIndex} {A : Array ℕ} (hval : idx.Valid A) (l r bound : ℕ) :
    let res := reportLe idx l r bound
    res.val.Pairwise (· < ·) ∧
    (∀ k, k ∈ res.val ↔ ∃ hk : k < A.size, l ≤ k ∧ k ≤ r ∧ A[k]'hk ≤ bound) ∧
    res.cost ≤ 60 * res.val.length + 30 := by
  unfold reportLe
  rw [hval.1]
  by_cases hempty : A.size = 0 ∨ r < l
  · simp only [hempty, ↓reduceIte, CostM.val_charge, CostM.cost_charge]
    refine ⟨List.Pairwise.nil, fun k => ?_, by omega⟩
    simp only [List.not_mem_nil, false_iff, not_exists]
    intro hk ⟨h1, h2, _⟩; omega
  · simp only [hempty, ↓reduceIte]
    set r' := min r (A.size - 1)
    by_cases hlr' : l ≤ r'
    · obtain ⟨elems, hval_eq, hpw, hmem, hcost⟩ :=
        reportLeAux_spec hval bound (r' - l) l r' [] le_rfl hlr' (by omega)
      rw [List.append_nil] at hval_eq
      rw [hval_eq]
      refine ⟨hpw, fun k => ?_, hcost⟩
      rw [hmem k]
      constructor
      · rintro ⟨hk, h1, h2, h3⟩; exact ⟨hk, h1, by omega, h3⟩
      · rintro ⟨hk, h1, h2, h3⟩; exact ⟨hk, h1, by omega, h3⟩
    · rw [reportLeAux]
      simp only [hval.1, show ¬(l ≤ r' ∧ r' < A.size) by omega, ↓reduceDIte,
        CostM.val_charge, CostM.cost_charge]
      refine ⟨List.Pairwise.nil, fun k => ?_, by omega⟩
      simp only [List.not_mem_nil, false_iff, not_exists]
      intro hk ⟨h1, h2, _⟩; omega

/-- Report all indices `k ∈ [l, r]` (`k < idx.arr.size`) satisfying `bound ≤ A[k]` in strictly
increasing order and `O(1 + Occ)` worst-case steps, by delegating to `reportLe` on `idx.rmq`. -/
def reportGe (idx : RMaxQIndex) (l r bound : ℕ) : CostM (List ℕ) :=
  if idx.maxVal < bound then
    CostM.charge 2 []
  else
    (reportLe idx.rmq l r (idx.maxVal - bound)).bind fun out => CostM.charge 2 out

/-- Exactness, duplicate-freeness, and `O(1 + Occ)` worst-case step bound for `reportGe`. -/
theorem reportGe_spec {idx : RMaxQIndex} {A : Array ℕ} (hval : idx.Valid A) (l r bound : ℕ) :
    let res := reportGe idx l r bound
    res.val.Pairwise (· < ·) ∧
    (∀ k, k ∈ res.val ↔ ∃ hk : k < A.size, l ≤ k ∧ k ≤ r ∧ bound ≤ A[k]'hk) ∧
    res.cost ≤ 60 * res.val.length + 32 := by
  obtain ⟨_, hmax, hBsz, hBval, hrmq_val⟩ := hval
  unfold reportGe
  by_cases hgt : idx.maxVal < bound
  · simp only [hgt, ↓reduceIte, CostM.val_charge, CostM.cost_charge]
    refine ⟨List.Pairwise.nil, fun k => ?_, by omega⟩
    simp only [List.not_mem_nil, false_iff, not_exists]
    intro hk ⟨_, _, hge⟩
    have hle := hmax k hk
    have hAk_eq : A.getD k 0 = A[k]'hk := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk, Option.getD_some]
    omega
  · simp only [hgt, ↓reduceIte, CostM.val_bind, CostM.val_charge,
      CostM.cost_bind, CostM.cost_charge]
    obtain ⟨hpw, hmem, hcost⟩ := reportLe_spec hrmq_val l r (idx.maxVal - bound)
    refine ⟨hpw, fun k => ?_, by omega⟩
    rw [hmem k]
    constructor
    · rintro ⟨hkB, h1, h2, h3⟩
      have hk : k < A.size := by omega
      have hBk := hBval k hk
      have hBk_eq : idx.rmq.arr.getD k 0 = idx.rmq.arr[k]'hkB := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hkB, Option.getD_some]
      have hAk_eq : A.getD k 0 = A[k]'hk := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk, Option.getD_some]
      have hle := hmax k hk
      exact ⟨hk, h1, h2, by omega⟩
    · rintro ⟨hk, h1, h2, h3⟩
      have hkB : k < idx.rmq.arr.size := by omega
      have hBk := hBval k hk
      have hBk_eq : idx.rmq.arr.getD k 0 = idx.rmq.arr[k]'hkB := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hkB, Option.getD_some]
      have hAk_eq : A.getD k 0 = A[k]'hk := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk, Option.getD_some]
      have hle := hmax k hk
      exact ⟨hkB, h1, h2, by omega⟩

end Papers.arxiv_2508_05124

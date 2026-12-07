module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Levent Sarioglu, "Budgeted
   Dynamic Trace Structures for Token-Efficient Sequential Computation", arXiv:2605.22879,
   https://arxiv.org/abs/2605.22879. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.Foundations.Analysis.Asymptotics.CostBound
public import Papers.arxiv_2605_22879.TraceGraph

import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Trace Histories, Budget Policies, Cost Caches, Pagination, and Compaction

This module formalizes the history, budget, pagination, caching, and compaction theory of
`arXiv:2605.22879` (*Budgeted Dynamic Trace Structures for Token-Efficient Sequential
Computation*):

- Section 2.2 (`main.tex:199-222`): trace items `TraceItem`, histories, Definition 2.2
  (`BudgetPolicy`), exact/approximate token cost `approxTokens`.
- Section 2.3 & Section 4.6 (`main.tex:223-253`, `713-723`): Definition 2.3
  (`IsBoundarySafe`), character-boundary middle truncation `middleTruncate`, and budget/UTF-8
  safety proofs.
- Section 3.3 (`main.tex:357-382`): Definition 3.1 (`TraceReferenceConsistent`) and its
  preservation under graph upserts, state updates, appends, and compaction.
- Section 3.4 (`main.tex:383-416`): Algorithm 1 (`\label{alg:page}`, `pageHistory`,
  `pageHistoryTimed`) and iterated pagination completeness.
- Section 3.5 & Section 3.6 (`main.tex:417-447`): `CompactionWindow`, `BoundedCostCache`, and
  Proposition 3.2 (`cache_noninterference`).
- Section 4.2, Section 5.1–5.2, Appendix A.2–A.3 (`main.tex:562-611`, `761-774`, `824-833`,
  `1199-1215`): Algorithm 3 (`\label{alg:compact}`, `compact`, `compactCachedTimed`,
  `compactUncachedTimed`), charged-summary variant (`compactChargedSummary`), Lemma 4.1
  (`suffix_maximality`), Appendix A.2 (`replacement_validity`), Appendix A.3
  (`budget_monotonicity`), Theorem 5.2 (`compaction_bounds`), and Section 5.2
  (`budget_lower_bound`).
-/

public section

namespace Papers.arxiv_2605_22879

open Asymptotics Cslib Cslib.Algorithms.Lean

/-! ### Histories and budget policies (§2.2) -/

/-- A history trace item `(id_i, payload_i)` together with a summary marker (`main.tex:206`,
`235`, `370`). -/
@[ext]
structure TraceItem (V : Type*) where
  /-- Trace identifier `id_i`. -/
  id : V
  /-- Textual payload `payload_i`. -/
  payload : String
  /-- Whether this item is a compaction summary item `(0, S)`. -/
  isSummary : Bool := false
  deriving DecidableEq, Repr

/-- Measurement mode `m ∈ {bytes, tok}` for budget accounting (Definition 2.2). -/
inductive BudgetMode where
  /-- Byte-length accounting `bytes(x)`. -/
  | bytes
  /-- Tokenizer-unit accounting `tok(x)`. -/
  | tokens
  deriving DecidableEq, Repr

/-- **Definition 2.2 (Budget policy, `main.tex:211-215`)**: a pair `(m, B)` consisting of a
measurement mode and a nonnegative budget limit `B ∈ ℕ`. -/
@[ext]
structure BudgetPolicy where
  /-- Measurement mode (`bytes` or `tokens`). -/
  mode : BudgetMode
  /-- Nonnegative budget limit `B`. -/
  limit : ℕ
  deriving DecidableEq, Repr

/-- Approximate token estimator `tok̂(x) = ⌈|x| / 4⌉` (`main.tex:219`). -/
def approxTokens (x : String) : ℕ :=
  (x.utf8ByteSize + 3) / 4

/-- `approxTokens x` is the exact integer ceiling `⌈|x|_bytes / 4⌉`:
`4 * approxTokens x ≥ |x|_bytes` and `4 * (approxTokens x - 1) < |x|_bytes` when nonzero. -/
theorem approxTokens_spec (x : String) :
    x.utf8ByteSize ≤ 4 * approxTokens x ∧
    (0 < x.utf8ByteSize → 4 * (approxTokens x - 1) < x.utf8ByteSize) := by
  unfold approxTokens
  omega

/-- Cost induced by a `BudgetPolicy` given a tokenizer `tok : String → ℕ` (Definition 2.2). -/
def BudgetPolicy.cost (policy : BudgetPolicy) (tok : String → ℕ) (x : String) : ℕ :=
  match policy.mode with
  | .bytes => x.utf8ByteSize
  | .tokens => tok x

/-- Total cost of a history sequence under an item cost function. -/
def historyCost {V : Type*} (itemCost : TraceItem V → ℕ) (H : List (TraceItem V)) : ℕ :=
  (H.map itemCost).sum

/-- `historyCost` of the empty history is `0`. -/
@[simp]
theorem historyCost_nil {V : Type*} (itemCost : TraceItem V → ℕ) :
    historyCost itemCost [] = 0 := by rfl

/-- `historyCost` on `cons`. -/
@[simp]
theorem historyCost_cons {V : Type*} (itemCost : TraceItem V → ℕ)
    (h : TraceItem V) (H : List (TraceItem V)) :
    historyCost itemCost (h :: H) = itemCost h + historyCost itemCost H := by rfl

/-- `historyCost` is additive over list concatenation. -/
@[simp]
theorem historyCost_append {V : Type*} (itemCost : TraceItem V → ℕ)
    (H₁ H₂ : List (TraceItem V)) :
    historyCost itemCost (H₁ ++ H₂) = historyCost itemCost H₁ + historyCost itemCost H₂ := by
  simp [historyCost, List.map_append, List.sum_append]

/-- Any suffix of a history has total cost at most that of the full history. -/
theorem historyCost_le_of_suffix {V : Type*} (itemCost : TraceItem V → ℕ)
    {S H : List (TraceItem V)} (hsuf : S <:+ H) :
    historyCost itemCost S ≤ historyCost itemCost H := by
  obtain ⟨pre, rfl⟩ := hsuf
  rw [historyCost_append]
  exact Nat.le_add_left _ _

/-! ### Boundary-safe truncation (§2.3 & §4.6) -/

/-- UTF-8 byte length computed directly from the Unicode scalar values of a `String`. -/
def utf8CharBytes (cs : List Char) : ℕ :=
  (cs.map Char.utf8Size).sum

/-- `utf8CharBytes` is additive on list concatenation. -/
@[simp]
theorem utf8CharBytes_append (cs₁ cs₂ : List Char) :
    utf8CharBytes (cs₁ ++ cs₂) = utf8CharBytes cs₁ + utf8CharBytes cs₂ := by
  simp [utf8CharBytes, List.map_append, List.sum_append]

/-- `utf8CharBytes` is preserved by reversing a character list. -/
@[simp]
theorem utf8CharBytes_reverse (cs : List Char) :
    utf8CharBytes cs.reverse = utf8CharBytes cs := by
  simp [utf8CharBytes, List.map_reverse, List.sum_reverse]

/-- Longest character-aligned prefix of `cs` whose total UTF-8 byte size is at most `b`. -/
def takeCharsByBytes : List Char → ℕ → List Char
  | [], _ => []
  | c :: cs, b =>
    if c.utf8Size ≤ b then c :: takeCharsByBytes cs (b - c.utf8Size) else []

/-- `takeCharsByBytes cs b` is always a prefix of `cs` (never splits a UTF-8 character). -/
theorem takeCharsByBytes_prefix (cs : List Char) (b : ℕ) :
    takeCharsByBytes cs b <+: cs := by
  induction cs generalizing b with
  | nil => exact List.prefix_refl []
  | cons c cs ih =>
    unfold takeCharsByBytes
    split_ifs
    · exact List.cons_prefix_cons.mpr ⟨rfl, ih _⟩
    · exact List.nil_prefix

/-- The UTF-8 byte length of `takeCharsByBytes cs b` never exceeds `b`. -/
theorem utf8CharBytes_takeCharsByBytes_le (cs : List Char) (b : ℕ) :
    utf8CharBytes (takeCharsByBytes cs b) ≤ b := by
  induction cs generalizing b with
  | nil => simp [takeCharsByBytes, utf8CharBytes]
  | cons c cs ih =>
    unfold takeCharsByBytes
    split_ifs with hcb
    · simp only [utf8CharBytes, List.map_cons, List.sum_cons]
      have hrest := ih (b - c.utf8Size)
      unfold utf8CharBytes at hrest
      omega
    · simp [utf8CharBytes]

/-- `takeCharsByBytes` is monotone with respect to prefix order in the byte budget `b`. -/
theorem takeCharsByBytes_mono (cs : List Char) {b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) :
    takeCharsByBytes cs b₁ <+: takeCharsByBytes cs b₂ := by
  induction cs generalizing b₁ b₂ with
  | nil => exact List.prefix_refl []
  | cons c cs ih =>
    unfold takeCharsByBytes
    split_ifs with h₁ h₂
    · exact List.cons_prefix_cons.mpr ⟨rfl, ih (by omega)⟩
    · omega
    · exact List.nil_prefix
    · exact List.nil_prefix

/-- A byte offset `pos` is a valid UTF-8 character boundary of `s` if it equals the total UTF-8
byte size of a whole-character prefix of `s`. -/
def IsUtf8CharBoundary (s : String) (pos : ℕ) : Prop :=
  ∃ k ≤ s.toList.length, pos = utf8CharBytes (s.toList.take k)

/-- **Definition 2.3 (Boundary-safe truncation, `main.tex:244-247`)**: a truncation function
`trunc : String → ℕ → String` with nonempty omission marker `marker` is boundary-safe if every
output is valid UTF-8 and, whenever material is omitted (`trunc s b ≠ s`), the output is a
character-aligned prefix of `s`, followed by `marker`, followed by a character-aligned suffix of
`s` (so no UTF-8 character is ever split and omission is explicitly marked). -/
def IsBoundarySafe (marker : String) (trunc : String → ℕ → String) : Prop :=
  marker ≠ "" ∧
  (∀ s b, (trunc s b).toByteArray.IsValidUTF8) ∧
  (∀ s b, trunc s b ≠ s → ∃ pre suf : List Char,
    (trunc s b).toList = pre ++ marker.toList ++ suf ∧
    pre <+: s.toList ∧ suf <:+ s.toList ∧
    IsUtf8CharBoundary s (utf8CharBytes pre))

/-- Concrete boundary-safe middle truncation (`main.tex:251-252`, `713-723`):
returns `s` unchanged when `utf8CharBytes s.toList ≤ budget`; otherwise reserves marker bytes,
splits the remaining byte allowance between left and right, aligns both cuts to UTF-8 character
boundaries, and inserts `marker`. -/
def middleTruncate (marker : String) (s : String) (budget : ℕ) : String :=
  if utf8CharBytes s.toList ≤ budget then
    s
  else
    let rem := budget - utf8CharBytes marker.toList
    let leftB := rem / 2
    let rightB := rem - leftB
    let pre := takeCharsByBytes s.toList leftB
    let suf := (takeCharsByBytes s.toList.reverse rightB).reverse
    String.ofList (pre ++ marker.toList ++ suf)

/-- `middleTruncate` is boundary-safe for any nonempty omission marker (Definition 2.3). -/
theorem isBoundarySafe_middleTruncate {marker : String} (hm : marker ≠ "") :
    IsBoundarySafe marker (middleTruncate marker) := by
  refine ⟨hm, fun s b => (middleTruncate marker s b).isValidUTF8, fun s b hne => ?_⟩
  unfold middleTruncate at hne ⊢
  by_cases hle : utf8CharBytes s.toList ≤ b
  · rw [ite_eq_left hle] at hne
    exact absurd rfl hne
  · rw [ite_eq_right hle]
    set rem := b - utf8CharBytes marker.toList
    set leftB := rem / 2
    set rightB := rem - leftB
    set pre := takeCharsByBytes s.toList leftB
    set suf := (takeCharsByBytes s.toList.reverse rightB).reverse
    refine ⟨pre, suf, String.toList_ofList, takeCharsByBytes_prefix _ _, ?_, ?_⟩
    · have hp : takeCharsByBytes s.toList.reverse rightB <+: s.toList.reverse :=
        takeCharsByBytes_prefix _ _
      exact List.reverse_prefix.mp (by simpa [suf] using hp)
    · have hp := takeCharsByBytes_prefix s.toList leftB
      refine ⟨pre.length, hp.length_le, ?_⟩
      obtain ⟨t, ht⟩ := hp
      have htake : s.toList.take pre.length = pre := by
        rw [← ht, List.take_left]
      rw [htake]

/-- When `budget` accommodates the omission marker, `middleTruncate` respects the byte budget
(§4.6, `main.tex:718-720`). -/
theorem utf8CharBytes_middleTruncate_le {marker : String} (s : String) {budget : ℕ}
    (hm : utf8CharBytes marker.toList ≤ budget) :
    utf8CharBytes (middleTruncate marker s budget).toList ≤ budget := by
  unfold middleTruncate
  split_ifs with hle
  · exact hle
  · rw [String.toList_ofList, utf8CharBytes_append, utf8CharBytes_append, utf8CharBytes_reverse]
    set rem := budget - utf8CharBytes marker.toList
    have h1 := utf8CharBytes_takeCharsByBytes_le s.toList (rem / 2)
    have h2 := utf8CharBytes_takeCharsByBytes_le s.toList.reverse (rem - rem / 2)
    omega

/-! ### Trace-reference consistency (§3.3) -/

/-- **Definition 3.1 (Trace-reference consistency, `main.tex:368-372`)**: a pair `(G, H)` is
trace-reference consistent (with respect to external identifier namespace `external` and reference
extractor `refs`) if every identifier appearing in a non-summary history item belongs either to
`G.vertices` or to `external`. -/
def TraceReferenceConsistent {V S : Type*} (G : TraceGraph V S) (H : List (TraceItem V))
    (external : Set V) (refs : TraceItem V → Finset V) : Prop :=
  ∀ h ∈ H, h.isSummary = false → ∀ v ∈ refs h, v ∈ G.vertices ∨ v ∈ external

/-- Constructor lemma for `TraceReferenceConsistent`. -/
theorem traceReferenceConsistent_of_forall {V S : Type*} {G : TraceGraph V S}
    {H : List (TraceItem V)} {external : Set V} {refs : TraceItem V → Finset V}
    (h : ∀ x ∈ H, x.isSummary = false → ∀ v ∈ refs x, v ∈ G.vertices ∨ v ∈ external) :
    TraceReferenceConsistent G H external refs := h

/-- Trace-reference consistency is preserved by edge upserts (`main.tex:374-375`). -/
theorem TraceReferenceConsistent.upsert {V S : Type*} [DecidableEq V] [DecidableEq S]
    {G : TraceGraph V S} {H : List (TraceItem V)} {external : Set V}
    {refs : TraceItem V → Finset V}
    (hcons : TraceReferenceConsistent G H external refs) (u v : V) (σ : S) :
    TraceReferenceConsistent (G.upsert u v σ) H external refs := by
  intro h hh hns w hw
  rcases hcons h hh hns w hw with hG | hExt
  · left
    rw [TraceGraph.upsert_vertices]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hG)
  · exact Or.inr hExt

/-- Trace-reference consistency is preserved by edge-state updates (`main.tex:374-375`). -/
theorem TraceReferenceConsistent.setState {V S : Type*} [DecidableEq V] [DecidableEq S]
    {G : TraceGraph V S} {H : List (TraceItem V)} {external : Set V}
    {refs : TraceItem V → Finset V}
    (hcons : TraceReferenceConsistent G H external refs) (v : V) (σ : S) :
    TraceReferenceConsistent (G.setState v σ) H external refs := by
  intro h hh hns w hw
  rw [TraceGraph.setState_vertices]
  exact hcons h hh hns w hw

/-- Trace-reference consistency is preserved by history append when the appended item satisfies the
consistency condition (`main.tex:375-376`). -/
theorem TraceReferenceConsistent.append {V S : Type*} {G : TraceGraph V S}
    {H : List (TraceItem V)} {external : Set V} {refs : TraceItem V → Finset V}
    (hcons : TraceReferenceConsistent G H external refs) {h : TraceItem V}
    (hh : h.isSummary = false → ∀ v ∈ refs h, v ∈ G.vertices ∨ v ∈ external) :
    TraceReferenceConsistent G (H ++ [h]) external refs := by
  intro x hx hns v hv
  rcases List.mem_append.mp hx with hxH | hx1
  · exact hcons x hxH hns v hv
  · obtain rfl := List.mem_singleton.mp hx1
    exact hh hns v hv

/-! ### Pagination (Algorithm 1, §3.4) -/

/-- Output of Algorithm 1 (`Page`): a slice of history items and an optional next cursor. -/
@[ext]
structure PageResult (α : Type*) where
  /-- Returned page slice. -/
  items : List α
  /-- Next cursor offset, or `none` (`⊥`) if the end of the history has been reached. -/
  nextCursor : Option ℕ
  deriving DecidableEq, Repr

/-- **Algorithm 1 (`\label{alg:page}`, `main.tex:394-409`)**: return a slice of at most `pageSize`
items starting at 0-based cursor `offset`, paired with the next cursor (`none` at the end). -/
def pageHistory {α : Type*} (H : List α) (offset pageSize : ℕ) : PageResult α :=
  let slice := (H.drop offset).take pageSize
  let next := if offset + pageSize < H.length then some (offset + pageSize) else none
  ⟨slice, next⟩

/-- Timed version of Algorithm 1 charging `O(p)` time after cursor resolution (Table 1, §3.4). -/
def pageHistoryTimed {α : Type*} (H : List α) (offset pageSize : ℕ) : TimeM ℕ (PageResult α) :=
  let res := pageHistory H offset pageSize
  ⟨res, 1 + res.items.length⟩

/-- Length of a returned page is `min pageSize (H.length - offset)`. -/
theorem pageHistory_items_length {α : Type*} (H : List α) (offset pageSize : ℕ) :
    (pageHistory H offset pageSize).items.length = min pageSize (H.length - offset) := by
  simp [pageHistory]

/-- Slice returned by `pageHistory`. -/
theorem pageHistory_items {α : Type*} (H : List α) (offset pageSize : ℕ) :
    (pageHistory H offset pageSize).items = (H.drop offset).take pageSize := by
  rfl

/-- Next cursor returned by `pageHistory`. -/
theorem pageHistory_nextCursor {α : Type*} (H : List α) (offset pageSize : ℕ) :
    (pageHistory H offset pageSize).nextCursor =
      if offset + pageSize < H.length then some (offset + pageSize) else none := by
  rfl

/-- Exact time bound `≤ pageSize + 1` for Algorithm 1 (`O(p)` after cursor resolution). -/
theorem pageHistoryTimed_time_le {α : Type*} (H : List α) (offset pageSize : ℕ) :
    (pageHistoryTimed H offset pageSize).time ≤ pageSize + 1 := by
  dsimp only [pageHistoryTimed]
  rw [pageHistory_items_length]
  omega

/-- Iteratively collect all pages starting from `offset` with `fuel` page steps. -/
def collectPages {α : Type*} (H : List α) (pageSize : ℕ) : ℕ → ℕ → List (List α)
  | 0, _ => []
  | fuel + 1, offset =>
    let res := pageHistory H offset pageSize
    match res.nextCursor with
    | none => [res.items]
    | some next => res.items :: collectPages H pageSize fuel next

/-- Iterated pagination with `pageSize > 0` and sufficient fuel covers `H.drop offset` completely
in order. -/
theorem flatten_collectPages {α : Type*} (H : List α) {pageSize : ℕ} (hp : 0 < pageSize) :
    ∀ fuel offset, H.length - offset ≤ fuel * pageSize →
      (collectPages H pageSize fuel offset).flatten = H.drop offset
  | 0, offset, hlen => by
    have hge : H.length ≤ offset := by omega
    simp [collectPages, List.drop_eq_nil_of_le hge]
  | fuel + 1, offset, hlen => by
    unfold collectPages pageHistory
    dsimp only
    split_ifs with hlt
    · simp only [List.flatten_cons]
      have hrem : H.length - (offset + pageSize) ≤ fuel * pageSize := by
        have : (fuel + 1) * pageSize = fuel * pageSize + pageSize := Nat.succ_mul fuel pageSize
        omega
      rw [flatten_collectPages H hp fuel (offset + pageSize) hrem, ← List.drop_drop,
        List.take_append_drop]
    · simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
      exact List.take_of_length_le (by simp; omega)

/-- Starting from offset `0` with `pageSize > 0`, iterated pagination recovers the full history `H`
in at most `H.length` pages (in fact `⌈H.length / pageSize⌉` pages). -/
theorem flatten_collectPages_zero {α : Type*} (H : List α) {pageSize : ℕ} (hp : 0 < pageSize) :
    (collectPages H pageSize H.length 0).flatten = H := by
  have hbound : H.length - 0 ≤ H.length * pageSize := by
    calc H.length - 0 = H.length * 1 := by omega
      _ ≤ H.length * pageSize := Nat.mul_le_mul_left H.length hp
  simpa using flatten_collectPages H hp H.length 0 hbound

/-! ### Compaction window and bounded cost cache (§3.5, §3.6, Proposition 3.2) -/

/-- Compaction window state recording the current epoch and optional prefill estimate (§3.6,
`main.tex:440-446`). -/
@[ext]
structure CompactionWindow where
  /-- Current compaction epoch ordinal. -/
  epoch : ℕ
  /-- Optional prefill representation-cost estimate for the current window. -/
  prefillEstimate : Option ℕ
  deriving DecidableEq, Repr

/-- Starting a new compaction window increments the epoch ordinal and clears the prefill
estimate (`main.tex:444-445`). -/
def CompactionWindow.advance (w : CompactionWindow) : CompactionWindow :=
  ⟨w.epoch + 1, none⟩

/-- A finite bounded cost cache storing at most `capacity` distinct key-cost entries (§3.5). -/
@[ext]
structure BoundedCostCache (K : Type*) where
  /-- Explicit entry capacity `C`. -/
  capacity : ℕ
  /-- Cached `(key, cost)` entries with distinct keys. -/
  entries : List (K × ℕ)
  /-- Keys stored in the cache are distinct. -/
  nodupKeys : (entries.map Prod.fst).Nodup
  /-- The number of cached entries never exceeds `capacity`. -/
  size_le : entries.length ≤ capacity

namespace BoundedCostCache

/-- Empty cost cache with capacity `C`. -/
def empty {K : Type*} (C : ℕ) : BoundedCostCache K where
  capacity := C
  entries := []
  nodupKeys := List.nodup_nil
  size_le := Nat.zero_le C

/-- Current number of cached entries. -/
def size {K : Type*} (C : BoundedCostCache K) : ℕ :=
  C.entries.length

/-- The number of cached entries never exceeds `C.capacity`. -/
theorem size_le_capacity {K : Type*} (C : BoundedCostCache K) : C.size ≤ C.capacity :=
  C.size_le

/-- Capacity of `BoundedCostCache.empty`. -/
theorem capacity_empty {K : Type*} (C : ℕ) : (empty (K := K) C).capacity = C := by rfl

/-- Size of `BoundedCostCache.empty` is `0`. -/
theorem size_empty {K : Type*} (C : ℕ) : (empty (K := K) C).size = 0 := by rfl

/-- Look up a cached cost for key `k`. -/
def lookup {K : Type*} [DecidableEq K] (C : BoundedCostCache K) (k : K) : Option ℕ :=
  (C.entries.find? fun p => decide (p.1 = k)).map Prod.snd

/-- Cache recomputability invariant (Proposition 3.2): every cached entry agrees with the exact
measurement function `cost`. -/
def Recomputable {K : Type*} [DecidableEq K] (cost : K → ℕ) (C : BoundedCostCache K) : Prop :=
  ∀ k v, C.lookup k = some v → v = cost k

/-- The empty cache is trivially recomputable for any cost function. -/
theorem recomputable_empty {K : Type*} [DecidableEq K] (cost : K → ℕ) (C : ℕ) :
    (empty (K := K) C).Recomputable cost := by
  intro k v h
  simp [empty, lookup] at h

/-- Evict any subset `S` of keys from `C`, preserving capacity and key uniqueness. -/
def evict {K : Type*} [DecidableEq K] (C : BoundedCostCache K) (S : Finset K) :
    BoundedCostCache K where
  capacity := C.capacity
  entries := C.entries.filter fun p => decide (p.1 ∉ S)
  nodupKeys := by
    have hsub : ((C.entries.filter fun p => decide (p.1 ∉ S)).map Prod.fst).Sublist
        (C.entries.map Prod.fst) :=
      (List.filter_sublist).map Prod.fst
    exact C.nodupKeys.sublist hsub
  size_le := List.length_filter_le _ _ |>.trans C.size_le

/-- Measure cost of `k` using cache `C`, falling back to exact recomputation `cost k` on miss. -/
def cachedCost {K : Type*} [DecidableEq K] (C : BoundedCostCache K) (cost : K → ℕ) (k : K) : ℕ :=
  (C.lookup k).getD (cost k)

/-- Lookup in `C.evict S` returns `none` for evicted keys and agrees with `C.lookup` otherwise. -/
theorem lookup_evict_eq_some_imp {K : Type*} [DecidableEq K] (C : BoundedCostCache K)
    (S : Finset K) {k : K} {v : ℕ} (h : (C.evict S).lookup k = some v) :
    C.lookup k = some v := by
  unfold lookup at h ⊢
  unfold evict at h
  obtain ⟨p, hfind, rfl⟩ := Option.map_eq_some_iff.mp h
  have hmem := List.mem_of_find?_eq_some hfind
  dsimp only at hmem
  have hp_pred := List.find?_some hfind
  have hp_eq : p.1 = k := of_decide_eq_true hp_pred
  have hp_in : p ∈ C.entries := (List.mem_filter.mp hmem).1
  cases hfindC : C.entries.find? (fun q => decide (q.1 = k)) with
  | none =>
    exact absurd (List.find?_eq_none.mp hfindC p hp_in) (by simp [hp_eq])
  | some q =>
    have hq_in : q ∈ C.entries := List.mem_of_find?_eq_some hfindC
    have hq_pred := List.find?_some hfindC
    have hq_eq : q.1 = k := of_decide_eq_true hq_pred
    have hpq : p = q := by
      have hnd := C.nodupKeys
      have hkey : p.1 = q.1 := hp_eq.trans hq_eq.symm
      clear hfind hfindC hp_pred hp_eq hq_pred hq_eq hmem h
      generalize C.entries = L at hnd hp_in hq_in
      induction L with
      | nil => cases hp_in
      | cons a rest ih =>
        simp only [List.map_cons, List.nodup_cons] at hnd
        obtain ⟨hnotmem, hnd_rest⟩ := hnd
        rcases List.mem_cons.mp hp_in with rfl | hp'
        · rcases List.mem_cons.mp hq_in with rfl | hq'
          · rfl
          · exact absurd (hkey ▸ List.mem_map_of_mem (f := Prod.fst) hq') hnotmem
        · rcases List.mem_cons.mp hq_in with rfl | hq'
          · exact absurd (hkey.symm ▸ List.mem_map_of_mem (f := Prod.fst) hp') hnotmem
          · exact ih hnd_rest hp' hq'
    simp [hpq]

/-- Evicting any subset preserves recomputability. -/
theorem Recomputable.evict {K : Type*} [DecidableEq K] {cost : K → ℕ} {C : BoundedCostCache K}
    (hrec : C.Recomputable cost) (S : Finset K) :
    (C.evict S).Recomputable cost :=
  fun k v h => hrec k v (C.lookup_evict_eq_some_imp S h)

/-- A recomputable cache always returns the exact cost `cost k`. -/
theorem Recomputable.cachedCost_eq {K : Type*} [DecidableEq K] {cost : K → ℕ}
    {C : BoundedCostCache K} (hrec : C.Recomputable cost) (k : K) :
    C.cachedCost cost k = cost k := by
  unfold cachedCost
  cases h : C.lookup k with
  | none => rfl
  | some v => exact hrec k v h

end BoundedCostCache

/-! ### Budgeted suffix compaction (Algorithm 3, Lemma 4.1, Thm 5.2, App A.2–A.3) -/

/-- Backward scan loop of Algorithm 3 (`main.tex:569-581`) operating on reversed history `rev`,
remaining budget `b`, and accumulated suffix `acc`. -/
def compactScan {V : Type*} (cost : String → ℕ) (trunc : String → ℕ → String) :
    List (TraceItem V) → ℕ → List (TraceItem V) → List (TraceItem V)
  | [], _, acc => acc
  | h :: rest, b, acc =>
    let c := cost h.payload
    if c ≤ b then
      compactScan cost trunc rest (b - c) (h :: acc)
    else if 0 < b then
      ⟨h.id, trunc h.payload b, h.isSummary⟩ :: acc
    else
      acc

/-- Retained suffix `R(B)` selected by Algorithm 3 before prepending the summary item. -/
def compactSuffix {V : Type*} (cost : String → ℕ) (trunc : String → ℕ → String)
    (H : List (TraceItem V)) (B : ℕ) : List (TraceItem V) :=
  compactScan cost trunc H.reverse B []

/-- **Algorithm 3 (`\label{alg:compact}`, `main.tex:562-586`)**: budgeted suffix compaction
returning `(summaryId, summaryPayload)` prepended to `compactSuffix cost trunc H B`. -/
def compact {V : Type*} (cost : String → ℕ) (trunc : String → ℕ → String)
    (summaryId : V) (summaryPayload : String) (H : List (TraceItem V)) (B : ℕ) :
    List (TraceItem V) :=
  ⟨summaryId, summaryPayload, true⟩ :: compactSuffix cost trunc H B

/-- Charged-summary compaction variant (§2.5, `main.tex:306-311`): charges summary cost `s` against
`B`, compacting the suffix under budget `B - s` when `s ≤ B` and truncating the summary itself
when `s > B`. -/
def compactChargedSummary {V : Type*} (cost : String → ℕ) (trunc : String → ℕ → String)
    (summaryId : V) (summaryPayload : String) (H : List (TraceItem V)) (B : ℕ) :
    List (TraceItem V) :=
  let s := cost summaryPayload
  if s ≤ B then
    compact cost trunc summaryId summaryPayload H (B - s)
  else
    [⟨summaryId, trunc summaryPayload B, true⟩]

/-- Untruncated backward scan selecting whole items while `cost h.payload ≤ b`. -/
def wholeSuffixScan {V : Type*} (cost : String → ℕ) :
    List (TraceItem V) → ℕ → List (TraceItem V) → List (TraceItem V)
  | [], _, acc => acc
  | h :: rest, b, acc =>
    let c := cost h.payload
    if c ≤ b then
      wholeSuffixScan cost rest (b - c) (h :: acc)
    else
      acc

/-- Longest untruncated suffix selected by Algorithm 3 under budget `B`. -/
def wholeSuffix {V : Type*} (cost : String → ℕ) (H : List (TraceItem V)) (B : ℕ) :
    List (TraceItem V) :=
  wholeSuffixScan cost H.reverse B []

/-- Structural decomposition of Algorithm 3's backward scan (`compactScan` vs `wholeSuffixScan`). -/
private theorem compactScan_decomp {V : Type*} (cost : String → ℕ)
    (trunc : String → ℕ → String) :
    ∀ (rev : List (TraceItem V)) (b : ℕ) (acc : List (TraceItem V)),
      let W := wholeSuffixScan cost rev b acc
      let R := compactScan cost trunc rev b acc
      ∃ pre : List (TraceItem V),
        rev.reverse ++ acc = pre ++ W ∧
        historyCost (fun h => cost h.payload) W ≤ b + historyCost (fun h => cost h.payload) acc ∧
        ((pre = [] ∧ R = W) ∨
         (∃ init boundary, pre = init ++ [boundary] ∧
           let rem := b + historyCost (fun h => cost h.payload) acc -
             historyCost (fun h => cost h.payload) W
           rem < cost boundary.payload ∧
           R = if 0 < rem then
                 ⟨boundary.id, trunc boundary.payload rem, boundary.isSummary⟩ :: W
               else W))
  | [], b, acc =>
    ⟨[], by simp [wholeSuffixScan], by simp [wholeSuffixScan], Or.inl ⟨rfl, rfl⟩⟩
  | h :: rest, b, acc => by
    dsimp only [wholeSuffixScan, compactScan]
    by_cases hcb : cost h.payload ≤ b
    · rw [ite_eq_left hcb, ite_eq_left hcb]
      obtain ⟨pre, heq, hcost, hcases⟩ :=
        compactScan_decomp cost trunc rest (b - cost h.payload) (h :: acc)
      refine ⟨pre, ?_, ?_, ?_⟩
      · simpa [List.reverse_cons, List.append_assoc] using heq
      · simp only [historyCost_cons] at hcost
        omega
      · rcases hcases with ⟨rfl, hR⟩ | ⟨init, boundary, rfl, hlt, hR⟩
        · exact Or.inl ⟨rfl, hR⟩
        · right
          refine ⟨init, boundary, rfl, ?_, ?_⟩
          · simp only [historyCost_cons] at hlt ⊢
            have hrem_eq : b - cost h.payload + (cost h.payload +
                historyCost (fun x => cost x.payload) acc) =
                b + historyCost (fun x => cost x.payload) acc := by omega
            rwa [hrem_eq] at hlt
          · simp only [historyCost_cons] at hR ⊢
            have hrem_eq : b - cost h.payload + (cost h.payload +
                historyCost (fun x => cost x.payload) acc) =
                b + historyCost (fun x => cost x.payload) acc := by omega
            rwa [hrem_eq] at hR
    · rw [ite_eq_right hcb, ite_eq_right hcb]
      refine ⟨rest.reverse ++ [h], by simp [List.reverse_cons, List.append_assoc],
        by omega, Or.inr ⟨rest.reverse, h, rfl, ?_, ?_⟩⟩
      · have hsub : b + historyCost (fun x => cost x.payload) acc -
            historyCost (fun x => cost x.payload) acc = b := by omega
        rw [hsub]; omega
      · have hsub : b + historyCost (fun x => cost x.payload) acc -
            historyCost (fun x => cost x.payload) acc = b := by omega
        rw [hsub]

/-- Complete characterization of `compactSuffix` and `wholeSuffix` on `H` and budget `B`. -/
theorem compactSuffix_spec {V : Type*} (cost : String → ℕ) (trunc : String → ℕ → String)
    (H : List (TraceItem V)) (B : ℕ) :
    let W := wholeSuffix cost H B
    let R := compactSuffix cost trunc H B
    ∃ pre : List (TraceItem V),
      H = pre ++ W ∧
      historyCost (fun h => cost h.payload) W ≤ B ∧
      ((pre = [] ∧ R = W) ∨
       (∃ init boundary, pre = init ++ [boundary] ∧
         let rem := B - historyCost (fun h => cost h.payload) W
         rem < cost boundary.payload ∧
         R = if 0 < rem then
               ⟨boundary.id, trunc boundary.payload rem, boundary.isSummary⟩ :: W
             else W)) := by
  have h := compactScan_decomp cost trunc H.reverse B []
  simpa [wholeSuffix, compactSuffix] using h

/-- **Proposition 3.2 (Cache noninterference, `main.tex:426-438`)**:
evicting any subset `S` from a recomputable cost cache `C` preserves recomputability and leaves
the trace graph `G`, history `H`, and compacted replacement identical to exact accounting. -/
theorem cache_noninterference {V S : Type*}
    (G : TraceGraph V S) (H : List (TraceItem V))
    (policy : BudgetPolicy) (tok : String → ℕ)
    (C : BoundedCostCache String) (hrec : C.Recomputable (policy.cost tok))
    (evicted : Finset String)
    (trunc : String → ℕ → String) (summaryId : V) (summaryPayload : String) :
    (C.evict evicted).Recomputable (policy.cost tok) ∧
    (∀ x, (C.evict evicted).cachedCost (policy.cost tok) x = policy.cost tok x) ∧
    (G, H, compact ((C.evict evicted).cachedCost (policy.cost tok)) trunc summaryId
        summaryPayload H policy.limit) =
      (G, H, compact (policy.cost tok) trunc summaryId summaryPayload H policy.limit) ∧
    compact ((C.evict evicted).cachedCost (policy.cost tok)) trunc summaryId summaryPayload
        H policy.limit =
      compact (C.cachedCost (policy.cost tok)) trunc summaryId summaryPayload H policy.limit := by
  have hrec' : (C.evict evicted).Recomputable (policy.cost tok) := hrec.evict evicted
  have hfun' : (C.evict evicted).cachedCost (policy.cost tok) = policy.cost tok :=
    funext fun x => hrec'.cachedCost_eq x
  have hfun : C.cachedCost (policy.cost tok) = policy.cost tok :=
    funext fun x => hrec.cachedCost_eq x
  refine ⟨hrec', fun x => hrec'.cachedCost_eq x, by rw [hfun'], by rw [hfun', hfun]⟩

/-- **Lemma 4.1 (Suffix maximality, `main.tex:597-611`)**:
for any budget `B ∈ ℕ` and nonnegative item cost function `cost : String → ℕ`:
1. `wholeSuffix cost H B` is a suffix of `H` with total cost at most `B`;
2. every suffix `S <:+ H` with total cost at most `B` is a suffix of `wholeSuffix cost H B`
   (in particular `S.length ≤ (wholeSuffix cost H B).length`);
3. if `compactSuffix` includes an extra item beyond `wholeSuffix`, it is precisely the boundary
   item immediately preceding `wholeSuffix` truncated to the exact remaining budget
   `rem = B - cost(wholeSuffix) > 0` (and its total byte cost stays `≤ B` whenever `trunc`
   respects `rem`). -/
theorem suffix_maximality {V : Type*} (cost : String → ℕ) (trunc : String → ℕ → String)
    (H : List (TraceItem V)) (B : ℕ) :
    wholeSuffix cost H B <:+ H ∧
    historyCost (fun h => cost h.payload) (wholeSuffix cost H B) ≤ B ∧
    (∀ S : List (TraceItem V), S <:+ H →
      historyCost (fun h => cost h.payload) S ≤ B →
      S <:+ wholeSuffix cost H B ∧ S.length ≤ (wholeSuffix cost H B).length) ∧
    (compactSuffix cost trunc H B = wholeSuffix cost H B ∨
      ∃ init boundary, H = init ++ [boundary] ++ wholeSuffix cost H B ∧
        let rem := B - historyCost (fun h => cost h.payload) (wholeSuffix cost H B)
        0 < rem ∧ rem < cost boundary.payload ∧
        compactSuffix cost trunc H B =
          ⟨boundary.id, trunc boundary.payload rem, boundary.isSummary⟩ ::
            wholeSuffix cost H B) := by
  obtain ⟨pre, hH, hWcost, hcases⟩ := compactSuffix_spec cost trunc H B
  refine ⟨⟨pre, hH.symm⟩, hWcost, ?_, ?_⟩
  · intro S hSH hScost
    obtain ⟨preS, hpreS⟩ := hSH
    have hlen : S.length ≤ (wholeSuffix cost H B).length := by
      by_contra hgt
      have hgt' : (wholeSuffix cost H B).length < S.length := Nat.lt_of_not_ge hgt
      rcases hcases with ⟨rfl, _⟩ | ⟨init, boundary, rfl, hlt, _⟩
      · have hlenH : H.length = (wholeSuffix cost H B).length := by
          have := congrArg List.length hH
          simpa using this
        have hSlen : S.length ≤ H.length := by
          rw [← hpreS, List.length_append]; omega
        omega
      · have hEq : preS ++ S = (init ++ [boundary]) ++ wholeSuffix cost H B := hpreS.trans hH
        have hEq' : preS ++ S = init ++ (boundary :: wholeSuffix cost H B) := by
          simpa [List.append_assoc] using hEq
        have hlenS : (boundary :: wholeSuffix cost H B).length ≤ S.length := by
          simp only [List.length_cons]; omega
        have hlenP : preS.length ≤ init.length := by
          have := congrArg List.length hEq'
          simp only [List.length_append, List.length_cons] at this
          omega
        have hsuf : boundary :: wholeSuffix cost H B <:+ S := by
          have hdrop := congrArg (List.drop preS.length) hEq'
          rw [List.drop_left] at hdrop
          have hdrop' : (init ++ boundary :: wholeSuffix cost H B).drop preS.length =
              init.drop preS.length ++ boundary :: wholeSuffix cost H B := by
            rw [List.drop_append_of_le_length hlenP]
          rw [hdrop'] at hdrop
          exact ⟨init.drop preS.length, hdrop.symm⟩
        have hbc := historyCost_le_of_suffix (fun h => cost h.payload) hsuf
        rw [historyCost_cons] at hbc
        omega
    have hEq : preS ++ S = pre ++ wholeSuffix cost H B := hpreS.trans hH
    have hlenP : pre.length ≤ preS.length := by
      have := congrArg List.length hEq
      simp only [List.length_append] at this
      omega
    have hsuf : S <:+ wholeSuffix cost H B := by
      have hdrop := congrArg (List.drop pre.length) hEq
      rw [List.drop_left, List.drop_append_of_le_length hlenP] at hdrop
      exact ⟨preS.drop pre.length, hdrop⟩
    exact ⟨hsuf, hlen⟩
  · rcases hcases with ⟨_, hR⟩ | ⟨init, boundary, rfl, hlt, hR⟩
    · exact Or.inl hR
    · by_cases hpos : 0 < B - historyCost (fun h => cost h.payload) (wholeSuffix cost H B)
      · right
        refine ⟨init, boundary, by simpa [List.append_assoc] using hH, hpos, hlt, ?_⟩
        simpa [hpos] using hR
      · left
        simpa [hpos] using hR

/-- Compaction preserves `TraceReferenceConsistent` whenever truncation does not introduce new
trace references (`main.tex:377-379`). -/
theorem TraceReferenceConsistent.compact {V S : Type*} {G : TraceGraph V S}
    {H : List (TraceItem V)} {external : Set V} {refs : TraceItem V → Finset V}
    (hcons : TraceReferenceConsistent G H external refs)
    (cost : String → ℕ) (trunc : String → ℕ → String)
    (htrunc : ∀ (h : TraceItem V) (b : ℕ),
      refs ⟨h.id, trunc h.payload b, h.isSummary⟩ ⊆ refs h)
    (summaryId : V) (summaryPayload : String) (B : ℕ) :
    TraceReferenceConsistent G (compact cost trunc summaryId summaryPayload H B) external refs := by
  obtain ⟨hWsuf, _, _, hRcases⟩ := suffix_maximality cost trunc H B
  intro x hx hns v hv
  simp only [Papers.arxiv_2605_22879.compact, List.mem_cons] at hx
  rcases hx with rfl | hxR
  · simp at hns
  · rcases hRcases with hRW | ⟨init, boundary, hH, _, _, hRb⟩
    · rw [hRW] at hxR
      exact hcons x (hWsuf.subset hxR) hns v hv
    · rw [hRb, List.mem_cons] at hxR
      rcases hxR with rfl | hxW
      · have hmem : boundary ∈ H := by rw [hH]; simp
        exact hcons boundary hmem hns v (htrunc boundary _ hv)
      · exact hcons x (hWsuf.subset hxW) hns v hv

/-- Valid replacement history predicate (Appendix A.2, `main.tex:1199-1206`): the sequence starts
with a summary item, every payload is valid UTF-8, and every non-summary item comes either
verbatim from `H` or via boundary-safe truncation of a single boundary item. -/
def IsValidReplacement {V : Type*} (H R : List (TraceItem V))
    (marker : String) (trunc : String → ℕ → String) : Prop :=
  (∃ s rest, R = s :: rest ∧ s.isSummary = true) ∧
  (∀ item ∈ R, item.payload.toByteArray.IsValidUTF8) ∧
  (∀ item ∈ R.tail, item ∈ H ∨
    ∃ orig ∈ H, ∃ b > 0, item = ⟨orig.id, trunc orig.payload b, orig.isSummary⟩ ∧
      IsBoundarySafe marker trunc)

/-- **Appendix A.2 (Replacement validity, `main.tex:1199-1206`)**:
when `trunc` is boundary-safe (e.g. `middleTruncate` with a nonempty marker), Algorithm 3 returns
a valid replacement history. -/
theorem replacement_validity {V : Type*} (cost : String → ℕ)
    {marker : String} {trunc : String → ℕ → String} (hsafe : IsBoundarySafe marker trunc)
    (summaryId : V) (summaryPayload : String) (H : List (TraceItem V)) (B : ℕ) :
    IsValidReplacement H (compact cost trunc summaryId summaryPayload H B) marker trunc := by
  obtain ⟨hWsuf, _, _, hRcases⟩ := suffix_maximality cost trunc H B
  refine ⟨⟨⟨summaryId, summaryPayload, true⟩, compactSuffix cost trunc H B, rfl, rfl⟩,
    fun item _ => item.payload.isValidUTF8, ?_⟩
  intro item hmem
  simp only [compact, List.tail_cons] at hmem
  rcases hRcases with hRW | ⟨init, boundary, hH, hpos, _, hRb⟩
  · rw [hRW] at hmem
    exact Or.inl (hWsuf.subset hmem)
  · rw [hRb, List.mem_cons] at hmem
    rcases hmem with rfl | hW
    · exact Or.inr ⟨boundary, by rw [hH]; simp, _, hpos, rfl, hsafe⟩
    · exact Or.inl (hWsuf.subset hW)

/-- **Appendix A.3 (Budget monotonicity, `main.tex:1208-1215`)**:
if `B₁ ≤ B₂`, then:
1. the untruncated suffix satisfies `wholeSuffix cost H B₁ <:+ wholeSuffix cost H B₂`;
2. either `compactSuffix cost trunc H B₁ <:+ compactSuffix cost trunc H B₂`, or
   `compactSuffix cost trunc H B₁` begins with a boundary item `h_j` truncated at budget `b₁ > 0`
   where under `B₂` either `h_j` is retained whole (`h_j :: W₁ <:+ W₂`) or `h_j` is truncated at a
   larger budget `b₂ ≥ b₁` (`compactSuffix H B₂ = trunc h_j b₂ :: W₁`). -/
theorem budget_monotonicity {V : Type*} (cost : String → ℕ) (trunc : String → ℕ → String)
    (H : List (TraceItem V)) {B₁ B₂ : ℕ} (hB : B₁ ≤ B₂) :
    let W₁ := wholeSuffix cost H B₁
    let W₂ := wholeSuffix cost H B₂
    let R₁ := compactSuffix cost trunc H B₁
    let R₂ := compactSuffix cost trunc H B₂
    W₁ <:+ W₂ ∧
    (R₁ <:+ R₂ ∨
      ∃ boundary b₁, 0 < b₁ ∧
        R₁ = ⟨boundary.id, trunc boundary.payload b₁, boundary.isSummary⟩ :: W₁ ∧
        (boundary :: W₁ <:+ W₂ ∨
          ∃ b₂, b₁ ≤ b₂ ∧
            R₂ = ⟨boundary.id, trunc boundary.payload b₂, boundary.isSummary⟩ :: W₁)) := by
  dsimp only
  obtain ⟨hW₁suf, hW₁cost, _, hR₁cases⟩ := suffix_maximality cost trunc H B₁
  obtain ⟨hW₂suf, hW₂cost, hW₂max, hR₂cases⟩ := suffix_maximality cost trunc H B₂
  have hW₁W₂ : wholeSuffix cost H B₁ <:+ wholeSuffix cost H B₂ :=
    (hW₂max _ hW₁suf (hW₁cost.trans hB)).1
  have hW₂R₂ : wholeSuffix cost H B₂ <:+ compactSuffix cost trunc H B₂ := by
    rcases hR₂cases with hEq | ⟨_, _, _, _, _, hEq⟩
    · rw [hEq]
    · rw [hEq]; exact List.suffix_cons _ _
  refine ⟨hW₁W₂, ?_⟩
  rcases hR₁cases with hR₁W₁ | ⟨init₁, bnd₁, hH₁, hpos₁, hlt₁, hR₁b⟩
  · left
    rw [hR₁W₁]
    exact hW₁W₂.trans hW₂R₂
  · right
    refine ⟨bnd₁, B₁ - historyCost (fun h => cost h.payload) (wholeSuffix cost H B₁),
      hpos₁, hR₁b, ?_⟩
    obtain ⟨mid, hmid⟩ := hW₁W₂
    cases mid with
    | nil =>
      right
      have hWeq : wholeSuffix cost H B₁ = wholeSuffix cost H B₂ := by simpa using hmid
      refine ⟨B₂ - historyCost (fun h => cost h.payload) (wholeSuffix cost H B₂),
        by rw [← hWeq]; omega, ?_⟩
      rcases hR₂cases with hR₂W₂ | ⟨init₂, bnd₂, hH₂, _, _, hR₂b⟩
      · exfalso
        obtain ⟨pre₂, hH₂, _, hcases₂⟩ := compactSuffix_spec cost trunc H B₂
        rcases hcases₂ with ⟨rfl, _⟩ | ⟨init₂, bnd₂, rfl, hlt₂, hEq₂⟩
        · have hlen := congrArg List.length (hH₁.symm.trans hH₂)
          rw [hWeq] at hlen
          simp only [List.length_append, List.length_cons, List.length_nil] at hlen
          omega
        · have hpos₂ : 0 < B₂ - historyCost (fun h => cost h.payload) (wholeSuffix cost H B₂) := by
            rw [← hWeq]; omega
          rw [ite_eq_left hpos₂] at hEq₂
          have hlen := congrArg List.length (hR₂W₂.symm.trans hEq₂)
          simp at hlen
      · have hEqH : (init₁ ++ [bnd₁]) ++ wholeSuffix cost H B₁ =
            (init₂ ++ [bnd₂]) ++ wholeSuffix cost H B₁ := by
          have h1 : (init₁ ++ [bnd₁]) ++ wholeSuffix cost H B₁ =
              (init₂ ++ [bnd₂]) ++ wholeSuffix cost H B₂ := hH₁.symm.trans hH₂
          rwa [← hWeq] at h1
        have hpre : init₁ ++ [bnd₁] = init₂ ++ [bnd₂] := List.append_cancel_right hEqH
        have hbnd : bnd₁ = bnd₂ := by
          have := congrArg List.getLast? hpre
          simpa using this
        rw [hR₂b, ← hbnd, ← hWeq]
    | cons a l =>
      left
      obtain ⟨pre₂, hpre₂⟩ := hW₂suf
      have hEqH : (pre₂ ++ a :: l) ++ wholeSuffix cost H B₁ =
          (init₁ ++ [bnd₁]) ++ wholeSuffix cost H B₁ := by
        calc (pre₂ ++ a :: l) ++ wholeSuffix cost H B₁
            = pre₂ ++ (a :: l ++ wholeSuffix cost H B₁) := List.append_assoc _ _ _
          _ = pre₂ ++ wholeSuffix cost H B₂ := by rw [hmid]
          _ = H := hpre₂
          _ = (init₁ ++ [bnd₁]) ++ wholeSuffix cost H B₁ := hH₁
      have hpre : pre₂ ++ a :: l = init₁ ++ [bnd₁] := List.append_cancel_right hEqH
      have hlast : (a :: l).getLast (List.cons_ne_nil a l) = bnd₁ := by
        have h1 : (pre₂ ++ a :: l).getLast? = (init₁ ++ [bnd₁]).getLast? :=
          congrArg List.getLast? hpre
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil a l),
          List.getLast?_eq_some_getLast (List.cons_ne_nil a l)] at h1
        simpa using h1
      have hdropLast : (a :: l).dropLast ++ [bnd₁] = a :: l := by
        rw [← hlast, List.dropLast_append_getLast (List.cons_ne_nil a l)]
      refine ⟨(a :: l).dropLast, ?_⟩
      calc (a :: l).dropLast ++ bnd₁ :: wholeSuffix cost H B₁
          = ((a :: l).dropLast ++ [bnd₁]) ++ wholeSuffix cost H B₁ := by
            simp [List.append_assoc]
        _ = (a :: l) ++ wholeSuffix cost H B₁ := by rw [hdropLast]
        _ = wholeSuffix cost H B₂ := hmid

/-! ### Theorem 5.2: Compaction time and output space bounds (`main.tex:761-774`) -/

/-- Timed backward scan for cached item costs (`1` tick per inspected item). -/
def compactScanCached {V : Type*} (cost : String → ℕ) (trunc : String → ℕ → String) :
    List (TraceItem V) → ℕ → List (TraceItem V) → TimeM ℕ (List (TraceItem V))
  | [], _, acc => pure acc
  | h :: rest, b, acc => do
    TimeM.tick 1
    let c := cost h.payload
    if c ≤ b then
      compactScanCached cost trunc rest (b - c) (h :: acc)
    else if 0 < b then
      pure (⟨h.id, trunc h.payload b, h.isSummary⟩ :: acc)
    else
      pure acc

/-- Timed Algorithm 3 with cached item costs (Theorem 5.2). -/
def compactCachedTimed {V : Type*} (cost : String → ℕ) (trunc : String → ℕ → String)
    (summaryId : V) (summaryPayload : String) (H : List (TraceItem V)) (B : ℕ) :
    TimeM ℕ (List (TraceItem V)) := do
  let suf ← compactScanCached cost trunc H.reverse B []
  TimeM.tick 1
  pure (⟨summaryId, summaryPayload, true⟩ :: suf)

/-- Timed backward scan without cached costs (`1 + |h_i|_bytes` ticks per inspected item). -/
def compactScanUncached {V : Type*} (cost : String → ℕ) (trunc : String → ℕ → String) :
    List (TraceItem V) → ℕ → List (TraceItem V) → TimeM ℕ (List (TraceItem V))
  | [], _, acc => pure acc
  | h :: rest, b, acc => do
    TimeM.tick (1 + h.payload.utf8ByteSize)
    let c := cost h.payload
    if c ≤ b then
      compactScanUncached cost trunc rest (b - c) (h :: acc)
    else if 0 < b then
      pure (⟨h.id, trunc h.payload b, h.isSummary⟩ :: acc)
    else
      pure acc

/-- Timed Algorithm 3 without cached item costs (Theorem 5.2). -/
def compactUncachedTimed {V : Type*} (cost : String → ℕ) (trunc : String → ℕ → String)
    (summaryId : V) (summaryPayload : String) (H : List (TraceItem V)) (B : ℕ) :
    TimeM ℕ (List (TraceItem V)) := do
  let suf ← compactScanUncached cost trunc H.reverse B []
  TimeM.tick 1
  pure (⟨summaryId, summaryPayload, true⟩ :: suf)

/-- The inspected suffix `h_j, ..., h_n` read by Algorithm 3 (the whole retained items plus the
first rejecting boundary item `h_j`, if any). -/
def inspectedSuffixScan {V : Type*} (cost : String → ℕ) :
    List (TraceItem V) → ℕ → List (TraceItem V) → List (TraceItem V)
  | [], _, acc => acc
  | h :: rest, b, acc =>
    let c := cost h.payload
    if c ≤ b then
      inspectedSuffixScan cost rest (b - c) (h :: acc)
    else
      h :: acc

/-- The inspected suffix `h_j, ..., h_n` of `H` under budget `B` (`main.tex:764`). -/
def inspectedSuffix {V : Type*} (cost : String → ℕ) (H : List (TraceItem V)) (B : ℕ) :
    List (TraceItem V) :=
  inspectedSuffixScan cost H.reverse B []

private theorem compactScanCached_spec {V : Type*} (cost : String → ℕ)
    (trunc : String → ℕ → String) :
    ∀ (rev : List (TraceItem V)) (b : ℕ) (acc : List (TraceItem V)),
      (compactScanCached cost trunc rev b acc).ret = compactScan cost trunc rev b acc ∧
      (compactScanCached cost trunc rev b acc).time + acc.length ≤
        (compactScan cost trunc rev b acc).length + 1
  | [], _, acc => by simp [compactScanCached, compactScan]
  | h :: rest, b, acc => by
    unfold compactScanCached compactScan
    by_cases hcb : cost h.payload ≤ b
    · simp only [hcb, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
      obtain ⟨hret, htime⟩ :=
        compactScanCached_spec cost trunc rest (b - cost h.payload) (h :: acc)
      simp only [List.length_cons] at htime
      exact ⟨hret, by omega⟩
    · by_cases hb : 0 < b
      · simp only [hcb, hb, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind,
          TimeM.time_tick, TimeM.time_pure, List.length_cons]
        exact ⟨trivial, by omega⟩
      · simp only [hcb, hb, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind,
          TimeM.time_tick, TimeM.time_pure]
        exact ⟨trivial, by omega⟩

private theorem compactScanUncached_spec {V : Type*} (cost : String → ℕ)
    (trunc : String → ℕ → String) :
    ∀ (rev : List (TraceItem V)) (b : ℕ) (acc : List (TraceItem V)),
      (compactScanUncached cost trunc rev b acc).ret = compactScan cost trunc rev b acc ∧
      (compactScanUncached cost trunc rev b acc).time +
          acc.length + (acc.map fun x => x.payload.utf8ByteSize).sum ≤
        ((compactScan cost trunc rev b acc).length + 1) +
          ((inspectedSuffixScan cost rev b acc).map fun x => x.payload.utf8ByteSize).sum
  | [], _, acc => by simp [compactScanUncached, compactScan, inspectedSuffixScan]
  | h :: rest, b, acc => by
    unfold compactScanUncached compactScan inspectedSuffixScan
    by_cases hcb : cost h.payload ≤ b
    · simp only [hcb, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
      obtain ⟨hret, htime⟩ :=
        compactScanUncached_spec cost trunc rest (b - cost h.payload) (h :: acc)
      simp only [List.length_cons, List.map_cons, List.sum_cons] at htime
      exact ⟨hret, by omega⟩
    · by_cases hb : 0 < b
      · simp only [hcb, hb, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind,
          TimeM.time_tick, TimeM.time_pure, List.length_cons, List.map_cons, List.sum_cons]
        exact ⟨trivial, by omega⟩
      · simp only [hcb, hb, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind,
          TimeM.time_tick, TimeM.time_pure, List.map_cons, List.sum_cons]
        exact ⟨trivial, by omega⟩

/-- Exact cached compaction bounds: return value matches `compact`, output length is `q + 1`, and
time is at most `q + 2` where `q = (compactSuffix cost trunc H B).length`. -/
theorem compactCachedTimed_spec {V : Type*} (cost : String → ℕ) (trunc : String → ℕ → String)
    (summaryId : V) (summaryPayload : String) (H : List (TraceItem V)) (B : ℕ) :
    (compactCachedTimed cost trunc summaryId summaryPayload H B).ret =
      compact cost trunc summaryId summaryPayload H B ∧
    (compactCachedTimed cost trunc summaryId summaryPayload H B).ret.length =
      (compactSuffix cost trunc H B).length + 1 ∧
    (compactCachedTimed cost trunc summaryId summaryPayload H B).time ≤
      (compactSuffix cost trunc H B).length + 2 := by
  obtain ⟨hret, htime⟩ := compactScanCached_spec cost trunc H.reverse B []
  unfold compactCachedTimed compact compactSuffix
  simp only [List.length_nil, add_zero] at htime
  refine ⟨?_, ?_, ?_⟩
  · simp [hret]
  · simp [hret]
  · simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
    omega

/-- Exact uncached compaction bounds: return value matches `compact`, and time is at most
`(q + 2) + ∑_{h ∈ inspectedSuffix} |h|_bytes`. -/
theorem compactUncachedTimed_spec {V : Type*} (cost : String → ℕ) (trunc : String → ℕ → String)
    (summaryId : V) (summaryPayload : String) (H : List (TraceItem V)) (B : ℕ) :
    (compactUncachedTimed cost trunc summaryId summaryPayload H B).ret =
      compact cost trunc summaryId summaryPayload H B ∧
    (compactUncachedTimed cost trunc summaryId summaryPayload H B).time ≤
      (compactSuffix cost trunc H B).length + 2 +
        ((inspectedSuffix cost H B).map fun x => x.payload.utf8ByteSize).sum := by
  obtain ⟨hret, htime⟩ := compactScanUncached_spec cost trunc H.reverse B []
  unfold compactUncachedTimed compact compactSuffix inspectedSuffix
  simp only [List.length_nil, List.map_nil, List.sum_nil, add_zero] at htime
  refine ⟨by simp [hret], ?_⟩
  simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
  omega

/-- Input bundle for Theorem 5.2 asymptotic compaction bounds. -/
structure CompactionQuery (V : Type*) where
  /-- Item payload cost function. -/
  cost : String → ℕ
  /-- Boundary truncation function. -/
  trunc : String → ℕ → String
  /-- Summary identifier. -/
  summaryId : V
  /-- Summary payload string. -/
  summaryPayload : String
  /-- Input trace history. -/
  history : List (TraceItem V)
  /-- Budget limit `B`. -/
  budget : ℕ

/-- **Theorem 5.2 (Compaction bounds, `main.tex:761-774`)**:
1. With cached item costs, Algorithm 3 runs in `O(q + 1)` time and `O(q + 1)` output space;
2. Without cached costs, Algorithm 3 runs in `O(q + 1 + ∑_{i=j}^n |h_i|)` time. -/
theorem compaction_bounds (V : Type*) :
    CostIsBigO Filter.atTop (fun q : ℕ => (q : ℝ) + 1)
      (fun r : CompactionQuery V => (compactSuffix r.cost r.trunc r.history r.budget).length)
      (fun r : CompactionQuery V =>
        (compactCachedTimed r.cost r.trunc r.summaryId r.summaryPayload r.history r.budget).time) ∧
    CostIsBigO Filter.atTop (fun q : ℕ => (q : ℝ) + 1)
      (fun r : CompactionQuery V => (compactSuffix r.cost r.trunc r.history r.budget).length)
      (fun r : CompactionQuery V =>
        (compactCachedTimed r.cost r.trunc r.summaryId r.summaryPayload
          r.history r.budget).ret.length) ∧
    CostIsBigO Filter.atTop (fun p : ℕ × ℕ => (p.1 : ℝ) + 1 + (p.2 : ℝ))
      (fun r : CompactionQuery V =>
        ((compactSuffix r.cost r.trunc r.history r.budget).length,
          ((inspectedSuffix r.cost r.history r.budget).map fun x => x.payload.utf8ByteSize).sum))
      (fun r : CompactionQuery V =>
        (compactUncachedTimed r.cost r.trunc r.summaryId r.summaryPayload
          r.history r.budget).time) := by
  refine ⟨?_, ?_, ?_⟩
  · refine CostIsBigO.of_le_nat (F := fun q => q + 2) (fun _ _ h => Nat.add_le_add_right h 2) ?_
      (fun r => (compactCachedTimed_spec r.cost r.trunc r.summaryId r.summaryPayload
        r.history r.budget).2.2)
    refine IsBigO.of_bound 2 ?_
    filter_upwards with q
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    push_cast
    linarith
  · refine CostIsBigO.of_le_nat (F := fun q => q + 1) (fun _ _ h => Nat.add_le_add_right h 1) ?_
      (fun r => le_of_eq (compactCachedTimed_spec r.cost r.trunc r.summaryId r.summaryPayload
        r.history r.budget).2.1)
    refine IsBigO.of_bound 1 ?_
    filter_upwards with q
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    push_cast
    linarith
  · refine CostIsBigO.of_le_nat (F := fun p : ℕ × ℕ => p.1 + 2 + p.2)
      (fun _ _ h => Nat.add_le_add (Nat.add_le_add_right h.1 2) h.2) ?_
      (fun r => (compactUncachedTimed_spec r.cost r.trunc r.summaryId r.summaryPayload
        r.history r.budget).2)
    refine IsBigO.of_bound 2 ?_
    filter_upwards with p
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    push_cast
    linarith

/-! ### Section 5.2: Budget Lower Bound (`main.tex:824-833`) -/

/-- Adaptive decision-tree algorithm querying item costs `costs : Fin n → ℕ` one index at a time
and returning a natural-number suffix length. -/
inductive CostQueryAlg (n : ℕ) where
  /-- Terminate and return the suffix length `ans`. -/
  | done (ans : ℕ)
  /-- Query the cost at index `i`, branching on the observed cost value. -/
  | query (i : Fin n) (next : ℕ → CostQueryAlg n)

namespace CostQueryAlg

/-- Output computed by `alg` on cost oracle `costs`. -/
def eval {n : ℕ} : CostQueryAlg n → (Fin n → ℕ) → ℕ
  | .done ans, _ => ans
  | .query i next, costs => eval (next (costs i)) costs

/-- Set of item indices queried by `alg` on cost oracle `costs`. -/
def queriedSet {n : ℕ} : CostQueryAlg n → (Fin n → ℕ) → Finset (Fin n)
  | .done _, _ => ∅
  | .query i next, costs => insert i (queriedSet (next (costs i)) costs)

/-- Number of cost queries executed by `alg` on `costs`. -/
def queryCount {n : ℕ} : CostQueryAlg n → (Fin n → ℕ) → ℕ
  | .done _, _ => 0
  | .query i next, costs => 1 + queryCount (next (costs i)) costs

/-- The number of distinct queried indices is at most the total query count. -/
theorem card_queriedSet_le_queryCount {n : ℕ} (alg : CostQueryAlg n) (costs : Fin n → ℕ) :
    (alg.queriedSet costs).card ≤ alg.queryCount costs := by
  induction alg with
  | done _ => simp [queriedSet, queryCount]
  | query i next ih =>
    simp only [queriedSet, queryCount]
    have h1 := Finset.card_insert_le i (queriedSet (next (costs i)) costs)
    have h2 := ih (costs i)
    omega

/-- Adversary indistinguishability: if two cost oracles agree on every index queried by `alg` on
`costs₁`, then `alg` returns the same answer on both. -/
theorem eval_eq_of_agree_on_queried {n : ℕ} (alg : CostQueryAlg n)
    {costs₁ costs₂ : Fin n → ℕ}
    (hagree : ∀ i ∈ alg.queriedSet costs₁, costs₁ i = costs₂ i) :
    alg.eval costs₁ = alg.eval costs₂ := by
  induction alg with
  | done _ => rfl
  | query i next ih =>
    have hi : costs₁ i = costs₂ i := hagree i (Finset.mem_insert_self i _)
    simp only [eval, ← hi]
    exact ih (costs₁ i) fun j hj => hagree j (Finset.mem_insert_of_mem hj)

end CostQueryAlg

/-- Exact longest fitting suffix length for a cost vector `costs : Fin n → ℕ` and budget `B`:
the maximum `k ≤ n` whose last `k` entries sum to at most `B`. -/
def maxFittingSuffixLen {n : ℕ} (costs : Fin n → ℕ) (B : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter fun k =>
    (∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => n - k ≤ j.1), costs j) ≤ B).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos n), by
      have hempty : ((Finset.univ : Finset (Fin n)).filter fun j => n - 0 ≤ j.1) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro j _
        omega
      rw [hempty]
      simp⟩⟩

private theorem sum_last_costs_of_const {n q : ℕ} (hq : q + 1 ≤ n)
    (costs : Fin n → ℕ) (hlast : ∀ j : Fin n, n - q ≤ j.1 → costs j = 1) :
    (∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => n - q ≤ j.1), costs j) = q := by
  have hsum : ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => n - q ≤ j.1), costs j =
      ∑ _j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => n - q ≤ j.1), 1 :=
    Finset.sum_congr rfl fun j hj => hlast j (Finset.mem_filter.mp hj).2
  rw [hsum, Finset.sum_const, smul_eq_mul, mul_one]
  trans (Finset.range q).card
  · refine Finset.card_bij (fun (j : Fin n) _ => j.1 - (n - q)) ?_ ?_ ?_
    · intro j hj
      have hge := (Finset.mem_filter.mp hj).2
      exact Finset.mem_range.mpr (by omega)
    · intro j₁ hj₁ j₂ hj₂ hEq
      have hge₁ := (Finset.mem_filter.mp hj₁).2
      have hge₂ := (Finset.mem_filter.mp hj₂).2
      exact Fin.ext (by omega)
    · intro t ht
      have hlt := Finset.mem_range.mp ht
      exact ⟨⟨n - q + t, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
        by dsimp; omega⟩
  · exact Finset.card_range q

/-- **Section 5.2 (Budget lower bound, `main.tex:824-833`)**:
on a history of length `n ≥ q + 1` whose last `q` items fit under budget `B = q + 1` (each of
cost `1`) and whose `(q + 1)`-st item from the end exceeds the remaining budget by `1` (cost `2`),
every exact cost-query algorithm must query all `q + 1` boundary/suffix indices, so
`alg.queryCount costs₀ ≥ q + 1`. -/
theorem budget_lower_bound {n q : ℕ} (hq : q + 1 ≤ n) (alg : CostQueryAlg n)
    (hcorrect : ∀ costs : Fin n → ℕ, alg.eval costs = maxFittingSuffixLen costs (q + 1)) :
    ∃ costs₀ : Fin n → ℕ,
      maxFittingSuffixLen costs₀ (q + 1) = q ∧ q + 1 ≤ alg.queryCount costs₀ := by
  let costs₀ : Fin n → ℕ := fun j => if n - q ≤ j.1 then 1 else 2
  have hsum_q : (∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => n - q ≤ j.1),
      costs₀ j) = q :=
    sum_last_costs_of_const hq costs₀ fun j hj => ite_eq_left hj
  have hmax₀ : maxFittingSuffixLen costs₀ (q + 1) = q := by
    apply le_antisymm
    · unfold maxFittingSuffixLen
      refine Finset.max'_le _ _ _ fun k hk => ?_
      obtain ⟨hk_lt, hk_sum⟩ := Finset.mem_filter.mp hk
      by_contra hgt
      have hge : q + 1 ≤ k := by omega
      let bnd : Fin n := ⟨n - (q + 1), by omega⟩
      have hbnd_mem : bnd ∈ (Finset.univ : Finset (Fin n)).filter (fun j => n - k ≤ j.1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [bnd]; omega⟩
      have hlast_sub : ((Finset.univ : Finset (Fin n)).filter (fun j => n - q ≤ j.1)) ⊆
          ((Finset.univ : Finset (Fin n)).filter (fun j => n - k ≤ j.1)).erase bnd := by
        intro j hj
        have hgej := (Finset.mem_filter.mp hj).2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
        intro hEq
        have := congrArg Fin.val hEq
        dsimp [bnd] at this
        omega
      have hlb : q + 2 ≤
          ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => n - k ≤ j.1), costs₀ j := by
        rw [← Finset.add_sum_erase _ _ hbnd_mem]
        have hbnd_val : costs₀ bnd = 2 := by
          dsimp [costs₀, bnd]
          rw [ite_eq_right (by omega)]
        have hrest : q ≤ ∑ j ∈ ((Finset.univ : Finset (Fin n)).filter
            (fun j => n - k ≤ j.1)).erase bnd, costs₀ j := by
          rw [← hsum_q]
          exact Finset.sum_le_sum_of_subset hlast_sub
        omega
      omega
    · unfold maxFittingSuffixLen
      exact Finset.le_max' _ q (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), by rw [hsum_q]; omega⟩)
  refine ⟨costs₀, hmax₀, ?_⟩
  let tailSet : Finset (Fin n) :=
    (Finset.univ : Finset (Fin n)).filter fun j => n - (q + 1) ≤ j.1
  have htail_card : tailSet.card = q + 1 := by
    trans (Finset.range (q + 1)).card
    · refine Finset.card_bij (fun (j : Fin n) _ => j.1 - (n - (q + 1))) ?_ ?_ ?_
      · intro j hj
        have := (Finset.mem_filter.mp hj).2
        exact Finset.mem_range.mpr (by omega)
      · intro j₁ hj₁ j₂ hj₂ hEq
        have h₁ := (Finset.mem_filter.mp hj₁).2
        have h₂ := (Finset.mem_filter.mp hj₂).2
        exact Fin.ext (by omega)
      · intro t ht
        have := Finset.mem_range.mp ht
        exact ⟨⟨n - (q + 1) + t, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩
    · exact Finset.card_range (q + 1)
  have hsub : tailSet ⊆ alg.queriedSet costs₀ := by
    intro i hi
    by_contra hnot
    have hge_i := (Finset.mem_filter.mp hi).2
    by_cases hibnd : i.1 = n - (q + 1)
    · let costs₁ : Fin n → ℕ := fun j => if j = i then 1 else costs₀ j
      have hagree : ∀ j ∈ alg.queriedSet costs₀, costs₀ j = costs₁ j := by
        intro j hj
        have hji : j ≠ i := fun hEq => hnot (hEq ▸ hj)
        simp [costs₁, hji]
      have heval : maxFittingSuffixLen costs₁ (q + 1) = q := by
        rw [← hcorrect costs₁, ← alg.eval_eq_of_agree_on_queried hagree, hcorrect costs₀, hmax₀]
      have hfit : q + 1 ≤ maxFittingSuffixLen costs₁ (q + 1) := by
        unfold maxFittingSuffixLen
        refine Finset.le_max' _ (q + 1) (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), ?_⟩)
        have hsum1 : (∑ j ∈ (Finset.univ : Finset (Fin n)).filter
            (fun j => n - (q + 1) ≤ j.1), costs₁ j) = q + 1 := by
          have hall : ∀ j ∈ tailSet, costs₁ j = 1 := by
            intro j hj
            have hgj := (Finset.mem_filter.mp hj).2
            by_cases hji : j = i
            · simp [costs₁, hji]
            · have hgt : n - q ≤ j.1 := by
                have hne : j.1 ≠ n - (q + 1) := fun h => hji (Fin.ext (h.trans hibnd.symm))
                omega
              dsimp [costs₁, costs₀]
              rw [ite_eq_right hji, ite_eq_left hgt]
          calc ∑ j ∈ tailSet, costs₁ j = ∑ _j ∈ tailSet, 1 := Finset.sum_congr rfl hall
            _ = tailSet.card := by simp
            _ = q + 1 := htail_card
        exact hsum1.le
      omega
    · have hgt_i : n - q ≤ i.1 := by omega
      let costs₁ : Fin n → ℕ := fun j => if j = i then q + 2 else costs₀ j
      have hagree : ∀ j ∈ alg.queriedSet costs₀, costs₀ j = costs₁ j := by
        intro j hj
        have hji : j ≠ i := fun hEq => hnot (hEq ▸ hj)
        simp [costs₁, hji]
      have heval : maxFittingSuffixLen costs₁ (q + 1) = q := by
        rw [← hcorrect costs₁, ← alg.eval_eq_of_agree_on_queried hagree, hcorrect costs₀, hmax₀]
      have hmax_mem : maxFittingSuffixLen costs₁ (q + 1) ∈
          (Finset.range (n + 1)).filter (fun k =>
            (∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => n - k ≤ j.1), costs₁ j) ≤
              q + 1) :=
        Finset.max'_mem _ _
      rw [heval] at hmax_mem
      have hsum_le := (Finset.mem_filter.mp hmax_mem).2
      have hi_in : i ∈ (Finset.univ : Finset (Fin n)).filter (fun j => n - q ≤ j.1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt_i⟩
      have hsingle : costs₁ i ≤
          ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => n - q ≤ j.1), costs₁ j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi_in
      have hval : costs₁ i = q + 2 := by simp [costs₁]
      omega
  calc q + 1 = tailSet.card := htail_card.symm
    _ ≤ (alg.queriedSet costs₀).card := Finset.card_le_card hsub
    _ ≤ alg.queryCount costs₀ := alg.card_queriedSet_le_queryCount costs₀

end Papers.arxiv_2605_22879

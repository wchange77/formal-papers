module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franck Cassez, "Verification of the
   Incremental Merkle Tree Algorithm with Dafny", arXiv:2105.06009,
   https://arxiv.org/abs/2105.06009. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.Counter
public import CslibFrontier.Foundations.Data.BitString.List.Binary

/-!
# Complete Binary Trees, Merkle Trees, Paths, and Siblings

This module formalizes the tree, path, sibling, and zero-hash definitions and structural lemmas
from Sections 2–4 of Franck Cassez, *Verification of the Incremental Merkle Tree Algorithm with
Dafny* (`arXiv:2105.06009`).

## Main definitions

* `Papers.arxiv_2105_06009.Tree`: non-empty binary trees whose nodes carry values of a generic
  type `α` (corresponding to `Tree<T>` in Section 4).
* `Papers.arxiv_2105_06009.Tree.IsComplete`, `Papers.arxiv_2105_06009.Tree.IsDecoratedWith`,
  `Papers.arxiv_2105_06009.Tree.IsLeavesIndexedFrom`: completeness, synthesized-attribute
  decoration by a binary hash function, and left-to-right leaf indexing.
* `Papers.arxiv_2105_06009.padRight`, `Papers.arxiv_2105_06009.buildMerkle`: right-padding
  of lists to length `2 ^ h` and construction of the attributed Merkle tree `T(L̄)`.
* `Papers.arxiv_2105_06009.zeroHash`, `Papers.arxiv_2105_06009.zeroHashes`: default root
  hashes `zero^l` of all-default subtrees at level `l`.
* `Papers.arxiv_2105_06009.natToBitList`, `Papers.arxiv_2105_06009.bitListToNat`,
  `Papers.arxiv_2105_06009.nextPath`: MSB-first binary path encoding and successor path
  (reusing `Cslib.BitString.binaryWord`, `Cslib.BitString.binaryValue`, and
  `Cslib.BitString.increment`).
* `Papers.arxiv_2105_06009.Tree.nodeAt?`, `Papers.arxiv_2105_06009.Tree.siblingAt?`,
  `Papers.arxiv_2105_06009.HasSiblingsOnPath`,
  `Papers.arxiv_2105_06009.HasLeftSiblingsOnPath`: path navigation and sibling relations.

## Main results

* `Papers.arxiv_2105_06009.Tree.IsComplete.length_leaves` and
  `Papers.arxiv_2105_06009.Tree.IsComplete.numNodes_eq`: a complete binary tree of height `h`
  has `2 ^ h` leaves and `2 ^ (h + 1) - 1` nodes (Section 2).
* `Papers.arxiv_2105_06009.buildMerkle_isComplete`,
  `Papers.arxiv_2105_06009.buildMerkle_isDecoratedWith`,
  `Papers.arxiv_2105_06009.buildMerkle_leaves`: specification of `buildMerkle`.
* `Papers.arxiv_2105_06009.nextPath_decomposition`: any non-rightmost path has the form
  `w ++ [false] ++ List.replicate k true` with successor `w ++ [true] ++ List.replicate k false`
  (Section 3).
* `Papers.arxiv_2105_06009.right_sibling_eq_zeroHash`: when all leaves right of `ν(p)` have
  the default value, every right sibling at level `l` along `p` has hash `zeroHash hash zero l`
  (Section 3).
* `Papers.arxiv_2105_06009.siblingAt?_buildMerkle_append_eq`: inserting a value at leaf `k`
  preserves every sibling along the path to leaf `k`.
-/

public section

namespace Papers.arxiv_2105_06009

open Cslib.BitString

universe u

/-! ### Binary trees, completeness, and hash decoration -/

/-- A non-empty binary tree with node decorations of type `α`. Leaves are at height `0` and
internal nodes have exactly two subtrees (`Tree<T>` in Section 2 and Section 4). -/
inductive Tree (α : Type u) : Type u
  /-- A leaf node carrying value `val`. -/
  | leaf (val : α) : Tree α
  /-- An internal node carrying value `val` with `left` and `right` children. -/
  | node (val : α) (left right : Tree α) : Tree α
  deriving DecidableEq, Repr

namespace Tree

variable {α : Type u}

/-- The value stored at the root of a tree (`t.rootv` / `node.v`). -/
def rootVal : Tree α → α
  | .leaf v => v
  | .node v _ _ => v

@[simp] theorem rootVal_leaf (v : α) : (Tree.leaf v).rootVal = v := by rfl

@[simp] theorem rootVal_node (v : α) (l r : Tree α) : (Tree.node v l r).rootVal = v := by rfl

/-- The height of a tree, defined as the length of the longest path from root to leaf.
A single leaf has height `0` (Section 2, footnote 4). -/
def height : Tree α → ℕ
  | .leaf _ => 0
  | .node _ l r => 1 + max l.height r.height

@[simp] theorem height_leaf (v : α) : (Tree.leaf v).height = 0 := by rfl

@[simp] theorem height_node (v : α) (l r : Tree α) :
    (Tree.node v l r).height = 1 + max l.height r.height := by rfl

/-- The total number of nodes (leaves and internal nodes) in a tree. -/
def numNodes : Tree α → ℕ
  | .leaf _ => 1
  | .node _ l r => 1 + l.numNodes + r.numNodes

@[simp] theorem numNodes_leaf (v : α) : (Tree.leaf v).numNodes = 1 := by rfl

@[simp] theorem numNodes_node (v : α) (l r : Tree α) :
    (Tree.node v l r).numNodes = 1 + l.numNodes + r.numNodes := by rfl

/-- The list of leaf values of a tree from left to right (`leavesIn`). -/
def leaves : Tree α → List α
  | .leaf v => [v]
  | .node _ l r => l.leaves ++ r.leaves

@[simp] theorem leaves_leaf (v : α) : (Tree.leaf v).leaves = [v] := by rfl

@[simp] theorem leaves_node (v : α) (l r : Tree α) :
    (Tree.node v l r).leaves = l.leaves ++ r.leaves := by rfl

/-- A complete (perfect) binary tree is one in which every internal node has two complete
children of equal height (`isCompleteTree`, Section 2). -/
def IsComplete : Tree α → Prop
  | .leaf _ => True
  | .node _ l r => l.IsComplete ∧ r.IsComplete ∧ l.height = r.height

@[simp] theorem isComplete_leaf (v : α) : (Tree.leaf v).IsComplete := by trivial

theorem isComplete_node_iff (v : α) (l r : Tree α) :
    (Tree.node v l r).IsComplete ↔ l.IsComplete ∧ r.IsComplete ∧ l.height = r.height := by
  rfl

/-- A tree is decorated with the synthesized attribute `hash` if every internal node stores
`hash l.rootVal r.rootVal` and both subtrees are decorated with `hash` (`isDecoratedWith`). -/
def IsDecoratedWith (hash : α → α → α) : Tree α → Prop
  | .leaf _ => True
  | .node v l r => v = hash l.rootVal r.rootVal ∧ l.IsDecoratedWith hash ∧ r.IsDecoratedWith hash

@[simp] theorem isDecoratedWith_leaf (hash : α → α → α) (v : α) :
    (Tree.leaf v).IsDecoratedWith hash := by trivial

theorem isDecoratedWith_node_iff (hash : α → α → α) (v : α) (l r : Tree α) :
    (Tree.node v l r).IsDecoratedWith hash ↔
      v = hash l.rootVal r.rootVal ∧ l.IsDecoratedWith hash ∧ r.IsDecoratedWith hash := by
  rfl

/-- A tree of value-index pairs has its leaves uniquely indexed left-to-right starting from `start`
(`hasLeavesIndexedFrom`, Listing A.4). -/
def IsLeavesIndexedFrom (t : Tree (α × ℕ)) (start : ℕ) : Prop :=
  t.leaves.map Prod.snd = (List.range t.leaves.length).map (· + start)

/-- Semantic constructor for `IsLeavesIndexedFrom`: a tree has leaves indexed from `start`
whenever the `i`-th leaf carries index `i + start`. -/
theorem isLeavesIndexedFrom_of_getElem {t : Tree (α × ℕ)} {start : ℕ}
    (h : ∀ (i : ℕ) (hi : i < t.leaves.length), (t.leaves[i]'hi).2 = i + start) :
    t.IsLeavesIndexedFrom start := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [List.getElem_map, List.getElem_range]
  exact h i (by simpa using hi)

/-- A complete binary tree of height `h` has `2 ^ h` leaves (Section 2). -/
theorem IsComplete.length_leaves {t : Tree α} (ht : t.IsComplete) :
    t.leaves.length = 2 ^ t.height := by
  induction t with
  | leaf v => simp
  | node v l r ihl ihr =>
    rcases (isComplete_node_iff v l r).mp ht with ⟨hl, hr, heq⟩
    simp only [leaves_node, List.length_append, height_node, ihl hl, ihr hr, heq, max_self]
    rw [Nat.add_comm 1, Nat.pow_succ]
    omega

/-- A complete binary tree of height `h` has `2 ^ (h + 1) - 1` nodes (Section 2). -/
theorem IsComplete.numNodes_eq {t : Tree α} (ht : t.IsComplete) :
    t.numNodes = 2 ^ (t.height + 1) - 1 := by
  induction t with
  | leaf v => simp
  | node v l r ihl ihr =>
    rcases (isComplete_node_iff v l r).mp ht with ⟨hl, hr, heq⟩
    have hpow : 1 ≤ 2 ^ (r.height + 1) := Nat.one_le_two_pow
    simp only [numNodes_node, height_node, ihl hl, ihr hr, heq, max_self]
    have hpow2 : 2 ^ (1 + r.height + 1) = 2 * 2 ^ (r.height + 1) := by
      rw [show 1 + r.height + 1 = (r.height + 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    omega

/-- Two complete binary trees of the same height that are decorated with `hash` and have the
same leaf list are equal. -/
theorem eq_of_leaves_eq {hash : α → α → α} {t₁ t₂ : Tree α}
    (hc₁ : t₁.IsComplete) (hc₂ : t₂.IsComplete)
    (hd₁ : t₁.IsDecoratedWith hash) (hd₂ : t₂.IsDecoratedWith hash)
    (hleaves : t₁.leaves = t₂.leaves) : t₁ = t₂ := by
  have hh : t₁.height = t₂.height := by
    have h1 := hc₁.length_leaves
    have h2 := hc₂.length_leaves
    rw [hleaves] at h1
    exact Nat.pow_right_injective (by omega : 1 < 2) (h1.symm.trans h2)
  induction t₁ generalizing t₂ with
  | leaf v₁ =>
    cases t₂ with
    | leaf v₂ =>
      simp only [leaves_leaf, List.cons.injEq, and_true] at hleaves
      rw [hleaves]
    | node v₂ l₂ r₂ =>
      simp only [height_leaf, height_node] at hh
      omega
  | node v₁ l₁ r₁ ihl ihr =>
    cases t₂ with
    | leaf v₂ =>
      simp only [height_leaf, height_node] at hh
      omega
    | node v₂ l₂ r₂ =>
      rcases (isComplete_node_iff v₁ l₁ r₁).mp hc₁ with ⟨hl₁, hr₁, heq₁⟩
      rcases (isComplete_node_iff v₂ l₂ r₂).mp hc₂ with ⟨hl₂, hr₂, heq₂⟩
      rcases (isDecoratedWith_node_iff hash v₁ l₁ r₁).mp hd₁ with ⟨hv₁, hdl₁, hdr₁⟩
      rcases (isDecoratedWith_node_iff hash v₂ l₂ r₂).mp hd₂ with ⟨hv₂, hdl₂, hdr₂⟩
      have hhl : l₁.height = l₂.height := by
        simp only [height_node, heq₁, heq₂, max_self] at hh
        omega
      have hlenl : l₁.leaves.length = l₂.leaves.length := by
        rw [hl₁.length_leaves, hl₂.length_leaves, hhl]
      simp only [leaves_node] at hleaves
      have ⟨hll, hrr⟩ := List.append_inj hleaves hlenl
      have hleq := ihl hl₁ hl₂ hdl₁ hdl₂ hll hhl
      have hreq := ihr hr₁ hr₂ hdr₁ hdr₂ hrr (by omega)
      subst hleq; subst hreq
      rw [hv₁, hv₂]

end Tree

/-! ### Default zero hashes and `buildMerkle` -/

section BuildMerkle

variable {α : Type u}

/-- Right-pad a list `L` with default value `zero` to length `2 ^ h` (when `L.length ≤ 2 ^ h`),
denoted `L̄` in Section 2. -/
def padRight (h : ℕ) (zero : α) (L : List α) : List α :=
  L ++ List.replicate (2 ^ h - L.length) zero

/-- Length of `padRight h zero L` when `L.length ≤ 2 ^ h`. -/
theorem length_padRight {h : ℕ} {zero : α} {L : List α} (hL : L.length ≤ 2 ^ h) :
    (padRight h zero L).length = 2 ^ h := by
  simp only [padRight, List.length_append, List.length_replicate]
  omega

/-- Element lookup in `padRight h zero L` for an index inside `L`. -/
theorem getElem_padRight_lt {h : ℕ} {zero : α} {L : List α} {i : ℕ}
    (hi : i < L.length) (hpad : i < (padRight h zero L).length) :
    (padRight h zero L)[i]'hpad = L[i]'hi := by
  simp only [padRight]
  exact List.getElem_append_left hi

/-- Element lookup in `padRight h zero L` for an index in the padded tail. -/
theorem getElem_padRight_ge {h : ℕ} {zero : α} {L : List α} {i : ℕ}
    (hi : L.length ≤ i) (hpad : i < (padRight h zero L).length) :
    (padRight h zero L)[i]'hpad = zero := by
  simp only [padRight]
  rw [List.getElem_append_right (by omega)]
  simp

/-- Construct the complete `hash`-decorated Merkle tree of height `h` from a leaf list `L` of
length `2 ^ h` (using `zero` only as fallback if `L` is too short). -/
def buildMerkleOfFull (hash : α → α → α) (zero : α) : ℕ → List α → Tree α
  | 0, L => .leaf (L.headD zero)
  | h + 1, L =>
    let l := buildMerkleOfFull hash zero h (L.take (2 ^ h))
    let r := buildMerkleOfFull hash zero h (L.drop (2 ^ h))
    .node (hash l.rootVal r.rootVal) l r

@[simp] theorem buildMerkleOfFull_zero (hash : α → α → α) (zero : α) (L : List α) :
    buildMerkleOfFull hash zero 0 L = .leaf (L.headD zero) := by rfl

@[simp] theorem buildMerkleOfFull_succ (hash : α → α → α) (zero : α) (h : ℕ) (L : List α) :
    buildMerkleOfFull hash zero (h + 1) L =
      .node (hash (buildMerkleOfFull hash zero h (L.take (2 ^ h))).rootVal
        (buildMerkleOfFull hash zero h (L.drop (2 ^ h))).rootVal)
        (buildMerkleOfFull hash zero h (L.take (2 ^ h)))
        (buildMerkleOfFull hash zero h (L.drop (2 ^ h))) := by rfl

/-- Specification function `buildMerkle(h, L, hash)` (Sections 2 and 4): builds the complete
Merkle tree of height `h` with right-padded leaves `padRight h zero L` decorated by `hash`. -/
def buildMerkle (hash : α → α → α) (zero : α) (h : ℕ) (L : List α) : Tree α :=
  buildMerkleOfFull hash zero h (padRight h zero L)

/-- `buildMerkleOfFull` always has height `h`. -/
@[simp] theorem buildMerkleOfFull_height (hash : α → α → α) (zero : α) (h : ℕ) (L : List α) :
    (buildMerkleOfFull hash zero h L).height = h := by
  induction h generalizing L with
  | zero => simp
  | succ h ih =>
    simp only [buildMerkleOfFull_succ, Tree.height_node, ih, max_self]
    omega

/-- `buildMerkleOfFull` always returns a complete binary tree. -/
theorem buildMerkleOfFull_isComplete (hash : α → α → α) (zero : α) (h : ℕ) (L : List α) :
    (buildMerkleOfFull hash zero h L).IsComplete := by
  induction h generalizing L with
  | zero => exact Tree.isComplete_leaf _
  | succ h ih =>
    rw [buildMerkleOfFull_succ, Tree.isComplete_node_iff]
    exact ⟨ih _, ih _, by rw [buildMerkleOfFull_height, buildMerkleOfFull_height]⟩

/-- `buildMerkleOfFull` is always decorated with `hash`. -/
theorem buildMerkleOfFull_isDecoratedWith (hash : α → α → α) (zero : α) (h : ℕ) (L : List α) :
    (buildMerkleOfFull hash zero h L).IsDecoratedWith hash := by
  induction h generalizing L with
  | zero => exact Tree.isDecoratedWith_leaf hash _
  | succ h ih =>
    rw [buildMerkleOfFull_succ, Tree.isDecoratedWith_node_iff]
    exact ⟨rfl, ih _, ih _⟩

/-- The leaves of `buildMerkleOfFull hash zero h L` equal `L` whenever `L.length = 2 ^ h`. -/
theorem buildMerkleOfFull_leaves (hash : α → α → α) (zero : α) (h : ℕ) {L : List α}
    (hL : L.length = 2 ^ h) :
    (buildMerkleOfFull hash zero h L).leaves = L := by
  induction h generalizing L with
  | zero =>
    cases L with
    | nil => simp at hL
    | cons x xs =>
      simp only [List.length_cons, Nat.pow_zero, Nat.add_eq_right] at hL
      have hxs : xs = [] := List.length_eq_zero_iff.mp hL
      subst hxs
      simp
  | succ h ih =>
    have hpow : 2 ^ h ≤ L.length := by
      rw [hL, Nat.pow_succ]
      omega
    have htake : (L.take (2 ^ h)).length = 2 ^ h := by
      rw [List.length_take]
      omega
    have hdrop : (L.drop (2 ^ h)).length = 2 ^ h := by
      rw [List.length_drop, hL, Nat.pow_succ]
      omega
    simp only [buildMerkleOfFull_succ, Tree.leaves_node, ih htake, ih hdrop, List.take_append_drop]

/-- `buildMerkle` produces a complete binary tree. -/
theorem buildMerkle_isComplete (hash : α → α → α) (zero : α) (h : ℕ) (L : List α) :
    (buildMerkle hash zero h L).IsComplete := by
  exact buildMerkleOfFull_isComplete hash zero h (padRight h zero L)

/-- `buildMerkle` produces a tree of height `h`. -/
@[simp] theorem buildMerkle_height (hash : α → α → α) (zero : α) (h : ℕ) (L : List α) :
    (buildMerkle hash zero h L).height = h := by
  exact buildMerkleOfFull_height hash zero h (padRight h zero L)

/-- `buildMerkle` produces a tree decorated with `hash`. -/
theorem buildMerkle_isDecoratedWith (hash : α → α → α) (zero : α) (h : ℕ) (L : List α) :
    (buildMerkle hash zero h L).IsDecoratedWith hash := by
  exact buildMerkleOfFull_isDecoratedWith hash zero h (padRight h zero L)

/-- The leaves of `buildMerkle hash zero h L` are `padRight h zero L` when `L.length ≤ 2 ^ h`. -/
theorem buildMerkle_leaves (hash : α → α → α) (zero : α) {h : ℕ} {L : List α}
    (hL : L.length ≤ 2 ^ h) :
    (buildMerkle hash zero h L).leaves = padRight h zero L := by
  exact buildMerkleOfFull_leaves hash zero h (length_padRight hL)

/-- The default hash `zero^l` at level `l`: `zero^0 = zero` and
`zero^(l + 1) = hash (zero^l) (zero^l)` (Section 3). -/
def zeroHash (hash : α → α → α) (zero : α) : ℕ → α
  | 0 => zero
  | l + 1 => hash (zeroHash hash zero l) (zeroHash hash zero l)

@[simp] theorem zeroHash_zero (hash : α → α → α) (zero : α) :
    zeroHash hash zero 0 = zero := by rfl

@[simp] theorem zeroHash_succ (hash : α → α → α) (zero : α) (l : ℕ) :
    zeroHash hash zero (l + 1) = hash (zeroHash hash zero l) (zeroHash hash zero l) := by rfl

/-- Bottom-up list `[zero^0, zero^1, ..., zero^(h - 1)]` of default right-sibling hashes
(`zero_hashes` in Figure 1 and Section 4). -/
def zeroHashes (hash : α → α → α) (zero : α) (h : ℕ) : List α :=
  (List.range h).map (zeroHash hash zero)

@[simp] theorem length_zeroHashes (hash : α → α → α) (zero : α) (h : ℕ) :
    (zeroHashes hash zero h).length = h := by
  simp [zeroHashes]

@[simp] theorem getElem_zeroHashes (hash : α → α → α) (zero : α) (h i : ℕ)
    (hi : i < (zeroHashes hash zero h).length) :
    (zeroHashes hash zero h)[i]'hi = zeroHash hash zero i := by
  simp [zeroHashes]

/-- Any complete `hash`-decorated tree whose leaves are all `zero` has root hash
`zeroHash hash zero t.height` (Section 3). -/
theorem rootVal_eq_zeroHash_of_all_zero {hash : α → α → α} {zero : α} {t : Tree α}
    (hc : t.IsComplete) (hd : t.IsDecoratedWith hash)
    (hall : ∀ x ∈ t.leaves, x = zero) :
    t.rootVal = zeroHash hash zero t.height := by
  induction t with
  | leaf v =>
    have hv : v = zero := hall v (by simp)
    simp [hv]
  | node v l r ihl ihr =>
    rcases (Tree.isComplete_node_iff v l r).mp hc with ⟨hl, hr, heq⟩
    rcases (Tree.isDecoratedWith_node_iff hash v l r).mp hd with ⟨hv, hdl, hdr⟩
    have hlz : ∀ x ∈ l.leaves, x = zero := fun x hx => hall x (by simp [hx])
    have hrz : ∀ x ∈ r.leaves, x = zero := fun x hx => hall x (by simp [hx])
    simp only [Tree.rootVal_node, Tree.height_node, heq, max_self]
    rw [hv, ihl hl hdl hlz, ihr hr hdr hrz, heq]
    rw [show 1 + r.height = r.height + 1 by omega, zeroHash_succ]

/-- The Merkle tree for the empty list has root hash `zeroHash hash zero h`. -/
theorem buildMerkle_nil_rootVal (hash : α → α → α) (zero : α) (h : ℕ) :
    (buildMerkle hash zero h []).rootVal = zeroHash hash zero h := by
  have hall : ∀ x ∈ (buildMerkle hash zero h []).leaves, x = zero := by
    intro x hx
    rw [buildMerkle_leaves hash zero (Nat.zero_le _)] at hx
    simp only [padRight, List.nil_append, List.mem_replicate] at hx
    exact hx.2
  rw [rootVal_eq_zeroHash_of_all_zero (buildMerkle_isComplete hash zero h [])
    (buildMerkle_isDecoratedWith hash zero h []) hall, buildMerkle_height]

end BuildMerkle

/-! ### Binary path encodings and successor paths -/

section Paths

/-- MSB-first binary encoding of `k` over `h` bits (`natToBitList(k, h)` in Section 4),
delegated to `Cslib.BitString.binaryWord`. -/
abbrev natToBitList (k h : ℕ) : List Bool :=
  Cslib.BitString.binaryWord h k

/-- Natural number decoded from an MSB-first bit list (`false` = `0`, `true` = `1`),
delegated to `Cslib.BitString.binaryValue`. -/
abbrev bitListToNat (p : List Bool) : ℕ :=
  Cslib.BitString.binaryValue p

/-- Successor path `nextPath(p)` (MSB-first binary increment of a fixed-width bit list,
Sections 3 and 4), defined via `Cslib.BitString.increment`. -/
def nextPath (p : List Bool) : List Bool :=
  (Cslib.BitString.increment p.reverse).reverse

@[simp] theorem length_nextPath (p : List Bool) : (nextPath p).length = p.length := by
  simp [nextPath]

/-- `lsbValue` of the reversal equals `binaryValue`. -/
theorem lsbValue_reverse_eq_binaryValue (p : List Bool) :
    Cslib.BitString.lsbValue p.reverse = bitListToNat p := by
  induction p using List.reverseRecOn with
  | nil => rfl
  | append_singleton p b ih =>
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append, Cslib.BitString.lsbValue, bitListToNat,
      Cslib.BitString.binaryValue_snoc] at ih ⊢
    rw [ih]
    omega

/-- `bitListToNat` of `nextPath p` is `bitListToNat p + 1` whenever `p` is not all-ones. -/
theorem bitListToNat_nextPath {p : List Bool} (hp : bitListToNat p + 1 < 2 ^ p.length) :
    bitListToNat (nextPath p) = bitListToNat p + 1 := by
  have h1 : Cslib.BitString.lsbValue p.reverse + 1 < 2 ^ p.reverse.length := by
    rw [List.length_reverse, lsbValue_reverse_eq_binaryValue]
    exact hp
  have h2 := Cslib.BitString.lsbValue_increment p.reverse h1
  rw [← lsbValue_reverse_eq_binaryValue]
  simp only [nextPath, List.reverse_reverse]
  rw [h2, lsbValue_reverse_eq_binaryValue]

/-- `natToBitList k h` has length `h` whenever `k < 2 ^ h`. -/
theorem length_natToBitList {h k : ℕ} (hk : k < 2 ^ h) : (natToBitList k h).length = h :=
  Cslib.BitString.length_binaryWord hk

/-- `natToBitList` splits off the least-significant bit on the right. -/
theorem natToBitList_succ {h k : ℕ} (hk : k < 2 ^ (h + 1)) :
    natToBitList k (h + 1) = natToBitList (k / 2) h ++ [decide (k % 2 = 1)] := by
  have hk2 : k / 2 < 2 ^ h := by
    rw [Nat.pow_succ] at hk
    omega
  apply Cslib.BitString.binaryValue_injective_of_length_eq
  · rw [Cslib.BitString.length_binaryWord hk, List.length_append,
      Cslib.BitString.length_binaryWord hk2, List.length_singleton]
  · rw [Cslib.BitString.binaryValue_binaryWord, Cslib.BitString.binaryValue_snoc,
      Cslib.BitString.binaryValue_binaryWord]
    by_cases hodd : k % 2 = 1 <;> simp [hodd] <;> omega

/-- `natToBitList` for `0` is `List.replicate h false`. -/
theorem natToBitList_zero (h : ℕ) : natToBitList 0 h = List.replicate h false := by
  apply Cslib.BitString.binaryValue_injective_of_length_eq
  · rw [Cslib.BitString.length_binaryWord (Nat.two_pow_pos h), List.length_replicate]
  · rw [Cslib.BitString.binaryValue_binaryWord]
    have h0 := Cslib.BitString.binaryValue_replicate_false_append h []
    rw [List.append_nil] at h0
    exact h0.symm

/-- `natToBitList` is left-inverse to `bitListToNat` on paths of length `h`. -/
theorem natToBitList_bitListToNat {p : List Bool} :
    natToBitList (bitListToNat p) p.length = p := by
  apply Cslib.BitString.binaryValue_injective_of_length_eq
  · exact Cslib.BitString.length_binaryWord (Cslib.BitString.binaryValue_lt_two_pow p)
  · exact Cslib.BitString.binaryValue_binaryWord p.length (bitListToNat p)

/-- `nextPath` of `natToBitList k h` equals `natToBitList (k + 1) h` when `k + 1 < 2 ^ h`. -/
theorem nextPath_natToBitList {h k : ℕ} (hk : k + 1 < 2 ^ h) :
    nextPath (natToBitList k h) = natToBitList (k + 1) h := by
  have hk' : k < 2 ^ h := by omega
  apply Cslib.BitString.binaryValue_injective_of_length_eq
  · rw [length_nextPath, Cslib.BitString.length_binaryWord hk',
      Cslib.BitString.length_binaryWord hk]
  · have hlt : bitListToNat (natToBitList k h) + 1 < 2 ^ (natToBitList k h).length := by
      dsimp only [bitListToNat, natToBitList]
      rw [Cslib.BitString.binaryValue_binaryWord, Cslib.BitString.length_binaryWord hk']
      exact hk
    have hstep := bitListToNat_nextPath hlt
    dsimp only [bitListToNat, natToBitList] at hstep ⊢
    rw [hstep, Cslib.BitString.binaryValue_binaryWord, Cslib.BitString.binaryValue_binaryWord]

/-- A path `p` represents an index `< 2 ^ p.length - 1` iff it contains at least one `false`
bit (Listing A.4 postcondition 1 and Section 3). -/
theorem exists_false_iff_bitListToNat_lt (p : List Bool) :
    (∃ i, ∃ hi : i < p.length, p[i]'hi = false) ↔ bitListToNat p + 1 < 2 ^ p.length := by
  dsimp only [bitListToNat]
  constructor
  · rintro ⟨i, hi, hpi⟩
    have hne : p ≠ List.replicate p.length true := by
      intro heq
      have := congrArg (fun l => l[i]?) heq
      simp [hi, hpi] at this
    have hlt := Cslib.BitString.binaryValue_lt_two_pow p
    have hval_ne : Cslib.BitString.binaryValue p + 1 ≠ 2 ^ p.length := by
      intro heq
      apply hne
      apply Cslib.BitString.binaryValue_injective_of_length_eq (by simp)
      have hrep := Cslib.BitString.binaryValue_replicate_true p.length
      omega
    omega
  · intro hlt
    by_contra hnone
    have hall : ∀ i (hi : i < p.length), p[i]'hi = true := by
      intro i hi
      cases hb : p[i]'hi with
      | true => rfl
      | false => exfalso; exact hnone ⟨i, hi, hb⟩
    have heq : p = List.replicate p.length true := by
      apply List.ext_getElem (by simp)
      intro i hi _
      simp [hall i hi]
    have hrep := Cslib.BitString.binaryValue_replicate_true p.length
    rw [heq] at hlt
    simp only [List.length_replicate] at hlt
    omega

/-- Structural decomposition of any non-rightmost path `p` and its successor `nextPath p`
(Section 3): `p = w ++ [false] ++ List.replicate k true` and
`nextPath p = w ++ [true] ++ List.replicate k false`. -/
theorem nextPath_decomposition {p : List Bool} (hp : bitListToNat p + 1 < 2 ^ p.length) :
    ∃ (w : List Bool) (k : ℕ),
      p = w ++ [false] ++ List.replicate k true ∧
      nextPath p = w ++ [true] ++ List.replicate k false := by
  have haux : ∀ (u : List Bool), Cslib.BitString.lsbValue u + 1 < 2 ^ u.length →
      ∃ (k : ℕ) (v : List Bool),
        u = List.replicate k true ++ false :: v ∧
        Cslib.BitString.increment u = List.replicate k false ++ true :: v := by
    intro u
    induction u with
    | nil => simp [Cslib.BitString.lsbValue]
    | cons b u ih =>
      intro hu
      cases b with
      | false =>
        exact ⟨0, u, rfl, rfl⟩
      | true =>
        simp only [Cslib.BitString.lsbValue, Bool.toNat_true, List.length_cons, Nat.pow_succ] at hu
        have hu' : Cslib.BitString.lsbValue u + 1 < 2 ^ u.length := by omega
        obtain ⟨k, v, h1, h2⟩ := ih hu'
        refine ⟨k + 1, v, ?_, ?_⟩
        · simp [List.replicate_succ, h1]
        · simp [Cslib.BitString.increment, List.replicate_succ, h2]
  have hrev : Cslib.BitString.lsbValue p.reverse + 1 < 2 ^ p.reverse.length := by
    rw [List.length_reverse, lsbValue_reverse_eq_binaryValue]
    exact hp
  obtain ⟨k, v, h1, h2⟩ := haux p.reverse hrev
  refine ⟨v.reverse, k, ?_, ?_⟩
  · have h := congrArg List.reverse h1
    simp only [List.reverse_reverse, List.reverse_append, List.reverse_cons,
      List.reverse_replicate] at h
    simpa [List.append_assoc] using h
  · simp only [nextPath, h2, List.reverse_append, List.reverse_cons,
      List.reverse_replicate, List.append_assoc]

end Paths

/-! ### Path navigation and siblings in complete binary trees -/

section Navigation

variable {α : Type u}

/-- Follow a top-down path `p` of bits (`false` = left, `true` = right) from the root of `t`
(`nodeAt(p, r)` in Section 4). -/
def Tree.nodeAt? : List Bool → Tree α → Option (Tree α)
  | [], t => some t
  | false :: p, .node _ l _ => l.nodeAt? p
  | true :: p, .node _ _ r => r.nodeAt? p
  | _ :: _, .leaf _ => none

@[simp] theorem Tree.nodeAt?_nil (t : Tree α) : t.nodeAt? [] = some t := by rfl

@[simp] theorem Tree.nodeAt?_cons_false (v : α) (l r : Tree α) (p : List Bool) :
    (Tree.node v l r).nodeAt? (false :: p) = l.nodeAt? p := by rfl

@[simp] theorem Tree.nodeAt?_cons_true (v : α) (l r : Tree α) (p : List Bool) :
    (Tree.node v l r).nodeAt? (true :: p) = r.nodeAt? p := by rfl

@[simp] theorem Tree.nodeAt?_cons_leaf (v : α) (b : Bool) (p : List Bool) :
    (Tree.leaf v).nodeAt? (b :: p) = none := by cases b <;> rfl

/-- The path to the sibling of a non-empty path `p` (flipping the final bit of `p`). -/
def siblingPath (p : List Bool) : List Bool :=
  match p.reverse with
  | [] => []
  | b :: rest => rest.reverse ++ [!b]

@[simp] theorem siblingPath_nil : siblingPath [] = [] := by rfl

@[simp] theorem siblingPath_snoc (w : List Bool) (b : Bool) :
    siblingPath (w ++ [b]) = w ++ [!b] := by
  simp [siblingPath]

@[simp] theorem length_siblingPath (p : List Bool) : (siblingPath p).length = p.length := by
  cases p using List.reverseRecOn with
  | nil => simp
  | append_singleton w b => simp

/-- The sibling subtree of the node at non-empty path `p` in `t` (`siblingAt(p, r)`). -/
def Tree.siblingAt? (p : List Bool) (t : Tree α) : Option (Tree α) :=
  if p.isEmpty then none else t.nodeAt? (siblingPath p)

@[simp] theorem Tree.siblingAt?_nil (t : Tree α) : t.siblingAt? [] = none := by rfl

theorem Tree.siblingAt?_snoc (t : Tree α) (w : List Bool) (b : Bool) :
    t.siblingAt? (w ++ [b]) = t.nodeAt? (w ++ [!b]) := by
  simp [Tree.siblingAt?]

/-- Top-down sibling specification along a path `p` in `t` (Listings A.3 and A.4):
`left` and `right` have length `p.length`, and at each depth `i < p.length`, the sibling of
`ν(p.take (i + 1))` has root value `right[i]` if `p[i] = false` and `left[i]` if `p[i] = true`. -/
structure HasSiblingsOnPath (t : Tree α) (p : List Bool) (left right : List α) : Prop where
  /-- `left` has the same length as `p`. -/
  left_length : left.length = p.length
  /-- `right` has the same length as `p`. -/
  right_length : right.length = p.length
  /-- At every depth `i < p.length`, `left[i]` or `right[i]` matches the sibling root value. -/
  sibling_eq : ∀ (i : ℕ) (hi : i < p.length),
    (t.siblingAt? (p.take (i + 1))).map Tree.rootVal =
      some (if p[i]'hi then left[i]'(left_length ▸ hi) else right[i]'(right_length ▸ hi))

/-- Left-sibling specification along a path `p` in `t` (Listing A.4 postcondition 2):
`left` has length `p.length`, and for every right-child step `p[i] = true`, the left sibling
of `ν(p.take (i + 1))` has root value `left[i]`. -/
structure HasLeftSiblingsOnPath (t : Tree α) (p : List Bool) (left : List α) : Prop where
  /-- `left` has the same length as `p`. -/
  left_length : left.length = p.length
  /-- For every right step `p[i] = true`, `left[i]` matches the left sibling root value. -/
  left_sibling_eq : ∀ (i : ℕ) (hi : i < p.length), p[i]'hi = true →
    (t.siblingAt? (p.take (i + 1))).map Tree.rootVal = some (left[i]'(left_length ▸ hi))

/-- `Tree.nodeAt?` distributes over path concatenation. -/
theorem Tree.nodeAt?_append (t : Tree α) (p q : List Bool) :
    t.nodeAt? (p ++ q) = (t.nodeAt? p).bind (fun s => s.nodeAt? q) := by
  induction p generalizing t with
  | nil => simp
  | cons b p ih =>
    cases t with
    | leaf v => simp
    | node v l r =>
      cases b <;> simp [ih]

/-- Every path of length `≤ t.height` in a complete tree lands on a complete subtree of height
`t.height - p.length`. -/
theorem Tree.nodeAt?_of_isComplete {t : Tree α} {p : List Bool}
    (hc : t.IsComplete) (hp : p.length ≤ t.height) :
    ∃ s : Tree α, t.nodeAt? p = some s ∧ s.IsComplete ∧ s.height = t.height - p.length := by
  induction p generalizing t with
  | nil => exact ⟨t, Tree.nodeAt?_nil t, hc, by simp⟩
  | cons b p ih =>
    cases t with
    | leaf v => simp at hp
    | node v l r =>
      rcases (Tree.isComplete_node_iff v l r).mp hc with ⟨hl, hr, heq⟩
      simp only [List.length_cons, Tree.height_node, heq, max_self] at hp ⊢
      cases b with
      | false =>
        obtain ⟨s, hs, hsc, hsh⟩ := ih hl (by omega)
        exact ⟨s, hs, hsc, by omega⟩
      | true =>
        obtain ⟨s, hs, hsc, hsh⟩ := ih hr (by omega)
        exact ⟨s, hs, hsc, by omega⟩

/-- Every subtree reached by `Tree.nodeAt?` inherits `IsDecoratedWith hash`. -/
theorem Tree.isDecoratedWith_of_nodeAt? {hash : α → α → α} {t s : Tree α} {p : List Bool}
    (hd : t.IsDecoratedWith hash) (hnode : t.nodeAt? p = some s) :
    s.IsDecoratedWith hash := by
  induction p generalizing t with
  | nil =>
    rw [Tree.nodeAt?_nil, Option.some.injEq] at hnode
    rwa [← hnode]
  | cons b p ih =>
    cases t with
    | leaf v =>
      rw [Tree.nodeAt?_cons_leaf] at hnode
      cases hnode
    | node v l r =>
      rcases (Tree.isDecoratedWith_node_iff hash v l r).mp hd with ⟨_, hdl, hdr⟩
      cases b with
      | false => exact ih hdl hnode
      | true => exact ih hdr hnode

/-- The leaves of the subtree at path `p` in a complete tree `t` are the slice of `t.leaves`
of length `2 ^ (t.height - p.length)` starting at `bitListToNat p * 2 ^ (t.height - p.length)`. -/
theorem Tree.leaves_of_nodeAt? {t s : Tree α} {p : List Bool}
    (hc : t.IsComplete) (hnode : t.nodeAt? p = some s) :
    s.leaves = (t.leaves.drop (bitListToNat p * 2 ^ (t.height - p.length))).take
      (2 ^ (t.height - p.length)) := by
  induction p generalizing t with
  | nil =>
    rw [Tree.nodeAt?_nil, Option.some.injEq] at hnode
    subst hnode
    simp [Cslib.BitString.binaryValue, hc.length_leaves]
  | cons b p ih =>
    cases t with
    | leaf v =>
      rw [Tree.nodeAt?_cons_leaf] at hnode
      cases hnode
    | node v l r =>
      rcases (Tree.isComplete_node_iff v l r).mp hc with ⟨hl, hr, heq⟩
      have hplen : p.length ≤ r.height := by
        have hlen : ∀ (q : List Bool) (u : Tree α), u.IsComplete →
            (u.nodeAt? q).isSome → q.length ≤ u.height := by
          intro q
          induction q with
          | nil => intro u _ _; exact Nat.zero_le _
          | cons c q ihq =>
            intro u hu hsome
            cases u with
            | leaf _ => simp at hsome
            | node _ u₁ u₂ =>
              rcases (Tree.isComplete_node_iff _ u₁ u₂).mp hu with ⟨hu₁, hu₂, hueq⟩
              cases c with
              | false =>
                have := ihq u₁ hu₁ hsome
                simp only [List.length_cons, Tree.height_node, hueq, max_self]
                omega
              | true =>
                have := ihq u₂ hu₂ hsome
                simp only [List.length_cons, Tree.height_node, hueq, max_self]
                omega
        cases b with
        | false =>
          have := hlen p l hl (by rw [Tree.nodeAt?_cons_false] at hnode; simp [hnode])
          omega
        | true =>
          exact hlen p r hr (by rw [Tree.nodeAt?_cons_true] at hnode; simp [hnode])
      have hbv : bitListToNat (b :: p) = b.toNat * 2 ^ p.length + bitListToNat p := by
        have h1 : Cslib.BitString.lsbValue (b :: p).reverse =
            Cslib.BitString.lsbValue p.reverse + 2 ^ p.length * b.toNat := by
          rw [List.reverse_cons, Cslib.BitString.lsbValue_append, List.length_reverse,
            Cslib.BitString.lsbValue_singleton]
        rw [← lsbValue_reverse_eq_binaryValue, ← lsbValue_reverse_eq_binaryValue, h1]
        rw [Nat.mul_comm (2 ^ p.length), Nat.add_comm]
      have hpow_split : 2 ^ p.length * 2 ^ (r.height - p.length) = 2 ^ r.height := by
        rw [← Nat.pow_add, Nat.add_sub_of_le hplen]
      have hht : (Tree.node v l r).height - (b :: p).length = r.height - p.length := by
        simp only [Tree.height_node, heq, max_self, List.length_cons]
        omega
      rw [hht, hbv, Tree.leaves_node]
      cases b with
      | false =>
        simp only [Bool.toNat_false, Nat.zero_mul, Nat.zero_add]
        rw [ih hl hnode, heq]
        have hbound : bitListToNat p * 2 ^ (r.height - p.length) + 2 ^ (r.height - p.length) ≤
            l.leaves.length := by
          rw [hl.length_leaves, heq, ← Nat.succ_mul]
          have hlt := Cslib.BitString.binaryValue_lt_two_pow p
          calc (bitListToNat p + 1) * 2 ^ (r.height - p.length)
              ≤ 2 ^ p.length * 2 ^ (r.height - p.length) := Nat.mul_le_mul_right _ hlt
            _ = 2 ^ r.height := hpow_split
        have hle_drop : bitListToNat p * 2 ^ (r.height - p.length) ≤ l.leaves.length :=
          le_trans (Nat.le_add_right _ _) hbound
        rw [List.drop_append_of_le_length hle_drop,
          List.take_append_of_le_length (by rw [List.length_drop]; omega)]
      | true =>
        simp only [Bool.toNat_true, Nat.one_mul]
        rw [ih hr hnode]
        rw [Nat.add_mul, hpow_split, ← heq, ← hl.length_leaves]
        rw [List.drop_append]
        have hdrop_l :
            l.leaves.drop (l.leaves.length + bitListToNat p * 2 ^ (l.height - p.length)) = [] :=
          List.drop_eq_nil_of_le (Nat.le_add_right _ _)
        rw [heq] at hdrop_l ⊢
        rw [hdrop_l, List.nil_append, Nat.add_sub_cancel_left]

/-- Following a full-height path `p` in a complete tree reaches the leaf at index
`bitListToNat p` (Section 3 and Section 4). -/
theorem Tree.nodeAt?_full_path {t : Tree α} {p : List Bool}
    (hc : t.IsComplete) (hp : p.length = t.height) :
    t.nodeAt? p =
      some (.leaf (t.leaves[bitListToNat p]'(by
        rw [hc.length_leaves, ← hp]; exact Cslib.BitString.binaryValue_lt_two_pow p))) := by
  obtain ⟨s, hnode, _, hsh⟩ := Tree.nodeAt?_of_isComplete hc (le_of_eq hp)
  have hleaves := Tree.leaves_of_nodeAt? hc hnode
  rw [hp, Nat.sub_self, Nat.pow_zero, Nat.mul_one] at hleaves
  have hidx : bitListToNat p < t.leaves.length := by
    rw [hc.length_leaves, ← hp]
    exact Cslib.BitString.binaryValue_lt_two_pow p
  have hslice : (t.leaves.drop (bitListToNat p)).take 1 = [t.leaves[bitListToNat p]'hidx] := by
    rw [List.drop_eq_getElem_cons hidx, List.take_succ_cons, List.take_zero]
  rw [hslice] at hleaves
  cases s with
  | leaf v =>
    simp only [Tree.leaves_leaf, List.cons.injEq, and_true] at hleaves
    rw [hnode, hleaves]
  | node v l r =>
    simp only [Tree.height_node] at hsh
    omega

/-- Following `natToBitList k t.height` in a complete tree reaches the `k`-th leaf. -/
theorem Tree.nodeAt?_natToBitList {t : Tree α} {k : ℕ}
    (hc : t.IsComplete) (hk : k < 2 ^ t.height) :
    t.nodeAt? (natToBitList k t.height) =
      some (.leaf (t.leaves[k]'(by rw [hc.length_leaves]; exact hk))) := by
  have hp : (natToBitList k t.height).length = t.height := Cslib.BitString.length_binaryWord hk
  have h := Tree.nodeAt?_full_path hc hp
  have hval : bitListToNat (natToBitList k t.height) = k :=
    Cslib.BitString.binaryValue_binaryWord t.height k
  simpa [hval] using h

/-- In a complete tree whose leaves are indexed left-to-right from `0`, `nodeAt? p r = some (leaf
(leaves[k]))` uniquely identifies `p = natToBitList k r.height` (Listing A.4). -/
theorem Tree.eq_natToBitList_of_isLeavesIndexedFrom {t : Tree (α × ℕ)} {p : List Bool} {k : ℕ}
    (hc : t.IsComplete) (hidx : t.IsLeavesIndexedFrom 0)
    (hp : p.length = t.height) (hk : k < t.leaves.length)
    (hnode : t.nodeAt? p = some (.leaf (t.leaves[k]'hk))) :
    p = natToBitList k t.height := by
  have hfull := Tree.nodeAt?_full_path hc hp
  rw [hfull, Option.some.injEq, Tree.leaf.injEq] at hnode
  have hbv_lt : bitListToNat p < t.leaves.length := by
    rw [hc.length_leaves, ← hp]
    exact Cslib.BitString.binaryValue_lt_two_pow p
  have hsnd_eq : (t.leaves[bitListToNat p]'hbv_lt).2 = (t.leaves[k]'hk).2 :=
    congrArg Prod.snd hnode
  have hget : ∀ (j : ℕ) (hj : j < t.leaves.length), (t.leaves[j]'hj).2 = j := by
    intro j hj
    have h1 := congrArg (fun l => l[j]?) hidx
    simp only [List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some,
      List.getElem?_range hj, Nat.add_zero, Option.some.injEq] at h1
    exact h1
  rw [hget _ hbv_lt, hget _ hk] at hsnd_eq
  rw [← hp, ← hsnd_eq]
  exact natToBitList_bitListToNat.symm

/-- Every leaf index in the right sibling of `p.take (i + 1)` (when `p[i] = false`) is strictly
greater than `bitListToNat p`. -/
theorem lt_leaf_index_of_right_sibling {p : List Bool} {i : ℕ}
    (hi : i < p.length) (hfalse : p[i]'hi = false) :
    bitListToNat p < bitListToNat (siblingPath (p.take (i + 1))) * 2 ^ (p.length - (i + 1)) := by
  have htake : p.take (i + 1) = p.take i ++ [false] := by
    rw [List.take_succ_eq_append_getElem hi, hfalse]
  have hsib : siblingPath (p.take (i + 1)) = p.take i ++ [true] := by
    rw [htake, siblingPath_snoc]; rfl
  have hsplit : p = p.take i ++ [false] ++ p.drop (i + 1) := by
    rw [← htake, List.take_append_drop]
  have hbv_append : ∀ u v : List Bool,
      bitListToNat (u ++ v) = bitListToNat u * 2 ^ v.length + bitListToNat v := by
    intro u v
    have h := Cslib.BitString.lsbValue_append v.reverse u.reverse
    rw [← List.reverse_append, lsbValue_reverse_eq_binaryValue,
      lsbValue_reverse_eq_binaryValue, lsbValue_reverse_eq_binaryValue,
      List.length_reverse] at h
    rw [h, Nat.mul_comm, Nat.add_comm]
  rw [hsib]
  conv_lhs => rw [hsplit]
  rw [hbv_append, List.length_drop]
  dsimp only [bitListToNat]
  rw [Cslib.BitString.binaryValue_snoc, Cslib.BitString.binaryValue_snoc]
  simp only [Bool.toNat_false, Bool.toNat_true, Nat.add_zero]
  have hdrop_lt : Cslib.BitString.binaryValue (p.drop (i + 1)) < 2 ^ (p.length - (i + 1)) := by
    simpa [List.length_drop] using Cslib.BitString.binaryValue_lt_two_pow (p.drop (i + 1))
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- Boxed property (Section 3): given a complete `hash`-decorated tree `t` and a full-height path
`p` such that all leaves strictly to the right of `ν(p)` have the default value `zero`, every
right sibling along `p` (at depth `i`, level `t.height - 1 - i`) has root hash
`zeroHash hash zero (t.height - 1 - i)`. -/
theorem right_sibling_eq_zeroHash {hash : α → α → α} {zero : α} {t : Tree α} {p : List Bool}
    (hc : t.IsComplete) (hd : t.IsDecoratedWith hash) (hp : p.length = t.height)
    (hright_zero : ∀ j (hj : j < t.leaves.length), bitListToNat p < j → t.leaves[j]'hj = zero)
    {i : ℕ} (hi : i < p.length) (hfalse : p[i]'hi = false) :
    (t.siblingAt? (p.take (i + 1))).map Tree.rootVal =
      some (zeroHash hash zero (t.height - 1 - i)) := by
  have htake_len : (p.take (i + 1)).length = i + 1 := by
    rw [List.length_take]
    omega
  have hnonempty : (p.take (i + 1)).isEmpty = false := by
    cases h : p.take (i + 1) with
    | nil => simp [h] at htake_len
    | cons _ _ => rfl
  have hsib_len : (siblingPath (p.take (i + 1))).length ≤ t.height := by
    rw [length_siblingPath, htake_len]
    omega
  obtain ⟨s, hnode, hsc, hsh⟩ := Tree.nodeAt?_of_isComplete hc hsib_len
  have hsd := Tree.isDecoratedWith_of_nodeAt? hd hnode
  have hsib_eq : t.siblingAt? (p.take (i + 1)) = some s := by
    simp only [Tree.siblingAt?, hnonempty, Bool.false_eq_true, ↓reduceIte, hnode]
  rw [hsib_eq, Option.map_some, Option.some.injEq]
  have hleaves := Tree.leaves_of_nodeAt? hc hnode
  have hall_zero : ∀ x ∈ s.leaves, x = zero := by
    intro x hx
    rw [hleaves] at hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    simp only [List.getElem_take, List.getElem_drop]
    have hstart := lt_leaf_index_of_right_sibling hi hfalse
    have hpow_eq : t.height - (siblingPath (p.take (i + 1))).length = p.length - (i + 1) := by
      rw [length_siblingPath, htake_len, hp]
    have hj_lt :
        bitListToNat (siblingPath (p.take (i + 1))) *
            2 ^ (t.height - (siblingPath (p.take (i + 1))).length) + j <
          t.leaves.length := by
      simp only [List.length_take, List.length_drop] at hj
      omega
    have hgt : bitListToNat p <
        bitListToNat (siblingPath (p.take (i + 1))) *
            2 ^ (t.height - (siblingPath (p.take (i + 1))).length) + j := by
      rw [hpow_eq]
      omega
    exact hright_zero _ hj_lt hgt
  rw [rootVal_eq_zeroHash_of_all_zero hsc hsd hall_zero, hsh, length_siblingPath, htake_len]
  congr 1
  omega

/-- Every leaf index in any sibling subtree along path `p` is distinct from `bitListToNat p`. -/
theorem sibling_leaf_index_ne {p : List Bool} {i j : ℕ}
    (hi : i < p.length) (hj : j < 2 ^ (p.length - (i + 1))) :
    bitListToNat (siblingPath (p.take (i + 1))) * 2 ^ (p.length - (i + 1)) + j ≠
      bitListToNat p := by
  have htake : p.take (i + 1) = p.take i ++ [p[i]'hi] :=
    List.take_succ_eq_append_getElem hi
  have hsib : siblingPath (p.take (i + 1)) = p.take i ++ [!(p[i]'hi)] := by
    rw [htake, siblingPath_snoc]
  have hsplit : p = p.take i ++ [p[i]'hi] ++ p.drop (i + 1) := by
    rw [← htake, List.take_append_drop]
  have hbv_append : ∀ u v : List Bool,
      bitListToNat (u ++ v) = bitListToNat u * 2 ^ v.length + bitListToNat v := by
    intro u v
    have h := Cslib.BitString.lsbValue_append v.reverse u.reverse
    rw [← List.reverse_append, lsbValue_reverse_eq_binaryValue,
      lsbValue_reverse_eq_binaryValue, lsbValue_reverse_eq_binaryValue,
      List.length_reverse] at h
    rw [h, Nat.mul_comm, Nat.add_comm]
  have hdrop_lt : Cslib.BitString.binaryValue (p.drop (i + 1)) < 2 ^ (p.length - (i + 1)) := by
    simpa [List.length_drop] using Cslib.BitString.binaryValue_lt_two_pow (p.drop (i + 1))
  rw [hsib]
  conv_rhs => rw [hsplit, hbv_append, List.length_drop]
  dsimp only [bitListToNat]
  rw [Cslib.BitString.binaryValue_snoc, Cslib.BitString.binaryValue_snoc]
  cases p[i]'hi <;>
    simp only [Bool.not_false, Bool.not_true, Bool.toNat_false, Bool.toNat_true, Nat.add_zero,
      Nat.add_mul, Nat.one_mul] <;> omega

/-- Appending a new value `v` to `L` (at leaf index `k = L.length`) leaves every sibling subtree
along the path to leaf `k` completely unchanged. -/
theorem siblingAt?_buildMerkle_append_eq {hash : α → α → α} {zero : α} {h : ℕ}
    {L : List α} {v : α} (hL : L.length < 2 ^ h) {i : ℕ} (hi : i < h) :
    (buildMerkle hash zero h (L ++ [v])).siblingAt? ((natToBitList L.length h).take (i + 1)) =
      (buildMerkle hash zero h L).siblingAt? ((natToBitList L.length h).take (i + 1)) := by
  set p := natToBitList L.length h
  have hp : p.length = h := Cslib.BitString.length_binaryWord hL
  have hbv : bitListToNat p = L.length := Cslib.BitString.binaryValue_binaryWord h L.length
  have htake_len : (p.take (i + 1)).length = i + 1 := by
    rw [List.length_take]; omega
  have hnonempty : (p.take (i + 1)).isEmpty = false := by
    cases h' : p.take (i + 1) with
    | nil => simp [h'] at htake_len
    | cons _ _ => rfl
  have hsib_len : (siblingPath (p.take (i + 1))).length ≤ h := by
    rw [length_siblingPath, htake_len]; omega
  set t₁ := buildMerkle hash zero h L
  set t₂ := buildMerkle hash zero h (L ++ [v])
  obtain ⟨s₁, hs₁, hc₁, _⟩ := Tree.nodeAt?_of_isComplete
    (buildMerkle_isComplete hash zero h L) (by rw [buildMerkle_height]; exact hsib_len)
  obtain ⟨s₂, hs₂, hc₂, _⟩ := Tree.nodeAt?_of_isComplete
    (buildMerkle_isComplete hash zero h (L ++ [v])) (by rw [buildMerkle_height]; exact hsib_len)
  have hd₁ := Tree.isDecoratedWith_of_nodeAt? (buildMerkle_isDecoratedWith hash zero h L) hs₁
  have hd₂ := Tree.isDecoratedWith_of_nodeAt?
    (buildMerkle_isDecoratedWith hash zero h (L ++ [v])) hs₂
  simp only [Tree.siblingAt?, hnonempty, Bool.false_eq_true, ↓reduceIte]
  rw [hs₁, hs₂, Option.some.injEq]
  apply Tree.eq_of_leaves_eq hc₂ hc₁ hd₂ hd₁
  rw [Tree.leaves_of_nodeAt? (buildMerkle_isComplete hash zero h (L ++ [v])) hs₂,
    Tree.leaves_of_nodeAt? (buildMerkle_isComplete hash zero h L) hs₁]
  rw [buildMerkle_height, buildMerkle_height]
  have hleaves₁ : t₁.leaves = padRight h zero L :=
    buildMerkle_leaves hash zero (le_of_lt hL)
  have hleaves₂ : t₂.leaves = padRight h zero (L ++ [v]) :=
    buildMerkle_leaves hash zero (by simp only [List.length_append, List.length_singleton]; omega)
  rw [hleaves₁, hleaves₂]
  have hlen₁ : (padRight h zero L).length = 2 ^ h := length_padRight (le_of_lt hL)
  have hlen₂ : (padRight h zero (L ++ [v])).length = 2 ^ h :=
    length_padRight (by simp only [List.length_append, List.length_singleton]; omega)
  apply List.ext_getElem
  · simp [hlen₁, hlen₂]
  · intro j hj₂ hj₁
    simp only [List.getElem_take, List.getElem_drop]
    have hlen_sib : (siblingPath (p.take (i + 1))).length = i + 1 := by
      rw [length_siblingPath, htake_len]
    have hj_lt : j < 2 ^ (p.length - (i + 1)) := by
      simp only [List.length_take] at hj₂
      have hj_le := lt_of_lt_of_le hj₂ (Nat.min_le_left _ _)
      rwa [hlen_sib, ← hp] at hj_le
    have hidx_ne :
        bitListToNat (siblingPath (p.take (i + 1))) *
            2 ^ (h - (siblingPath (p.take (i + 1))).length) + j ≠ L.length := by
      rw [hlen_sib, ← hp, ← hbv]
      exact sibling_leaf_index_ne (p := p) (i := i) (j := j) (by omega) hj_lt
    set idx := bitListToNat (siblingPath (p.take (i + 1))) *
      2 ^ (h - (siblingPath (p.take (i + 1))).length) + j
    have hidx_lt₁ : idx < (padRight h zero L).length := by
      simp only [List.length_take, List.length_drop] at hj₁
      omega
    have hidx_lt₂ : idx < (padRight h zero (L ++ [v])).length := by
      simp only [List.length_take, List.length_drop] at hj₂
      omega
    by_cases hlt : idx < L.length
    · rw [getElem_padRight_lt (by simp only [List.length_append, List.length_singleton]; omega)
        hidx_lt₂, getElem_padRight_lt hlt hidx_lt₁, List.getElem_append_left hlt]
    · rw [getElem_padRight_ge (by simp only [List.length_append, List.length_singleton]; omega)
        hidx_lt₂, getElem_padRight_ge (by omega) hidx_lt₁]

/-- For the empty deposit list `[]`, `HasSiblingsOnPath` holds at index `0` for ANY list `left`
of length `h` together with `(zeroHashes hash zero h).reverse` (supports Section 5,
Optimisation 1). -/
theorem hasSiblingsOnPath_buildMerkle_nil (hash : α → α → α) (zero : α) (h : ℕ)
    {left : List α} (hleft : left.length = h) :
    HasSiblingsOnPath (buildMerkle hash zero h []) (natToBitList 0 h) left
      (zeroHashes hash zero h).reverse := by
  have hp : (natToBitList 0 h).length = h := Cslib.BitString.length_binaryWord (Nat.two_pow_pos h)
  refine ⟨by rw [hleft, hp], by rw [List.length_reverse, length_zeroHashes, hp], ?_⟩
  intro i hi
  have hpi : (natToBitList 0 h)[i]'hi = false := by
    have hzero := natToBitList_zero h
    simp [hzero]
  simp only [hpi, Bool.false_eq_true, ↓reduceIte]
  have hrz : ∀ j (hj : j < (buildMerkle hash zero h []).leaves.length),
      bitListToNat (natToBitList 0 h) < j → (buildMerkle hash zero h []).leaves[j]'hj = zero := by
    intro j hj _
    have hleaves := buildMerkle_leaves hash zero (h := h) (L := []) (Nat.zero_le _)
    have hj' : j < (padRight h zero []).length := by rwa [← hleaves]
    have hget := getElem_padRight_ge (h := h) (zero := zero) (L := []) (Nat.zero_le j) hj'
    simpa [hleaves] using hget
  have hrs := right_sibling_eq_zeroHash (buildMerkle_isComplete hash zero h [])
    (buildMerkle_isDecoratedWith hash zero h []) (by rw [buildMerkle_height, hp]) hrz hi hpi
  rw [hrs, buildMerkle_height]
  congr 1
  have hi' : i < h := by omega
  rw [List.getElem_reverse (by rw [List.length_reverse, length_zeroHashes]; omega)]
  simp only [length_zeroHashes, getElem_zeroHashes]

end Navigation

end Papers.arxiv_2105_06009

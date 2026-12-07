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

public import Papers.arxiv_2105_06009.Trees

/-!
# Recursive and Index-Based Incremental Merkle Tree Algorithms

This module formalizes the recursive path-based and index-based incremental Merkle tree algorithms
and their total-correctness and equivalence proofs from Sections 3–4 of Franck Cassez,
*Verification of the Incremental Merkle Tree Algorithm with Dafny* (`arXiv:2105.06009`).

## Main definitions

* `Papers.arxiv_2105_06009.computeRootUp`: bottom-up recursive root-hash computation along a
  path (Listing A.1).
* `Papers.arxiv_2105_06009.insertValue`: bottom-up recursive left-sibling update for the
  successor path (Listing A.2).
* `Papers.arxiv_2105_06009.computeRootUpWithIndex`: index-based recursive root-hash algorithm
  (Listing A.5).
* `Papers.arxiv_2105_06009.insertValueWithIndex`: index-based recursive left-sibling update
  algorithm (`computeLeftSiblingsOnNextpathWithIndex` in Section 4, Listing A.7).

## Main results

* `Papers.arxiv_2105_06009.computeRootUp_isCorrect_for_tree`: total correctness of
  `computeRootUp` against complete `hash`-decorated Merkle trees (Listing A.3).
* `Papers.arxiv_2105_06009.insertValue_isCorrect_in_tree` and
  `Papers.arxiv_2105_06009.insertValue_isCorrect_in_indexed_tree`: total correctness of
  `insertValue` for path-addressed and leaf-indexed Merkle trees (Listing A.4).
* `Papers.arxiv_2105_06009.computeRootUpWithIndex_eq_computeRootUp`: equivalence of
  `computeRootUpWithIndex` and `computeRootUp` (Listing A.5).
* `Papers.arxiv_2105_06009.insertValueWithIndex_eq_insertValue`: equivalence of
  `insertValueWithIndex` and `insertValue` (Section 4).
-/

public section

namespace Papers.arxiv_2105_06009

open Cslib.BitString

universe u

variable {α : Type u}

private theorem exists_snoc {β : Type*} (l : List β) (hl : l ≠ []) :
    ∃ l' x, l = l' ++ [x] := by
  rcases List.eq_nil_or_concat l with h | ⟨l', x, h⟩
  · exact absurd h hl
  · exact ⟨l', x, by simpa using h⟩

/-! ### Recursive root-hash computation (`computeRootUp`, Listings A.1 and A.3) -/

private def computeRootUpRev (hash : α → α → α) : List Bool → List α → List α → α → α
  | [], _, _, seed => seed
  | false :: pRev, _ :: lRev, rHead :: rRev, seed =>
    computeRootUpRev hash pRev lRev rRev (hash seed rHead)
  | true :: pRev, lHead :: lRev, _ :: rRev, seed =>
    computeRootUpRev hash pRev lRev rRev (hash lHead seed)
  | _, _, _, seed => seed

/-- Recursive bottom-up algorithm `computeRootUp(p, left, right, seed)` (Listing A.1).
Given top-down path `p`, top-down sibling lists `left` and `right` of matching length, and
`seed` at `ν(p)`, propagates `hash` upward to compute the root hash. -/
def computeRootUp (hash : α → α → α) (p : List Bool) (left right : List α) (seed : α) : α :=
  computeRootUpRev hash p.reverse left.reverse right.reverse seed

@[simp] theorem computeRootUp_nil (hash : α → α → α) (left right : List α) (seed : α) :
    computeRootUp hash [] left right seed = seed := by
  rfl

theorem computeRootUp_snoc_false (hash : α → α → α) (p : List Bool) (left right : List α)
    (l r seed : α) :
    computeRootUp hash (p ++ [false]) (left ++ [l]) (right ++ [r]) seed =
      computeRootUp hash p left right (hash seed r) := by
  simp [computeRootUp, computeRootUpRev]

theorem computeRootUp_snoc_true (hash : α → α → α) (p : List Bool) (left right : List α)
    (l r seed : α) :
    computeRootUp hash (p ++ [true]) (left ++ [l]) (right ++ [r]) seed =
      computeRootUp hash p left right (hash l seed) := by
  simp [computeRootUp, computeRootUpRev]

private def computeRootUpStepsRev : List Bool → List α → List α → ℕ
  | [], _, _ => 0
  | false :: pRev, _ :: lRev, _ :: rRev => 1 + computeRootUpStepsRev pRev lRev rRev
  | true :: pRev, _ :: lRev, _ :: rRev => 1 + computeRootUpStepsRev pRev lRev rRev
  | _, _, _ => 0

/-- Number of `hash` evaluations performed by `computeRootUp` (linear-time complexity,
Section 3). -/
def computeRootUpSteps (p : List Bool) (left right : List α) : ℕ :=
  computeRootUpStepsRev p.reverse left.reverse right.reverse

/-- `computeRootUp` performs exactly `p.length` hash evaluations when `left` and `right` have
length `p.length` (Section 3, linear time in `|p|`). -/
theorem computeRootUpSteps_eq_length (p : List Bool) {left right : List α}
    (hl : left.length = p.length) (hr : right.length = p.length) :
    computeRootUpSteps p left right = p.length := by
  induction p using List.reverseRecOn generalizing left right with
  | nil => rfl
  | append_singleton p b ih =>
    obtain ⟨l', l, rfl⟩ := exists_snoc left (by intro h; simp [h] at hl)
    obtain ⟨r', rt, rfl⟩ := exists_snoc right (by intro h; simp [h] at hr)
    simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hl hr
    have hih := ih hl hr
    cases b <;>
      simp only [computeRootUpSteps, computeRootUpStepsRev, List.reverse_append, List.reverse_cons,
        List.reverse_nil, List.nil_append, List.singleton_append, List.length_append,
        List.length_singleton] at hih ⊢ <;>
      omega

private theorem hasSiblingsOnPath_init {t : Tree α} {w : List Bool} {b : Bool}
    {l' r' : List α} {l rt : α}
    (hsib : HasSiblingsOnPath t (w ++ [b]) (l' ++ [l]) (r' ++ [rt])) :
    HasSiblingsOnPath t w l' r' := by
  have hll : l'.length = w.length := by
    have h := hsib.left_length
    simp only [List.length_append, List.length_singleton] at h
    omega
  have hrl : r'.length = w.length := by
    have h := hsib.right_length
    simp only [List.length_append, List.length_singleton] at h
    omega
  refine ⟨hll, hrl, ?_⟩
  intro i hi
  have hi' : i < (w ++ [b]).length := by
    simp only [List.length_append, List.length_singleton]; omega
  have hstep := hsib.sibling_eq i hi'
  have htake : (w ++ [b]).take (i + 1) = w.take (i + 1) := by
    rw [List.take_append_of_le_length (by omega)]
  have hgetp : (w ++ [b])[i]'hi' = w[i]'hi := List.getElem_append_left hi
  have hgetl : (l' ++ [l])[i]'(hsib.left_length ▸ hi') = l'[i]'(hll ▸ hi) :=
    List.getElem_append_left (hll ▸ hi)
  have hgetr : (r' ++ [rt])[i]'(hsib.right_length ▸ hi') = r'[i]'(hrl ▸ hi) :=
    List.getElem_append_left (hrl ▸ hi)
  rw [htake, hgetp, hgetl, hgetr] at hstep
  exact hstep

/-- Generalized correctness of `computeRootUp` for any prefix path `p` of length `≤ r.height`. -/
theorem computeRootUp_isCorrect_of_le_height {hash : α → α → α} {r : Tree α} {p : List Bool}
    {left right : List α} {seed : α}
    (hc : r.IsComplete) (hd : r.IsDecoratedWith hash) (hp : p.length ≤ r.height)
    (hseed : (r.nodeAt? p).map Tree.rootVal = some seed)
    (hsib : HasSiblingsOnPath r p left right) :
    r.rootVal = computeRootUp hash p left right seed := by
  induction p using List.reverseRecOn generalizing left right seed with
  | nil =>
    simp only [Tree.nodeAt?_nil, Option.map_some, Option.some.injEq] at hseed
    rw [computeRootUp_nil, hseed]
  | append_singleton w b ih =>
    have hwl : w.length < r.height := by
      simp only [List.length_append, List.length_singleton] at hp
      omega
    obtain ⟨l', l, rfl⟩ := exists_snoc left (by
      intro h; have := hsib.left_length; simp [h] at this)
    obtain ⟨r', rt, rfl⟩ := exists_snoc right (by
      intro h; have := hsib.right_length; simp [h] at this)
    have hll : l'.length = w.length := by
      have := hsib.left_length
      simp only [List.length_append, List.length_singleton] at this
      omega
    have hrl : r'.length = w.length := by
      have := hsib.right_length
      simp only [List.length_append, List.length_singleton] at this
      omega
    obtain ⟨s, hsnode, _, hsh⟩ := Tree.nodeAt?_of_isComplete hc (le_of_lt hwl)
    have hsd := Tree.isDecoratedWith_of_nodeAt? hd hsnode
    cases s with
    | leaf v =>
      simp only [Tree.height_leaf] at hsh
      omega
    | node v lc rc =>
      rcases (Tree.isDecoratedWith_node_iff hash v lc rc).mp hsd with ⟨hv, _, _⟩
      have hidx : w.length < (w ++ [b]).length := by simp
      have hsib_last := hsib.sibling_eq w.length hidx
      have htake_all : (w ++ [b]).take (w.length + 1) = w ++ [b] := by
        rw [List.take_of_length_le (by simp)]
      rw [htake_all, Tree.siblingAt?_snoc] at hsib_last
      have hgetb : (w ++ [b])[w.length]'hidx = b := by simp
      have hgetl : (l' ++ [l])[w.length]'(hsib.left_length ▸ hidx) = l := by
        simp [hll]
      have hgetr : (r' ++ [rt])[w.length]'(hsib.right_length ▸ hidx) = rt := by
        simp [hrl]
      rw [hgetb, hgetl, hgetr] at hsib_last
      have hnode_app : r.nodeAt? (w ++ [b]) = (Tree.node v lc rc).nodeAt? [b] := by
        rw [Tree.nodeAt?_append, hsnode, Option.bind_some]
      have hsib_app : r.nodeAt? (w ++ [!b]) = (Tree.node v lc rc).nodeAt? [!b] := by
        rw [Tree.nodeAt?_append, hsnode, Option.bind_some]
      rw [hnode_app] at hseed
      rw [hsib_app] at hsib_last
      have hsib_init := hasSiblingsOnPath_init hsib
      cases b with
      | false =>
        simp only [Tree.nodeAt?_cons_false, Tree.nodeAt?_nil, Option.map_some,
          Option.some.injEq] at hseed
        simp only [Bool.not_false, Tree.nodeAt?_cons_true, Tree.nodeAt?_nil, Option.map_some,
          Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsib_last
        rw [computeRootUp_snoc_false]
        apply ih (le_of_lt hwl) _ hsib_init
        rw [hsnode, Option.map_some, Tree.rootVal_node, hv, hseed, hsib_last]
      | true =>
        simp only [Tree.nodeAt?_cons_true, Tree.nodeAt?_nil, Option.map_some,
          Option.some.injEq] at hseed
        simp only [Bool.not_true, Tree.nodeAt?_cons_false, Tree.nodeAt?_nil, Option.map_some,
          ↓reduceIte, Option.some.injEq] at hsib_last
        rw [computeRootUp_snoc_true]
        apply ih (le_of_lt hwl) _ hsib_init
        rw [hsnode, Option.map_some, Tree.rootVal_node, hv, hseed, hsib_last]

/-- Total correctness of `computeRootUp` (Listing A.3, `computeRootUpIsCorrectForTree`):
if `r` is a complete `hash`-decorated Merkle tree of height `|p|`, `seed` is the value at `ν(p)`,
and `left`/`right` store the top-down sibling values along `p`, then `computeRootUp` returns
`r.rootVal`. -/
theorem computeRootUp_isCorrect_for_tree {hash : α → α → α} {r : Tree α} {p : List Bool}
    {left right : List α} {seed : α}
    (hp : p.length = r.height)
    (hc : r.IsComplete) (hd : r.IsDecoratedWith hash)
    (hseed : (r.nodeAt? p).map Tree.rootVal = some seed)
    (hsib : HasSiblingsOnPath r p left right) :
    r.rootVal = computeRootUp hash p left right seed :=
  computeRootUp_isCorrect_of_le_height hc hd (le_of_eq hp) hseed hsib

/-- Root hash of `buildMerkle hash zero h L` computed via `computeRootUp` at path
`natToBitList L.length h` with default seed `zero` (Section 3, eq. on `pi2`). -/
theorem computeRootUp_buildMerkle_eq_rootVal {hash : α → α → α} {zero : α} {h : ℕ}
    {L : List α} {left : List α} (hL : L.length < 2 ^ h)
    (hsib : HasSiblingsOnPath (buildMerkle hash zero h L) (natToBitList L.length h)
      left (zeroHashes hash zero h).reverse) :
    (buildMerkle hash zero h L).rootVal =
      computeRootUp hash (natToBitList L.length h) left (zeroHashes hash zero h).reverse zero := by
  have hp : (natToBitList L.length h).length = (buildMerkle hash zero h L).height := by
    rw [buildMerkle_height, Cslib.BitString.length_binaryWord hL]
  have hnode := Tree.nodeAt?_full_path (buildMerkle_isComplete hash zero h L) hp
  have hleaves := buildMerkle_leaves hash zero (le_of_lt hL)
  have hbv : bitListToNat (natToBitList L.length h) = L.length :=
    Cslib.BitString.binaryValue_binaryWord h L.length
  have hseed : ((buildMerkle hash zero h L).nodeAt? (natToBitList L.length h)).map Tree.rootVal =
      some zero := by
    rw [hnode, Option.map_some, Tree.rootVal_leaf, Option.some.injEq]
    have hidx : L.length < (padRight h zero L).length := by
      rw [length_padRight (le_of_lt hL)]; exact hL
    have hget := getElem_padRight_ge (h := h) (zero := zero) (L := L) (le_refl L.length) hidx
    simpa [hbv, hleaves] using hget
  exact computeRootUp_isCorrect_for_tree hp (buildMerkle_isComplete hash zero h L)
    (buildMerkle_isDecoratedWith hash zero h L) hseed hsib

/-! ### Recursive left-sibling update (`insertValue`, Listings A.2 and A.4) -/

private def insertValueRev (hash : α → α → α) : List Bool → List α → List α → α → List α
  | [], _, _, _ => []
  | false :: _, _ :: lRev, _ :: _, seed => seed :: lRev
  | [true], lHead :: _, _ :: _, _ => [lHead]
  | true :: pRev, lHead :: lRev, _ :: rRev, seed =>
    lHead :: insertValueRev hash pRev lRev rRev (hash lHead seed)
  | _, lRev, _, _ => lRev

/-- Recursive bottom-up algorithm `insertValue(p, left, right, seed)` (Listing A.2; named
`computeLeftSiblingOnNextPathFromLeftRight` in Listing A.4). Computes the top-down left-sibling
list for `nextPath p` after inserting `seed` at `ν(p)`. -/
def insertValue (hash : α → α → α) (p : List Bool) (left right : List α) (seed : α) : List α :=
  (insertValueRev hash p.reverse left.reverse right.reverse seed).reverse

theorem insertValue_singleton_false (hash : α → α → α) (l r seed : α) :
    insertValue hash [false] [l] [r] seed = [seed] := by
  rfl

theorem insertValue_singleton_true (hash : α → α → α) (l r seed : α) :
    insertValue hash [true] [l] [r] seed = [l] := by
  rfl

theorem insertValue_snoc_false (hash : α → α → α) (p : List Bool) (left right : List α)
    (l r seed : α) :
    insertValue hash (p ++ [false]) (left ++ [l]) (right ++ [r]) seed = left ++ [seed] := by
  simp [insertValue, insertValueRev]

theorem insertValue_snoc_true (hash : α → α → α) {p : List Bool} (hp : p ≠ [])
    (left right : List α) (l r seed : α) :
    insertValue hash (p ++ [true]) (left ++ [l]) (right ++ [r]) seed =
      insertValue hash p left right (hash l seed) ++ [l] := by
  simp only [insertValue, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.singleton_append]
  have hrev : p.reverse ≠ [] := by simpa using hp
  cases h : p.reverse with
  | nil => exact absurd h hrev
  | cons b rest =>
    simp [insertValueRev]

/-- `insertValue` preserves the length of the sibling vector. -/
theorem length_insertValue (hash : α → α → α) (p : List Bool) {left right : List α} (seed : α)
    (hl : left.length = p.length) (hr : right.length = p.length) :
    (insertValue hash p left right seed).length = p.length := by
  induction p using List.reverseRecOn generalizing left right seed with
  | nil => rfl
  | append_singleton p b ih =>
    obtain ⟨l', l, rfl⟩ := exists_snoc left (by intro h; simp [h] at hl)
    obtain ⟨r', rt, rfl⟩ := exists_snoc right (by intro h; simp [h] at hr)
    simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hl hr
    cases b with
    | false =>
      rw [insertValue_snoc_false]
      simp [hl]
    | true =>
      by_cases hp : p = []
      · subst hp
        have hl' : l' = [] := List.length_eq_zero_iff.mp hl
        have hr' : r' = [] := List.length_eq_zero_iff.mp hr
        subst hl'; subst hr'
        simp [insertValue_singleton_true]
      · rw [insertValue_snoc_true hash hp, List.length_append, ih (hash l seed) hl hr]
        simp

/-- `insertValue` is independent of the `right` sibling list (as long as its length matches `p`). -/
theorem insertValue_right_irrelevant (hash : α → α → α) (p : List Bool)
    {left right₁ right₂ : List α} (seed : α)
    (hl : left.length = p.length) (hr₁ : right₁.length = p.length)
    (hr₂ : right₂.length = p.length) :
    insertValue hash p left right₁ seed = insertValue hash p left right₂ seed := by
  induction p using List.reverseRecOn generalizing left right₁ right₂ seed with
  | nil => rfl
  | append_singleton p b ih =>
    obtain ⟨l', l, rfl⟩ := exists_snoc left (by intro h; simp [h] at hl)
    obtain ⟨r₁', rt₁, rfl⟩ := exists_snoc right₁ (by intro h; simp [h] at hr₁)
    obtain ⟨r₂', rt₂, rfl⟩ := exists_snoc right₂ (by intro h; simp [h] at hr₂)
    simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hl hr₁ hr₂
    cases b with
    | false =>
      rw [insertValue_snoc_false, insertValue_snoc_false]
    | true =>
      by_cases hp : p = []
      · subst hp
        have hl' : l' = [] := List.length_eq_zero_iff.mp hl
        have hr₁' : r₁' = [] := List.length_eq_zero_iff.mp hr₁
        have hr₂' : r₂' = [] := List.length_eq_zero_iff.mp hr₂
        subst hl'; subst hr₁'; subst hr₂'
        simp only [List.nil_append]
        rw [insertValue_singleton_true, insertValue_singleton_true]
      · rw [insertValue_snoc_true hash hp, insertValue_snoc_true hash hp,
          ih (hash l seed) hl hr₁ hr₂]

/-- Helper folding left-sibling hashes bottom-up across a suffix of right-child steps. -/
private def foldUpRight (hash : α → α → α) : List α → α → α
  | [], seed => seed
  | l :: rest, seed => hash l (foldUpRight hash rest seed)

private theorem foldUpRight_snoc (hash : α → α → α) (ls : List α) (l seed : α) :
    foldUpRight hash (ls ++ [l]) seed = foldUpRight hash ls (hash l seed) := by
  induction ls with
  | nil => rfl
  | cons x xs ih => simp [foldUpRight, ih]

private theorem insertValue_decomp (hash : α → α → α) (w : List Bool) (k : ℕ)
    {lW lTail rW rTail : List α} {lMid rMid seed : α}
    (hlT : lTail.length = k) (hrT : rTail.length = k) :
    insertValue hash (w ++ [false] ++ List.replicate k true)
      (lW ++ [lMid] ++ lTail) (rW ++ [rMid] ++ rTail) seed =
      lW ++ [foldUpRight hash lTail seed] ++ lTail := by
  induction k generalizing lTail rTail seed with
  | zero =>
    have hlT0 : lTail = [] := List.length_eq_zero_iff.mp hlT
    have hrT0 : rTail = [] := List.length_eq_zero_iff.mp hrT
    subst hlT0; subst hrT0
    simp only [List.replicate_zero, List.append_nil, foldUpRight]
    exact insertValue_snoc_false hash w lW rW lMid rMid seed
  | succ k ih =>
    obtain ⟨lt', lLast, rfl⟩ := exists_snoc lTail (by intro h; simp [h] at hlT)
    obtain ⟨rt', rLast, rfl⟩ := exists_snoc rTail (by intro h; simp [h] at hrT)
    simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hlT hrT
    have hrep : List.replicate (k + 1) true = List.replicate k true ++ [true] :=
      List.replicate_succ'
    rw [hrep, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc,
      insertValue_snoc_true hash (by simp), ih hlT hrT, foldUpRight_snoc]
    simp [List.append_assoc]

private theorem foldUpRight_eq_nodeAt?_rootVal {hash : α → α → α} {r : Tree α}
    {w : List Bool} {k : ℕ} {lW lTail rW rTail : List α} {lMid rMid seed : α}
    (hc : r.IsComplete) (hd : r.IsDecoratedWith hash)
    (hp : (w ++ [false] ++ List.replicate k true).length ≤ r.height)
    (hlW : lW.length = w.length) (hlT : lTail.length = k) (hrT : rTail.length = k)
    (hseed : (r.nodeAt? (w ++ [false] ++ List.replicate k true)).map Tree.rootVal = some seed)
    (hsib : HasSiblingsOnPath r (w ++ [false] ++ List.replicate k true)
      (lW ++ [lMid] ++ lTail) (rW ++ [rMid] ++ rTail)) :
    (r.nodeAt? (w ++ [false])).map Tree.rootVal = some (foldUpRight hash lTail seed) := by
  induction k generalizing lTail rTail seed with
  | zero =>
    have hlT0 : lTail = [] := List.length_eq_zero_iff.mp hlT
    subst hlT0
    simpa [foldUpRight] using hseed
  | succ k ih =>
    obtain ⟨lt', lLast, rfl⟩ := exists_snoc lTail (by intro h; simp [h] at hlT)
    obtain ⟨rt', rLast, rfl⟩ := exists_snoc rTail (by intro h; simp [h] at hrT)
    simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hlT hrT
    have hrep : List.replicate (k + 1) true = List.replicate k true ++ [true] :=
      List.replicate_succ'
    rw [hrep, ← List.append_assoc] at hp hseed hsib
    rw [← List.append_assoc, ← List.append_assoc] at hsib
    set p' := w ++ [false] ++ List.replicate k true
    have hp'_lt : p'.length < r.height := by
      simp only [List.length_append, List.length_singleton] at hp
      omega
    obtain ⟨s, hsnode, _, hsh⟩ := Tree.nodeAt?_of_isComplete hc (le_of_lt hp'_lt)
    have hsd := Tree.isDecoratedWith_of_nodeAt? hd hsnode
    cases s with
    | leaf v =>
      simp only [Tree.height_leaf] at hsh
      omega
    | node v lc rc =>
      rcases (Tree.isDecoratedWith_node_iff hash v lc rc).mp hsd with ⟨hv, _, _⟩
      have hidx : p'.length < (p' ++ [true]).length := by simp
      have hsib_last := hsib.sibling_eq p'.length hidx
      have htake_all : (p' ++ [true]).take (p'.length + 1) = p' ++ [true] := by
        rw [List.take_of_length_le (by simp)]
      rw [htake_all, Tree.siblingAt?_snoc] at hsib_last
      have hgetb : (p' ++ [true])[p'.length]'hidx = true := by simp
      have hlen_l' : (lW ++ [lMid] ++ lt').length = p'.length := by
        simp [p', hlW, hlT]
      have hgetl :
          (lW ++ [lMid] ++ lt' ++ [lLast])[p'.length]'(hsib.left_length ▸ hidx) = lLast := by
        rw [List.getElem_append_right (by omega)]
        simp
      simp only [hgetb, ↓reduceIte, hgetl] at hsib_last
      have hnode_app : r.nodeAt? (p' ++ [true]) = some rc := by
        rw [Tree.nodeAt?_append, hsnode, Option.bind_some, Tree.nodeAt?_cons_true, Tree.nodeAt?_nil]
      have hsib_app : r.nodeAt? (p' ++ [false]) = some lc := by
        rw [Tree.nodeAt?_append, hsnode, Option.bind_some, Tree.nodeAt?_cons_false,
          Tree.nodeAt?_nil]
      rw [hnode_app, Option.map_some, Option.some.injEq] at hseed
      rw [Bool.not_true, hsib_app, Option.map_some, Option.some.injEq] at hsib_last
      have hsib_init := hasSiblingsOnPath_init hsib
      have hseed' : (r.nodeAt? p').map Tree.rootVal = some (hash lLast seed) := by
        rw [hsnode, Option.map_some, Tree.rootVal_node, hv, hseed, hsib_last]
      rw [foldUpRight_snoc]
      exact ih (le_of_lt hp'_lt) hlT hrT hseed' hsib_init

/-- Total correctness of `insertValue` in a complete `hash`-decorated Merkle tree (Listing A.4,
`insertValuetIsCorrectInATree`, path-index form): if `k < r.leaves.length - 1` (which
automatically implies `1 ≤ r.height = p.length`), `p` is the binary path to leaf `k` of length
`r.height`, `seed` is the value at `ν(p)`, and `left`/`right` hold the siblings along `p`, then:
1. `p` contains at least one `0` (`false`) bit; and
2. `insertValue hash p left right seed` gives the left siblings of `nextPath p` in `r`. -/
theorem insertValue_isCorrect_in_tree {hash : α → α → α} {r : Tree α} {p : List Bool}
    {left right : List α} {seed : α} {k : ℕ}
    (hc : r.IsComplete) (hd : r.IsDecoratedWith hash)
    (hk : k < r.leaves.length - 1) (hp : p.length = r.height)
    (hpk : p = natToBitList k r.height)
    (hseed : (r.nodeAt? p).map Tree.rootVal = some seed)
    (hsib : HasSiblingsOnPath r p left right) :
    (∃ i, ∃ hi : i < p.length, p[i]'hi = false) ∧
      HasLeftSiblingsOnPath r (nextPath p) (insertValue hash p left right seed) := by
  have hk_lt : k + 1 < 2 ^ p.length := by
    have hll := hc.length_leaves
    rw [← hp] at hll
    have hpow_pos : 1 ≤ 2 ^ p.length := Nat.one_le_two_pow
    omega
  have hbv : bitListToNat p = k := by
    rw [hpk]
    exact Cslib.BitString.binaryValue_binaryWord r.height k
  have hlt : bitListToNat p + 1 < 2 ^ p.length := by omega
  have hexists : ∃ i, ∃ hi : i < p.length, p[i]'hi = false :=
    (exists_false_iff_bitListToNat_lt p).mpr hlt
  refine ⟨hexists, ?_⟩
  obtain ⟨w, m, hp_eq, hnext_eq⟩ := nextPath_decomposition hlt
  have hlen_p : p.length = w.length + 1 + m := by
    rw [hp_eq]
    simp only [List.length_append, List.length_singleton, List.length_replicate]
  have hl_len : left.length = w.length + 1 + m := by rw [hsib.left_length, hlen_p]
  have hr_len : right.length = w.length + 1 + m := by rw [hsib.right_length, hlen_p]
  set lW := left.take w.length
  set lMid := left[w.length]'(by omega)
  set lTail := left.drop (w.length + 1)
  set rW := right.take w.length
  set rMid := right[w.length]'(by omega)
  set rTail := right.drop (w.length + 1)
  have hlW_len : lW.length = w.length := by simp [lW]; omega
  have hlT_len : lTail.length = m := by simp [lTail]; omega
  have hrT_len : rTail.length = m := by simp [rTail]; omega
  have hleft_eq : left = lW ++ [lMid] ++ lTail := by
    have h1 := List.take_append_drop (w.length + 1) left
    rw [List.take_succ_eq_append_getElem (by omega)] at h1
    exact h1.symm
  have hright_eq : right = rW ++ [rMid] ++ rTail := by
    have h1 := List.take_append_drop (w.length + 1) right
    rw [List.take_succ_eq_append_getElem (by omega)] at h1
    exact h1.symm
  have hval :
      insertValue hash p left right seed = lW ++ [foldUpRight hash lTail seed] ++ lTail := by
    rw [hp_eq, hleft_eq, hright_eq]
    exact insertValue_decomp hash w m hlT_len hrT_len
  have hmid_root :
      (r.nodeAt? (w ++ [false])).map Tree.rootVal = some (foldUpRight hash lTail seed) := by
    rw [hp_eq] at hp hseed hsib
    rw [hleft_eq, hright_eq] at hsib
    exact foldUpRight_eq_nodeAt?_rootVal hc hd (le_of_eq hp) hlW_len hlT_len hrT_len hseed hsib
  have hres_len : (insertValue hash p left right seed).length = (nextPath p).length := by
    rw [length_insertValue hash p seed hsib.left_length hsib.right_length, length_nextPath]
  refine ⟨hres_len, ?_⟩
  intro i hi hnext_i
  have hi_p : i < p.length := by rwa [length_nextPath] at hi
  by_cases hlt_w : i < w.length
  · have htake_eq : (nextPath p).take (i + 1) = p.take (i + 1) := by
      rw [hnext_eq, hp_eq, List.append_assoc, List.append_assoc,
        List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
    have hp_i : p[i]'hi_p = true := by
      have h1 : (nextPath p)[i]'hi = w[i]'hlt_w := by
        simp only [hnext_eq, List.append_assoc]
        exact List.getElem_append_left hlt_w
      have h2 : p[i]'hi_p = w[i]'hlt_w := by
        simp only [hp_eq, List.append_assoc]
        exact List.getElem_append_left hlt_w
      rw [h2, ← h1, hnext_i]
    have hsib_i := hsib.sibling_eq i hi_p
    simp only [hp_i, ↓reduceIte] at hsib_i
    rw [htake_eq, hsib_i]
    congr 1
    have hget_res :
        (insertValue hash p left right seed)[i]'(hres_len ▸ hi) = lW[i]'(hlW_len ▸ hlt_w) := by
      simp only [hval, List.append_assoc]
      exact List.getElem_append_left (hlW_len ▸ hlt_w)
    have hget_left : left[i]'(hsib.left_length ▸ hi_p) = lW[i]'(hlW_len ▸ hlt_w) := by
      simp only [hleft_eq, List.append_assoc]
      exact List.getElem_append_left (hlW_len ▸ hlt_w)
    rw [hget_res, hget_left]
  · by_cases heq_w : i = w.length
    · subst heq_w
      have htake_eq : (nextPath p).take (w.length + 1) = w ++ [true] := by
        rw [hnext_eq, List.take_append_of_le_length (by simp)]
        rw [List.take_of_length_le (by simp)]
      rw [htake_eq, Tree.siblingAt?_snoc, Bool.not_true, hmid_root]
      congr 1
      have hget_res :
          (insertValue hash p left right seed)[w.length]'(hres_len ▸ hi) =
            foldUpRight hash lTail seed := by
        simp only [hval, List.append_assoc]
        rw [List.getElem_append_right (by omega)]
        simp [hlW_len]
      exact hget_res.symm
    · exfalso
      have hfalse : (nextPath p)[i]'hi = false := by
        simp only [hnext_eq]
        rw [List.getElem_append_right (by simp; omega)]
        simp
      rw [hfalse] at hnext_i
      cases hnext_i

/-- Exact leaf-indexed statement of Listing A.4 (`insertValuetIsCorrectInATree`):
when `r : Tree (α × ℕ)` has its leaves uniquely indexed left-to-right from `0` and
`r.nodeAt? p = some (.leaf r.leaves[k])` for `k < r.leaves.length - 1`, `insertValue` computes the
left siblings of `nextPath p`. -/
theorem insertValue_isCorrect_in_indexed_tree {hash : (α × ℕ) → (α × ℕ) → (α × ℕ)}
    {r : Tree (α × ℕ)} {p : List Bool} {left right : List (α × ℕ)} {seed : α × ℕ} {k : ℕ}
    (hc : r.IsComplete) (hd : r.IsDecoratedWith hash)
    (hidx : r.IsLeavesIndexedFrom 0)
    (hk : k < r.leaves.length - 1) (hp : p.length = r.height)
    (hnode : r.nodeAt? p = some (.leaf (r.leaves[k]'(by omega))))
    (hseed : (r.nodeAt? p).map Tree.rootVal = some seed)
    (hsib : HasSiblingsOnPath r p left right) :
    (∃ i, ∃ hi : i < p.length, p[i]'hi = false) ∧
      HasLeftSiblingsOnPath r (nextPath p) (insertValue hash p left right seed) := by
  have hpk := Tree.eq_natToBitList_of_isLeavesIndexedFrom hc hidx hp (by omega) hnode
  exact insertValue_isCorrect_in_tree hc hd hk hp hpk hseed hsib

/-! ### Index-based recursive algorithms and equivalence proofs (Section 4, Listing A.5) -/

/-- Index-based recursive root-hash computation `computeRootUpWithIndex(h, k, left, right, seed)`
(Listing A.5). Uses height `h` and leaf counter `k` instead of an explicit bit list `p`. -/
def computeRootUpWithIndex (hash : α → α → α) :
    ℕ → ℕ → List α → List α → α → α
  | 0, _, _, _, seed => seed
  | h + 1, k, left, right, seed =>
    if k % 2 = 0 then
      computeRootUpWithIndex hash h (k / 2) left.dropLast right.dropLast
        (hash seed (right.getLastD seed))
    else
      computeRootUpWithIndex hash h (k / 2) left.dropLast right.dropLast
        (hash (left.getLastD seed) seed)

@[simp] theorem computeRootUpWithIndex_zero (hash : α → α → α) (k : ℕ)
    (left right : List α) (seed : α) :
    computeRootUpWithIndex hash 0 k left right seed = seed := by rfl

theorem computeRootUpWithIndex_succ (hash : α → α → α) (h k : ℕ)
    (left right : List α) (seed : α) :
    computeRootUpWithIndex hash (h + 1) k left right seed =
      if k % 2 = 0 then
        computeRootUpWithIndex hash h (k / 2) left.dropLast right.dropLast
          (hash seed (right.getLastD seed))
      else
        computeRootUpWithIndex hash h (k / 2) left.dropLast right.dropLast
          (hash (left.getLastD seed) seed) := by rfl

/-- Equivalence of `computeRootUpWithIndex` and `computeRootUp` (Listing A.5 postcondition):
for `|left| = |right| = h` and `k < 2 ^ h`,
`computeRootUpWithIndex hash h k left right seed = computeRootUp hash (natToBitList k h) ...`. -/
theorem computeRootUpWithIndex_eq_computeRootUp (hash : α → α → α) (h k : ℕ)
    {left right : List α} (seed : α)
    (hl : left.length = h) (hr : right.length = h) (hk : k < 2 ^ h) :
    computeRootUpWithIndex hash h k left right seed =
      computeRootUp hash (natToBitList k h) left right seed := by
  induction h generalizing k left right seed with
  | zero =>
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    have hnat : natToBitList 0 0 = [] := natToBitList_zero 0
    rw [computeRootUpWithIndex_zero, hnat, computeRootUp_nil]
  | succ h ih =>
    obtain ⟨l', l, rfl⟩ := exists_snoc left (by intro h0; simp [h0] at hl)
    obtain ⟨r', rt, rfl⟩ := exists_snoc right (by intro h0; simp [h0] at hr)
    simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hl hr
    have hk2 : k / 2 < 2 ^ h := by rw [Nat.pow_succ] at hk; omega
    rw [natToBitList_succ hk, computeRootUpWithIndex_succ]
    simp only [List.dropLast_concat, List.getLastD_concat]
    by_cases heven : k % 2 = 0
    · have hdec : decide (k % 2 = 1) = false := by simp [heven]
      rw [hdec]
      simp only [heven, ↓reduceIte]
      rw [computeRootUp_snoc_false, ih (k / 2) (hash seed rt) hl hr hk2]
    · have hodd : k % 2 = 1 := by omega
      have hdec : decide (k % 2 = 1) = true := by simp [hodd]
      rw [hdec]
      simp only [heven, ↓reduceIte]
      rw [computeRootUp_snoc_true, ih (k / 2) (hash l seed) hl hr hk2]

/-- Index-based recursive left-sibling update `insertValueWithIndex(h, k, left, right, seed)`
(`computeLeftSiblingsOnNextpathWithIndex` in Section 4 and Listing A.7). -/
def insertValueWithIndex (hash : α → α → α) :
    ℕ → ℕ → List α → List α → α → List α
  | 0, _, _, _, _ => []
  | 1, k, left, _, seed =>
    if k % 2 = 0 then [seed] else left
  | h + 2, k, left, right, seed =>
    if k % 2 = 0 then
      left.dropLast ++ [seed]
    else
      insertValueWithIndex hash (h + 1) (k / 2) left.dropLast right.dropLast
        (hash (left.getLastD seed) seed) ++ [left.getLastD seed]

theorem insertValueWithIndex_one (hash : α → α → α) (k : ℕ)
    (left right : List α) (seed : α) :
    insertValueWithIndex hash 1 k left right seed =
      if k % 2 = 0 then [seed] else left := by rfl

theorem insertValueWithIndex_add_two (hash : α → α → α) (h k : ℕ)
    (left right : List α) (seed : α) :
    insertValueWithIndex hash (h + 2) k left right seed =
      if k % 2 = 0 then
        left.dropLast ++ [seed]
      else
        insertValueWithIndex hash (h + 1) (k / 2) left.dropLast right.dropLast
          (hash (left.getLastD seed) seed) ++ [left.getLastD seed] := by rfl

/-- Equivalence of `insertValueWithIndex` and `insertValue` (Section 4,
`IndexBasedAlgorithm.dfy`): for `1 ≤ h`, `|left| = |right| = h`, and `k < 2 ^ h`,
`insertValueWithIndex hash h k left right seed = insertValue hash (natToBitList k h) ...`. -/
theorem insertValueWithIndex_eq_insertValue (hash : α → α → α) (h k : ℕ)
    {left right : List α} (seed : α)
    (hpos : 1 ≤ h) (hl : left.length = h) (hr : right.length = h) (hk : k < 2 ^ h) :
    insertValueWithIndex hash h k left right seed =
      insertValue hash (natToBitList k h) left right seed := by
  induction h generalizing k left right seed with
  | zero => omega
  | succ h ih =>
    cases h with
    | zero =>
      obtain ⟨l, rfl⟩ : ∃ l, left = [l] := by
        cases left with
        | nil => simp at hl
        | cons l ls =>
          simp only [List.length_cons, Nat.add_eq_right] at hl
          exact ⟨l, by rw [List.length_eq_zero_iff.mp hl]⟩
      obtain ⟨rt, rfl⟩ : ∃ rt, right = [rt] := by
        cases right with
        | nil => simp at hr
        | cons rt rs =>
          simp only [List.length_cons, Nat.add_eq_right] at hr
          exact ⟨rt, by rw [List.length_eq_zero_iff.mp hr]⟩
      rw [insertValueWithIndex_one, natToBitList_succ hk]
      have hk0 : k / 2 = 0 := by omega
      rw [hk0, natToBitList_zero 0, List.replicate_zero, List.nil_append]
      by_cases heven : k % 2 = 0
      · have hdec : decide (k % 2 = 1) = false := by simp [heven]
        rw [hdec]
        simp only [heven, ↓reduceIte]
        exact (insertValue_singleton_false hash l rt seed).symm
      · have hodd : k % 2 = 1 := by omega
        have hdec : decide (k % 2 = 1) = true := by simp [hodd]
        rw [hdec]
        simp only [heven, ↓reduceIte]
        exact (insertValue_singleton_true hash l rt seed).symm
    | succ h =>
      obtain ⟨l', l, rfl⟩ := exists_snoc left (by intro h0; simp [h0] at hl)
      obtain ⟨r', rt, rfl⟩ := exists_snoc right (by intro h0; simp [h0] at hr)
      simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hl hr
      have hk2 : k / 2 < 2 ^ (h + 1) := by rw [Nat.pow_succ] at hk; omega
      have hne : natToBitList (k / 2) (h + 1) ≠ [] := by
        intro h0
        have hlen := length_natToBitList hk2
        rw [h0] at hlen
        simp at hlen
      rw [natToBitList_succ hk, insertValueWithIndex_add_two]
      simp only [List.dropLast_concat, List.getLastD_concat]
      by_cases heven : k % 2 = 0
      · have hdec : decide (k % 2 = 1) = false := by simp [heven]
        rw [hdec]
        simp only [heven, ↓reduceIte]
        exact (insertValue_snoc_false hash _ _ _ _ _ _).symm
      · have hodd : k % 2 = 1 := by omega
        have hdec : decide (k % 2 = 1) = true := by simp [hodd]
        rw [hdec]
        simp only [heven, ↓reduceIte]
        rw [insertValue_snoc_true hash hne, ih (k / 2) (hash l seed) (by omega) hl hr hk2]

end Papers.arxiv_2105_06009

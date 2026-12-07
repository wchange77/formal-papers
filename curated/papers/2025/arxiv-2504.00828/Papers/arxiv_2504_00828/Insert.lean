module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Songpeng Liu, "Linked Array Tree: A
   Constant-Time Search Structure for Big Data", arXiv:2504.00828,
   https://arxiv.org/abs/2504.00828. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00828.FindLeft
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Ring

/-!
# Linked Array Tree Insertion, Linked-List Splicing, and Step Bounds

Executable insertion algorithm (`main.tex:146-162`), singly-linked data-array splicing,
well-formedness and lookup correctness proofs, and exact insertion step bounds
(`2h ≤ I_i ≤ h + (2h - 3) * r`, `main.tex:236-258`) from Songpeng Liu, *"Linked Array Tree:
A Constant-Time Search Structure for Big Data"* (`arXiv:2504.00828`).

## Main definitions

- `spliceBlock`: splice a newly allocated data-array block `q` after `leftOpt` in `(head, nextPtr)`.
- `InsertNodeResult`, `LATNode.insertNode`: recursive insertion allocating missing arrays along
  the search path without moving existing entries.
- `LinkedArrayTree.insertWithSteps`, `LinkedArrayTree.insert`, `LinkedArrayTree.insertSteps`:
  instrumented tree-level insertion combining path allocation, Algorithm 2 (`findLeftDataArray`),
  and linked-list splicing.

## Main results

- `pairwise_lt_eq_of_mem_iff`, `linksMatch_spliceBlock`: canonical sorted-list uniqueness and
  linked-list splice correctness.
- `LinkedArrayTree.search_insert_self`, `LinkedArrayTree.search_insert_ne`: functional
  correctness of insertion.
- `LinkedArrayTree.wellFormed_insert`: insertion preserves `NonEmptySubtree` and `LinksMatch`.
- `LinkedArrayTree.insertSteps_map`: insertion step count is independent of stored values.
- `LinkedArrayTree.insertSteps_ge_two_mul_height`: lower bound `2 * h ≤ I_i` when a newly
  allocated data array has a left neighbor (`main.tex:254`).
- `LinkedArrayTree.insertSteps_le_worst`, `LinkedArrayTree.insertSteps_le_linear`: upper bounds
  `I_i ≤ h + (2h - 3) * r` (`h ≥ 2`, `main.tex:254`) and `I_i ≤ (2r + 1) * h` (`h ≥ 1`).
-/

namespace Papers.arxiv_2504_00828

public section

universe u v

/-! ### Sorted-List Uniqueness and Linked-List Splicing -/

/-- Two strictly ascending lists of natural numbers with the same elements are equal. -/
theorem pairwise_lt_eq_of_mem_iff {l₁ l₂ : List ℕ}
    (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b tl =>
      have : b ∈ ([] : List ℕ) := (hmem b).mpr (by simp)
      simp at this
  | cons a tl₁ ih =>
    cases l₂ with
    | nil =>
      have : a ∈ ([] : List ℕ) := (hmem a).mp (by simp)
      simp at this
    | cons b tl₂ =>
      rw [List.pairwise_cons] at h₁ h₂
      have hab : a = b := by
        have ha : a ∈ b :: tl₂ := (hmem a).mp (by simp)
        have hb : b ∈ a :: tl₁ := (hmem b).mpr (by simp)
        rw [List.mem_cons] at ha hb
        rcases ha with rfl | ha'
        · rfl
        · rcases hb with rfl | hb'
          · rfl
          · have h1 := h₂.1 a ha'
            have h2 := h₁.1 b hb'
            omega
      subst hab
      congr 1
      apply ih h₁.2 h₂.2
      intro x
      constructor
      · intro hx
        have hxa : x ≠ a := Nat.ne_of_gt (h₁.1 x hx)
        have hx' : x ∈ a :: tl₂ := (hmem x).mp (List.mem_cons_of_mem a hx)
        rw [List.mem_cons] at hx'
        exact hx'.resolve_left hxa
      · intro hx
        have hxa : x ≠ a := Nat.ne_of_gt (h₂.1 x hx)
        have hx' : x ∈ a :: tl₁ := (hmem x).mpr (List.mem_cons_of_mem a hx)
        rw [List.mem_cons] at hx'
        exact hx'.resolve_left hxa

/-- Splice newly allocated data-array block `q` immediately after `leftOpt` (or at the head
when `leftOpt = none`) in the data-level singly-linked list `(head, nextPtr)`. -/
def spliceBlock (head : Option ℕ) (nextPtr : ℕ → Option ℕ)
    (leftOpt : Option ℕ) (q : ℕ) : Option ℕ × (ℕ → Option ℕ) :=
  match leftOpt with
  | none => (some q, fun b ↦ if b = q then head else nextPtr b)
  | some L =>
    (head, fun b ↦ if b = q then nextPtr L else if b = L then some q else nextPtr b)

private theorem pairwise_append_split {l : List ℕ} (hp : l.Pairwise (· < ·)) {L : ℕ}
    (hL : L ∈ l) :
    ∃ pre suf : List ℕ, l = pre ++ L :: suf ∧
      (∀ x ∈ pre, x < L) ∧ (∀ x ∈ suf, L < x) ∧
      pre.Pairwise (· < ·) ∧ suf.Pairwise (· < ·) := by
  induction l with
  | nil => simp at hL
  | cons a tl ih =>
    rw [List.pairwise_cons] at hp
    rw [List.mem_cons] at hL
    rcases hL with rfl | htl
    · exact ⟨[], tl, rfl, fun _ h ↦ by simp at h, hp.1, by simp, hp.2⟩
    · rcases ih hp.2 htl with ⟨pre, suf, rfl, hpre, hsuf, hppre, hpsuf⟩
      have haL : a < L := hp.1 L (by simp)
      refine ⟨a :: pre, suf, rfl, ?_, hsuf, ?_, hpsuf⟩
      · intro x hx
        rw [List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact haL
        · exact hpre x hx'
      · rw [List.pairwise_cons]
        exact ⟨fun x hx ↦ hp.1 x (by simp [hx]), hppre⟩

/-- Splicing `q ∉ blocks` immediately after the maximum block `< q` (or at the head if none)
preserves `LinksMatch` for the updated strictly ascending block list `blocks'`. -/
theorem linksMatch_spliceBlock {blocks blocks' : List ℕ} {head : Option ℕ}
    {nextPtr : ℕ → Option ℕ} {leftOpt : Option ℕ} {q : ℕ}
    (hp : blocks.Pairwise (· < ·)) (hp' : blocks'.Pairwise (· < ·))
    (hq : q ∉ blocks) (hmem : ∀ x, x ∈ blocks' ↔ x = q ∨ x ∈ blocks)
    (hm : LinksMatch blocks head nextPtr)
    (hleft_some : ∀ L, leftOpt = some L →
      L ∈ blocks ∧ L < q ∧ ∀ x ∈ blocks, x < q → x ≤ L)
    (hleft_none : leftOpt = none → ∀ x ∈ blocks, q < x) :
    let res := spliceBlock head nextPtr leftOpt q
    LinksMatch blocks' res.1 res.2 := by
  rw [linksMatch_iff] at hm
  rcases hm with ⟨hhead, hnone, hnext⟩
  cases leftOpt with
  | none =>
    have hleft := hleft_none rfl
    have hq_cons : blocks' = q :: blocks := by
      apply pairwise_lt_eq_of_mem_iff hp'
      · rw [List.pairwise_cons]; exact ⟨hleft, hp⟩
      · intro x; simp [hmem x]
    rw [hq_cons, spliceBlock, linksMatch_iff]
    refine ⟨rfl, ?_, ?_⟩
    · intro b hb
      simp only [List.mem_cons, not_or] at hb
      simp [hb.1, hnone b hb.2]
    · intro i hi
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, ↓reduceIte, hhead]
        cases blocks <;> rfl
      | succ i' =>
        have hi' : i' < blocks.length := by simpa using hi
        have hne : blocks[i'] ≠ q := fun heq ↦ hq (heq ▸ List.getElem_mem hi')
        simp only [List.getElem_cons_succ, hne, ↓reduceIte]
        exact hnext i' hi'
  | some L =>
    rcases hleft_some L rfl with ⟨hL_mem, hLq, hL_max⟩
    rcases pairwise_append_split hp hL_mem with ⟨pre, suf, rfl, hpre, hsuf, hppre, hpsuf⟩
    have hq_lt_suf : ∀ x ∈ suf, q < x := by
      intro x hx
      have hx_mem : x ∈ pre ++ L :: suf := by simp [hx]
      have hx_ne : x ≠ q := fun heq ↦ hq (heq ▸ hx_mem)
      have hx_gt_L : L < x := hsuf x hx
      have hnot_lt : ¬x < q := fun hlt ↦ by
        have := hL_max x hx_mem hlt
        omega
      omega
    have hblocks'_eq : blocks' = pre ++ L :: q :: suf := by
      apply pairwise_lt_eq_of_mem_iff hp'
      · rw [List.pairwise_append]
        refine ⟨hppre, ?_, ?_⟩
        · rw [List.pairwise_cons]
          refine ⟨?_, ?_⟩
          · intro x hx
            rw [List.mem_cons] at hx
            rcases hx with rfl | hx'
            · exact hLq
            · exact hsuf x hx'
          · rw [List.pairwise_cons]
            exact ⟨hq_lt_suf, hpsuf⟩
        · intro x hx y hy
          have hxL : x < L := hpre x hx
          simp only [List.mem_cons] at hy
          rcases hy with rfl | rfl | hy'
          · exact hxL
          · omega
          · have := hsuf y hy'; omega
      · intro x
        rw [hmem x]
        simp only [List.mem_append, List.mem_cons]
        tauto
    rw [hblocks'_eq, spliceBlock, linksMatch_iff]
    have hLq_ne : L ≠ q := Nat.ne_of_lt hLq
    refine ⟨?_, ?_, ?_⟩
    · rw [hhead]
      cases pre <;> rfl
    · intro b hb
      simp only [List.mem_append, List.mem_cons, not_or] at hb
      have hb_old : b ∉ pre ++ L :: suf := by
        simp only [List.mem_append, List.mem_cons, not_or]
        exact ⟨hb.1, hb.2.1, hb.2.2.2⟩
      simp [hb.2.2.1, hb.2.1, hnone b hb_old]
    · intro i hi
      have hlen' : (pre ++ L :: q :: suf).length = pre.length + suf.length + 2 := by simp; omega
      by_cases hi1 : i < pre.length
      · have hget : (pre ++ L :: q :: suf)[i] = pre[i] := List.getElem_append_left hi1
        have hltL : pre[i] < L := hpre _ (List.getElem_mem hi1)
        have hne_q : pre[i] ≠ q := by omega
        have hne_L : pre[i] ≠ L := by omega
        rw [hget]
        simp only [hne_q, ↓reduceIte, hne_L]
        have hi_old : i < (pre ++ L :: suf).length := by simp; omega
        have hget_old : (pre ++ L :: suf)[i] = pre[i] := List.getElem_append_left hi1
        rw [← hget_old, hnext i hi_old]
        by_cases hi1' : i + 1 < pre.length
        · rw [List.getElem?_append_left hi1', List.getElem?_append_left hi1']
        · have heq : i + 1 = pre.length := by omega
          rw [heq, List.getElem?_append_right (Nat.le_refl _),
            List.getElem?_append_right (Nat.le_refl _)]
          simp
      · by_cases hi2 : i = pre.length
        · subst hi2
          have hget : (pre ++ L :: q :: suf)[pre.length] = L := by
            rw [List.getElem_append_right (Nat.le_refl _)]; simp
          rw [hget]
          simp only [hLq_ne, ↓reduceIte]
          rw [List.getElem?_append_right (by omega)]
          have hsub : pre.length + 1 - pre.length = 1 := by omega
          simp [hsub]
        · by_cases hi3 : i = pre.length + 1
          · subst hi3
            have hget : (pre ++ L :: q :: suf)[pre.length + 1] = q := by
              rw [List.getElem_append_right (by omega)]
              have hsub : pre.length + 1 - pre.length = 1 := by omega
              simp [hsub]
            rw [hget]
            simp only [↓reduceIte]
            have hL_idx : pre.length < (pre ++ L :: suf).length := by simp
            have hL_get : (pre ++ L :: suf)[pre.length] = L := by
              rw [List.getElem_append_right (Nat.le_refl _)]; simp
            rw [← hL_get, hnext pre.length hL_idx]
            rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
            have h1 : pre.length + 1 - pre.length = 1 := by omega
            have h2 : pre.length + 1 + 1 - pre.length = 2 := by omega
            simp [h1, h2]
          · set m := i - pre.length - 2 with hm_def
            have hi_suf : m < suf.length := by omega
            have hget : (pre ++ L :: q :: suf)[i] = suf[m] := by
              rw [List.getElem_append_right (by omega)]
              have hidx : i - pre.length = m + 2 := by omega
              simp only [hidx]
              rfl
            have hgt_q : q < suf[m] := hq_lt_suf _ (List.getElem_mem hi_suf)
            have hne_q : suf[m] ≠ q := by omega
            have hne_L : suf[m] ≠ L := by omega
            rw [hget]
            simp only [hne_q, ↓reduceIte, hne_L]
            have hi_old : i - 1 < (pre ++ L :: suf).length := by simp; omega
            have hget_old : (pre ++ L :: suf)[i - 1] = suf[m] := by
              rw [List.getElem_append_right (by omega)]
              have hidx : i - 1 - pre.length = m + 1 := by omega
              simp only [hidx]
              rfl
            rw [← hget_old, hnext (i - 1) hi_old]
            rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
            have h1 : i - 1 + 1 - pre.length = m + 2 := by omega
            have h2 : i + 1 - pre.length = m + 3 := by omega
            simp only [h1, h2]
            rfl

/-! ### Recursive Insertion (`main.tex:146-162`) -/

/-- Result of recursive insertion on a `LATNode r α d`. -/
structure InsertNodeResult (r d : ℕ) (α : Type u) where
  /-- Updated subtree containing the inserted key-value pair. -/
  node : LATNode r α d
  /-- Whether a new data array was allocated during insertion. -/
  allocatedNew : Bool
  /-- Number of level iterations (`I_s`) performed along the search path. -/
  searchSteps : ℕ

/-- Recursive insertion on a `LATNode r α d`, allocating any missing index or data arrays
along the remainder path for key `k` without moving existing entries (`main.tex:146-147`). -/
def LATNode.insertNode {r : ℕ} {α : Type u} :
    {d : ℕ} → LATNode r α d → ℕ → α → InsertNodeResult r d α
  | 0, .data slots, k, v =>
    if h : k % r < r then
      let wasEmpty := !((List.finRange r).any fun i ↦ (slots i).isSome)
      let slots' : Fin r → Option α := fun i ↦ if i = ⟨k % r, h⟩ then some v else slots i
      { node := .data slots', allocatedNew := wasEmpty, searchSteps := 1 }
    else
      { node := .data slots, allocatedNew := false, searchSteps := 1 }
  | d + 1, .index children, k, v =>
    if h : (k / r ^ (d + 1)) % r < r then
      let idx : Fin r := ⟨(k / r ^ (d + 1)) % r, h⟩
      (children idx).elim
        (let sub := LATNode.insertNode (LATNode.empty r α d) k v
         { node := .index (fun i ↦ if i = idx then .ptr sub.node else children i),
           allocatedNew := true,
           searchSteps := sub.searchSteps + 1 })
        (fun child ↦
          let sub := LATNode.insertNode child k v
          { node := .index (fun i ↦ if i = idx then .ptr sub.node else children i),
            allocatedNew := sub.allocatedNew,
            searchSteps := sub.searchSteps + 1 })
    else
      { node := .index children, allocatedNew := false, searchSteps := 1 }
termination_by d _ _ _ => d

/-- Unfolding `insertNode` on a data array (`d = 0`). -/
theorem LATNode.insertNode_data {r : ℕ} {α : Type u} (slots : Fin r → Option α) (k : ℕ) (v : α) :
    LATNode.insertNode (.data slots) k v =
      if h : k % r < r then
        let wasEmpty := !((List.finRange r).any fun i ↦ (slots i).isSome)
        let slots' : Fin r → Option α := fun i ↦ if i = ⟨k % r, h⟩ then some v else slots i
        { node := .data slots', allocatedNew := wasEmpty, searchSteps := 1 }
      else
        { node := .data slots, allocatedNew := false, searchSteps := 1 } := by
  rw [LATNode.insertNode]

/-- Unfolding `insertNode` on an index array (`d + 1`). -/
theorem LATNode.insertNode_index {r d : ℕ} {α : Type u}
    (children : Fin r → LATChild r α d) (k : ℕ) (v : α) :
    LATNode.insertNode (.index children) k v =
      if h : (k / r ^ (d + 1)) % r < r then
        let idx : Fin r := ⟨(k / r ^ (d + 1)) % r, h⟩
        (children idx).elim
          (let sub := LATNode.insertNode (LATNode.empty r α d) k v
           { node := .index (fun i ↦ if i = idx then .ptr sub.node else children i),
             allocatedNew := true,
             searchSteps := sub.searchSteps + 1 })
          (fun child ↦
            let sub := LATNode.insertNode child k v
            { node := .index (fun i ↦ if i = idx then .ptr sub.node else children i),
              allocatedNew := sub.allocatedNew,
              searchSteps := sub.searchSteps + 1 })
      else
        { node := .index children, allocatedNew := false, searchSteps := 1 } := by
  rw [LATNode.insertNode]

/-- Tree-level instrumented insertion (`main.tex:146-162`): descends to key `k` allocating
missing arrays (`I_s` steps), and whenever a new data array was allocated, runs Algorithm 2
(`findLeftDataArray`, `I_f` steps) and splices the new block into `(head, nextPtr)`. -/
def LinkedArrayTree.insertWithSteps {r d : ℕ} {α : Type u}
    (t : LinkedArrayTree r d α) (k : ℕ) (v : α) : LinkedArrayTree r d α × ℕ :=
  let res := t.root.insertNode k v
  if res.allocatedNew then
    let tMid : LinkedArrayTree r d α := { t with root := res.node }
    let fRes := tMid.findLeftDataArray k
    let links := spliceBlock t.head t.nextPtr fRes.1 (k / r)
    ({ root := res.node, head := links.1, nextPtr := links.2 }, res.searchSteps + fRes.2)
  else
    ({ t with root := res.node }, res.searchSteps)

/-- Updated `LinkedArrayTree` after inserting `(k, v)`. -/
def LinkedArrayTree.insert {r d : ℕ} {α : Type u}
    (t : LinkedArrayTree r d α) (k : ℕ) (v : α) : LinkedArrayTree r d α :=
  (t.insertWithSteps k v).1

/-- Total iteration count `I_i` of inserting `(k, v)` into `t`. -/
def LinkedArrayTree.insertSteps {r d : ℕ} {α : Type u}
    (t : LinkedArrayTree r d α) (k : ℕ) (v : α) : ℕ :=
  (t.insertWithSteps k v).2

/-- The root node after `t.insert k v` is `(t.root.insertNode k v).node`. -/
theorem LinkedArrayTree.insert_root {r d : ℕ} {α : Type u}
    (t : LinkedArrayTree r d α) (k : ℕ) (v : α) :
    (t.insert k v).root = (t.root.insertNode k v).node := by
  unfold LinkedArrayTree.insert LinkedArrayTree.insertWithSteps
  dsimp only
  split <;> rfl

/-- Equation lemma expressing `t.insertSteps k v` in terms of `insertNode` and
`findLeftDataArray`. -/
theorem LinkedArrayTree.insertSteps_eq {r d : ℕ} {α : Type u}
    (t : LinkedArrayTree r d α) (k : ℕ) (v : α) :
    t.insertSteps k v =
      let res := t.root.insertNode k v
      if res.allocatedNew then
        res.searchSteps + ({ t with root := res.node }.findLeftDataArray k).2
      else res.searchSteps := by
  unfold LinkedArrayTree.insertSteps LinkedArrayTree.insertWithSteps
  dsimp only
  split <;> rfl

/-! ### Correctness, Invariant Preservation, and Step Bounds for Insertion -/

/-- For `0 < r`, `insertNode` traverses all `d + 1` levels (`I_s = h`). -/
theorem LATNode.insertNode_searchSteps {r : ℕ} (hr : 0 < r) {α : Type u} :
    {d : ℕ} → (node : LATNode r α d) → (k : ℕ) → (v : α) →
      (node.insertNode k v).searchSteps = d + 1
  | 0, .data slots, k, v => by
    rw [LATNode.insertNode_data]
    have hlt : k % r < r := Nat.mod_lt k hr
    simp [hlt]
  | d + 1, .index children, k, v => by
    rw [LATNode.insertNode_index]
    have hlt : (k / r ^ (d + 1)) % r < r := Nat.mod_lt _ hr
    simp only [hlt, ↓reduceDIte]
    cases children ⟨(k / r ^ (d + 1)) % r, hlt⟩ with
    | null =>
      simp only [LATChild.elim_null]
      exact congrArg (· + 1) (LATNode.insertNode_searchSteps hr (LATNode.empty r α d) k v)
    | ptr child =>
      simp only [LATChild.elim_ptr]
      exact congrArg (· + 1) (LATNode.insertNode_searchSteps hr child k v)
termination_by d _ _ _ => d

/-- Mapping values commutes with `insertNode` and preserves `allocatedNew` and `searchSteps`. -/
theorem LATNode.insertNode_map {r : ℕ} {α : Type u} {β : Type v} (f : α → β) :
    {d : ℕ} → (node : LATNode r α d) → (k : ℕ) → (v : α) →
      let r1 := (node.map f).insertNode k (f v)
      let r2 := node.insertNode k v
      r1.node = r2.node.map f ∧ r1.allocatedNew = r2.allocatedNew ∧
        r1.searchSteps = r2.searchSteps
  | 0, .data slots, k, v => by
    rw [LATNode.map_data, LATNode.insertNode_data, LATNode.insertNode_data]
    by_cases hlt : k % r < r
    · simp only [hlt, ↓reduceDIte, LATNode.map_data]
      refine ⟨?_, ?_, trivial⟩
      · congr 1
        funext i
        split <;> simp
      · simp
    · simp [hlt]
  | d + 1, .index children, k, v => by
    rw [LATNode.map_index, LATNode.insertNode_index, LATNode.insertNode_index]
    by_cases hlt : (k / r ^ (d + 1)) % r < r
    · simp only [hlt, ↓reduceDIte]
      cases hc : children ⟨(k / r ^ (d + 1)) % r, hlt⟩ with
      | null =>
        simp only [LATChild.map_null, LATChild.elim_null, LATNode.map_index]
        have ih := LATNode.insertNode_map f (LATNode.empty r α d) k v
        rw [LATNode.map_empty f d] at ih
        refine ⟨?_, trivial, by dsimp only at ih; omega⟩
        congr 1
        funext i
        by_cases hi : i = ⟨(k / r ^ (d + 1)) % r, hlt⟩
        · subst hi; simp [ih.1]
        · simp [hi]
      | ptr child =>
        simp only [LATChild.map_ptr, LATChild.elim_ptr, LATNode.map_index]
        have ih := LATNode.insertNode_map f child k v
        refine ⟨?_, ih.2.1, by dsimp only at ih; omega⟩
        congr 1
        funext i
        by_cases hi : i = ⟨(k / r ^ (d + 1)) % r, hlt⟩
        · subst hi; simp [ih.1]
        · simp [hi]
    · simp [hlt]
termination_by d _ _ _ => d

/-- Mapping values preserves `insertSteps` identically. -/
theorem LinkedArrayTree.insertSteps_map {r d : ℕ} {α : Type u} {β : Type v}
    (f : α → β) (t : LinkedArrayTree r d α) (k : ℕ) (v : α) :
    (t.map f).insertSteps k (f v) = t.insertSteps k v := by
  unfold LinkedArrayTree.insertSteps LinkedArrayTree.insertWithSteps
  simp only [LinkedArrayTree.map_root, LinkedArrayTree.map_head, LinkedArrayTree.map_nextPtr]
  rcases LATNode.insertNode_map f t.root k v with ⟨hnode, halloc, hsteps⟩
  rw [halloc, hsteps]
  split
  · have hmid : LinkedArrayTree.mk ((t.root.map f).insertNode k (f v)).node t.head t.nextPtr =
        (LinkedArrayTree.mk (t.root.insertNode k v).node t.head t.nextPtr).map f := by
      apply LinkedArrayTree.ext
      · simp [hnode]
      · simp
      · simp
    have hf := LinkedArrayTree.findLeftDataArray_map f
      (LinkedArrayTree.mk (t.root.insertNode k v).node t.head t.nextPtr) k
    rw [hmid, hf]
  · rfl

/-- After `insertNode` (for `0 < r`), the resulting node always satisfies `hasData` and
`NonEmptySubtree`. -/
theorem LATNode.insertNode_nonEmpty {r : ℕ} (hr : 0 < r) {α : Type u} :
    {d : ℕ} → {node : LATNode r α d} → node.NonEmptySubtree → (k : ℕ) → (v : α) →
      (node.insertNode k v).node.hasData ∧ (node.insertNode k v).node.NonEmptySubtree
  | 0, .data slots, _, k, v => by
    rw [LATNode.insertNode_data]
    have hlt : k % r < r := Nat.mod_lt k hr
    simp only [hlt, ↓reduceDIte, LATNode.hasData_data_iff, LATNode.nonEmptySubtree_data, and_true]
    exact ⟨⟨k % r, hlt⟩, by simp⟩
  | d + 1, .index children, hne, k, v => by
    rw [LATNode.nonEmptySubtree_index_iff] at hne
    rw [LATNode.insertNode_index]
    have hlt : (k / r ^ (d + 1)) % r < r := Nat.mod_lt _ hr
    simp only [hlt, ↓reduceDIte]
    cases hc : children ⟨(k / r ^ (d + 1)) % r, hlt⟩ with
    | null =>
      simp only [LATChild.elim_null]
      have ih := LATNode.insertNode_nonEmpty hr (LATNode.nonEmptySubtree_empty r α d) k v
      refine ⟨?_, ?_⟩
      · rw [LATNode.hasData_index_iff]
        exact ⟨⟨(k / r ^ (d + 1)) % r, hlt⟩, _, by simp, ih.1⟩
      · rw [LATNode.nonEmptySubtree_index_iff]
        intro i child hci
        by_cases hi : i = ⟨(k / r ^ (d + 1)) % r, hlt⟩
        · subst hi; simp only [↓reduceIte] at hci; cases hci; exact ih
        · simp only [hi, ↓reduceIte] at hci; exact hne i child hci
    | ptr child =>
      simp only [LATChild.elim_ptr]
      have ih := LATNode.insertNode_nonEmpty hr (hne _ child hc).2 k v
      refine ⟨?_, ?_⟩
      · rw [LATNode.hasData_index_iff]
        exact ⟨⟨(k / r ^ (d + 1)) % r, hlt⟩, _, by simp, ih.1⟩
      · rw [LATNode.nonEmptySubtree_index_iff]
        intro i child' hci
        by_cases hi : i = ⟨(k / r ^ (d + 1)) % r, hlt⟩
        · subst hi; simp only [↓reduceIte] at hci; cases hci; exact ih
        · simp only [hi, ↓reduceIte] at hci; exact hne i child' hci
termination_by d _ _ _ _ => d

/-- Exact characterization of `allocatedBlocks` and `allocatedNew` for `insertNode`. -/
theorem LATNode.insertNode_blocks {r : ℕ} (hr : 0 < r) {α : Type u} :
    {d : ℕ} → {node : LATNode r α d} → node.NonEmptySubtree →
      {k : ℕ} → k < r ^ (d + 1) → (v : α) →
      let res := node.insertNode k v
      (∀ x, x ∈ res.node.allocatedBlocks ↔ x = k / r ∨ x ∈ node.allocatedBlocks) ∧
      (res.allocatedNew = true ↔ k / r ∉ node.allocatedBlocks)
  | 0, .data slots, _, k, hk, v => by
    rw [pow_one] at hk
    have hdiv : k / r = 0 := Nat.div_eq_of_lt hk
    have hlt : k % r < r := Nat.mod_lt k hr
    intro res
    have hres_eq : res = {
        node := .data (fun i ↦ if i = ⟨k % r, hlt⟩ then some v else slots i),
        allocatedNew := !((List.finRange r).any fun i ↦ (slots i).isSome),
        searchSteps := 1 } := by
      simp [res, LATNode.insertNode_data, hlt]
    have hany_new : ((List.finRange r).any fun i ↦
        (if i = ⟨k % r, hlt⟩ then some v else slots i).isSome) = true :=
      List.any_eq_true.mpr ⟨⟨k % r, hlt⟩, List.mem_finRange _, by simp⟩
    rw [hres_eq]
    simp only [LATNode.allocatedBlocks_data, hany_new, ↓reduceIte, List.mem_singleton, hdiv]
    constructor
    · intro x
      split <;> simp
    · cases hany : ((List.finRange r).any fun i ↦ (slots i).isSome) <;> simp
  | d + 1, .index children, hne, k, hk, v => by
    rw [LATNode.nonEmptySubtree_index_iff] at hne
    have hpow : 0 < r ^ (d + 1) := Nat.pow_pos hr
    set idxVal := k / r ^ (d + 1) with hidx_def
    have hidx_lt : idxVal < r := by
      rw [hidx_def, Nat.div_lt_iff_lt_mul hpow]
      simpa [pow_succ, Nat.mul_comm] using hk
    have hidx_mod : idxVal % r = idxVal := Nat.mod_eq_of_lt hidx_lt
    have hk_rem_lt : k % r ^ (d + 1) < r ^ (d + 1) := Nat.mod_lt k hpow
    -- Notice: `(k % r ^ (d + 1))` and `k` have the same remainders at depth `d`,
    -- and `k / r = idxVal * r ^ d + (k % r ^ (d + 1)) / r`!
    have hdiv_decomp : k / r = idxVal * r ^ d + (k % r ^ (d + 1)) / r := by
      have hdm := Nat.div_add_mod k (r ^ (d + 1))
      have hpow_eq : r ^ (d + 1) = r * r ^ d := by rw [pow_succ, Nat.mul_comm]
      calc k / r = (r ^ (d + 1) * idxVal + k % r ^ (d + 1)) / r := by rw [hidx_def, hdm]
        _ = (r * (idxVal * r ^ d) + k % r ^ (d + 1)) / r := by rw [hpow_eq]; ring_nf
        _ = idxVal * r ^ d + (k % r ^ (d + 1)) / r := Nat.mul_add_div hr _ _
    have hrem_div_lt : (k % r ^ (d + 1)) / r < r ^ d := by
      rw [Nat.div_lt_iff_lt_mul hr]
      simpa [pow_succ] using hk_rem_lt
    -- `insertNode` on a depth-`d` subtree depends only on `k % r ^ (d + 1)`!
    have hmod_inv : ∀ (c : LATNode r α d), c.insertNode k v = c.insertNode (k % r ^ (d + 1)) v := by
      intro c
      have aux : ∀ (m : ℕ) (n : LATNode r α m) (a b : ℕ),
          (∀ j ≤ m, (a / r ^ j) % r = (b / r ^ j) % r) → n.insertNode a v = n.insertNode b v := by
        intro m
        induction m with
        | zero =>
          intro n a b hab
          cases n with
          | data sl =>
            have h0 := hab 0 (Nat.le_refl 0)
            simp only [pow_zero, Nat.div_one] at h0
            rw [LATNode.insertNode_data, LATNode.insertNode_data]
            simp [h0]
        | succ m ih =>
          intro n a b hab
          cases n with
          | index ch =>
            have htop := hab (m + 1) (Nat.le_refl _)
            rw [LATNode.insertNode_index, LATNode.insertNode_index]
            simp only [htop]
            by_cases hlt' : (b / r ^ (m + 1)) % r < r
            · simp only [hlt', ↓reduceDIte]
              cases ch ⟨(b / r ^ (m + 1)) % r, hlt'⟩ with
              | null =>
                simp only [LATChild.elim_null]
                have hsub := ih (LATNode.empty r α m) a b (fun j hj ↦ hab j (Nat.le_succ_of_le hj))
                simp [hsub]
              | ptr ch' =>
                simp only [LATChild.elim_ptr]
                have hsub := ih ch' a b (fun j hj ↦ hab j (Nat.le_succ_of_le hj))
                simp [hsub]
            · simp [hlt']
      apply aux d c k (k % r ^ (d + 1))
      intro j hj
      have hpow_split : r ^ (d + 1) = r ^ j * r ^ (d + 1 - j) := by
        rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      have hdm := Nat.div_add_mod k (r ^ (d + 1))
      have hposj : 0 < r ^ j := Nat.pow_pos hr
      have h1 : k / r ^ j = r ^ (d + 1 - j) * (k / r ^ (d + 1)) + (k % r ^ (d + 1)) / r ^ j := by
        calc k / r ^ j = (r ^ (d + 1) * (k / r ^ (d + 1)) + k % r ^ (d + 1)) / r ^ j := by
              rw [hdm]
          _ = (r ^ j * (r ^ (d + 1 - j) * (k / r ^ (d + 1))) + k % r ^ (d + 1)) / r ^ j := by
              rw [hpow_split, Nat.mul_assoc]
          _ = r ^ (d + 1 - j) * (k / r ^ (d + 1)) + (k % r ^ (d + 1)) / r ^ j :=
              Nat.mul_add_div hposj _ _
      have hdvd : r ∣ r ^ (d + 1 - j) := dvd_pow_self r (by omega)
      rcases hdvd with ⟨t, ht⟩
      rw [h1, ht, Nat.mul_assoc, Nat.mul_add_mod]
    intro res
    have hidx_eq : (k / r ^ (d + 1)) % r = idxVal := by rw [← hidx_def, hidx_mod]
    cases hc : children ⟨idxVal, hidx_lt⟩ with
    | null =>
      have hres_eq : res =
          let sub := (LATNode.empty r α d).insertNode (k % r ^ (d + 1)) v
          { node := .index (fun i ↦ if i = ⟨idxVal, hidx_lt⟩ then .ptr sub.node else children i),
            allocatedNew := true,
            searchSteps := sub.searchSteps + 1 } := by
        simp only [res, LATNode.insertNode_index, hidx_eq, hidx_lt, ↓reduceDIte, hc,
          LATChild.elim_null, hmod_inv]
      rcases LATNode.insertNode_blocks hr (LATNode.nonEmptySubtree_empty r α d) hk_rem_lt v with
        ⟨hsub_mem, _⟩
      have hsub_blocks : ∀ b,
          b ∈ ((LATNode.empty r α d).insertNode (k % r ^ (d + 1)) v).node.allocatedBlocks ↔
          b = (k % r ^ (d + 1)) / r := by
        intro b
        rw [hsub_mem b, LATNode.allocatedBlocks_empty]
        simp
      rw [hres_eq]
      constructor
      · intro x
        rw [LATNode.mem_allocatedBlocks_index_iff, LATNode.mem_allocatedBlocks_index_iff]
        constructor
        · rintro ⟨i, child, rel, hci, hrel, rfl⟩
          by_cases hi : i = ⟨idxVal, hidx_lt⟩
          · subst hi
            simp only [↓reduceIte] at hci
            cases hci
            rw [(hsub_blocks rel).mp hrel]
            left
            exact hdiv_decomp.symm
          · simp only [hi, ↓reduceIte] at hci
            right
            exact ⟨i, child, rel, hci, hrel, rfl⟩
        · rintro (rfl | ⟨i, child, rel, hci, hrel, rfl⟩)
          · refine ⟨⟨idxVal, hidx_lt⟩, _, (k % r ^ (d + 1)) / r, by simp,
              (hsub_blocks _).mpr rfl, hdiv_decomp⟩
          · have hne_i : i ≠ ⟨idxVal, hidx_lt⟩ := by
              intro heq; subst heq; rw [hc] at hci; cases hci
            exact ⟨i, child, rel, by simp [hne_i, hci], hrel, rfl⟩
      · simp only [true_iff]
        intro hmem
        rw [LATNode.mem_allocatedBlocks_index_iff] at hmem
        rcases hmem with ⟨i, child, rel, hci, hrel, heq⟩
        have hrellt : rel < r ^ d := child.mem_allocatedBlocks_lt hrel
        have hi_eq : i.val = idxVal := by
          have h1 : (i.val * r ^ d + rel) / r ^ d = i.val := by
            rw [Nat.mul_comm, Nat.mul_add_div (Nat.pow_pos hr), Nat.div_eq_of_lt hrellt, add_zero]
          have h2 : (idxVal * r ^ d + (k % r ^ (d + 1)) / r) / r ^ d = idxVal := by
            rw [Nat.mul_comm, Nat.mul_add_div (Nat.pow_pos hr), Nat.div_eq_of_lt hrem_div_lt,
              add_zero]
          rw [← h1, ← heq, hdiv_decomp, h2]
        have hfin : i = ⟨idxVal, hidx_lt⟩ := Fin.ext hi_eq
        subst hfin
        rw [hc] at hci
        cases hci
    | ptr child0 =>
      have hres_eq : res =
          let sub := child0.insertNode (k % r ^ (d + 1)) v
          { node := .index (fun i ↦ if i = ⟨idxVal, hidx_lt⟩ then .ptr sub.node else children i),
            allocatedNew := sub.allocatedNew,
            searchSteps := sub.searchSteps + 1 } := by
        simp only [res, LATNode.insertNode_index, hidx_eq, hidx_lt, ↓reduceDIte, hc,
          LATChild.elim_ptr, hmod_inv]
      rcases LATNode.insertNode_blocks hr (hne _ child0 hc).2 hk_rem_lt v with
        ⟨hsub_mem, hsub_alloc⟩
      rw [hres_eq]
      constructor
      · intro x
        rw [LATNode.mem_allocatedBlocks_index_iff, LATNode.mem_allocatedBlocks_index_iff]
        constructor
        · rintro ⟨i, child, rel, hci, hrel, rfl⟩
          by_cases hi : i = ⟨idxVal, hidx_lt⟩
          · subst hi
            simp only [↓reduceIte] at hci
            cases hci
            rcases (hsub_mem rel).mp hrel with rfl | hrel_old
            · left; exact hdiv_decomp.symm
            · right; exact ⟨⟨idxVal, hidx_lt⟩, child0, rel, hc, hrel_old, rfl⟩
          · simp only [hi, ↓reduceIte] at hci
            right; exact ⟨i, child, rel, hci, hrel, rfl⟩
        · rintro (rfl | ⟨i, child, rel, hci, hrel, rfl⟩)
          · exact ⟨⟨idxVal, hidx_lt⟩, _, (k % r ^ (d + 1)) / r, by simp,
              (hsub_mem _).mpr (Or.inl rfl), hdiv_decomp⟩
          · by_cases hi : i = ⟨idxVal, hidx_lt⟩
            · subst hi
              rw [hc] at hci
              cases hci
              exact ⟨⟨idxVal, hidx_lt⟩, _, rel, by simp, (hsub_mem rel).mpr (Or.inr hrel), rfl⟩
            · exact ⟨i, child, rel, by simp [hi, hci], hrel, rfl⟩
      · rw [hsub_alloc]
        constructor
        · intro hnot hmem
          rw [LATNode.mem_allocatedBlocks_index_iff] at hmem
          rcases hmem with ⟨i, child, rel, hci, hrel, heq⟩
          have hrellt : rel < r ^ d := child.mem_allocatedBlocks_lt hrel
          have hi_eq : i.val = idxVal := by
            have h1 : (i.val * r ^ d + rel) / r ^ d = i.val := by
              rw [Nat.mul_comm, Nat.mul_add_div (Nat.pow_pos hr), Nat.div_eq_of_lt hrellt, add_zero]
            have h2 : (idxVal * r ^ d + (k % r ^ (d + 1)) / r) / r ^ d = idxVal := by
              rw [Nat.mul_comm, Nat.mul_add_div (Nat.pow_pos hr), Nat.div_eq_of_lt hrem_div_lt,
                add_zero]
            rw [← h1, ← heq, hdiv_decomp, h2]
          have hfin : i = ⟨idxVal, hidx_lt⟩ := Fin.ext hi_eq
          subst hfin
          rw [hc] at hci
          cases hci
          have hrel_eq : rel = (k % r ^ (d + 1)) / r := by
            simp only at heq
            omega
          exact hnot (hrel_eq ▸ hrel)
        · intro hnot hmem_sub
          apply hnot
          rw [LATNode.mem_allocatedBlocks_index_iff]
          exact ⟨⟨idxVal, hidx_lt⟩, child0, (k % r ^ (d + 1)) / r, hc, hmem_sub, hdiv_decomp⟩
termination_by d _ _ _ _ _ => d

/-- Functional correctness of `insertNode` on lookup: searching the inserted key returns
`some v`, and searching any other key `< r ^ (d + 1)` returns its previous value. -/
theorem LATNode.search_insertNode {r : ℕ} (hr : 0 < r) {α : Type u} :
    {d : ℕ} → (node : LATNode r α d) → {k k' : ℕ} →
      k < r ^ (d + 1) → k' < r ^ (d + 1) → (v : α) →
      ((node.insertNode k v).node.searchWithSteps k').1 =
        if k' = k then some v else (node.searchWithSteps k').1
  | 0, .data slots, k, k', hk, hk', v => by
    rw [pow_one] at hk hk'
    have hmodk : k % r = k := Nat.mod_eq_of_lt hk
    have hmodk' : k' % r = k' := Nat.mod_eq_of_lt hk'
    rw [LATNode.insertNode_data]
    simp only [hmodk, hk, ↓reduceDIte, LATNode.searchWithSteps_data, hmodk', hk']
    by_cases heq : k' = k
    · subst heq; simp
    · have hne : (⟨k', hk'⟩ : Fin r) ≠ ⟨k, hk⟩ := fun h ↦ heq (congrArg Fin.val h)
      simp [heq, hne]
  | d + 1, .index children, k, k', hk, hk', v => by
    have hpow : 0 < r ^ (d + 1) := Nat.pow_pos hr
    have hlt_k : k / r ^ (d + 1) < r := by
      rw [Nat.div_lt_iff_lt_mul hpow]; simpa [pow_succ, Nat.mul_comm] using hk
    have hlt_k' : k' / r ^ (d + 1) < r := by
      rw [Nat.div_lt_iff_lt_mul hpow]; simpa [pow_succ, Nat.mul_comm] using hk'
    have hmod_k : (k / r ^ (d + 1)) % r = k / r ^ (d + 1) := Nat.mod_eq_of_lt hlt_k
    have hmod_k' : (k' / r ^ (d + 1)) % r = k' / r ^ (d + 1) := Nat.mod_eq_of_lt hlt_k'
    -- Reduce `searchWithSteps` and `insertNode` to `% r ^ (d + 1)`
    have hsearch_mod : ∀ (c : LATNode r α d) (a : ℕ),
        (c.searchWithSteps a).1 = (c.searchWithSteps (a % r ^ (d + 1))).1 := by
      intro c a
      have aux : ∀ (m : ℕ) (n : LATNode r α m) (x y : ℕ),
          (∀ j ≤ m, (x / r ^ j) % r = (y / r ^ j) % r) →
            (n.searchWithSteps x).1 = (n.searchWithSteps y).1 := by
        intro m
        induction m with
        | zero =>
          intro n x y hxy
          cases n with
          | data sl =>
            have h0 := hxy 0 (Nat.le_refl 0)
            simp only [pow_zero, Nat.div_one] at h0
            simp [LATNode.searchWithSteps_data, h0]
        | succ m ih =>
          intro n x y hxy
          cases n with
          | index ch =>
            have htop := hxy (m + 1) (Nat.le_refl _)
            simp only [LATNode.searchWithSteps_index, htop]
            split
            · cases ch _ with
              | null => simp only [LATChild.elim_null]
              | ptr ch' =>
                simp only [LATChild.elim_ptr]
                exact ih ch' x y (fun j hj ↦ hxy j (Nat.le_succ_of_le hj))
            · rfl
      apply aux d c a (a % r ^ (d + 1))
      intro j hj
      have hpow_split : r ^ (d + 1) = r ^ j * r ^ (d + 1 - j) := by
        rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      have hdm := Nat.div_add_mod a (r ^ (d + 1))
      have hposj : 0 < r ^ j := Nat.pow_pos hr
      have h1 : a / r ^ j = r ^ (d + 1 - j) * (a / r ^ (d + 1)) + (a % r ^ (d + 1)) / r ^ j := by
        calc a / r ^ j = (r ^ (d + 1) * (a / r ^ (d + 1)) + a % r ^ (d + 1)) / r ^ j := by rw [hdm]
          _ = (r ^ j * (r ^ (d + 1 - j) * (a / r ^ (d + 1))) + a % r ^ (d + 1)) / r ^ j := by
              rw [hpow_split, Nat.mul_assoc]
          _ = r ^ (d + 1 - j) * (a / r ^ (d + 1)) + (a % r ^ (d + 1)) / r ^ j :=
              Nat.mul_add_div hposj _ _
      rcases dvd_pow_self r (show d + 1 - j ≠ 0 by omega) with ⟨t, ht⟩
      rw [h1, ht, Nat.mul_assoc, Nat.mul_add_mod]
    have hinsert_mod : ∀ (c : LATNode r α d),
        c.insertNode k v = c.insertNode (k % r ^ (d + 1)) v := by
      intro c
      have aux : ∀ (m : ℕ) (n : LATNode r α m) (x y : ℕ),
          (∀ j ≤ m, (x / r ^ j) % r = (y / r ^ j) % r) →
            n.insertNode x v = n.insertNode y v := by
        intro m
        induction m with
        | zero =>
          intro n x y hxy
          cases n with
          | data sl =>
            have h0 := hxy 0 (Nat.le_refl 0)
            simp only [pow_zero, Nat.div_one] at h0
            rw [LATNode.insertNode_data, LATNode.insertNode_data]; simp [h0]
        | succ m ih =>
          intro n x y hxy
          cases n with
          | index ch =>
            have htop := hxy (m + 1) (Nat.le_refl _)
            rw [LATNode.insertNode_index, LATNode.insertNode_index]
            simp only [htop]
            split
            · cases ch _ with
              | null =>
                simp only [LATChild.elim_null]
                have hsub := ih (LATNode.empty r α m) x y (fun j hj ↦ hxy j (Nat.le_succ_of_le hj))
                simp [hsub]
              | ptr ch' =>
                simp only [LATChild.elim_ptr]
                have hsub := ih ch' x y (fun j hj ↦ hxy j (Nat.le_succ_of_le hj))
                simp [hsub]
            · rfl
      apply aux d c k (k % r ^ (d + 1))
      intro j hj
      have hpow_split : r ^ (d + 1) = r ^ j * r ^ (d + 1 - j) := by
        rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      have hdm := Nat.div_add_mod k (r ^ (d + 1))
      have hposj : 0 < r ^ j := Nat.pow_pos hr
      have h1 : k / r ^ j = r ^ (d + 1 - j) * (k / r ^ (d + 1)) + (k % r ^ (d + 1)) / r ^ j := by
        calc k / r ^ j = (r ^ (d + 1) * (k / r ^ (d + 1)) + k % r ^ (d + 1)) / r ^ j := by rw [hdm]
          _ = (r ^ j * (r ^ (d + 1 - j) * (k / r ^ (d + 1))) + k % r ^ (d + 1)) / r ^ j := by
              rw [hpow_split, Nat.mul_assoc]
          _ = r ^ (d + 1 - j) * (k / r ^ (d + 1)) + (k % r ^ (d + 1)) / r ^ j :=
              Nat.mul_add_div hposj _ _
      rcases dvd_pow_self r (show d + 1 - j ≠ 0 by omega) with ⟨t, ht⟩
      rw [h1, ht, Nat.mul_assoc, Nat.mul_add_mod]
    rw [LATNode.insertNode_index]
    simp only [hmod_k, hlt_k, ↓reduceDIte]
    cases hc : children ⟨k / r ^ (d + 1), hlt_k⟩ with
    | null =>
      simp only [LATChild.elim_null, LATNode.searchWithSteps_index, hmod_k', hlt_k', ↓reduceDIte]
      by_cases hdiv_eq : k' / r ^ (d + 1) = k / r ^ (d + 1)
      · have hfin : (⟨k' / r ^ (d + 1), hlt_k'⟩ : Fin r) = ⟨k / r ^ (d + 1), hlt_k⟩ :=
          Fin.ext hdiv_eq
        simp only [hfin, ↓reduceIte, hc, LATChild.elim_ptr, LATChild.elim_null]
        rw [hinsert_mod, hsearch_mod,
          LATNode.search_insertNode hr (LATNode.empty r α d) (Nat.mod_lt k hpow)
            (Nat.mod_lt k' hpow) v]
        have hrem_iff : k' % r ^ (d + 1) = k % r ^ (d + 1) ↔ k' = k := by
          constructor
          · intro hrem
            have h1 := Nat.div_add_mod k (r ^ (d + 1))
            have h2 := Nat.div_add_mod k' (r ^ (d + 1))
            rw [hdiv_eq] at h2
            omega
          · intro heq; subst heq; rfl
        have hempty_search : ((LATNode.empty r α d).searchWithSteps (k' % r ^ (d + 1))).1 = none :=
          LATNode.search_eq_none_of_not_hasData
            (by
              intro hd
              have := (LATNode.allocatedBlocks_ne_nil_iff
                (LATNode.nonEmptySubtree_empty r α d)).mpr hd
              simp [LATNode.allocatedBlocks_empty] at this) _
        by_cases heq : k' = k
        · simp [heq]
        · have hne : k' % r ^ (d + 1) ≠ k % r ^ (d + 1) := fun h ↦ heq (hrem_iff.mp h)
          simp [heq, hne, hempty_search]
      · have hne_k : k' ≠ k := fun h ↦ hdiv_eq (by rw [h])
        have hfin_ne : (⟨k' / r ^ (d + 1), hlt_k'⟩ : Fin r) ≠ ⟨k / r ^ (d + 1), hlt_k⟩ :=
          fun h ↦ hdiv_eq (congrArg Fin.val h)
        simp [hne_k, hfin_ne]
    | ptr child0 =>
      simp only [LATChild.elim_ptr, LATNode.searchWithSteps_index, hmod_k', hlt_k', ↓reduceDIte]
      by_cases hdiv_eq : k' / r ^ (d + 1) = k / r ^ (d + 1)
      · have hfin : (⟨k' / r ^ (d + 1), hlt_k'⟩ : Fin r) = ⟨k / r ^ (d + 1), hlt_k⟩ :=
          Fin.ext hdiv_eq
        simp only [hfin, ↓reduceIte, hc, LATChild.elim_ptr]
        rw [hinsert_mod, hsearch_mod,
          LATNode.search_insertNode hr child0 (Nat.mod_lt k hpow) (Nat.mod_lt k' hpow) v,
          ← hsearch_mod]
        have hrem_iff : k' % r ^ (d + 1) = k % r ^ (d + 1) ↔ k' = k := by
          constructor
          · intro hrem
            have h1 := Nat.div_add_mod k (r ^ (d + 1))
            have h2 := Nat.div_add_mod k' (r ^ (d + 1))
            rw [hdiv_eq] at h2
            omega
          · intro heq; subst heq; rfl
        by_cases heq : k' = k
        · simp [heq]
        · have hne : k' % r ^ (d + 1) ≠ k % r ^ (d + 1) := fun h ↦ heq (hrem_iff.mp h)
          simp [heq, hne]
      · have hne_k : k' ≠ k := fun h ↦ hdiv_eq (by rw [h])
        have hfin_ne : (⟨k' / r ^ (d + 1), hlt_k'⟩ : Fin r) ≠ ⟨k / r ^ (d + 1), hlt_k⟩ :=
          fun h ↦ hdiv_eq (congrArg Fin.val h)
        simp [hne_k, hfin_ne]
termination_by d _ _ _ _ _ _ => d

/-- Inserting `(k, v)` into a `LinkedArrayTree` makes `search k` return `some v`. -/
theorem LinkedArrayTree.search_insert_self {r d : ℕ} (hr : 0 < r) {α : Type u}
    (t : LinkedArrayTree r d α) {k : ℕ} (hk : k < maxSize r t.height) (v : α) :
    (t.insert k v).search k = some v := by
  rw [LinkedArrayTree.height_eq, maxSize_eq_pow] at hk
  have hroot : (t.insert k v).root = (t.root.insertNode k v).node := by
    unfold LinkedArrayTree.insert LinkedArrayTree.insertWithSteps
    dsimp only
    split <;> rfl
  rw [LinkedArrayTree.search_eq, hroot, LATNode.search_insertNode hr t.root hk hk v]
  simp

/-- Inserting `(k, v)` leaves lookup unchanged at every other key `k' ≠ k` (`< maxSize`). -/
theorem LinkedArrayTree.search_insert_ne {r d : ℕ} (hr : 0 < r) {α : Type u}
    (t : LinkedArrayTree r d α) {k k' : ℕ}
    (hk : k < maxSize r t.height) (hk' : k' < maxSize r t.height) (hne : k' ≠ k) (v : α) :
    (t.insert k v).search k' = t.search k' := by
  rw [LinkedArrayTree.height_eq, maxSize_eq_pow] at hk hk'
  have hroot : (t.insert k v).root = (t.root.insertNode k v).node := by
    unfold LinkedArrayTree.insert LinkedArrayTree.insertWithSteps
    dsimp only
    split <;> rfl
  rw [LinkedArrayTree.search_eq, LinkedArrayTree.search_eq, hroot,
    LATNode.search_insertNode hr t.root hk hk' v]
  simp [hne]

/-- Insertion preserves well-formedness (`NonEmptySubtree` and `LinksMatch`) for `2 ≤ r`
and `k < maxSize r t.height`. -/
theorem LinkedArrayTree.wellFormed_insert {r d : ℕ} (hr : 2 ≤ r) {α : Type u}
    {t : LinkedArrayTree r d α} (ht : t.WellFormed) {k : ℕ}
    (hk : k < maxSize r t.height) (v : α) :
    (t.insert k v).WellFormed := by
  have hr0 : 0 < r := by omega
  have hwf := (LinkedArrayTree.wellFormed_iff t).mp ht
  have hk_pow : k < r ^ (d + 1) := by simpa [LinkedArrayTree.height_eq, maxSize_eq_pow] using hk
  rcases LATNode.insertNode_nonEmpty hr0 hwf.1 k v with ⟨_, hne'⟩
  rcases LATNode.insertNode_blocks hr0 hwf.1 hk_pow v with ⟨hmem', halloc_iff⟩
  unfold LinkedArrayTree.insert LinkedArrayTree.insertWithSteps
  dsimp only
  cases halloc : (t.root.insertNode k v).allocatedNew with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [LinkedArrayTree.wellFormed_iff]
    refine ⟨hne', ?_⟩
    have hq_in : k / r ∈ t.root.allocatedBlocks := by
      by_contra hnot
      have := halloc_iff.mpr hnot
      rw [halloc] at this
      cases this
    have hblocks_eq : (t.root.insertNode k v).node.allocatedBlocks = t.root.allocatedBlocks := by
      apply pairwise_lt_eq_of_mem_iff (LATNode.allocatedBlocks_pairwise _)
        (LATNode.allocatedBlocks_pairwise _)
      intro x
      rw [hmem' x]
      exact ⟨fun h ↦ h.elim (fun heq ↦ heq ▸ hq_in) id, Or.inr⟩
    rw [hblocks_eq]
    exact hwf.2
  | true =>
    simp only [↓reduceIte]
    rw [LinkedArrayTree.wellFormed_iff]
    refine ⟨hne', ?_⟩
    have hq_notin : k / r ∉ t.root.allocatedBlocks := halloc_iff.mp halloc
    set tMid : LinkedArrayTree r d α := { t with root := (t.root.insertNode k v).node }
    have hleft_mid :
        (∀ L, (tMid.findLeftDataArray k).1 = some L →
          L ∈ t.root.allocatedBlocks ∧ L < k / r ∧
            ∀ x ∈ t.root.allocatedBlocks, x < k / r → x ≤ L) ∧
        ((tMid.findLeftDataArray k).1 = none →
          ∀ x ∈ t.root.allocatedBlocks, k / r < x) := by
      cases d with
      | zero =>
        rw [LinkedArrayTree.findLeftDataArray_zero]
        refine ⟨(fun _ h ↦ by cases h), fun _ x hx ↦ ?_⟩
        have hlt := t.root.mem_allocatedBlocks_lt hx
        simp only [pow_zero, Nat.lt_one_iff] at hlt
        have hk0 : k / r = 0 := Nat.div_eq_of_lt (by simpa using hk_pow)
        subst hlt
        rw [hk0] at hq_notin
        exact absurd hx hq_notin
      | succ d' =>
        rw [LinkedArrayTree.findLeftDataArray_succ]
        by_cases hklt : k < r
        · simp only [hklt, ↓reduceIte]
          have hk0 : k / r = 0 := Nat.div_eq_of_lt hklt
          refine ⟨(fun _ h ↦ by cases h), fun _ x hx ↦ ?_⟩
          have hne0 : x ≠ 0 := fun h ↦ hq_notin (hk0 ▸ h ▸ hx)
          omega
        · simp only [hklt, ↓reduceIte]
          have hkge : r ≤ k := by omega
          have hq_pos : 1 ≤ k / r := Nat.div_pos hkge hr0
          have hq_lt : k / r < r ^ (d' + 1) := by
            rw [Nat.div_lt_iff_lt_mul hr0]
            simpa [pow_succ] using hk_pow
          have htarget_eq : leftSearchKey r k / r = k / r - 1 := leftSearchKey_div hr0 hkge
          have htarget_lt : leftSearchKey r k / r < r ^ (d' + 1) := by omega
          have hcorr := (LATNode.findLeftNode_true_master hr hne' htarget_lt).1
          refine ⟨fun L hres ↦ ?_, fun hres x hx ↦ ?_⟩
          · rw [hres, isMaxBlockLe_some_iff] at hcorr
            rcases hcorr with ⟨hL_mem', hL_le, hL_max⟩
            have hL_lt : L < k / r := by omega
            have hL_mem : L ∈ t.root.allocatedBlocks := by
              rcases (hmem' L).mp hL_mem' with rfl | hL_old
              · omega
              · exact hL_old
            exact ⟨hL_mem, hL_lt, fun x hx hxlt ↦ hL_max x ((hmem' x).mpr (Or.inr hx)) (by omega)⟩
          · rw [hres, isMaxBlockLe_none_iff] at hcorr
            have hgt := hcorr x ((hmem' x).mpr (Or.inr hx))
            have hne_q : x ≠ k / r := fun h ↦ hq_notin (h ▸ hx)
            omega
    exact linksMatch_spliceBlock (LATNode.allocatedBlocks_pairwise _)
      (LATNode.allocatedBlocks_pairwise _) hq_notin hmem' hwf.2 hleft_mid.1 hleft_mid.2

/-- Lower bound `2 * height ≤ I_i` (`main.tex:254`): when inserting `(k, v)` allocates a new
data array and a left data array exists (i.e. some existing allocated block `< k / r`),
insertion takes at least `2 * t.height` steps. -/
theorem LinkedArrayTree.insertSteps_ge_two_mul_height {r d : ℕ} (hr : 2 ≤ r) {α : Type u}
    {t : LinkedArrayTree r d α} (ht : t.WellFormed) {k : ℕ}
    (hk : k < maxSize r t.height) (v : α)
    (hnew : k / r ∉ t.root.allocatedBlocks)
    (hleft_ex : ∃ b ∈ t.root.allocatedBlocks, b < k / r) :
    2 * t.height ≤ t.insertSteps k v := by
  have hr0 : 0 < r := by omega
  have hwf := (LinkedArrayTree.wellFormed_iff t).mp ht
  have hk_pow : k < r ^ (d + 1) := by simpa [LinkedArrayTree.height_eq, maxSize_eq_pow] using hk
  rcases LATNode.insertNode_nonEmpty hr0 hwf.1 k v with ⟨_, hne'⟩
  rcases LATNode.insertNode_blocks hr0 hwf.1 hk_pow v with ⟨hmem', halloc_iff⟩
  have halloc : (t.root.insertNode k v).allocatedNew = true := halloc_iff.mpr hnew
  have hs : (t.root.insertNode k v).searchSteps = d + 1 :=
    LATNode.insertNode_searchSteps hr0 t.root k v
  unfold LinkedArrayTree.insertSteps LinkedArrayTree.insertWithSteps
  dsimp only
  simp only [halloc, ↓reduceIte, hs, LinkedArrayTree.height_eq]
  cases d with
  | zero =>
    exfalso
    rcases hleft_ex with ⟨b, _, hb_lt⟩
    have hk0 : k / r = 0 := Nat.div_eq_of_lt (by simpa using hk_pow)
    omega
  | succ d' =>
    rcases hleft_ex with ⟨b0, hb0_mem, hb0_lt⟩
    have hkge : r ≤ k := by
      by_contra hlt
      have hk0 : k / r = 0 := Nat.div_eq_of_lt (by omega)
      omega
    rw [LinkedArrayTree.findLeftDataArray_succ]
    simp only [show ¬k < r by omega, ↓reduceIte]
    have hq_pos : 1 ≤ k / r := Nat.div_pos hkge hr0
    have hq_lt : k / r < r ^ (d' + 1) := by
      rw [Nat.div_lt_iff_lt_mul hr0]; simpa [pow_succ] using hk_pow
    have htarget_eq : leftSearchKey r k / r = k / r - 1 := leftSearchKey_div hr0 hkge
    have htarget_lt : leftSearchKey r k / r < r ^ (d' + 1) := by omega
    rcases LATNode.findLeftNode_true_master hr hne' htarget_lt with ⟨hcorr, hlo, _⟩
    cases hres : (LATNode.findLeftNode (t.root.insertNode k v).node
        (leftSearchKey r k / r) true).1 with
    | none =>
      exfalso
      rw [hres, isMaxBlockLe_none_iff] at hcorr
      have hgt := hcorr b0 ((hmem' b0).mpr (Or.inr hb0_mem))
      omega
    | some b =>
      have hge := hlo b hres
      omega

/-- Exact upper bound `I_i ≤ height + (2 * height - 3) * radix` (`main.tex:254`): holds for
all `2 ≤ r`, all `2 ≤ t.height` (`d = d' + 1`), any well-formed LAT `t`, and any
`k < maxSize r t.height`. -/
theorem LinkedArrayTree.insertSteps_le_worst {r d' : ℕ} (hr : 2 ≤ r) {α : Type u}
    {t : LinkedArrayTree r (d' + 1) α} (ht : t.WellFormed) {k : ℕ}
    (hk : k < maxSize r t.height) (v : α) :
    t.insertSteps k v ≤ t.height + (2 * t.height - 3) * r := by
  have hr0 : 0 < r := by omega
  have hwf := (LinkedArrayTree.wellFormed_iff t).mp ht
  have hk_pow : k < r ^ (d' + 2) := by simpa [LinkedArrayTree.height_eq, maxSize_eq_pow] using hk
  rcases LATNode.insertNode_nonEmpty hr0 hwf.1 k v with ⟨_, hne'⟩
  have hs : (t.root.insertNode k v).searchSteps = d' + 2 :=
    LATNode.insertNode_searchSteps hr0 t.root k v
  unfold LinkedArrayTree.insertSteps LinkedArrayTree.insertWithSteps
  dsimp only
  rw [LinkedArrayTree.height_eq]
  split
  · rw [hs, LinkedArrayTree.findLeftDataArray_succ]
    by_cases hklt : k < r
    · simp [hklt]
    · simp only [hklt, ↓reduceIte]
      have hkge : r ≤ k := by omega
      have hq_pos : 1 ≤ k / r := Nat.div_pos hkge hr0
      have hq_lt : k / r < r ^ (d' + 1) := by
        rw [Nat.div_lt_iff_lt_mul hr0]; simpa [pow_succ] using hk_pow
      have htarget_eq : leftSearchKey r k / r = k / r - 1 := leftSearchKey_div hr0 hkge
      have htarget_strict : leftSearchKey r k / r + 1 < r ^ (d' + 1) := by omega
      have htarget_lt : leftSearchKey r k / r < r ^ (d' + 1) := by omega
      have hhi := (LATNode.findLeftNode_true_master hr hne' htarget_lt).2.2 htarget_strict
      have hcoef : 2 * (d' + 1 + 1) - 3 = 2 * d' + 1 := by omega
      rw [hcoef]
      cases hres : (LATNode.findLeftNode (t.root.insertNode k v).node
          (leftSearchKey r k / r) true).1 with
      | some b =>
        have hb := (hhi.1 b hres).1
        omega
      | none =>
        have hnone := hhi.2 hres
        have hle : (d' + 1) * r ≤ (2 * d' + 1) * r := Nat.mul_le_mul_right r (by omega)
        omega
  · rw [hs]
    omega

/-- Uniform linear-in-height upper bound `I_i ≤ (2 * r + 1) * h` valid for all `2 ≤ r` and all
heights `h = d + 1 ≥ 1`. -/
theorem LinkedArrayTree.insertSteps_le_linear {r d : ℕ} (hr : 2 ≤ r) {α : Type u}
    {t : LinkedArrayTree r d α} (ht : t.WellFormed) {k : ℕ}
    (hk : k < maxSize r t.height) (v : α) :
    t.insertSteps k v ≤ (2 * r + 1) * t.height := by
  cases d with
  | zero =>
    have hs : (t.root.insertNode k v).searchSteps = 1 :=
      LATNode.insertNode_searchSteps (by omega) t.root k v
    unfold LinkedArrayTree.insertSteps LinkedArrayTree.insertWithSteps
    dsimp only
    simp only [LinkedArrayTree.findLeftDataArray_zero, LinkedArrayTree.height_eq, hs]
    split <;> omega
  | succ d' =>
    have hw := LinkedArrayTree.insertSteps_le_worst hr ht hk v
    have hcoef : 2 * t.height - 3 ≤ 2 * t.height := Nat.sub_le _ _
    have hmul : (2 * t.height - 3) * r ≤ 2 * t.height * r := Nat.mul_le_mul_right r hcoef
    calc t.insertSteps k v ≤ t.height + (2 * t.height - 3) * r := hw
      _ ≤ t.height + 2 * t.height * r := Nat.add_le_add_left hmul _
      _ = (2 * r + 1) * t.height := by ring

end

end Papers.arxiv_2504_00828

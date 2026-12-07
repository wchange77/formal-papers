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

public import Papers.arxiv_2504_00828.Insert
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linked Array Tree Deletion, Unlinking, and Theorem 3.3 Step Bounds

Executable deletion algorithm (`main.tex:163-165`), singly-linked data-array unlinking,
well-formedness and lookup correctness proofs, and exact deletion step-count bounds
(`I_d ≤ 3hr - 4r + h + 1` when a left data array exists or `h ≥ 3`, and
`I_d ≤ 3hr - 2r + h + 1` unconditionally for all `h ≥ 1, r ≥ 2`, `main.tex:260-272`) from
Songpeng Liu, *"Linked Array Tree: A Constant-Time Search Structure for Big Data"*
(`arXiv:2504.00828`).

## Main definitions

- `unlinkBlock`: unlink a freed data-array block `q` given its left neighbor `leftOpt`.
- `DeleteNodeResult`, `LATNode.deleteNode`: recursive deletion clearing the value slot and
  recursively scanning and freeing empty ancestor index arrays via `scanUp`.
- `LinkedArrayTree.deleteWithSteps`, `LinkedArrayTree.delete`, `LinkedArrayTree.deleteSteps`:
  instrumented tree-level deletion combining search (`I_s`), Algorithm 2 (`I_f`), unlinking,
  and clear-checking (`I_c`).

## Main results

- `linksMatch_unlinkBlock`: unlinking a freed block preserves `LinksMatch`.
- `LinkedArrayTree.search_delete_self`, `LinkedArrayTree.search_delete_ne`: functional
  correctness of deletion.
- `LinkedArrayTree.wellFormed_delete`: deletion preserves `NonEmptySubtree` and `LinksMatch`.
- `LinkedArrayTree.deleteSteps_map`: deletion step count is independent of stored values.
- `LATNode.findLeft_add_clearSteps_le`: exact cancellation theorem showing
  `I_f + I_c ≤ (3h - 4) * r + 1` whenever a left data array exists.
- `LinkedArrayTree.deleteSteps_le_sharp_of_ge_three`, `LinkedArrayTree.deleteSteps_le_paper_bound`,
  `LinkedArrayTree.deleteSteps_le_linear`: sharp and universal deletion step bounds.
-/

namespace Papers.arxiv_2504_00828

public section

universe u v

/-! ### Linked-List Unlinking -/

/-- Unlink a freed data-array block `q` from the singly-linked list `(head, nextPtr)`, given
its immediately preceding allocated block `leftOpt` (or `none` if `q` was the head). -/
def unlinkBlock (head : Option ℕ) (nextPtr : ℕ → Option ℕ)
    (leftOpt : Option ℕ) (q : ℕ) : Option ℕ × (ℕ → Option ℕ) :=
  match leftOpt with
  | none => (nextPtr q, fun b ↦ if b = q then none else nextPtr b)
  | some L =>
    (head, fun b ↦ if b = L then nextPtr q else if b = q then none else nextPtr b)

private theorem pairwise_append_split_delete {l : List ℕ} (hp : l.Pairwise (· < ·)) {q : ℕ}
    (hq : q ∈ l) :
    ∃ pre suf : List ℕ, l = pre ++ q :: suf ∧
      (∀ x ∈ pre, x < q) ∧ (∀ x ∈ suf, q < x) ∧
      pre.Pairwise (· < ·) ∧ suf.Pairwise (· < ·) := by
  induction l with
  | nil => simp at hq
  | cons a tl ih =>
    rw [List.pairwise_cons] at hp
    rw [List.mem_cons] at hq
    rcases hq with rfl | htl
    · exact ⟨[], tl, rfl, fun _ h ↦ by simp at h, hp.1, by simp, hp.2⟩
    · rcases ih hp.2 htl with ⟨pre, suf, rfl, hpre, hsuf, hppre, hpsuf⟩
      have haq : a < q := hp.1 q (by simp)
      refine ⟨a :: pre, suf, rfl, ?_, hsuf, ?_, hpsuf⟩
      · intro x hx
        rw [List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact haq
        · exact hpre x hx'
      · rw [List.pairwise_cons]
        exact ⟨fun x hx ↦ hp.1 x (by simp [hx]), hppre⟩

/-- Unlinking `q ∈ blocks` given the maximum block `< q` (or `none` if `q` is the minimum)
preserves `LinksMatch` for the updated strictly ascending block list `blocks'`. -/
theorem linksMatch_unlinkBlock {blocks blocks' : List ℕ} {head : Option ℕ}
    {nextPtr : ℕ → Option ℕ} {leftOpt : Option ℕ} {q : ℕ}
    (hp : blocks.Pairwise (· < ·)) (hp' : blocks'.Pairwise (· < ·))
    (hq : q ∈ blocks) (hmem : ∀ x, x ∈ blocks' ↔ x ∈ blocks ∧ x ≠ q)
    (hm : LinksMatch blocks head nextPtr)
    (hleft_some : ∀ L, leftOpt = some L →
      L ∈ blocks ∧ L < q ∧ ∀ x ∈ blocks, x < q → x ≤ L)
    (hleft_none : leftOpt = none → ∀ x ∈ blocks, q ≤ x) :
    let res := unlinkBlock head nextPtr leftOpt q
    LinksMatch blocks' res.1 res.2 := by
  rw [linksMatch_iff] at hm
  rcases hm with ⟨hhead, hnone, hnext⟩
  rcases pairwise_append_split_delete hp hq with ⟨pre, suf, rfl, hpre, hsuf, hppre, hpsuf⟩
  have hblocks'_eq : blocks' = pre ++ suf := by
    apply pairwise_lt_eq_of_mem_iff hp'
    · rw [List.pairwise_append]
      exact ⟨hppre, hpsuf, fun x hx y hy ↦ Nat.lt_trans (hpre x hx) (hsuf y hy)⟩
    · intro x
      rw [hmem x]
      simp only [List.mem_append, List.mem_cons]
      constructor
      · rintro ⟨hx | rfl | hx, hne⟩
        · exact Or.inl hx
        · exact absurd rfl hne
        · exact Or.inr hx
      · rintro (hx | hx)
        · exact ⟨Or.inl hx, Nat.ne_of_lt (hpre x hx)⟩
        · exact ⟨Or.inr (Or.inr hx), Nat.ne_of_gt (hsuf x hx)⟩
  cases leftOpt with
  | none =>
    have hleft := hleft_none rfl
    have hpre_nil : pre = [] := by
      cases pre with
      | nil => rfl
      | cons a _ =>
        have haq : a < q := hpre a (by simp)
        have hge : q ≤ a := hleft a (by simp)
        omega
    subst hpre_nil
    simp only [List.nil_append] at hblocks'_eq hhead hnone hnext ⊢
    rw [hblocks'_eq, unlinkBlock, linksMatch_iff]
    refine ⟨?_, ?_, ?_⟩
    · have h0 := hnext 0 (by simp)
      rw [List.head?_eq_getElem?]
      simpa using h0
    · intro b hb
      by_cases hbq : b = q
      · simp [hbq]
      · simp only [hbq, ↓reduceIte]
        exact hnone b (by simp [hbq, hb])
    · intro i hi
      have hne : suf[i] ≠ q := Nat.ne_of_gt (hsuf _ (List.getElem_mem hi))
      simp only [hne, ↓reduceIte]
      have hstep := hnext (i + 1) (Nat.succ_lt_succ hi)
      simpa using hstep
  | some L =>
    rcases hleft_some L rfl with ⟨hL_mem, hLq, hL_max⟩
    have hL_pre : L ∈ pre := by
      simp only [List.mem_append, List.mem_cons] at hL_mem
      rcases hL_mem with h | rfl | h
      · exact h
      · omega
      · have := hsuf L h; omega
    -- Since `L` is the maximum element of `pre`, `pre = pre₀ ++ [L]`!
    rcases pairwise_append_split_delete hppre hL_pre with
      ⟨pre₀, pre₁, hpre_eq, hpre₀, hpre₁, _, _⟩
    have hpre₁_nil : pre₁ = [] := by
      cases pre₁ with
      | nil => rfl
      | cons a _ =>
        have ha_pre : a ∈ pre := by rw [hpre_eq]; simp
        have ha_lt_q : a < q := hpre a ha_pre
        have ha_gt_L : L < a := hpre₁ a (by simp)
        have ha_le_L : a ≤ L := hL_max a (by simp [ha_pre]) ha_lt_q
        omega
    subst hpre₁_nil
    rw [hpre_eq] at hblocks'_eq hhead hnone hnext hpre
    have hLq_ne : L ≠ q := Nat.ne_of_lt hLq
    rw [hblocks'_eq, unlinkBlock, linksMatch_iff]
    have hpre_assoc : (pre₀ ++ [L]) ++ q :: suf = pre₀ ++ L :: q :: suf := by simp
    have hblocks'_assoc : (pre₀ ++ [L]) ++ suf = pre₀ ++ L :: suf := by simp
    rw [hpre_assoc] at hhead hnone hnext
    rw [hblocks'_assoc]
    refine ⟨?_, ?_, ?_⟩
    · rw [hhead]
      cases pre₀ <;> rfl
    · intro b hb
      by_cases hbq : b = q
      · subst hbq; simp [hLq_ne.symm]
      · simp only [List.mem_append, List.mem_cons, not_or] at hb
        have hbL : b ≠ L := hb.2.1
        simp only [hbL, ↓reduceIte, hbq]
        apply hnone b
        simp only [List.mem_append, List.mem_cons, not_or]
        exact ⟨hb.1, hbL, hbq, hb.2.2⟩
    · intro i hi
      by_cases hi1 : i < pre₀.length
      · have hget : (pre₀ ++ L :: suf)[i] = pre₀[i] := List.getElem_append_left hi1
        have hltL : pre₀[i] < L := hpre₀ _ (List.getElem_mem hi1)
        have hne_L : pre₀[i] ≠ L := by omega
        have hne_q : pre₀[i] ≠ q := by omega
        rw [hget]
        simp only [hne_L, ↓reduceIte, hne_q]
        have hi_old : i < (pre₀ ++ L :: q :: suf).length := by simp; omega
        have hget_old : (pre₀ ++ L :: q :: suf)[i] = pre₀[i] := List.getElem_append_left hi1
        rw [← hget_old, hnext i hi_old]
        by_cases hi1' : i + 1 < pre₀.length
        · rw [List.getElem?_append_left hi1', List.getElem?_append_left hi1']
        · have heq : i + 1 = pre₀.length := by omega
          rw [heq, List.getElem?_append_right (Nat.le_refl _),
            List.getElem?_append_right (Nat.le_refl _)]
          simp
      · by_cases hi2 : i = pre₀.length
        · subst hi2
          have hget : (pre₀ ++ L :: suf)[pre₀.length] = L := by
            rw [List.getElem_append_right (Nat.le_refl _)]; simp
          rw [hget]
          simp only [↓reduceIte]
          have hq_idx : pre₀.length + 1 < (pre₀ ++ L :: q :: suf).length := by simp
          have hq_get : (pre₀ ++ L :: q :: suf)[pre₀.length + 1] = q := by
            rw [List.getElem_append_right (by omega)]
            have h1 : pre₀.length + 1 - pre₀.length = 1 := by omega
            simp [h1]
          rw [← hq_get, hnext (pre₀.length + 1) hq_idx]
          rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
          have h1 : pre₀.length + 1 + 1 - pre₀.length = 2 := by omega
          have h2 : pre₀.length + 1 - pre₀.length = 1 := by omega
          simp [h1, h2]
        · set m := i - pre₀.length - 1 with hm_def
          have hi_suf : m < suf.length := by simp at hi; omega
          have hget : (pre₀ ++ L :: suf)[i] = suf[m] := by
            rw [List.getElem_append_right (by omega)]
            have hidx : i - pre₀.length = m + 1 := by omega
            simp only [hidx]
            rfl
          have hgt_q : q < suf[m] := hsuf _ (List.getElem_mem hi_suf)
          have hne_L : suf[m] ≠ L := by omega
          have hne_q : suf[m] ≠ q := by omega
          rw [hget]
          simp only [hne_L, ↓reduceIte, hne_q]
          have hi_old : i + 1 < (pre₀ ++ L :: q :: suf).length := by simp; omega
          have hget_old : (pre₀ ++ L :: q :: suf)[i + 1] = suf[m] := by
            rw [List.getElem_append_right (by omega)]
            have hidx : i + 1 - pre₀.length = m + 2 := by omega
            simp only [hidx]
            rfl
          rw [← hget_old, hnext (i + 1) hi_old]
          rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
          have h1 : i + 1 + 1 - pre₀.length = m + 3 := by omega
          have h2 : i + 1 - pre₀.length = m + 2 := by omega
          simp only [h1, h2]
          rfl

/-! ### Recursive Deletion (`main.tex:163-165, 260-272`) -/

/-- Result of recursive deletion on a `LATNode r α d`. -/
structure DeleteNodeResult (r d : ℕ) (α : Type u) where
  /-- Updated subtree after clearing key `k` and freeing empty non-root arrays. -/
  node : LATNode r α d
  /-- Whether the data array containing `k` became empty and was freed. -/
  dataFreed : Bool
  /-- Whether this entire subtree became empty (signaling its parent to free the pointer). -/
  becameEmpty : Bool
  /-- Search traversal iterations (`I_s`) performed along the branch to `k`. -/
  searchSteps : ℕ
  /-- Clear-check iterations (`I_c`) performed scanning arrays along the branch on return. -/
  clearSteps : ℕ

/-- Recursive deletion on a `LATNode r α d` (`main.tex:163-165`): locates key `k`, clears its
value slot, scans the data array via `scanUp`, and if empty, frees empty ancestor index arrays
going upward. -/
def LATNode.deleteNode {r : ℕ} {α : Type u} :
    {d : ℕ} → LATNode r α d → ℕ → DeleteNodeResult r d α
  | 0, .data slots, k =>
    if h : k % r < r then
      let idx : Fin r := ⟨k % r, h⟩
      if (slots idx).isSome then
        let slots' : Fin r → Option α := fun i ↦ if i = idx then none else slots i
        let scan := scanUp (fun i ↦ (slots' i).isSome)
        { node := .data slots', dataFreed := scan.1, becameEmpty := scan.1,
          searchSteps := 1, clearSteps := scan.2 }
      else
        { node := .data slots, dataFreed := false, becameEmpty := false,
          searchSteps := 1, clearSteps := 0 }
    else
      { node := .data slots, dataFreed := false, becameEmpty := false,
        searchSteps := 1, clearSteps := 0 }
  | d + 1, .index children, k =>
    if h : (k / r ^ (d + 1)) % r < r then
      let idx : Fin r := ⟨(k / r ^ (d + 1)) % r, h⟩
      (children idx).elim
        { node := .index children, dataFreed := false, becameEmpty := false,
          searchSteps := 1, clearSteps := 0 }
        (fun child ↦
          let sub := LATNode.deleteNode child k
          if sub.becameEmpty then
            let children' : Fin r → LATChild r α d :=
              fun i ↦ if i = idx then .null else children i
            let scan := scanUp (fun i ↦ (children' i).isPtr)
            { node := .index children', dataFreed := sub.dataFreed, becameEmpty := scan.1,
              searchSteps := sub.searchSteps + 1, clearSteps := sub.clearSteps + scan.2 }
          else
            let children' : Fin r → LATChild r α d :=
              fun i ↦ if i = idx then .ptr sub.node else children i
            { node := .index children', dataFreed := sub.dataFreed, becameEmpty := false,
              searchSteps := sub.searchSteps + 1, clearSteps := sub.clearSteps })
    else
      { node := .index children, dataFreed := false, becameEmpty := false,
        searchSteps := 1, clearSteps := 0 }
termination_by d _ _ => d

/-- Unfolding `deleteNode` on a data array (`d = 0`). -/
theorem LATNode.deleteNode_data {r : ℕ} {α : Type u} (slots : Fin r → Option α) (k : ℕ) :
    LATNode.deleteNode (.data slots) k =
      if h : k % r < r then
        let idx : Fin r := ⟨k % r, h⟩
        if (slots idx).isSome then
          let slots' : Fin r → Option α := fun i ↦ if i = idx then none else slots i
          let scan := scanUp (fun i ↦ (slots' i).isSome)
          { node := .data slots', dataFreed := scan.1, becameEmpty := scan.1,
            searchSteps := 1, clearSteps := scan.2 }
        else
          { node := .data slots, dataFreed := false, becameEmpty := false,
            searchSteps := 1, clearSteps := 0 }
      else
        { node := .data slots, dataFreed := false, becameEmpty := false,
          searchSteps := 1, clearSteps := 0 } := by
  rw [LATNode.deleteNode]

/-- Unfolding `deleteNode` on an index array (`d + 1`). -/
theorem LATNode.deleteNode_index {r d : ℕ} {α : Type u}
    (children : Fin r → LATChild r α d) (k : ℕ) :
    LATNode.deleteNode (.index children) k =
      if h : (k / r ^ (d + 1)) % r < r then
        let idx : Fin r := ⟨(k / r ^ (d + 1)) % r, h⟩
        (children idx).elim
          { node := .index children, dataFreed := false, becameEmpty := false,
            searchSteps := 1, clearSteps := 0 }
          (fun child ↦
            let sub := LATNode.deleteNode child k
            if sub.becameEmpty then
              let children' : Fin r → LATChild r α d :=
                fun i ↦ if i = idx then .null else children i
              let scan := scanUp (fun i ↦ (children' i).isPtr)
              { node := .index children', dataFreed := sub.dataFreed, becameEmpty := scan.1,
                searchSteps := sub.searchSteps + 1, clearSteps := sub.clearSteps + scan.2 }
            else
              let children' : Fin r → LATChild r α d :=
                fun i ↦ if i = idx then .ptr sub.node else children i
              { node := .index children', dataFreed := sub.dataFreed, becameEmpty := false,
                searchSteps := sub.searchSteps + 1, clearSteps := sub.clearSteps })
      else
        { node := .index children, dataFreed := false, becameEmpty := false,
          searchSteps := 1, clearSteps := 0 } := by
  rw [LATNode.deleteNode]

/-- Tree-level instrumented deletion (`main.tex:163-165, 261`): deletes key `k`, and if its
data array became empty (`dataFreed`), runs Algorithm 2 (`findLeftDataArray`, `I_f` steps)
and unlinks the freed data-array block from `(head, nextPtr)`, recording total iterations
`I_d = I_s + I_f + I_c`. -/
def LinkedArrayTree.deleteWithSteps {r d : ℕ} {α : Type u}
    (t : LinkedArrayTree r d α) (k : ℕ) : LinkedArrayTree r d α × ℕ :=
  let res := t.root.deleteNode k
  if res.dataFreed then
    let fRes := t.findLeftDataArray k
    let links := unlinkBlock t.head t.nextPtr fRes.1 (k / r)
    ({ root := res.node, head := links.1, nextPtr := links.2 },
      res.searchSteps + fRes.2 + res.clearSteps)
  else
    ({ t with root := res.node }, res.searchSteps + res.clearSteps)

/-- Updated `LinkedArrayTree` after deleting key `k`. -/
def LinkedArrayTree.delete {r d : ℕ} {α : Type u}
    (t : LinkedArrayTree r d α) (k : ℕ) : LinkedArrayTree r d α :=
  (t.deleteWithSteps k).1

/-- Total iteration count `I_d` of deleting key `k` from `t`. -/
def LinkedArrayTree.deleteSteps {r d : ℕ} {α : Type u}
    (t : LinkedArrayTree r d α) (k : ℕ) : ℕ :=
  (t.deleteWithSteps k).2

/-- The root node after `t.delete k` is `(t.root.deleteNode k).node`. -/
theorem LinkedArrayTree.delete_root {r d : ℕ} {α : Type u}
    (t : LinkedArrayTree r d α) (k : ℕ) :
    (t.delete k).root = (t.root.deleteNode k).node := by
  unfold LinkedArrayTree.delete LinkedArrayTree.deleteWithSteps
  dsimp only
  split <;> rfl

/-- Equation lemma expressing `t.deleteSteps k` in terms of `deleteNode` and
`findLeftDataArray`. -/
theorem LinkedArrayTree.deleteSteps_eq {r d : ℕ} {α : Type u}
    (t : LinkedArrayTree r d α) (k : ℕ) :
    t.deleteSteps k =
      let res := t.root.deleteNode k
      if res.dataFreed then res.searchSteps + (t.findLeftDataArray k).2 + res.clearSteps
      else res.searchSteps + res.clearSteps := by
  unfold LinkedArrayTree.deleteSteps LinkedArrayTree.deleteWithSteps
  dsimp only
  split <;> rfl

/-! ### Arithmetic Helper and Basic Properties of `deleteNode` -/

private theorem div_pow_mod_eq_mod_pow {r d : ℕ} (hr : 0 < r) (k j : ℕ) (hj : j ≤ d) :
    (k / r ^ j) % r = ((k % r ^ (d + 1)) / r ^ j) % r := by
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

private theorem deleteNode_mod_eq {r d : ℕ} (hr : 0 < r) {α : Type u}
    (node : LATNode r α d) (k : ℕ) :
    node.deleteNode k = node.deleteNode (k % r ^ (d + 1)) := by
  have aux : ∀ (m : ℕ) (n : LATNode r α m) (x y : ℕ),
      (∀ j ≤ m, (x / r ^ j) % r = (y / r ^ j) % r) → n.deleteNode x = n.deleteNode y := by
    intro m
    induction m with
    | zero =>
      intro n x y hxy
      cases n with
      | data sl =>
        have h0 := hxy 0 (Nat.le_refl 0)
        simp only [pow_zero, Nat.div_one] at h0
        rw [LATNode.deleteNode_data, LATNode.deleteNode_data]
        simp [h0]
    | succ m ih =>
      intro n x y hxy
      cases n with
      | index ch =>
        have htop := hxy (m + 1) (Nat.le_refl _)
        rw [LATNode.deleteNode_index, LATNode.deleteNode_index]
        simp only [htop]
        split
        · cases ch _ with
          | null => simp only [LATChild.elim_null]
          | ptr ch' =>
            simp only [LATChild.elim_ptr]
            have hsub := ih ch' x y (fun j hj ↦ hxy j (Nat.le_succ_of_le hj))
            simp [hsub]
        · rfl
  exact aux d node k (k % r ^ (d + 1)) (fun j hj ↦ div_pow_mod_eq_mod_pow hr k j hj)

private theorem searchWithSteps_fst_mod_eq {r d : ℕ} (hr : 0 < r) {α : Type u}
    (node : LATNode r α d) (k : ℕ) :
    (node.searchWithSteps k).1 = (node.searchWithSteps (k % r ^ (d + 1))).1 := by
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
  exact aux d node k (k % r ^ (d + 1)) (fun j hj ↦ div_pow_mod_eq_mod_pow hr k j hj)

/-- Basic step bounds for `deleteNode`: `searchSteps ≤ d + 1`, `clearSteps ≤ (d + 1) * r`,
and if `dataFreed = false` then `clearSteps ≤ r`. -/
theorem LATNode.deleteNode_steps_le {r : ℕ} {α : Type u} :
    {d : ℕ} → (node : LATNode r α d) → (k : ℕ) →
      let res := node.deleteNode k
      res.searchSteps ≤ d + 1 ∧ res.clearSteps ≤ (d + 1) * r ∧
        (res.dataFreed = false → res.clearSteps ≤ r ∧ res.becameEmpty = false)
  | 0, .data slots, k => by
    rw [LATNode.deleteNode_data]
    dsimp only
    by_cases hlt : k % r < r
    · simp only [hlt, ↓reduceDIte]
      split
      · have hscan := scanUp_snd_le (fun i : Fin r ↦
          (if i = ⟨k % r, hlt⟩ then (none : Option α) else slots i).isSome)
        refine ⟨Nat.le_refl 1, by simpa using hscan, fun hf ↦ ⟨hscan, hf⟩⟩
      · exact ⟨Nat.le_refl 1, Nat.zero_le _, fun _ ↦ ⟨Nat.zero_le _, rfl⟩⟩
    · simp only [hlt, ↓reduceDIte]
      exact ⟨Nat.le_refl 1, Nat.zero_le _, fun _ ↦ ⟨Nat.zero_le _, trivial⟩⟩
  | d + 1, .index children, k => by
    rw [LATNode.deleteNode_index]
    dsimp only
    by_cases hlt : (k / r ^ (d + 1)) % r < r
    · simp only [hlt, ↓reduceDIte]
      cases hc : children ⟨(k / r ^ (d + 1)) % r, hlt⟩ with
      | null =>
        simp only [LATChild.elim_null]
        exact ⟨by omega, Nat.zero_le _, fun _ ↦ ⟨Nat.zero_le _, trivial⟩⟩
      | ptr child =>
        simp only [LATChild.elim_ptr]
        rcases LATNode.deleteNode_steps_le child k with ⟨hs, hc_le, hnf⟩
        split
        · rename_i hbe
          dsimp only
          have hscan := scanUp_snd_le (fun i : Fin r ↦
            (if i = ⟨(k / r ^ (d + 1)) % r, hlt⟩ then LATChild.null else children i).isPtr)
          refine ⟨by omega, ?_, fun hf ↦ ?_⟩
          · calc (child.deleteNode k).clearSteps + (scanUp _).2
                ≤ (d + 1) * r + r := Nat.add_le_add hc_le hscan
              _ = (d + 2) * r := by ring
          · have hbe_false := (hnf hf).2
            rw [hbe_false] at hbe
            cases hbe
        · dsimp only
          refine ⟨by omega, ?_, fun hf ↦ ⟨(hnf hf).1, rfl⟩⟩
          calc (child.deleteNode k).clearSteps ≤ (d + 1) * r := hc_le
            _ ≤ (d + 2) * r := Nat.mul_le_mul_right r (Nat.le_succ _)
    · simp only [hlt, ↓reduceDIte]
      exact ⟨by omega, Nat.zero_le _, fun _ ↦ ⟨Nat.zero_le _, trivial⟩⟩
termination_by d _ _ => d

/-- Mapping values commutes with `deleteNode` and preserves all flags and step counts. -/
theorem LATNode.deleteNode_map {r : ℕ} {α : Type u} {β : Type v} (f : α → β) :
    {d : ℕ} → (node : LATNode r α d) → (k : ℕ) →
      let r1 := (node.map f).deleteNode k
      let r2 := node.deleteNode k
      r1.node = r2.node.map f ∧ r1.dataFreed = r2.dataFreed ∧
        r1.becameEmpty = r2.becameEmpty ∧ r1.searchSteps = r2.searchSteps ∧
        r1.clearSteps = r2.clearSteps
  | 0, .data slots, k => by
    rw [LATNode.map_data, LATNode.deleteNode_data, LATNode.deleteNode_data]
    dsimp only
    by_cases hlt : k % r < r
    · simp only [hlt, ↓reduceDIte, Option.isSome_map]
      split
      · dsimp only
        have hscan :
            scanUp (fun i : Fin r ↦ (if i = ⟨k % r, hlt⟩ then none else (slots i).map f).isSome) =
            scanUp (fun i : Fin r ↦ (if i = ⟨k % r, hlt⟩ then none else slots i).isSome) := by
          apply scanUp_congr
          intro i
          split <;> simp
        refine ⟨?_, congrArg Prod.fst hscan, congrArg Prod.fst hscan, rfl, congrArg Prod.snd hscan⟩
        rw [LATNode.map_data]
        congr 1
        funext i
        split <;> simp
      · simp
    · simp [hlt]
  | d + 1, .index children, k => by
    rw [LATNode.map_index, LATNode.deleteNode_index, LATNode.deleteNode_index]
    dsimp only
    by_cases hlt : (k / r ^ (d + 1)) % r < r
    · simp only [hlt, ↓reduceDIte]
      cases hc : children ⟨(k / r ^ (d + 1)) % r, hlt⟩ with
      | null =>
        simp [LATChild.map_null, LATChild.elim_null, LATNode.map_index]
      | ptr child =>
        simp only [LATChild.map_ptr, LATChild.elim_ptr]
        rcases LATNode.deleteNode_map f child k with ⟨hnode, hfreed, hbe, hss, hcs⟩
        rw [hbe]
        split
        · dsimp only
          have hscan :
              scanUp (fun i : Fin r ↦
                (if i = ⟨(k / r ^ (d + 1)) % r, hlt⟩ then .null
                  else (children i).map f).isPtr) =
              scanUp (fun i : Fin r ↦
                (if i = ⟨(k / r ^ (d + 1)) % r, hlt⟩ then .null else children i).isPtr) := by
            apply scanUp_congr
            intro i
            by_cases hi : i = ⟨(k / r ^ (d + 1)) % r, hlt⟩
            · simp [hi]
            · simp only [hi, ↓reduceIte]
              cases children i <;> simp
          refine ⟨?_, hfreed, congrArg Prod.fst hscan, by omega,
            by rw [hcs, congrArg Prod.snd hscan]⟩
          rw [LATNode.map_index]
          congr 1
          funext i
          by_cases hi : i = ⟨(k / r ^ (d + 1)) % r, hlt⟩ <;> simp [hi]
        · dsimp only
          refine ⟨?_, hfreed, rfl, by omega, hcs⟩
          rw [LATNode.map_index]
          congr 1
          funext i
          by_cases hi : i = ⟨(k / r ^ (d + 1)) % r, hlt⟩
          · subst hi; simp [hnode]
          · simp [hi]
    · simp [hlt]
termination_by d _ _ => d

/-- Mapping values preserves `deleteSteps` identically. -/
theorem LinkedArrayTree.deleteSteps_map {r d : ℕ} {α : Type u} {β : Type v}
    (f : α → β) (t : LinkedArrayTree r d α) (k : ℕ) :
    (t.map f).deleteSteps k = t.deleteSteps k := by
  unfold LinkedArrayTree.deleteSteps LinkedArrayTree.deleteWithSteps
  simp only [LinkedArrayTree.map_root]
  rcases LATNode.deleteNode_map f t.root k with ⟨_, hfreed, _, hss, hcs⟩
  rw [hfreed, hss, hcs, LinkedArrayTree.findLeftDataArray_map f t k]
  split <;> rfl

/-! ### Well-Formedness and Functional Correctness of Deletion -/

/-- Structural invariants preserved by `deleteNode`: `NonEmptySubtree`, exact `becameEmpty`
characterization (`becameEmpty = true ↔ ¬res.node.hasData` when `node.hasData`), and exact
`allocatedBlocks` update (`dataFreed` iff block `k / r` was removed). -/
theorem LATNode.deleteNode_inv {r : ℕ} (hr : 0 < r) {α : Type u} :
    {d : ℕ} → {node : LATNode r α d} → node.NonEmptySubtree →
      {k : ℕ} → k < r ^ (d + 1) →
      let res := node.deleteNode k
      res.node.NonEmptySubtree ∧
      (res.becameEmpty = true → ¬res.node.hasData) ∧
      (node.hasData → res.becameEmpty = false → res.node.hasData) ∧
      (res.dataFreed = true →
        k / r ∈ node.allocatedBlocks ∧
        ∀ x, x ∈ res.node.allocatedBlocks ↔ x ∈ node.allocatedBlocks ∧ x ≠ k / r) ∧
      (res.dataFreed = false → res.node.allocatedBlocks = node.allocatedBlocks)
  | 0, .data slots, _, k, hk => by
    rw [pow_one] at hk
    have hdiv : k / r = 0 := Nat.div_eq_of_lt hk
    have hlt : k % r < r := Nat.mod_lt k hr
    rw [LATNode.deleteNode_data]
    simp only [hlt, ↓reduceDIte]
    by_cases hocc : (slots ⟨k % r, hlt⟩).isSome = true
    · simp only [hocc, ↓reduceIte]
      set slots' : Fin r → Option α := fun i ↦ if i = ⟨k % r, hlt⟩ then none else slots i
      have hscan_iff := scanUp_fst_eq_true_iff (fun i : Fin r ↦ (slots' i).isSome)
      have hnode_mem : 0 ∈ (LATNode.data slots).allocatedBlocks := by
        rw [LATNode.allocatedBlocks_data]
        have hany : ((List.finRange r).any fun i ↦ (slots i).isSome) = true :=
          List.any_eq_true.mpr ⟨⟨k % r, hlt⟩, List.mem_finRange _, hocc⟩
        simp [hany]
      refine ⟨LATNode.nonEmptySubtree_data slots', ?_, ?_, ?_, ?_⟩
      · intro hbe hd
        rw [LATNode.hasData_data_iff] at hd
        rcases hd with ⟨i, hi⟩
        have hfalse := hscan_iff.mp hbe i
        rw [hi] at hfalse; cases hfalse
      · intro _ hbf
        rw [LATNode.hasData_data_iff]
        by_contra hnone
        push Not at hnone
        have hall : ∀ i : Fin r, (slots' i).isSome = false := by
          intro i
          cases h : (slots' i).isSome with
          | false => rfl
          | true => exact absurd h (hnone i)
        have htrue := hscan_iff.mpr hall
        rw [hbf] at htrue; cases htrue
      · intro hfreed
        have hall := hscan_iff.mp hfreed
        have hany_false : ((List.finRange r).any fun i ↦ (slots' i).isSome) = false := by
          rw [List.any_eq_false]
          intro i _
          simp [hall i]
        refine ⟨hdiv.symm ▸ hnode_mem, fun x ↦ ?_⟩
        rw [LATNode.allocatedBlocks_data, hany_false]
        simp only [Bool.false_eq_true, ↓reduceIte, List.not_mem_nil, false_iff, not_and,
          Classical.not_not, hdiv]
        intro hx
        have hx0 := (LATNode.data slots).mem_allocatedBlocks_lt hx
        simp only [pow_zero, Nat.lt_one_iff] at hx0
        exact hx0
      · intro hnf
        have hex : ∃ i : Fin r, (slots' i).isSome = true := by
          by_contra hnone
          push Not at hnone
          have hall : ∀ i : Fin r, (slots' i).isSome = false := by
            intro i
            cases h : (slots' i).isSome with
            | false => rfl
            | true => exact absurd h (hnone i)
          have htrue := hscan_iff.mpr hall
          rw [hnf] at htrue; cases htrue
        rcases hex with ⟨i, hi⟩
        have hany' : ((List.finRange r).any fun j ↦ (slots' j).isSome) = true :=
          List.any_eq_true.mpr ⟨i, List.mem_finRange i, hi⟩
        have hany : ((List.finRange r).any fun j ↦ (slots j).isSome) = true :=
          List.any_eq_true.mpr ⟨⟨k % r, hlt⟩, List.mem_finRange _, hocc⟩
        simp [LATNode.allocatedBlocks_data, hany', hany]
    · have hocc' : (slots ⟨k % r, hlt⟩).isSome = false := Bool.eq_false_iff.mpr hocc
      simp only [hocc', Bool.false_eq_true, ↓reduceIte]
      exact ⟨LATNode.nonEmptySubtree_data slots, (fun h ↦ by cases h), fun hd _ ↦ hd,
        (fun h ↦ by cases h), fun _ ↦ trivial⟩
  | d + 1, .index children, hne, k, hk => by
    have hpow : 0 < r ^ (d + 1) := Nat.pow_pos hr
    have hne_idx := (LATNode.nonEmptySubtree_index_iff children).mp hne
    set idxVal := k / r ^ (d + 1) with hidx_def
    have hidx_lt : idxVal < r := by
      rw [hidx_def, Nat.div_lt_iff_lt_mul hpow]
      simpa [pow_succ, Nat.mul_comm] using hk
    have hidx_mod : (k / r ^ (d + 1)) % r = idxVal := by
      rw [← hidx_def, Nat.mod_eq_of_lt hidx_lt]
    have hk_rem_lt : k % r ^ (d + 1) < r ^ (d + 1) := Nat.mod_lt k hpow
    have hdiv_decomp : k / r = idxVal * r ^ d + (k % r ^ (d + 1)) / r := by
      have hdm := Nat.div_add_mod k (r ^ (d + 1))
      have hpow_eq : r ^ (d + 1) = r * r ^ d := by rw [pow_succ, Nat.mul_comm]
      calc k / r = (r ^ (d + 1) * idxVal + k % r ^ (d + 1)) / r := by rw [hidx_def, hdm]
        _ = (r * (idxVal * r ^ d) + k % r ^ (d + 1)) / r := by rw [hpow_eq]; ring_nf
        _ = idxVal * r ^ d + (k % r ^ (d + 1)) / r := Nat.mul_add_div hr _ _
    have hrem_div_lt : (k % r ^ (d + 1)) / r < r ^ d := by
      rw [Nat.div_lt_iff_lt_mul hr]; simpa [pow_succ] using hk_rem_lt
    rw [LATNode.deleteNode_index]
    simp only [hidx_mod, hidx_lt, ↓reduceDIte]
    cases hc : children ⟨idxVal, hidx_lt⟩ with
    | null =>
      simp only [LATChild.elim_null]
      exact ⟨hne, (fun h ↦ by cases h), fun hd _ ↦ hd, (fun h ↦ by cases h), fun _ ↦ trivial⟩
    | ptr child0 =>
      simp only [LATChild.elim_ptr]
      have hmod_del : child0.deleteNode k = child0.deleteNode (k % r ^ (d + 1)) :=
        deleteNode_mod_eq hr child0 k
      rw [hmod_del]
      have hne0 := hne_idx ⟨idxVal, hidx_lt⟩ child0 hc
      rcases LATNode.deleteNode_inv hr hne0.2 hk_rem_lt with
        ⟨hsub_ne, hsub_empty, hsub_nonempty, hsub_freed, hsub_nfreed⟩
      set sub := child0.deleteNode (k % r ^ (d + 1)) with hsub_def
      cases hbe : sub.becameEmpty with
      | true =>
        simp only [↓reduceIte]
        set children' : Fin r → LATChild r α d :=
          fun i ↦ if i = ⟨idxVal, hidx_lt⟩ then .null else children i
        have hscan_iff := scanUp_fst_eq_true_iff (fun i : Fin r ↦ (children' i).isPtr)
        have hsub_blocks_nil : sub.node.allocatedBlocks = [] := by
          by_contra hne_nil
          exact hsub_empty hbe ((LATNode.allocatedBlocks_ne_nil_iff hsub_ne).mp hne_nil)
        have hsub_freed_true : sub.dataFreed = true := by
          by_contra hnf
          have hnf' : sub.dataFreed = false := Bool.eq_false_iff.mpr hnf
          have hbe' := (LATNode.deleteNode_steps_le child0 (k % r ^ (d + 1))).2.2 hnf'
          rw [hbe] at hbe'
          cases hbe'.2
        rcases hsub_freed hsub_freed_true with ⟨hrem_in, hsub_mem_iff⟩
        have hchild0_only : ∀ rel, rel ∈ child0.allocatedBlocks → rel = (k % r ^ (d + 1)) / r := by
          intro rel hrel
          by_contra hne_rel
          have hmem_sub : rel ∈ sub.node.allocatedBlocks := (hsub_mem_iff rel).mpr ⟨hrel, hne_rel⟩
          rw [hsub_blocks_nil] at hmem_sub
          simp at hmem_sub
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [LATNode.nonEmptySubtree_index_iff]
          intro i c hci
          by_cases hi : i = ⟨idxVal, hidx_lt⟩
          · simp [children', hi] at hci
          · simp only [children', hi, ↓reduceIte] at hci
            exact hne_idx i c hci
        · intro hscan_t hd
          rw [LATNode.hasData_index_iff] at hd
          rcases hd with ⟨i, c, hci, _⟩
          have hf := hscan_iff.mp hscan_t i
          rw [hci] at hf; simp at hf
        · intro _ hscan_f
          rw [LATNode.hasData_index_iff]
          have hex : ∃ i : Fin r, (children' i).isPtr = true := by
            by_contra hnone
            push Not at hnone
            have hall : ∀ i : Fin r, (children' i).isPtr = false := by
              intro i
              cases h : (children' i).isPtr with
              | false => rfl
              | true => exact absurd h (hnone i)
            have ht := hscan_iff.mpr hall
            rw [hscan_f] at ht; cases ht
          rcases hex with ⟨i, hi_ptr⟩
          cases hci : children' i with
          | null => simp [hci] at hi_ptr
          | ptr c =>
            have hne_i : i ≠ ⟨idxVal, hidx_lt⟩ := by
              intro heq; simp [children', heq] at hci
            have hci_old : children i = .ptr c := by simpa [children', hne_i] using hci
            exact ⟨i, c, hci, (hne_idx i c hci_old).1⟩
        · intro _
          refine ⟨?_, ?_⟩
          · rw [LATNode.mem_allocatedBlocks_index_iff]
            exact ⟨⟨idxVal, hidx_lt⟩, child0, (k % r ^ (d + 1)) / r, hc, hrem_in, hdiv_decomp⟩
          · intro x
            rw [LATNode.mem_allocatedBlocks_index_iff, LATNode.mem_allocatedBlocks_index_iff]
            constructor
            · rintro ⟨i, c, rel, hci, hrel, rfl⟩
              have hne_i : i ≠ ⟨idxVal, hidx_lt⟩ := by
                intro heq; simp [children', heq] at hci
              have hci_old : children i = .ptr c := by simpa [children', hne_i] using hci
              refine ⟨⟨i, c, rel, hci_old, hrel, rfl⟩, ?_⟩
              intro heq
              have hrellt : rel < r ^ d := c.mem_allocatedBlocks_lt hrel
              have h1 : (i.val * r ^ d + rel) / r ^ d = i.val := by
                rw [Nat.mul_comm, Nat.mul_add_div (Nat.pow_pos hr), Nat.div_eq_of_lt hrellt,
                  add_zero]
              have h2 : (idxVal * r ^ d + (k % r ^ (d + 1)) / r) / r ^ d = idxVal := by
                rw [Nat.mul_comm, Nat.mul_add_div (Nat.pow_pos hr), Nat.div_eq_of_lt hrem_div_lt,
                  add_zero]
              have hi_val_eq : i.val = idxVal := by rw [← h1, heq, hdiv_decomp, h2]
              exact hne_i (Fin.ext hi_val_eq)
            · rintro ⟨⟨i, c, rel, hci, hrel, rfl⟩, hne_q⟩
              by_cases hi : i = ⟨idxVal, hidx_lt⟩
              · subst hi
                rw [hc] at hci
                cases hci
                have hrel_eq := hchild0_only rel hrel
                exact absurd (by simp [hdiv_decomp, hrel_eq]) hne_q
              · exact ⟨i, c, rel, by simp [children', hi, hci], hrel, rfl⟩
        · intro hnf
          rw [hsub_freed_true] at hnf; cases hnf
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        set children' : Fin r → LATChild r α d :=
          fun i ↦ if i = ⟨idxVal, hidx_lt⟩ then .ptr sub.node else children i
        have hsub_hd : sub.node.hasData := hsub_nonempty hne0.1 hbe
        refine ⟨?_, (fun h ↦ by cases h), ?_, ?_, ?_⟩
        · rw [LATNode.nonEmptySubtree_index_iff]
          intro i c hci
          by_cases hi : i = ⟨idxVal, hidx_lt⟩
          · subst hi; simp only [children', ↓reduceIte] at hci; cases hci; exact ⟨hsub_hd, hsub_ne⟩
          · simp only [children', hi, ↓reduceIte] at hci; exact hne_idx i c hci
        · intro _ _
          rw [LATNode.hasData_index_iff]
          exact ⟨⟨idxVal, hidx_lt⟩, sub.node, by simp [children'], hsub_hd⟩
        · intro hfreed
          rcases hsub_freed hfreed with ⟨hrem_in, hsub_mem_iff⟩
          refine ⟨?_, ?_⟩
          · rw [LATNode.mem_allocatedBlocks_index_iff]
            exact ⟨⟨idxVal, hidx_lt⟩, child0, (k % r ^ (d + 1)) / r, hc, hrem_in, hdiv_decomp⟩
          · intro x
            rw [LATNode.mem_allocatedBlocks_index_iff, LATNode.mem_allocatedBlocks_index_iff]
            constructor
            · rintro ⟨i, c, rel, hci, hrel, rfl⟩
              by_cases hi : i = ⟨idxVal, hidx_lt⟩
              · subst hi
                simp only [children', ↓reduceIte] at hci
                cases hci
                rcases (hsub_mem_iff rel).mp hrel with ⟨hrel_old, hrel_ne⟩
                refine ⟨⟨⟨idxVal, hidx_lt⟩, child0, rel, hc, hrel_old, rfl⟩, ?_⟩
                intro heq
                simp only at heq
                omega
              · simp only [children', hi, ↓reduceIte] at hci
                refine ⟨⟨i, c, rel, hci, hrel, rfl⟩, ?_⟩
                intro heq
                have hrellt : rel < r ^ d := c.mem_allocatedBlocks_lt hrel
                have h1 : (i.val * r ^ d + rel) / r ^ d = i.val := by
                  rw [Nat.mul_comm, Nat.mul_add_div (Nat.pow_pos hr), Nat.div_eq_of_lt hrellt,
                    add_zero]
                have h2 : (idxVal * r ^ d + (k % r ^ (d + 1)) / r) / r ^ d = idxVal := by
                  rw [Nat.mul_comm, Nat.mul_add_div (Nat.pow_pos hr),
                    Nat.div_eq_of_lt hrem_div_lt, add_zero]
                exact hi (Fin.ext (by rw [← h1, heq, hdiv_decomp, h2]))
            · rintro ⟨⟨i, c, rel, hci, hrel, rfl⟩, hne_q⟩
              by_cases hi : i = ⟨idxVal, hidx_lt⟩
              · subst hi
                rw [hc] at hci
                cases hci
                have hrel_ne : rel ≠ (k % r ^ (d + 1)) / r := by
                  intro heq; exact hne_q (by simp [hdiv_decomp, heq])
                exact ⟨⟨idxVal, hidx_lt⟩, sub.node, rel, by simp [children'],
                  (hsub_mem_iff rel).mpr ⟨hrel, hrel_ne⟩, rfl⟩
              · exact ⟨i, c, rel, by simp [children', hi, hci], hrel, rfl⟩
        · intro hnf
          have hsub_eq := hsub_nfreed hnf
          rw [LATNode.allocatedBlocks_index, LATNode.allocatedBlocks_index]
          congr 1
          funext i
          by_cases hi : i = ⟨idxVal, hidx_lt⟩
          · subst hi; simp [children', hc, hsub_eq]
          · simp [children', hi]
termination_by d _ _ _ _ => d

/-- Functional correctness of `deleteNode` on lookup: searching the deleted key returns `none`,
and searching any other key `< r ^ (d + 1)` returns its previous value. -/
theorem LATNode.search_deleteNode {r : ℕ} (hr : 0 < r) {α : Type u} :
    {d : ℕ} → {node : LATNode r α d} → node.NonEmptySubtree →
      {k k' : ℕ} → k < r ^ (d + 1) → k' < r ^ (d + 1) →
      ((node.deleteNode k).node.searchWithSteps k').1 =
        if k' = k then none else (node.searchWithSteps k').1
  | 0, .data slots, _, k, k', hk, hk' => by
    rw [pow_one] at hk hk'
    have hmodk : k % r = k := Nat.mod_eq_of_lt hk
    have hmodk' : k' % r = k' := Nat.mod_eq_of_lt hk'
    rw [LATNode.deleteNode_data]
    simp only [hmodk, hk, ↓reduceDIte]
    by_cases hocc : (slots ⟨k, hk⟩).isSome = true
    · simp only [hocc, ↓reduceIte, LATNode.searchWithSteps_data, hmodk', hk']
      by_cases heq : k' = k
      · subst heq; simp
      · have hne : (⟨k', hk'⟩ : Fin r) ≠ ⟨k, hk⟩ := fun h ↦ heq (congrArg Fin.val h)
        simp [heq, hne]
    · have hocc' : (slots ⟨k, hk⟩).isSome = false := Bool.eq_false_iff.mpr hocc
      simp only [hocc', Bool.false_eq_true, ↓reduceIte, LATNode.searchWithSteps_data, hmodk', hk',
        ↓reduceDIte]
      by_cases heq : k' = k
      · subst heq
        simp only [↓reduceIte]
        exact Option.not_isSome_iff_eq_none.mp hocc
      · simp [heq]
  | d + 1, .index children, hne, k, k', hk, hk' => by
    have hpow : 0 < r ^ (d + 1) := Nat.pow_pos hr
    have hne_idx := (LATNode.nonEmptySubtree_index_iff children).mp hne
    have hlt_k : k / r ^ (d + 1) < r := by
      rw [Nat.div_lt_iff_lt_mul hpow]; simpa [pow_succ, Nat.mul_comm] using hk
    have hlt_k' : k' / r ^ (d + 1) < r := by
      rw [Nat.div_lt_iff_lt_mul hpow]; simpa [pow_succ, Nat.mul_comm] using hk'
    have hmod_k : (k / r ^ (d + 1)) % r = k / r ^ (d + 1) := Nat.mod_eq_of_lt hlt_k
    have hmod_k' : (k' / r ^ (d + 1)) % r = k' / r ^ (d + 1) := Nat.mod_eq_of_lt hlt_k'
    rw [LATNode.deleteNode_index]
    simp only [hmod_k, hlt_k, ↓reduceDIte]
    cases hc : children ⟨k / r ^ (d + 1), hlt_k⟩ with
    | null =>
      simp only [LATChild.elim_null, LATNode.searchWithSteps_index, hmod_k', hlt_k', ↓reduceDIte]
      by_cases heq : k' = k
      · subst heq; simp [hc]
      · simp [heq]
    | ptr child0 =>
      simp only [LATChild.elim_ptr]
      rw [deleteNode_mod_eq hr child0 k]
      have hne0 := hne_idx ⟨k / r ^ (d + 1), hlt_k⟩ child0 hc
      have hih := LATNode.search_deleteNode hr hne0.2 (Nat.mod_lt k hpow) (Nat.mod_lt k' hpow)
      have hinv := LATNode.deleteNode_inv hr hne0.2 (Nat.mod_lt k hpow)
      cases hbe : (child0.deleteNode (k % r ^ (d + 1))).becameEmpty with
      | true =>
        simp only [↓reduceIte, LATNode.searchWithSteps_index, hmod_k', hlt_k', ↓reduceDIte]
        by_cases hdiv_eq : k' / r ^ (d + 1) = k / r ^ (d + 1)
        · have hfin : (⟨k' / r ^ (d + 1), hlt_k'⟩ : Fin r) = ⟨k / r ^ (d + 1), hlt_k⟩ :=
            Fin.ext hdiv_eq
          simp only [hfin, ↓reduceIte, hc, LATChild.elim_null, LATChild.elim_ptr]
          have hnodata : ¬(child0.deleteNode (k % r ^ (d + 1))).node.hasData := hinv.2.1 hbe
          have hsearch_none :
              ((child0.deleteNode (k % r ^ (d + 1))).node.searchWithSteps (k' % r ^ (d + 1))).1 =
                none := LATNode.search_eq_none_of_not_hasData hnodata _
          rw [hih] at hsearch_none
          by_cases heq : k' = k
          · simp [heq]
          · have hrem_ne : k' % r ^ (d + 1) ≠ k % r ^ (d + 1) := by
              intro hrem
              have h1 := Nat.div_add_mod k (r ^ (d + 1))
              have h2 := Nat.div_add_mod k' (r ^ (d + 1))
              rw [hdiv_eq] at h2
              omega
            simp only [hrem_ne, ↓reduceIte] at hsearch_none
            rw [searchWithSteps_fst_mod_eq hr child0 k']
            simp [heq, hsearch_none]
        · have hne_k : k' ≠ k := fun h ↦ hdiv_eq (by rw [h])
          have hfin_ne : (⟨k' / r ^ (d + 1), hlt_k'⟩ : Fin r) ≠ ⟨k / r ^ (d + 1), hlt_k⟩ :=
            fun h ↦ hdiv_eq (congrArg Fin.val h)
          simp [hne_k, hfin_ne]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, LATNode.searchWithSteps_index, hmod_k', hlt_k',
          ↓reduceDIte]
        by_cases hdiv_eq : k' / r ^ (d + 1) = k / r ^ (d + 1)
        · have hfin : (⟨k' / r ^ (d + 1), hlt_k'⟩ : Fin r) = ⟨k / r ^ (d + 1), hlt_k⟩ :=
            Fin.ext hdiv_eq
          simp only [hfin, ↓reduceIte, hc, LATChild.elim_ptr]
          rw [searchWithSteps_fst_mod_eq hr _ k', hih, ← searchWithSteps_fst_mod_eq hr child0 k']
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

/-- Deleting key `k` from a well-formed `LinkedArrayTree` makes `search k` return `none`. -/
theorem LinkedArrayTree.search_delete_self {r d : ℕ} (hr : 0 < r) {α : Type u}
    {t : LinkedArrayTree r d α} (ht : t.WellFormed) {k : ℕ}
    (hk : k < maxSize r t.height) :
    (t.delete k).search k = none := by
  have hwf := (LinkedArrayTree.wellFormed_iff t).mp ht
  rw [LinkedArrayTree.height_eq, maxSize_eq_pow] at hk
  have hroot : (t.delete k).root = (t.root.deleteNode k).node := by
    unfold LinkedArrayTree.delete LinkedArrayTree.deleteWithSteps
    dsimp only
    split <;> rfl
  rw [LinkedArrayTree.search_eq, hroot, LATNode.search_deleteNode hr hwf.1 hk hk]
  simp

/-- Deleting key `k` leaves lookup unchanged at every other key `k' ≠ k` (`< maxSize`). -/
theorem LinkedArrayTree.search_delete_ne {r d : ℕ} (hr : 0 < r) {α : Type u}
    {t : LinkedArrayTree r d α} (ht : t.WellFormed) {k k' : ℕ}
    (hk : k < maxSize r t.height) (hk' : k' < maxSize r t.height) (hne : k' ≠ k) :
    (t.delete k).search k' = t.search k' := by
  have hwf := (LinkedArrayTree.wellFormed_iff t).mp ht
  rw [LinkedArrayTree.height_eq, maxSize_eq_pow] at hk hk'
  have hroot : (t.delete k).root = (t.root.deleteNode k).node := by
    unfold LinkedArrayTree.delete LinkedArrayTree.deleteWithSteps
    dsimp only
    split <;> rfl
  rw [LinkedArrayTree.search_eq, LinkedArrayTree.search_eq, hroot,
    LATNode.search_deleteNode hr hwf.1 hk hk']
  simp [hne]

/-- Deletion preserves well-formedness (`NonEmptySubtree` and `LinksMatch`) for `2 ≤ r`
and `k < maxSize r t.height`. -/
theorem LinkedArrayTree.wellFormed_delete {r d : ℕ} (hr : 2 ≤ r) {α : Type u}
    {t : LinkedArrayTree r d α} (ht : t.WellFormed) {k : ℕ}
    (hk : k < maxSize r t.height) :
    (t.delete k).WellFormed := by
  have hr0 : 0 < r := by omega
  have hwf := (LinkedArrayTree.wellFormed_iff t).mp ht
  have hk_pow : k < r ^ (d + 1) := by simpa [LinkedArrayTree.height_eq, maxSize_eq_pow] using hk
  rcases LATNode.deleteNode_inv hr0 hwf.1 hk_pow with
    ⟨hne', _, _, hfreed_spec, hnfreed_spec⟩
  unfold LinkedArrayTree.delete LinkedArrayTree.deleteWithSteps
  dsimp only
  cases hfreed : (t.root.deleteNode k).dataFreed with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [LinkedArrayTree.wellFormed_iff]
    exact ⟨hne', by rw [hnfreed_spec hfreed]; exact hwf.2⟩
  | true =>
    simp only [↓reduceIte]
    rw [LinkedArrayTree.wellFormed_iff]
    refine ⟨hne', ?_⟩
    rcases hfreed_spec hfreed with ⟨hq_in, hmem_iff⟩
    have hleft := LinkedArrayTree.findLeftDataArray_correct hr ht hk
    exact linksMatch_unlinkBlock (LATNode.allocatedBlocks_pairwise _)
      (LATNode.allocatedBlocks_pairwise _) hq_in hmem_iff hwf.2 hleft.1 hleft.2

/-! ### Exact Combined `findLeft + clear` Cancellation and Deletion Step Bounds -/

/-- Exact cancellation theorem for deletion (`main.tex:266-268`): whenever `2 ≤ r`,
`node : LATNode r α (d' + 1)` satisfies `NonEmptySubtree`, `r ≤ k < r ^ (d' + 2)`,
`(node.deleteNode k).dataFreed = true`, and `findLeftNode` locates a left data array
`some b`, the combined left-search and clear-check steps satisfy
`I_f + I_c ≤ (3 * d' + 2) * r + 1` (i.e. `(3 * h - 4) * r + 1` for `h = d' + 2`). -/
theorem LATNode.findLeft_add_clearSteps_le {r : ℕ} (hr : 2 ≤ r) {α : Type u} :
    {d' : ℕ} → {node : LATNode r α (d' + 1)} → node.NonEmptySubtree →
      {k b : ℕ} → r ≤ k → k < r ^ (d' + 2) →
      (node.deleteNode k).dataFreed = true →
      (LATNode.findLeftNode node (k / r - 1) true).1 = some b →
      (LATNode.findLeftNode node (k / r - 1) true).2 + (node.deleteNode k).clearSteps ≤
        (3 * d' + 2) * r + 1
  | 0, .index children, hne, k, b, hk_lo, hk_hi, hfreed, hfound => by
    have hr0 : 0 < r := by omega
    have hq_pos : 1 ≤ k / r := Nat.div_pos hk_lo hr0
    have hq_lt : k / r < r := by
      rw [Nat.div_lt_iff_lt_mul hr0]; simpa [pow_two] using hk_hi
    have htarget_lt : k / r - 1 < r ^ 1 := by rw [pow_one]; omega
    have htarget_strict : (k / r - 1) + 1 < r ^ 1 := by rw [pow_one]; omega
    rcases LATNode.findLeftNode_true_master hr hne htarget_lt with ⟨hcorr, _, hhi⟩
    rw [hfound, isMaxBlockLe_some_iff] at hcorr
    rcases hcorr with ⟨hb_mem, hb_le, _⟩
    have hf_le : (LATNode.findLeftNode (.index children) (k / r - 1) true).2 ≤ r - b := by
      have hslot := ((hhi htarget_strict).1 b hfound).2
      simp only [pow_zero, Nat.div_one, Nat.mod_one, Nat.sub_self, Nat.mul_zero, zero_add,
        one_mul] at hslot
      exact hslot (Or.inr ⟨trivial, hb_le⟩)
    -- `b ∈ allocatedBlocks` implies `children ⟨b, _⟩ = .ptr _`
    have hb_lt : b < r := by omega
    have hcb : (children ⟨b, hb_lt⟩).isPtr = true := by
      rw [LATNode.mem_allocatedBlocks_index_iff] at hb_mem
      rcases hb_mem with ⟨i, c, rel, hci, hrel, heq⟩
      have hrel0 : rel = 0 := by
        have hlt := c.mem_allocatedBlocks_lt hrel
        simp only [pow_zero, Nat.lt_one_iff] at hlt
        exact hlt
      have hib : i = ⟨b, hb_lt⟩ := Fin.ext (by
        simp only [pow_zero, mul_one, hrel0, add_zero] at heq
        exact heq.symm)
      subst hib
      simp [hci]
    -- Analyze `(LATNode.index children).deleteNode k`
    have hq_mod : (k / r ^ 1) % r = k / r := by rw [pow_one, Nat.mod_eq_of_lt hq_lt]
    rw [LATNode.deleteNode_index] at hfreed ⊢
    simp only [hq_mod, hq_lt, ↓reduceDIte] at hfreed ⊢
    cases hc : children ⟨k / r, hq_lt⟩ with
    | null =>
      rw [hc] at hfreed
      simp [LATChild.elim_null] at hfreed
    | ptr child0 =>
      rw [hc] at hfreed
      simp only [LATChild.elim_ptr] at hfreed ⊢
      have hsub_le : (child0.deleteNode k).clearSteps ≤ r := by
        simpa using (LATNode.deleteNode_steps_le child0 k).2.1
      split
      · dsimp only
        have hne_bq : (⟨b, hb_lt⟩ : Fin r) ≠ ⟨k / r, hq_lt⟩ := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp only at hv; omega
        have hscan_le : (scanUp (fun i : Fin r ↦
            (if i = ⟨k / r, hq_lt⟩ then .null else children i).isPtr)).2 ≤ b + 1 := by
          have hocc : (if (⟨b, hb_lt⟩ : Fin r) = ⟨k / r, hq_lt⟩ then .null
              else children ⟨b, hb_lt⟩).isPtr = true := by
            simp [hne_bq, hcb]
          exact (scanUp_of_exists_true (pred := fun i : Fin r ↦
            (if i = ⟨k / r, hq_lt⟩ then .null else children i).isPtr) hocc).2
        omega
      · dsimp only
        omega
  | d' + 1, .index children, hne, k, b, hk_lo, hk_hi, hfreed, hfound => by
    have hr0 : 0 < r := by omega
    have hpow : 0 < r ^ (d' + 1) := Nat.pow_pos hr0
    have hpow2 : 0 < r ^ (d' + 2) := Nat.pow_pos hr0
    have hne_idx := (LATNode.nonEmptySubtree_index_iff children).mp hne
    have hq_pos : 1 ≤ k / r := Nat.div_pos hk_lo hr0
    have hq_lt : k / r < r ^ (d' + 2) := by
      rw [Nat.div_lt_iff_lt_mul hr0]; simpa [pow_succ] using hk_hi
    have htarget_lt : k / r - 1 < r ^ (d' + 2) := by omega
    have htarget_strict : (k / r - 1) + 1 < r ^ (d' + 2) := by omega
    rcases LATNode.findLeftNode_true_master hr hne htarget_lt with ⟨hcorr, _, hhi⟩
    rw [hfound, isMaxBlockLe_some_iff] at hcorr
    rcases hcorr with ⟨hb_mem, hb_le, _⟩
    set idxVal := k / r ^ (d' + 2) with hidx_def
    have hidx_lt : idxVal < r := by
      rw [hidx_def, Nat.div_lt_iff_lt_mul hpow2]
      simpa [pow_succ, Nat.mul_comm] using hk_hi
    have hidx_mod : (k / r ^ (d' + 2)) % r = idxVal := by
      rw [← hidx_def, Nat.mod_eq_of_lt hidx_lt]
    have hq_div_eq : (k / r) / r ^ (d' + 1) = idxVal := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ', hidx_def]
    have hrem_q_eq : (k / r) % r ^ (d' + 1) = (k % r ^ (d' + 2)) / r := by
      have hdm := Nat.div_add_mod k (r ^ (d' + 2))
      have hpow_eq : r ^ (d' + 2) = r * r ^ (d' + 1) := by rw [pow_succ, Nat.mul_comm]
      have h1 : k / r = r ^ (d' + 1) * idxVal + (k % r ^ (d' + 2)) / r := by
        calc k / r = (r ^ (d' + 2) * idxVal + k % r ^ (d' + 2)) / r := by rw [hidx_def, hdm]
          _ = (r * (r ^ (d' + 1) * idxVal) + k % r ^ (d' + 2)) / r := by rw [hpow_eq]; ring_nf
          _ = r ^ (d' + 1) * idxVal + (k % r ^ (d' + 2)) / r := Nat.mul_add_div hr0 _ _
      have hlt_rem : (k % r ^ (d' + 2)) / r < r ^ (d' + 1) := by
        rw [Nat.div_lt_iff_lt_mul hr0]
        simpa [pow_succ] using Nat.mod_lt k hpow2
      rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_rem]
    set j := b / r ^ (d' + 1) with hj_def
    have hj_le_idx : j ≤ idxVal := by
      rw [hj_def, ← hq_div_eq]
      exact Nat.div_le_div_right (by omega)
    have hj_lt : j < r := by omega
    by_cases hji : j = idxVal
    · -- Subcase A: `b` lies strictly to the left of `k / r` INSIDE child `idxVal`!
      have hb_lt_q : b < k / r := by omega
      have hb_rem_lt : b % r ^ (d' + 1) < (k / r) % r ^ (d' + 1) := by
        have h1 := Nat.div_add_mod b (r ^ (d' + 1))
        have h2 := Nat.div_add_mod (k / r) (r ^ (d' + 1))
        rw [← hj_def, hji] at h1
        rw [hq_div_eq] at h2
        omega
      have hrem_q_pos : 1 ≤ (k / r) % r ^ (d' + 1) :=
        Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hb_rem_lt)
      have hs_eq : (k / r - 1) / r ^ (d' + 1) = idxVal := by
        have h2 := Nat.div_add_mod (k / r) (r ^ (d' + 1))
        rw [hq_div_eq] at h2
        have hsub : k / r - 1 = r ^ (d' + 1) * idxVal + ((k / r) % r ^ (d' + 1) - 1) := by omega
        have hlt' : (k / r) % r ^ (d' + 1) - 1 < r ^ (d' + 1) := by
          have := Nat.mod_lt (k / r) hpow; omega
        rw [hsub, Nat.mul_add_div hpow, Nat.div_eq_of_lt hlt', add_zero]
      have hrem_t_eq : (k / r - 1) % r ^ (d' + 1) = (k % r ^ (d' + 2)) / r - 1 := by
        have h2 := Nat.div_add_mod (k / r) (r ^ (d' + 1))
        rw [hq_div_eq] at h2
        have hsub : k / r - 1 = r ^ (d' + 1) * idxVal + ((k / r) % r ^ (d' + 1) - 1) := by omega
        have hlt' : (k / r) % r ^ (d' + 1) - 1 < r ^ (d' + 1) := by
          have := Nat.mod_lt (k / r) hpow; omega
        rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt', hrem_q_eq]
      -- Unfold `deleteNode` at `idxVal`
      rw [LATNode.deleteNode_index] at hfreed ⊢
      simp only [hidx_mod, hidx_lt, ↓reduceDIte] at hfreed ⊢
      cases hc : children ⟨idxVal, hidx_lt⟩ with
      | null =>
        rw [hc] at hfreed
        simp [LATChild.elim_null] at hfreed
      | ptr child0 =>
        rw [hc] at hfreed
        simp only [LATChild.elim_ptr] at hfreed ⊢
        rw [deleteNode_mod_eq hr0 child0 k] at hfreed ⊢
        have hne0 := hne_idx ⟨idxVal, hidx_lt⟩ child0 hc
        have hk_rem_lo : r ≤ k % r ^ (d' + 2) := by
          have : 1 ≤ (k % r ^ (d' + 2)) / r := by omega
          have hdm := Nat.div_add_mod (k % r ^ (d' + 2)) r
          have hmul : r ≤ r * ((k % r ^ (d' + 2)) / r) := by
            calc r = r * 1 := (Nat.mul_one r).symm
              _ ≤ r * ((k % r ^ (d' + 2)) / r) := Nat.mul_le_mul_left r this
          omega
        have hk_rem_hi : k % r ^ (d' + 2) < r ^ (d' + 2) := Nat.mod_lt k hpow2
        -- `b % r ^ (d' + 1)` is in `child0.allocatedBlocks` and `≠ (k % r ^ (d' + 2)) / r`!
        have hb_rem_in : b % r ^ (d' + 1) ∈ child0.allocatedBlocks := by
          rw [LATNode.mem_allocatedBlocks_index_iff] at hb_mem
          rcases hb_mem with ⟨i, c, rel, hci, hrel, heq⟩
          have hrellt : rel < r ^ (d' + 1) := c.mem_allocatedBlocks_lt hrel
          have hi_val : i.val = idxVal := by
            have h1 : (i.val * r ^ (d' + 1) + rel) / r ^ (d' + 1) = i.val := by
              rw [Nat.mul_comm, Nat.mul_add_div hpow, Nat.div_eq_of_lt hrellt, add_zero]
            rw [← h1, ← heq, ← hj_def, hji]
          have hfin : i = ⟨idxVal, hidx_lt⟩ := Fin.ext hi_val
          subst hfin
          rw [hc] at hci
          cases hci
          have hmod_rel : b % r ^ (d' + 1) = rel := by
            rw [heq, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hrellt]
          rwa [hmod_rel]
        have hfreed0 : (child0.deleteNode (k % r ^ (d' + 2))).dataFreed = true := by
          split at hfreed <;> exact hfreed
        have hinv0 := LATNode.deleteNode_inv hr0 hne0.2 hk_rem_hi
        have hsub_still : b % r ^ (d' + 1) ∈
            (child0.deleteNode (k % r ^ (d' + 2))).node.allocatedBlocks := by
          have hiff := (hinv0.2.2.2.1 hfreed0).2 (b % r ^ (d' + 1))
          exact hiff.mpr ⟨hb_rem_in, by omega⟩
        have hsub_be_false : (child0.deleteNode (k % r ^ (d' + 2))).becameEmpty = false := by
          cases hbe : (child0.deleteNode (k % r ^ (d' + 2))).becameEmpty with
          | false => rfl
          | true =>
            exfalso
            have hnodata := hinv0.2.1 hbe
            have hne_nil : (child0.deleteNode (k % r ^ (d' + 2))).node.allocatedBlocks ≠ [] :=
              List.ne_nil_of_mem hsub_still
            exact hnodata ((LATNode.allocatedBlocks_ne_nil_iff hinv0.1).mp hne_nil)
        simp only [hsub_be_false, Bool.false_eq_true, ↓reduceIte]
        -- Also `findLeftNode` on `child0` succeeds with `some b_sub`!
        have hsub_target_lt : (k % r ^ (d' + 2)) / r - 1 < r ^ (d' + 1) := by
          have := Nat.mod_lt (k / r) hpow; omega
        have hsub_corr := (LATNode.findLeftNode_true_master hr hne0.2 hsub_target_lt).1
        cases hsub_f : (LATNode.findLeftNode child0 ((k % r ^ (d' + 2)) / r - 1) true).1 with
        | none =>
          exfalso
          rw [hsub_f, isMaxBlockLe_none_iff] at hsub_corr
          have hgt := hsub_corr (b % r ^ (d' + 1)) hb_rem_in
          omega
        | some b_sub =>
          -- `findLeftNode` at `node` immediately returns from slot `idxVal`!
          have hf_eq : (LATNode.findLeftNode (.index children) (k / r - 1) true).2 =
              (LATNode.findLeftNode child0 ((k % r ^ (d' + 2)) / r - 1) true).2 + 1 := by
            rw [LATNode.findLeftNode_succ]
            have hs_mod : (k / r - 1) / r ^ (d' + 1) % r = idxVal := by
              rw [hs_eq, Nat.mod_eq_of_lt hidx_lt]
            simp only [↓reduceIte, hs_mod, hidx_lt, ↓reduceDIte, hrem_t_eq]
            have htop : (LATChild.elim (none, 1) (fun child ↦
                let res := child.findLeftNode ((k % r ^ (d' + 2)) / r - 1) true
                (Option.map (fun rel ↦ idxVal * r ^ (d' + 1) + rel) res.1, res.2 + 1))
                (children ⟨idxVal, hidx_lt⟩)).1 = some (idxVal * r ^ (d' + 1) + b_sub) := by
              simp [hc, hsub_f]
            rw [scanDown_of_top_some hidx_lt true htop]
            simp [hc]
          rw [hf_eq]
          change (LATNode.findLeftNode child0 ((k % r ^ (d' + 2)) / r - 1) true).2 + 1 +
              (child0.deleteNode (k % r ^ (d' + 2))).clearSteps ≤ (3 * (d' + 1) + 2) * r + 1
          have hih :=
            LATNode.findLeft_add_clearSteps_le hr hne0.2 hk_rem_lo hk_rem_hi hfreed0 hsub_f
          have h1 : (3 * (d' + 1) + 2) * r + 1 = (3 * d' + 2) * r + 1 + 3 * r := by ring
          omega
    · -- Subcase B: `j < idxVal`! Use slot cancellation `((2d'+3)r - j) + ((d'+2)r + j + 1)`!
      have hj_lt_idx : j < idxVal := by omega
      have hcond : b / r ^ (d' + 1) < (k / r - 1) / r ^ (d' + 1) ∨
          ((k / r - 1) % r ^ (d' + 1) = r ^ (d' + 1) - 1 ∧
            b / r ^ (d' + 1) ≤ (k / r - 1) / r ^ (d' + 1)) := by
        by_cases hrem0 : (k / r) % r ^ (d' + 1) = 0
        · right
          have h2 := Nat.div_add_mod (k / r) (r ^ (d' + 1))
          rw [hq_div_eq, hrem0, add_zero] at h2
          have hidx_pos : 1 ≤ idxVal :=
            Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le j) hj_lt_idx)
          have hsub : k / r - 1 = r ^ (d' + 1) * (idxVal - 1) + (r ^ (d' + 1) - 1) := by
            have h1 : r ^ (d' + 1) * idxVal = r ^ (d' + 1) * (idxVal - 1) + r ^ (d' + 1) := by
              have := Nat.sub_add_cancel hidx_pos
              calc r ^ (d' + 1) * idxVal = r ^ (d' + 1) * (idxVal - 1 + 1) := by rw [this]
                _ = r ^ (d' + 1) * (idxVal - 1) + r ^ (d' + 1) := by ring
            omega
          have hs_eq : (k / r - 1) / r ^ (d' + 1) = idxVal - 1 := by
            rw [hsub, Nat.mul_add_div hpow, Nat.div_eq_of_lt (by omega), add_zero]
          have hr_eq : (k / r - 1) % r ^ (d' + 1) = r ^ (d' + 1) - 1 := by
            rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          exact ⟨hr_eq, by rw [hs_eq, ← hj_def]; omega⟩
        · left
          have h2 := Nat.div_add_mod (k / r) (r ^ (d' + 1))
          rw [hq_div_eq] at h2
          have hrem_pos : 1 ≤ (k / r) % r ^ (d' + 1) := Nat.pos_of_ne_zero hrem0
          have hsub : k / r - 1 = r ^ (d' + 1) * idxVal + ((k / r) % r ^ (d' + 1) - 1) := by omega
          have hlt' : (k / r) % r ^ (d' + 1) - 1 < r ^ (d' + 1) := by
            have := Nat.mod_lt (k / r) hpow; omega
          have hs_eq : (k / r - 1) / r ^ (d' + 1) = idxVal := by
            rw [hsub, Nat.mul_add_div hpow, Nat.div_eq_of_lt hlt', add_zero]
          rw [hs_eq, ← hj_def]
          exact hj_lt_idx
      have hf_le : (LATNode.findLeftNode (.index children) (k / r - 1) true).2 ≤
          (2 * (d' + 1) + 1) * r - j :=
        ((hhi htarget_strict).1 b hfound).2 hcond
      -- Slot `j` is non-null in `children`!
      have hcj : (children ⟨j, hj_lt⟩).isPtr = true := by
        rw [LATNode.mem_allocatedBlocks_index_iff] at hb_mem
        rcases hb_mem with ⟨i, c, rel, hci, hrel, heq⟩
        have hrellt : rel < r ^ (d' + 1) := c.mem_allocatedBlocks_lt hrel
        have hi_val : i.val = j := by
          have h1 : (i.val * r ^ (d' + 1) + rel) / r ^ (d' + 1) = i.val := by
            rw [Nat.mul_comm, Nat.mul_add_div hpow, Nat.div_eq_of_lt hrellt, add_zero]
          rw [← h1, ← heq, ← hj_def]
        have hfin : i = ⟨j, hj_lt⟩ := Fin.ext hi_val
        subst hfin
        simp [hci]
      -- Unfold `deleteNode` at `idxVal`
      rw [LATNode.deleteNode_index] at hfreed ⊢
      simp only [hidx_mod, hidx_lt, ↓reduceDIte] at hfreed ⊢
      cases hc : children ⟨idxVal, hidx_lt⟩ with
      | null =>
        rw [hc] at hfreed
        simp [LATChild.elim_null] at hfreed
      | ptr child0 =>
        rw [hc] at hfreed
        simp only [LATChild.elim_ptr] at hfreed ⊢
        have hsub_le : (child0.deleteNode k).clearSteps ≤ (d' + 2) * r :=
          (LATNode.deleteNode_steps_le child0 k).2.1
        have hsum_id : (2 * (d' + 1) + 1) * r + (d' + 2) * r = (3 * (d' + 1) + 2) * r := by ring
        split
        · dsimp only
          have hne_ji : (⟨j, hj_lt⟩ : Fin r) ≠ ⟨idxVal, hidx_lt⟩ := fun h ↦ by
            have hv := congrArg Fin.val h; dsimp only at hv; omega
          have hocc : (if (⟨j, hj_lt⟩ : Fin r) = ⟨idxVal, hidx_lt⟩ then .null
              else children ⟨j, hj_lt⟩).isPtr = true := by
            simp [hne_ji, hcj]
          have hscan_le := (scanUp_of_exists_true (pred := fun i : Fin r ↦
            (if i = ⟨idxVal, hidx_lt⟩ then .null else children i).isPtr) hocc).2
          dsimp only at hscan_le
          have hj_le_big : j ≤ (2 * (d' + 1) + 1) * r := by nlinarith
          have hsub_add : (2 * (d' + 1) + 1) * r - j + j = (2 * (d' + 1) + 1) * r :=
            Nat.sub_add_cancel hj_le_big
          omega
        · dsimp only
          have hf_le' : (LATNode.findLeftNode (.index children) (k / r - 1) true).2 ≤
              (2 * (d' + 1) + 1) * r := Nat.le_trans hf_le (Nat.sub_le _ _)
          omega
termination_by d' _ _ _ _ _ _ _ _ => d'

/-- Sharper worst-case deletion bound `I_d ≤ 3hr - 4r + h + 1`: holds whenever `2 ≤ r`,
`t.WellFormed`, `k < maxSize r t.height`, and EITHER `3 ≤ t.height` (`2 ≤ d`) OR a left data
array exists for `k` (`main.tex:266-268`). -/
theorem LinkedArrayTree.deleteSteps_le_sharp {r d' : ℕ} (hr : 2 ≤ r) {α : Type u}
    {t : LinkedArrayTree r (d' + 1) α} (ht : t.WellFormed) {k : ℕ}
    (hk : k < maxSize r t.height)
    (hcase : 1 ≤ d' ∨ (t.findLeftDataArray k).1.isSome = true) :
    t.deleteSteps k ≤ 3 * t.height * r - 4 * r + t.height + 1 := by
  have hr0 : 0 < r := by omega
  have hwf := (LinkedArrayTree.wellFormed_iff t).mp ht
  have hk_pow : k < r ^ (d' + 2) := by simpa [LinkedArrayTree.height_eq, maxSize_eq_pow] using hk
  rcases LATNode.deleteNode_steps_le t.root k with ⟨hss, hcs, hnf⟩
  unfold LinkedArrayTree.deleteSteps LinkedArrayTree.deleteWithSteps
  dsimp only
  rw [LinkedArrayTree.height_eq]
  change _ ≤ 3 * (d' + 2) * r - 4 * r + (d' + 2) + 1
  have hss' : (t.root.deleteNode k).searchSteps ≤ d' + 2 := hss
  have hcs' : (t.root.deleteNode k).clearSteps ≤ (d' + 2) * r := hcs
  cases hfreed : (t.root.deleteNode k).dataFreed with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hc_r := (hnf hfreed).1
    have h4r : 4 * r ≤ 3 * (d' + 2) * r := by nlinarith
    have hge_r : r ≤ 3 * (d' + 2) * r - 4 * r := by
      have : 3 * (d' + 2) * r = (3 * d' + 6) * r := by ring
      have : 5 * r ≤ (3 * d' + 6) * r := by nlinarith
      omega
    omega
  | true =>
    simp only [↓reduceIte]
    rw [LinkedArrayTree.findLeftDataArray_succ] at hcase ⊢
    by_cases hklt : k < r
    · simp only [hklt, ↓reduceIte] at hcase ⊢
      have hd1 : 1 ≤ d' := hcase.resolve_right (by simp)
      have h4r : 4 * r ≤ 3 * (d' + 2) * r := by nlinarith
      have hcmp : (d' + 2) * r ≤ 3 * (d' + 2) * r - 4 * r := by
        have h1 : 3 * (d' + 2) * r - 4 * r = (3 * d' + 2) * r := by
          have : 3 * (d' + 2) * r = (3 * d' + 2) * r + 4 * r := by ring
          omega
        rw [h1]
        exact Nat.mul_le_mul_right r (by omega)
      omega
    · simp only [hklt, ↓reduceIte] at hcase ⊢
      have hkge : r ≤ k := by omega
      have htarget_eq : leftSearchKey r k / r = k / r - 1 := leftSearchKey_div hr0 hkge
      rw [htarget_eq] at hcase ⊢
      cases hfound : (LATNode.findLeftNode t.root (k / r - 1) true).1 with
      | some b =>
        have hcancel := LATNode.findLeft_add_clearSteps_le hr hwf.1 hkge hk_pow hfreed hfound
        have hcoef : 3 * (d' + 2) * r - 4 * r = (3 * d' + 2) * r := by
          have : 3 * (d' + 2) * r = (3 * d' + 2) * r + 4 * r := by ring
          omega
        omega
      | none =>
        have hd1 : 1 ≤ d' := hcase.resolve_right (by simp [hfound])
        have hq_pos : 1 ≤ k / r := Nat.div_pos hkge hr0
        have hq_lt : k / r < r ^ (d' + 1) := by
          rw [Nat.div_lt_iff_lt_mul hr0]; simpa [pow_succ] using hk_pow
        have htarget_lt : k / r - 1 < r ^ (d' + 1) := by omega
        have htarget_strict : (k / r - 1) + 1 < r ^ (d' + 1) := by omega
        have hf_none := ((LATNode.findLeftNode_true_master hr hwf.1 htarget_lt).2.2
          htarget_strict).2 hfound
        have hcoef : 3 * (d' + 2) * r - 4 * r = (3 * d' + 2) * r := by
          have : 3 * (d' + 2) * r = (3 * d' + 2) * r + 4 * r := by ring
          omega
        have hcmp : (d' + 1) * r + (d' + 2) * r ≤ (3 * d' + 2) * r := by
          have h1 : (d' + 1) * r + (d' + 2) * r = (2 * d' + 3) * r := by ring
          rw [h1]
          exact Nat.mul_le_mul_right r (by omega)
        omega

/-- Universal paper bound `I_d ≤ 3 * h * r - 2 * r + h + 1` (`main.tex:270`): holds
unconditionally for ALL `2 ≤ r`, ALL heights `h = d + 1 ≥ 1`, any well-formed LAT `t`, and
any key `k < maxSize r t.height`. -/
theorem LinkedArrayTree.deleteSteps_le_paper_bound {r d : ℕ} (hr : 2 ≤ r) {α : Type u}
    {t : LinkedArrayTree r d α} (ht : t.WellFormed) {k : ℕ}
    (hk : k < maxSize r t.height) :
    t.deleteSteps k ≤ 3 * t.height * r - 2 * r + t.height + 1 := by
  have hr0 : 0 < r := by omega
  have hwf := (LinkedArrayTree.wellFormed_iff t).mp ht
  rcases LATNode.deleteNode_steps_le t.root k with ⟨hss, hcs, _⟩
  cases d with
  | zero =>
    unfold LinkedArrayTree.deleteSteps LinkedArrayTree.deleteWithSteps
    dsimp only
    simp only [LinkedArrayTree.findLeftDataArray_zero, LinkedArrayTree.height_eq]
    have h1 : 3 * (0 + 1) * r - 2 * r = r := by omega
    split <;> omega
  | succ d' =>
    have hk_pow : k < r ^ (d' + 2) := by
      simpa [LinkedArrayTree.height_eq, maxSize_eq_pow] using hk
    have hcoef : 3 * (d' + 2) * r - 2 * r = (3 * d' + 4) * r := by
      have : 3 * (d' + 2) * r = (3 * d' + 4) * r + 2 * r := by ring
      omega
    cases hfound : (t.findLeftDataArray k).1 with
    | some b =>
      have hsharp := LinkedArrayTree.deleteSteps_le_sharp hr ht hk (Or.inr (by simp [hfound]))
      rw [LinkedArrayTree.height_eq] at hsharp ⊢
      have h4le : 3 * (d' + 2) * r - 4 * r ≤ 3 * (d' + 2) * r - 2 * r :=
        Nat.sub_le_sub_left (by omega) _
      omega
    | none =>
      unfold LinkedArrayTree.deleteSteps LinkedArrayTree.deleteWithSteps
      dsimp only
      rw [LinkedArrayTree.height_eq]
      change _ ≤ 3 * (d' + 2) * r - 2 * r + (d' + 2) + 1
      have hss' : (t.root.deleteNode k).searchSteps ≤ d' + 2 := hss
      have hcs' : (t.root.deleteNode k).clearSteps ≤ (d' + 2) * r := hcs
      cases hfreed : (t.root.deleteNode k).dataFreed with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hcmp : (d' + 2) * r ≤ (3 * d' + 4) * r := Nat.mul_le_mul_right r (by omega)
        omega
      | true =>
        simp only [↓reduceIte]
        have hf_le : (t.findLeftDataArray k).2 ≤ (d' + 1) * r := by
          rw [LinkedArrayTree.findLeftDataArray_succ] at hfound ⊢
          by_cases hklt : k < r
          · simp [hklt]
          · simp only [hklt, ↓reduceIte] at hfound ⊢
            have hkge : r ≤ k := by omega
            have hq_pos : 1 ≤ k / r := Nat.div_pos hkge hr0
            have hq_lt : k / r < r ^ (d' + 1) := by
              rw [Nat.div_lt_iff_lt_mul hr0]; simpa [pow_succ] using hk_pow
            have htarget_eq : leftSearchKey r k / r = k / r - 1 := leftSearchKey_div hr0 hkge
            rw [htarget_eq] at hfound ⊢
            have htarget_lt : k / r - 1 < r ^ (d' + 1) := by omega
            have htarget_strict : (k / r - 1) + 1 < r ^ (d' + 1) := by omega
            have hnone := ((LATNode.findLeftNode_true_master hr hwf.1 htarget_lt).2.2
              htarget_strict).2 hfound
            omega
        have hcmp : (d' + 1) * r + (d' + 2) * r ≤ (3 * d' + 4) * r := by
          have : (d' + 1) * r + (d' + 2) * r = (2 * d' + 3) * r := by ring
          rw [this]
          exact Nat.mul_le_mul_right r (by omega)
        omega

/-- Uniform linear-in-height upper bound `I_d ≤ (3 * r + 1) * h` valid for all `2 ≤ r` and all
heights `h = d + 1 ≥ 1`. -/
theorem LinkedArrayTree.deleteSteps_le_linear {r d : ℕ} (hr : 2 ≤ r) {α : Type u}
    {t : LinkedArrayTree r d α} (ht : t.WellFormed) {k : ℕ}
    (hk : k < maxSize r t.height) :
    t.deleteSteps k ≤ (3 * r + 1) * t.height := by
  have hp := LinkedArrayTree.deleteSteps_le_paper_bound hr ht hk
  have h2r : 2 * r ≤ 3 * t.height * r := by
    have hh : 1 ≤ t.height := by rw [LinkedArrayTree.height_eq]; omega
    nlinarith
  have h1 : 3 * t.height * r - 2 * r + t.height + 1 ≤ (3 * r + 1) * t.height := by
    have heq : (3 * r + 1) * t.height = 3 * t.height * r + t.height := by ring
    omega
  exact Nat.le_trans hp h1

end

end Papers.arxiv_2504_00828

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michaël Cadilhac, Guillermo A. Pérez,
   "Acacia-Bonsai: A Modern Implementation of Downset-Based LTL Realizability",
   arXiv:2204.06079, https://arxiv.org/abs/2204.06079. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Computability.Automata.SafraTree
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Safra Tree Lookup and Step-Level Tracking Lemmas

Auxiliary subtree lookup (`nodeOf?`, `nodeOf?_mk`, `containsName_eq_nodeOf?_isSome`,
`childrenUnionOf`, `childrenOf`) and six-step structural
tracking lemmas (`unmark`, `spawnAux`, `powersetStep`, `removeStates`, `horizontalMerge`,
`pruneEmpty`, `verticalMerge`) for `Computability.SafraNode` and `Computability.SafraTree`.

All proofs in this module use only standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2204_06079

open Computability

/-! ## Structural Node-Lookup API on `SafraNode` -/

section NodeLookup

variable {Q : Type*}

/-- Internal tracking helper `mem_foldl_union` for Safra determinization. -/
theorem mem_foldl_union [DecidableEq Q] (cs : List (SafraNode Q)) (q : Q) :
    q ∈ cs.foldl (fun acc d ↦ acc ∪ d.label) ∅ ↔ ∃ d ∈ cs, q ∈ d.label := by
  simpa [SafraNode.childrenUnion_mk] using
    (@SafraNode.mem_childrenUnion_iff Q _ ⟨0, ∅, false, cs⟩ q)

private theorem foldl_union_eq_biUnion [DecidableEq Q] (cs : List (SafraNode Q)) :
    cs.foldl (fun acc d ↦ acc ∪ d.label) ∅ = cs.toFinset.biUnion SafraNode.label := by
  ext q; simp [mem_foldl_union]

mutual
/-- Internal tracking helper `nodeOf?` for Safra determinization. -/
def nodeOf? : SafraNode Q → ℕ → Option (SafraNode Q)
  | ⟨n, l, m, cs⟩, j => if n = j then some ⟨n, l, m, cs⟩ else nodeOfList? j cs

private def nodeOfList? (j : ℕ) : List (SafraNode Q) → Option (SafraNode Q)
  | [] => none
  | c :: cs => match nodeOf? c j with | some u => some u | none => nodeOfList? j cs
end

private theorem nodeOfList?_eq (j : ℕ) (cs : List (SafraNode Q)) :
    nodeOfList? j cs = cs.findSome? (fun c ↦ nodeOf? c j) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [nodeOfList?, List.findSome?_cons, ih]
    cases nodeOf? c j <;> rfl

/-- Internal tracking helper `nodeOf?_mk` for Safra determinization. -/
theorem nodeOf?_mk (n : ℕ) (l : Finset Q) (m : Bool) (cs : List (SafraNode Q))
    (j : ℕ) :
    nodeOf? (⟨n, l, m, cs⟩ : SafraNode Q) j =
      if n = j then some ⟨n, l, m, cs⟩ else cs.findSome? (fun c ↦ nodeOf? c j) := by
  rw [nodeOf?, nodeOfList?_eq]

/-- Internal tracking helper `nodeOf?_isSome_iff` for Safra determinization. -/
theorem nodeOf?_isSome_iff (t : SafraNode Q) (j : ℕ) :
    (nodeOf? t j).isSome ↔ j ∈ t.names := by
  induction t using SafraNode.induction_on with
  | mk n l m cs ih =>
    rw [nodeOf?_mk, SafraNode.names_mk, List.mem_cons]
    by_cases h : n = j
    · simp [h]
    · simp only [h, ↓reduceIte, List.mem_flatMap, eq_comm (a := j), false_or]
      induction cs with
      | nil => simp
      | cons c cs ihcs =>
        simp only [List.findSome?_cons, List.mem_cons, exists_eq_or_imp]
        cases hfc : nodeOf? c j with
        | some u =>
          have hmem : j ∈ c.names := (ih c List.mem_cons_self).mp (by simp [hfc])
          simp [hmem]
        | none =>
          have hnot : j ∉ c.names := fun hmem ↦ by
            have := (ih c List.mem_cons_self).mpr hmem
            simp [hfc] at this
          simpa [hnot] using ihcs (fun c' hc' ↦ ih c' (List.mem_cons_of_mem c hc'))

private theorem nodeOf?_none_of_not_mem {t : SafraNode Q} {j : ℕ} (hj : j ∉ t.names) :
    nodeOf? t j = none :=
  Option.not_isSome_iff_eq_none.mp (mt (nodeOf?_isSome_iff t j).mp hj)

/-- Internal tracking helper `nodeOf?_self` for Safra determinization. -/
theorem nodeOf?_self (t : SafraNode Q) : nodeOf? t t.name = some t := by
  cases t; simp [nodeOf?_mk]

/-- Internal tracking helper `containsName_eq_nodeOf?_isSome` for Safra determinization. -/
theorem containsName_eq_nodeOf?_isSome (t : SafraNode Q) (j : ℕ) :
    t.containsName j = (nodeOf? t j).isSome := by
  rw [Bool.eq_iff_iff, SafraNode.containsName_eq_true_iff, nodeOf?_isSome_iff]

/-- Internal tracking helper `labelOf_eq_nodeOf?` for Safra determinization. -/
theorem labelOf_eq_nodeOf? (t : SafraNode Q) (j : ℕ) :
    t.labelOf j = match nodeOf? t j with | some u => u.label | none => ∅ := by
  induction t using SafraNode.induction_on with
  | mk n l m cs ih =>
    rw [SafraNode.labelOf_def, nodeOf?_mk]
    by_cases h : n = j
    · simp [h]
    · simp only [h, ↓reduceIte]
      induction cs with
      | nil => simp
      | cons c cs ihcs =>
        simp only [List.find?_cons, List.findSome?_cons]
        have hc := containsName_eq_nodeOf?_isSome c j
        cases hnc : nodeOf? c j with
        | some u =>
          have hcn : c.containsName j = true := by simp [hc, hnc]
          simp only [hcn, ih c List.mem_cons_self, hnc]
        | none =>
          have hcn : c.containsName j = false := by simp [hc, hnc]
          simp only [hcn]
          exact ihcs (fun c' hc' ↦ ih c' (List.mem_cons_of_mem c hc'))

/-- Internal tracking helper `isMarked_eq_nodeOf?` for Safra determinization. -/
theorem isMarked_eq_nodeOf? (t : SafraNode Q) (j : ℕ) :
    t.isMarked j = match nodeOf? t j with | some u => u.marked | none => false := by
  induction t using SafraNode.induction_on with
  | mk n l m cs ih =>
    rw [SafraNode.isMarked_def, nodeOf?_mk]
    by_cases h : n = j
    · simp [h]
    · simp only [h, ↓reduceIte]
      induction cs with
      | nil => simp
      | cons c cs ihcs =>
        simp only [List.find?_cons, List.findSome?_cons]
        have hc := containsName_eq_nodeOf?_isSome c j
        cases hnc : nodeOf? c j with
        | some u =>
          have hcn : c.containsName j = true := by simp [hc, hnc]
          simp only [hcn, ih c List.mem_cons_self, hnc]
        | none =>
          have hcn : c.containsName j = false := by simp [hc, hnc]
          simp only [hcn]
          exact ihcs (fun c' hc' ↦ ih c' (List.mem_cons_of_mem c hc'))

private theorem nodup_mem_flatMap {α β : Type*} {f : α → List β} {l : List α}
    (h : (l.flatMap f).Nodup) {x : α} (hx : x ∈ l) : (f x).Nodup := by
  induction l with
  | nil => simp at hx
  | cons a rest ih =>
    rw [List.flatMap_cons, List.nodup_append] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact ih h.2.1 hx

/-- Internal tracking helper `nodeOf?_spec` for Safra determinization. -/
theorem nodeOf?_spec {t u : SafraNode Q} {j : ℕ} (h : nodeOf? t j = some u) :
    u.name = j ∧ (∀ M [DecidableEq Q], t.IsWellFormed M → u.IsWellFormed M) ∧
      (t.names.Nodup → u.names.Nodup) := by
  induction t using SafraNode.induction_on with
  | mk n l m cs ih =>
    rw [nodeOf?_mk] at h
    by_cases hnj : n = j
    · rcases hnj with rfl
      simp only [↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨rfl, fun _ _ hw ↦ hw, id⟩
    · simp only [hnj, ↓reduceIte] at h
      obtain ⟨c, hcmem, hcu⟩ := List.exists_of_findSome?_eq_some h
      rcases ih c hcmem hcu with ⟨h1, h2, h3⟩
      refine ⟨h1, fun M _ hw ↦ ?_, fun hnd ↦ ?_⟩
      · rw [SafraNode.isWellFormed_iff] at hw
        exact h2 M (hw.2.2.2.2.2.2 c hcmem)
      · rw [SafraNode.names_mk, List.nodup_cons] at hnd
        exact h3 (nodup_mem_flatMap hnd.2 hcmem)

private theorem findSome?_nodeOf?_of_pw {cs : List (SafraNode Q)}
    (hpw : cs.Pairwise (fun a b ↦ List.Disjoint a.names b.names))
    {a : SafraNode Q} (ha : a ∈ cs) {k : ℕ} (hk : k ∈ a.names) :
    cs.findSome? (fun x ↦ nodeOf? x k) = nodeOf? a k := by
  induction cs with
  | nil => simp at ha
  | cons x rest ih =>
    simp only [List.findSome?_cons]
    rw [List.mem_cons] at ha
    rw [List.pairwise_cons] at hpw
    rcases ha with rfl | hrest
    · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp ((nodeOf?_isSome_iff a k).mpr hk)
      rw [hu]
    · have hdisj : k ∉ x.names := fun hkx ↦ hpw.1 a hrest hkx hk
      rw [nodeOf?_none_of_not_mem hdisj]
      exact ih hpw.2 hrest

/-- Internal tracking helper `nodeOf?_mem_children` for Safra determinization. -/
theorem nodeOf?_mem_children {t u : SafraNode Q} {j : ℕ}
    (hnd : t.names.Nodup) (h : nodeOf? t j = some u) (c : SafraNode Q) (hc : c ∈ u.children) :
    nodeOf? t c.name = some c := by
  induction t using SafraNode.induction_on with
  | mk n l m cs ih =>
    rw [nodeOf?_mk] at h
    rw [SafraNode.names_mk, List.nodup_cons] at hnd
    have hpw : cs.Pairwise (fun a b ↦ List.Disjoint a.names b.names) :=
      (List.nodup_flatMap.mp hnd.2).2
    by_cases hnj : n = j
    · rcases hnj with rfl
      simp only [↓reduceIte, Option.some.injEq] at h
      subst h
      rw [nodeOf?_mk]
      have hne : n ≠ c.name := fun heq ↦
        hnd.1 (heq ▸ List.mem_flatMap.mpr ⟨c, hc, SafraNode.name_mem_names c⟩)
      simp only [hne, ↓reduceIte]
      rw [findSome?_nodeOf?_of_pw hpw hc (SafraNode.name_mem_names c), nodeOf?_self]
    · simp only [hnj, ↓reduceIte] at h
      obtain ⟨a, hamem, hau⟩ := List.exists_of_findSome?_eq_some h
      have hand : a.names.Nodup := nodup_mem_flatMap hnd.2 hamem
      have hac := ih a hamem hand hau
      have hcn_mem : c.name ∈ a.names := (nodeOf?_isSome_iff a c.name).mp (by simp [hac])
      have hne : n ≠ c.name := fun heq ↦
        hnd.1 (heq ▸ List.mem_flatMap.mpr ⟨a, hamem, hcn_mem⟩)
      rw [nodeOf?_mk]
      simp only [hne, ↓reduceIte]
      rw [findSome?_nodeOf?_of_pw hpw hamem hcn_mem, hac]

/-- Internal tracking helper `childrenUnionOf` for Safra determinization. -/
def childrenUnionOf [Fintype Q] [DecidableEq Q] (T : SafraTree Q) (j : ℕ) : Finset Q :=
  match T.root? with
  | none => ∅
  | some t => match nodeOf? t j with | none => ∅ | some u => u.childrenUnion

/-- Internal tracking helper `childrenOf` for Safra determinization. -/
def childrenOf [Fintype Q] [DecidableEq Q] (T : SafraTree Q) (j : ℕ) :
    List (SafraNode Q) :=
  match T.root? with
  | none => []
  | some t => match nodeOf? t j with | none => [] | some u => u.children

/-- Unfolding equation for `childrenUnionOf`. -/
theorem childrenUnionOf_def [Fintype Q] [DecidableEq Q] (T : SafraTree Q) (j : ℕ) :
    childrenUnionOf T j =
      match T.root? with
      | none => ∅
      | some t => match nodeOf? t j with | none => ∅ | some u => u.childrenUnion := by
  unfold childrenUnionOf; rfl

/-- Unfolding equation for `childrenOf`. -/
theorem childrenOf_def [Fintype Q] [DecidableEq Q] (T : SafraTree Q) (j : ℕ) :
    childrenOf T j =
      match T.root? with
      | none => []
      | some t => match nodeOf? t j with | none => [] | some u => u.children := by
  unfold childrenOf; rfl

/-- Internal tracking helper `labelOf_tree_eq` for Safra determinization. -/
theorem labelOf_tree_eq [Fintype Q] [DecidableEq Q] (T : SafraTree Q) (j : ℕ) :
    T.labelOf j = match T.root? with
      | none => ∅
      | some t => match nodeOf? t j with | none => ∅ | some u => u.label := by
  rw [SafraTree.labelOf_def]
  cases T.root? with
  | none => simp
  | some t => simp only [labelOf_eq_nodeOf?]; cases nodeOf? t j <;> rfl

/-- Internal tracking helper `containsName_tree_eq` for Safra determinization. -/
theorem containsName_tree_eq [Fintype Q] [DecidableEq Q] (T : SafraTree Q) (j : ℕ) :
    T.containsName j = match T.root? with
      | none => false
      | some t => (nodeOf? t j).isSome := by
  rw [SafraTree.containsName_def]
  cases T.root? <;> simp [containsName_eq_nodeOf?_isSome]

/-- Internal tracking helper `isMarked_tree_eq` for Safra determinization. -/
theorem isMarked_tree_eq [Fintype Q] [DecidableEq Q] (T : SafraTree Q) (j : ℕ) :
    T.isMarked j = match T.root? with
      | none => false
      | some t => match nodeOf? t j with | none => false | some u => u.marked := by
  rw [SafraTree.isMarked_def]
  cases T.root? with
  | none => simp
  | some t => simp only [isMarked_eq_nodeOf?]; cases nodeOf? t j <;> rfl

end NodeLookup

/-! ## Step-Level Node Tracking for `SafraNode` Operations -/

section StepTracking

variable {Q : Type*}

/-- Internal tracking helper `AllMarkedFalse` for Safra determinization. -/
def AllMarkedFalse : SafraNode Q → Prop
  | ⟨_, _, m, cs⟩ => m = false ∧ ∀ c ∈ cs, AllMarkedFalse c

/-- Internal tracking helper `ChildSubset` for Safra determinization. -/
def ChildSubset : SafraNode Q → Prop
  | ⟨_, l, _, cs⟩ => (∀ c ∈ cs, c.label ⊆ l) ∧ ∀ c ∈ cs, ChildSubset c

/-- Internal tracking helper `allMarkedFalse_iff` for Safra determinization. -/
theorem allMarkedFalse_iff {t : SafraNode Q} :
    AllMarkedFalse t ↔ t.marked = false ∧ ∀ c ∈ t.children, AllMarkedFalse c := by
  cases t; rw [AllMarkedFalse]

/-- Internal tracking helper `childSubset_iff` for Safra determinization. -/
theorem childSubset_iff {t : SafraNode Q} :
    ChildSubset t ↔ (∀ c ∈ t.children, c.label ⊆ t.label) ∧ ∀ c ∈ t.children, ChildSubset c := by
  cases t; rw [ChildSubset]

/-- Internal tracking helper `childSubset_of_isWellFormed` for Safra determinization. -/
theorem childSubset_of_isWellFormed [DecidableEq Q] {M : ℕ} {t : SafraNode Q}
    (hw : t.IsWellFormed M) : ChildSubset t := by
  induction t using SafraNode.induction_on with
  | mk n l m cs ih =>
    rw [SafraNode.isWellFormed_iff] at hw
    refine childSubset_iff.mpr ⟨fun c hc ↦ ?_, fun c hc ↦ ih c hc (hw.2.2.2.2.2.2 c hc)⟩
    intro q hq
    exact hw.2.2.2.2.1.subset (SafraNode.mem_childrenUnion_iff.mpr ⟨c, hc, hq⟩)

private theorem nodeOf?_childSubset {t u : SafraNode Q} {j : ℕ} (hcs : ChildSubset t)
    (h : nodeOf? t j = some u) : ChildSubset u := by
  induction t using SafraNode.induction_on with
  | mk n l m cs ih =>
    rw [nodeOf?_mk] at h
    by_cases hnj : n = j
    · rcases hnj with rfl; simp only [↓reduceIte, Option.some.injEq] at h; subst h; exact hcs
    · simp only [hnj, ↓reduceIte] at h
      obtain ⟨c, hcmem, hcu⟩ := List.exists_of_findSome?_eq_some h
      exact ih c hcmem ((childSubset_iff.mp hcs).2 c hcmem) hcu

private theorem childSubset_empty_subtree {t u : SafraNode Q} {j : ℕ} (hcs : ChildSubset t)
    (hl : t.label = ∅) (h : nodeOf? t j = some u) : u.label = ∅ := by
  induction t using SafraNode.induction_on with
  | mk n l m cs ih =>
    rw [nodeOf?_mk] at h
    by_cases hnj : n = j
    · rcases hnj with rfl; simp only [↓reduceIte, Option.some.injEq] at h; subst h; exact hl
    · simp only [hnj, ↓reduceIte] at h
      obtain ⟨c, hcmem, hcu⟩ := List.exists_of_findSome?_eq_some h
      have hcs' := childSubset_iff.mp hcs
      have hce : c.label = ∅ := Finset.subset_empty.mp ((hcs'.1 c hcmem).trans (by rw [hl]))
      exact ih c hcmem (hcs'.2 c hcmem) hce hcu

/-! ### Step 1: `unmark` -/

/-- Internal tracking helper `names_unmark` for Safra determinization. -/
theorem names_unmark (t : SafraNode Q) : t.unmark.names = t.names := by
  induction t using SafraNode.induction_on with
  | mk n l m cs ih =>
    rw [SafraNode.unmark_mk, SafraNode.names_mk, SafraNode.names_mk]
    refine congrArg (n :: ·) ?_
    induction cs with
    | nil => rfl
    | cons c rest ihrest =>
      simp only [List.map_cons, List.flatMap_cons, ih c List.mem_cons_self,
        ihrest (fun d hd ↦ ih d (List.mem_cons_of_mem c hd))]

/-- Internal tracking helper `allMarkedFalse_unmark` for Safra determinization. -/
theorem allMarkedFalse_unmark (t : SafraNode Q) : AllMarkedFalse t.unmark := by
  induction t using SafraNode.induction_on with
  | mk n l m cs ih =>
    rw [SafraNode.unmark_mk, allMarkedFalse_iff]
    exact ⟨rfl, fun c' hc' ↦ by
      rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩; exact ih c hc⟩

/-- Internal tracking helper `childSubset_unmark` for Safra determinization. -/
theorem childSubset_unmark (t : SafraNode Q) (hcs : ChildSubset t) :
    ChildSubset t.unmark := by
  induction t using SafraNode.induction_on with
  | mk n l m cs ih =>
    rw [SafraNode.unmark_mk, childSubset_iff]
    have hcs' := childSubset_iff.mp hcs
    refine ⟨fun c' hc' ↦ ?_, fun c' hc' ↦ ?_⟩
    · rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩
      have hlab : c.unmark.label = c.label := by cases c; rw [SafraNode.unmark_mk]
      rw [hlab]; exact hcs'.1 c hc
    · rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩; exact ih c hc (hcs'.2 c hc)

private theorem nodeOf?_mapChildren {f : SafraNode Q → SafraNode Q}
    (hmk : ∀ n l m cs, f ⟨n, l, m, cs⟩ =
      ⟨n, (f ⟨n, l, m, cs⟩).label, (f ⟨n, l, m, cs⟩).marked, cs.map f⟩)
    (t : SafraNode Q) (j : ℕ) :
    nodeOf? (f t) j = (nodeOf? t j).map f := by
  induction t using SafraNode.induction_on with
  | mk n l m cs ih =>
    rw [hmk n l m cs, nodeOf?_mk, nodeOf?_mk]
    by_cases h : n = j
    · simp [h, ← hmk]
    · simp only [h, ↓reduceIte]
      induction cs with
      | nil => simp
      | cons c cs ihcs =>
        simp only [List.map_cons, List.findSome?_cons]
        rw [ih c List.mem_cons_self]
        cases nodeOf? c j <;> simp [ihcs (fun c' hc' ↦ ih c' (List.mem_cons_of_mem c hc'))]

/-- Internal tracking helper `nodeOf?_unmark` for Safra determinization. -/
theorem nodeOf?_unmark (t : SafraNode Q) (j : ℕ) :
    nodeOf? t.unmark j = (nodeOf? t j).map SafraNode.unmark :=
  nodeOf?_mapChildren (fun _ _ _ _ ↦ by rw [SafraNode.unmark_mk]) t j

/-- Internal tracking helper `childrenUnion_unmark` for Safra determinization. -/
theorem childrenUnion_unmark [DecidableEq Q] (t : SafraNode Q) :
    t.unmark.childrenUnion = t.childrenUnion := by
  cases t with
  | mk n l m cs =>
    rw [SafraNode.unmark_mk]
    ext q; simp only [SafraNode.childrenUnion_mk, mem_foldl_union, List.mem_map]
    constructor
    · rintro ⟨d, ⟨c, hc, rfl⟩, hqd⟩
      exact ⟨c, hc, by cases c; simpa [SafraNode.unmark_mk] using hqd⟩
    · rintro ⟨c, hc, hqc⟩
      exact ⟨c.unmark, ⟨c, hc, rfl⟩, by cases c; simpa [SafraNode.unmark_mk] using hqc⟩

/-! ### Step 2: `spawnAux` / `spawn` -/

/-- Internal tracking helper `spawnAux_name_label_marked` for Safra determinization. -/
theorem spawnAux_name_label_marked [DecidableEq Q] (M : ℕ) (accept : Finset Q)
    (used : Finset ℕ) (t : SafraNode Q) :
    (SafraNode.spawnAux M accept used t).1.name = t.name ∧
    (SafraNode.spawnAux M accept used t).1.label = t.label ∧
    (SafraNode.spawnAux M accept used t).1.marked = t.marked := by
  cases t; simp only [SafraNode.spawnAux_mk]; split_ifs <;> exact ⟨rfl, rfl, rfl⟩

/-- Internal tracking helper `spawnAux_inv_and_spec` for Safra determinization. -/
theorem spawnAux_inv_and_spec [DecidableEq Q] (M : ℕ) (accept : Finset Q) :
    ∀ (t : SafraNode Q) (used : Finset ℕ),
      (∀ k ∈ t.names, k ∈ used) → t.names.Nodup → used.card + t.nodeCount ≤ M →
      AllMarkedFalse t → ChildSubset t →
      let (t', used') := SafraNode.spawnAux M accept used t
      used ⊆ used' ∧ used'.card ≤ used.card + t.nodeCount ∧
      t'.names.Nodup ∧ (∀ k ∈ t'.names, k ∈ used') ∧
      (∀ k ∈ t'.names, k ∈ t.names ∨ k ∉ used) ∧
      AllMarkedFalse t' ∧ ChildSubset t' ∧
      (∀ j ∈ t.names, ∀ u, nodeOf? t j = some u → ∃ u', nodeOf? t' j = some u' ∧
        u'.name = u.name ∧ u'.label = u.label ∧
        u'.childrenUnion = u.childrenUnion ∪ (u.label ∩ accept) ∧
        u.children.length ≤ u'.children.length ∧
        ∀ (i : ℕ) (_ : i < u.children.length) (_ : i < u'.children.length),
          u'.children[i].name = u.children[i].name ∧
          u'.children[i].label = u.children[i].label) := by
  intro t
  induction t using SafraNode.induction_on with
  | mk n l m cs ih =>
    intro used hsub hnd hcard hm hcs
    rw [allMarkedFalse_iff] at hm
    rw [childSubset_iff] at hcs
    have hm_self : m = false := hm.1
    have hm_cs : ∀ c ∈ cs, AllMarkedFalse c := hm.2
    have hcs_sub : ∀ c ∈ cs, c.label ⊆ l := hcs.1
    have hcs_rec : ∀ c ∈ cs, ChildSubset c := hcs.2
    rw [SafraNode.names_mk, List.nodup_cons] at hnd
    have hnd_cs : (cs.flatMap SafraNode.names).Nodup := hnd.2
    have hn_not : n ∉ cs.flatMap SafraNode.names := hnd.1
    have hsub_cs : ∀ c ∈ cs, ∀ k ∈ c.names, k ∈ used := fun c hc k hk ↦
      hsub k (by
        rw [SafraNode.names_mk]; exact List.mem_cons_of_mem n (List.mem_flatMap.mpr ⟨c, hc, hk⟩))
    have hlist : ∀ (lcs : List (SafraNode Q)) (u₀ : Finset ℕ),
        (∀ c ∈ lcs, ∀ k ∈ c.names, k ∈ u₀) →
        (lcs.flatMap SafraNode.names).Nodup →
        u₀.card + (lcs.map SafraNode.nodeCount).sum ≤ M →
        (∀ c ∈ lcs, AllMarkedFalse c) →
        (∀ c ∈ lcs, ChildSubset c) →
        (∀ c ∈ lcs, ∀ u, (∀ k ∈ c.names, k ∈ u) → c.names.Nodup → u.card + c.nodeCount ≤ M →
          AllMarkedFalse c → ChildSubset c →
          u ⊆ (SafraNode.spawnAux M accept u c).2 ∧
          (SafraNode.spawnAux M accept u c).2.card ≤ u.card + c.nodeCount ∧
          (SafraNode.spawnAux M accept u c).1.names.Nodup ∧
          (∀ k ∈ (SafraNode.spawnAux M accept u c).1.names,
            k ∈ (SafraNode.spawnAux M accept u c).2) ∧
          (∀ k ∈ (SafraNode.spawnAux M accept u c).1.names, k ∈ c.names ∨ k ∉ u) ∧
          AllMarkedFalse (SafraNode.spawnAux M accept u c).1 ∧
          ChildSubset (SafraNode.spawnAux M accept u c).1 ∧
          (∀ j ∈ c.names, ∀ u_1, nodeOf? c j = some u_1 →
            ∃ u', nodeOf? (SafraNode.spawnAux M accept u c).1 j = some u' ∧
              u'.name = u_1.name ∧ u'.label = u_1.label ∧
              u'.childrenUnion = u_1.childrenUnion ∪ (u_1.label ∩ accept) ∧
              u_1.children.length ≤ u'.children.length ∧
              ∀ (i : ℕ) (_ : i < u_1.children.length) (_ : i < u'.children.length),
                u'.children[i].name = u_1.children[i].name ∧
                u'.children[i].label = u_1.children[i].label)) →
        let (cs', u') := SafraNode.spawnAuxList M accept u₀ lcs
        u₀ ⊆ u' ∧ u'.card ≤ u₀.card + (lcs.map SafraNode.nodeCount).sum ∧
        (cs'.flatMap SafraNode.names).Nodup ∧
        (∀ k ∈ cs'.flatMap SafraNode.names, k ∈ u') ∧
        (∀ k ∈ cs'.flatMap SafraNode.names, k ∈ lcs.flatMap SafraNode.names ∨ k ∉ u₀) ∧
        (∀ c' ∈ cs', AllMarkedFalse c') ∧
        (∀ c' ∈ cs', ChildSubset c') ∧
        cs'.length = lcs.length ∧
        (∀ (i : ℕ) (_ : i < cs'.length) (_ : i < lcs.length),
          cs'[i].name = lcs[i].name ∧ cs'[i].label = lcs[i].label) ∧
        (∀ j ∈ lcs.flatMap SafraNode.names, ∀ u_1,
          lcs.findSome? (fun c ↦ nodeOf? c j) = some u_1 →
          ∃ u', cs'.findSome? (fun c' ↦ nodeOf? c' j) = some u' ∧
            u'.name = u_1.name ∧ u'.label = u_1.label ∧
            u'.childrenUnion = u_1.childrenUnion ∪ (u_1.label ∩ accept) ∧
            u_1.children.length ≤ u'.children.length ∧
            ∀ (i : ℕ) (_ : i < u_1.children.length) (_ : i < u'.children.length),
              u'.children[i].name = u_1.children[i].name ∧
              u'.children[i].label = u_1.children[i].label) := by
      intro lcs
      induction lcs with
      | nil =>
        intro u₀ _ _ _ _ _ _
        simp [SafraNode.spawnAuxList_nil]
      | cons c rest ihrest =>
        intro u₀ hu₀ hnd_l hcard_l hm_l hcs_l ih_l
        rw [List.flatMap_cons, List.nodup_append] at hnd_l
        have hnd_c : c.names.Nodup := hnd_l.1
        have hnd_rest : (rest.flatMap SafraNode.names).Nodup := hnd_l.2.1
        have hdisj_cr : ∀ k ∈ c.names, k ∉ rest.flatMap SafraNode.names :=
          fun k hkc hkrest ↦ hnd_l.2.2 k hkc k hkrest rfl
        have hcard_c : u₀.card + c.nodeCount ≤ M := by
          simp only [List.map_cons, List.sum_cons] at hcard_l; omega
        have hc_spec := ih_l c List.mem_cons_self u₀ (hu₀ c List.mem_cons_self) hnd_c hcard_c
          (hm_l c List.mem_cons_self) (hcs_l c List.mem_cons_self)
        rcases hsp1 : SafraNode.spawnAux M accept u₀ c with ⟨c', u₁⟩
        rw [hsp1] at hc_spec
        dsimp only at hc_spec
        rcases hc_spec with
          ⟨hu₀u₁, hcard_u₁, hnd_c', hsub_c', hnew_c', hmc', hcsc', hnode_c⟩
        have hcard_rest : u₁.card + (rest.map SafraNode.nodeCount).sum ≤ M := by
          simp only [List.map_cons, List.sum_cons] at hcard_l; omega
        have hu₁_rest : ∀ d ∈ rest, ∀ k ∈ d.names, k ∈ u₁ := fun d hd k hk ↦
          hu₀u₁ (hu₀ d (List.mem_cons_of_mem c hd) k hk)
        have hrest_spec := ihrest u₁ hu₁_rest hnd_rest hcard_rest
          (fun d hd ↦ hm_l d (List.mem_cons_of_mem c hd))
          (fun d hd ↦ hcs_l d (List.mem_cons_of_mem c hd))
          (fun d hd ↦ ih_l d (List.mem_cons_of_mem c hd))
        rcases hsp2 : SafraNode.spawnAuxList M accept u₁ rest with ⟨rest', u₂⟩
        rw [hsp2] at hrest_spec
        dsimp only at hrest_spec
        rcases hrest_spec with
          ⟨hu₁u₂, hcard_u₂, hnd_rest', hsub_rest', hnew_rest', hm_rest', hcs_rest',
            hlen_rest, hget_rest, hnode_rest⟩
        simp only [SafraNode.spawnAuxList_cons, hsp1, hsp2]
        refine ⟨hu₀u₁.trans hu₁u₂, by simp only [List.map_cons, List.sum_cons]; omega, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [List.flatMap_cons, List.nodup_append]
          refine ⟨hnd_c', hnd_rest', fun k hkc' k' hkrest' hkk' ↦ ?_⟩
          subst hkk'
          have hku₁ : k ∈ u₁ := hsub_c' k hkc'
          rcases hnew_rest' k hkrest' with hkrest | hknotin
          · rcases hnew_c' k hkc' with hkc | hknu₀
            · exact hdisj_cr k hkc hkrest
            · obtain ⟨d, hd, hkd⟩ := List.mem_flatMap.mp hkrest
              exact hknu₀ (hu₀ d (List.mem_cons_of_mem c hd) k hkd)
          · exact hknotin hku₁
        · intro k hk
          rw [List.flatMap_cons, List.mem_append] at hk
          rcases hk with hkc' | hkrest'
          · exact hu₁u₂ (hsub_c' k hkc')
          · exact hsub_rest' k hkrest'
        · intro k hk
          rw [List.flatMap_cons, List.mem_append] at hk
          rcases hk with hkc' | hkrest'
          · rcases hnew_c' k hkc' with hkc | hknu₀
            · exact Or.inl (by rw [List.flatMap_cons]; exact List.mem_append_left _ hkc)
            · exact Or.inr hknu₀
          · rcases hnew_rest' k hkrest' with hkrest | hknu₁
            · exact Or.inl (by rw [List.flatMap_cons]; exact List.mem_append_right _ hkrest)
            · exact Or.inr fun hku₀ ↦ hknu₁ (hu₀u₁ hku₀)
        · intro x hx; rcases List.mem_cons.mp hx with rfl | hx <;> [exact hmc'; exact hm_rest' x hx]
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx <;> [exact hcsc'; exact hcs_rest' x hx]
        · simp [hlen_rest]
        · intro i hi₁ hi₂
          cases i with
          | zero =>
            have hnl := spawnAux_name_label_marked M accept u₀ c
            rw [hsp1] at hnl
            exact ⟨hnl.1, hnl.2.1⟩
          | succ j =>
            exact hget_rest j (Nat.lt_of_succ_lt_succ hi₁) (Nat.lt_of_succ_lt_succ hi₂)
        · intro j hj u_1 hfind
          rw [List.findSome?_cons]
          rw [List.findSome?_cons] at hfind
          rw [List.flatMap_cons, List.mem_append] at hj
          by_cases hjc : j ∈ c.names
          · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp ((nodeOf?_isSome_iff c j).mpr hjc)
            rw [hw] at hfind
            injection hfind with hwu; subst w
            obtain ⟨u', hu', hspec'⟩ := hnode_c j hjc u_1 hw
            rw [hu']
            exact ⟨u', rfl, hspec'⟩
          · have hnone : nodeOf? c j = none := nodeOf?_none_of_not_mem hjc
            rw [hnone] at hfind
            have hjrest : j ∈ rest.flatMap SafraNode.names := hj.resolve_left hjc
            have hjc' : j ∉ c'.names := by
              intro hmem
              rcases hnew_c' j hmem with h | h
              · exact hjc h
              · obtain ⟨d, hd, hjd⟩ := List.mem_flatMap.mp hjrest
                exact h (hu₀ d (List.mem_cons_of_mem c hd) j hjd)
            rw [nodeOf?_none_of_not_mem hjc']
            exact hnode_rest j hjrest u_1 hfind
    have hn_used : n ∈ used := hsub n (SafraNode.name_mem_names ⟨n, l, m, cs⟩)
    by_cases hne : (l ∩ accept).Nonempty
    · let x := SafraNode.nextFresh M used
      have hx_spec := SafraNode.nextFresh_spec (M := M) (used := used) (by
        rw [SafraNode.nodeCount_mk] at hcard; omega)
      let used₁ := insert x used
      have hcard_u₁ : used₁.card + (cs.map SafraNode.nodeCount).sum ≤ M := by
        have h1 : used₁.card ≤ used.card + 1 := Finset.card_insert_le x used
        rw [SafraNode.nodeCount_mk] at hcard; omega
      have hsub_cs₁ : ∀ c ∈ cs, ∀ k ∈ c.names, k ∈ used₁ := fun c hc k hk ↦
        Finset.mem_insert_of_mem (hsub_cs c hc k hk)
      have hspL := hlist cs used₁ hsub_cs₁ hnd_cs hcard_u₁ hm_cs hcs_rec
        (fun c hc ↦ ih c hc)
      rcases hsp2 : SafraNode.spawnAuxList M accept used₁ cs with ⟨cs', used₂⟩
      rw [hsp2] at hspL
      dsimp only at hspL
      rcases hspL with ⟨hu₁u₂, hcard_u₂, hnd_cs', hsub_cs', hnew_cs', hm_cs', hcs_cs',
        hlen_cs, hget_cs, hnode_cs⟩
      have hleaf_sub : l ∩ accept ⊆ l := Finset.inter_subset_left
      have hcs_sub' : ∀ c' ∈ cs' ++ [⟨x, l ∩ accept, false, []⟩], c'.label ⊆ l := by
        intro c' hc'
        rw [List.mem_append, List.mem_singleton] at hc'
        rcases hc' with hc' | rfl
        · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc'
          have hget := hget_cs i hi (by omega)
          rw [hget.2]
          exact hcs_sub _ (List.getElem_mem _)
        · exact hleaf_sub
      have hx_not_cs' : x ∉ cs'.flatMap SafraNode.names := by
        intro hmem
        rcases hnew_cs' x hmem with hx_cs | hx_not
        · obtain ⟨d, hd, hxd⟩ := List.mem_flatMap.mp hx_cs
          exact hx_spec.2.2 (hsub_cs d hd x hxd)
        · exact hx_not (Finset.mem_insert_self x used)
      have hn_not_cs' : n ∉ cs'.flatMap SafraNode.names := by
        intro hmem
        rcases hnew_cs' n hmem with hn_cs | hn_not
        · exact hn_not hn_cs
        · exact hn_not (Finset.mem_insert_of_mem hn_used)
      simp only [SafraNode.spawnAux_mk, hne, ↓reduceIte]
      rw [hsp2]
      dsimp only
      refine ⟨Finset.Subset.trans (Finset.subset_insert x used) hu₁u₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have h1 : used₁.card ≤ used.card + 1 := Finset.card_insert_le x used
        rw [SafraNode.nodeCount_mk]; omega
      · rw [SafraNode.names_mk, List.nodup_cons]
        refine ⟨?_, ?_⟩
        · have hnx : n ≠ SafraNode.nextFresh M used := fun h ↦ hx_spec.2.2 (h ▸ hn_used)
          simp [hn_not_cs', hnx]
        · rw [List.flatMap_append, List.nodup_append]
          refine ⟨hnd_cs', by simp [SafraNode.names_mk], fun k hk1 k' hk2 hkk' ↦ ?_⟩
          subst hkk'
          rw [List.flatMap_cons, List.flatMap_nil, List.append_nil, SafraNode.names_mk,
            List.flatMap_nil, List.mem_singleton] at hk2
          subst hk2
          exact hx_not_cs' hk1
      · intro k hk
        rw [SafraNode.names_mk, List.mem_cons, List.flatMap_append, List.mem_append] at hk
        rcases hk with rfl | hk1 | hk2
        · exact hu₁u₂ (Finset.mem_insert_of_mem hn_used)
        · exact hsub_cs' k hk1
        · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
            SafraNode.names_mk, List.mem_cons, List.not_mem_nil, or_false] at hk2
          subst hk2
          exact hu₁u₂ (Finset.mem_insert_self x used)
      · intro k hk
        rw [SafraNode.names_mk, List.mem_cons, List.flatMap_append, List.mem_append] at hk
        rcases hk with rfl | hk1 | hk2
        · exact Or.inl (SafraNode.name_mem_names _)
        · rcases hnew_cs' k hk1 with h | h
          · exact Or.inl (by rw [SafraNode.names_mk]; exact List.mem_cons_of_mem n h)
          · exact Or.inr fun hku ↦ h (Finset.mem_insert_of_mem hku)
        · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
            SafraNode.names_mk, List.mem_cons, List.not_mem_nil, or_false] at hk2
          subst hk2
          exact Or.inr hx_spec.2.2
      · rw [allMarkedFalse_iff]
        refine ⟨hm_self, fun c' hc' ↦ ?_⟩
        rw [List.mem_append, List.mem_singleton] at hc'
        rcases hc' with hc' | rfl
        · exact hm_cs' c' hc'
        · rw [allMarkedFalse_iff]; exact ⟨rfl, fun _ h ↦ by simp at h⟩
      · rw [childSubset_iff]
        refine ⟨hcs_sub', fun c' hc' ↦ ?_⟩
        rw [List.mem_append, List.mem_singleton] at hc'
        rcases hc' with hc' | rfl
        · exact hcs_cs' c' hc'
        · rw [childSubset_iff]; exact ⟨fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩
      · intro j hj u hu
        rw [nodeOf?_mk] at hu
        by_cases hnj : n = j
        · rcases hnj with rfl
          simp only [↓reduceIte, Option.some.injEq] at hu
          subst hu
          refine ⟨⟨n, l, m, cs' ++ [⟨x, l ∩ accept, false, []⟩]⟩, ?_, rfl, rfl, ?_, ?_, ?_⟩
          · simp [nodeOf?_mk]; rfl
          · rw [SafraNode.childrenUnion_mk, SafraNode.childrenUnion_mk]
            ext q
            simp only [mem_foldl_union, List.mem_append, List.mem_singleton, Finset.mem_union]
            constructor
            · rintro ⟨_, hc' | rfl, hq'⟩
              · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc'
                have hget := hget_cs i hi (by omega)
                exact Or.inl ⟨cs[i], List.getElem_mem _, hget.2 ▸ hq'⟩
              · exact Or.inr hq'
            · rintro (⟨c, hc, hqc⟩ | hqacc)
              · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
                have hget := hget_cs i (by omega) hi
                exact ⟨cs'[i], Or.inl (List.getElem_mem _), hget.2.symm ▸ hqc⟩
              · exact ⟨⟨x, l ∩ accept, false, []⟩, Or.inr rfl, hqacc⟩
          · simp [hlen_cs]
          · intro i hi₁ hi₂
            dsimp only at hi₁ hi₂ ⊢
            have hget := hget_cs i (by omega) hi₁
            rw [List.getElem_append_left (by omega)]
            exact hget
        · simp only [hnj, ↓reduceIte] at hu
          rw [SafraNode.names_mk, List.mem_cons] at hj
          have hj_cs : j ∈ cs.flatMap SafraNode.names := hj.resolve_left (Ne.symm hnj)
          obtain ⟨u', hu', hspec'⟩ := hnode_cs j hj_cs u hu
          refine ⟨u', ?_, hspec'⟩
          rw [nodeOf?_mk]
          simp only [hnj, ↓reduceIte, List.findSome?_append, hu', Option.some_or]
    · rcases hsp2 : SafraNode.spawnAuxList M accept used cs with ⟨cs', used₂⟩
      have hspL := hlist cs used hsub_cs hnd_cs (by rw [SafraNode.nodeCount_mk] at hcard; omega)
        hm_cs hcs_rec (fun c hc ↦ ih c hc)
      rw [hsp2] at hspL
      dsimp only at hspL
      rcases hspL with ⟨huu₂, hcard_u₂, hnd_cs', hsub_cs', hnew_cs', hm_cs', hcs_cs',
        hlen_cs, hget_cs, hnode_cs⟩
      have hn_not_cs' : n ∉ cs'.flatMap SafraNode.names := by
        intro hmem
        rcases hnew_cs' n hmem with hn_cs | hn_not
        · exact hn_not hn_cs
        · exact hn_not hn_used
      have hcs_sub' : ∀ c' ∈ cs', c'.label ⊆ l := fun c' hc' ↦ by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc'
        rw [(hget_cs i hi (by omega)).2]
        exact hcs_sub _ (List.getElem_mem _)
      have hacc_empty : l ∩ accept = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      simp only [SafraNode.spawnAux_mk, hne, ↓reduceIte]
      rw [hsp2]
      dsimp only
      refine ⟨huu₂, by rw [SafraNode.nodeCount_mk]; omega, ?_, ?_, ?_,
        allMarkedFalse_iff.mpr ⟨hm_self, hm_cs'⟩,
        childSubset_iff.mpr ⟨hcs_sub', hcs_cs'⟩, ?_⟩
      · rw [SafraNode.names_mk, List.nodup_cons]
        exact ⟨hn_not_cs', hnd_cs'⟩
      · intro k hk
        rw [SafraNode.names_mk, List.mem_cons] at hk
        rcases hk with rfl | hk
        · exact huu₂ hn_used
        · exact hsub_cs' k hk
      · intro k hk
        rw [SafraNode.names_mk, List.mem_cons] at hk
        rcases hk with rfl | hk
        · exact Or.inl (SafraNode.name_mem_names _)
        · rcases hnew_cs' k hk with h | h
          · exact Or.inl (by rw [SafraNode.names_mk]; exact List.mem_cons_of_mem n h)
          · exact Or.inr h
      · intro j hj u hu
        rw [nodeOf?_mk] at hu
        by_cases hnj : n = j
        · rcases hnj with rfl
          simp only [↓reduceIte, Option.some.injEq] at hu
          subst hu
          refine ⟨⟨n, l, m, cs'⟩, ?_, rfl, rfl, ?_, by simp [hlen_cs], ?_⟩
          · simp [nodeOf?_mk]
          · rw [hacc_empty, Finset.union_empty, SafraNode.childrenUnion_mk,
              SafraNode.childrenUnion_mk]
            ext q
            simp only [mem_foldl_union]
            constructor
            · rintro ⟨c', hc', hqc'⟩
              obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc'
              exact ⟨cs[i], List.getElem_mem _, (hget_cs i hi (by omega)).2 ▸ hqc'⟩
            · rintro ⟨c, hc, hqc⟩
              obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
              exact ⟨cs'[i], List.getElem_mem _, (hget_cs i (by omega) hi).2.symm ▸ hqc⟩
          · intro i hi₁ hi₂; exact hget_cs i hi₂ hi₁
        · simp only [hnj, ↓reduceIte] at hu
          rw [SafraNode.names_mk, List.mem_cons] at hj
          have hj_cs : j ∈ cs.flatMap SafraNode.names := hj.resolve_left (Ne.symm hnj)
          obtain ⟨u', hu', hspec'⟩ := hnode_cs j hj_cs u hu
          refine ⟨u', ?_, hspec'⟩
          rw [nodeOf?_mk]
          simp only [hnj, ↓reduceIte, hu']

/-! ### Step 3: `powersetStep` -/

private theorem flatMap_map_congr {α β : Type*} (g : α → α) (f : α → List β)
    (l : List α) (h : ∀ a ∈ l, f (g a) = f a) : (l.map g).flatMap f = l.flatMap f := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, List.flatMap_cons, h a List.mem_cons_self,
      ih (fun b hb ↦ h b (List.mem_cons_of_mem a hb))]

/-- Internal tracking helper `names_powersetStep` for Safra determinization. -/
theorem names_powersetStep [DecidableEq Q] (succ : Q → Finset Q) (t : SafraNode Q) :
    (t.powersetStep succ).names = t.names := by
  induction t using SafraNode.induction_on with
  | mk n l m cs ih =>
    rw [SafraNode.powersetStep_mk, SafraNode.names_mk, SafraNode.names_mk]
    exact congrArg (n :: ·) (flatMap_map_congr _ SafraNode.names cs ih)

/-- Internal tracking helper `allMarkedFalse_powersetStep` for Safra determinization. -/
theorem allMarkedFalse_powersetStep [DecidableEq Q] (succ : Q → Finset Q)
    (t : SafraNode Q) (hm : AllMarkedFalse t) : AllMarkedFalse (t.powersetStep succ) := by
  induction t using SafraNode.induction_on with
  | mk n l m cs ih =>
    rw [SafraNode.powersetStep_mk, allMarkedFalse_iff]
    rw [allMarkedFalse_iff] at hm
    exact ⟨hm.1, fun c' hc' ↦ by
      rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩; exact ih c hc (hm.2 c hc)⟩

/-- Internal tracking helper `childSubset_powersetStep` for Safra determinization. -/
theorem childSubset_powersetStep [DecidableEq Q] (succ : Q → Finset Q)
    (t : SafraNode Q) (hcs : ChildSubset t) : ChildSubset (t.powersetStep succ) := by
  induction t using SafraNode.induction_on with
  | mk n l m cs ih =>
    rw [SafraNode.powersetStep_mk, childSubset_iff]
    rw [childSubset_iff] at hcs
    refine ⟨fun c' hc' ↦ ?_, fun c' hc' ↦ ?_⟩
    · rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩
      have hsub := hcs.1 c hc
      cases c; simp only [SafraNode.powersetStep_mk]
      exact Finset.biUnion_subset_biUnion_of_subset_left succ hsub
    · rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩; exact ih c hc (hcs.2 c hc)

/-- Internal tracking helper `nodeOf?_powersetStep` for Safra determinization. -/
theorem nodeOf?_powersetStep [DecidableEq Q] (succ : Q → Finset Q) (t : SafraNode Q)
    (j : ℕ) :
    nodeOf? (t.powersetStep succ) j = (nodeOf? t j).map (SafraNode.powersetStep succ) :=
  nodeOf?_mapChildren (fun _ _ _ _ ↦ by rw [SafraNode.powersetStep_mk]) t j

/-- Internal tracking helper `childrenUnion_powersetStep` for Safra determinization. -/
theorem childrenUnion_powersetStep [DecidableEq Q] (succ : Q → Finset Q)
    (t : SafraNode Q) :
    (t.powersetStep succ).childrenUnion = t.childrenUnion.biUnion succ := by
  cases t with
  | mk n l m cs =>
    simp only [SafraNode.powersetStep_mk, SafraNode.childrenUnion_mk]
    ext q
    simp only [mem_foldl_union, List.mem_map, Finset.mem_biUnion]
    constructor
    · rintro ⟨_, ⟨c, hc, rfl⟩, hqd⟩
      have hcd : (c.powersetStep succ).label = c.label.biUnion succ := by
        cases c; rw [SafraNode.powersetStep_mk]
      rw [hcd, Finset.mem_biUnion] at hqd
      rcases hqd with ⟨p, hpc, hqp⟩
      exact ⟨p, ⟨c, hc, hpc⟩, hqp⟩
    · rintro ⟨p, ⟨c, hc, hpc⟩, hqp⟩
      refine ⟨c.powersetStep succ, ⟨c, hc, rfl⟩, ?_⟩
      have hcd : (c.powersetStep succ).label = c.label.biUnion succ := by
        cases c; rw [SafraNode.powersetStep_mk]
      rw [hcd, Finset.mem_biUnion]
      exact ⟨p, hpc, hqp⟩

/-! ### Step 4: `removeStates` and `horizontalMerge` -/

private theorem allMarkedFalse_removeStates [DecidableEq Q] (S : Finset Q) (t : SafraNode Q)
    (hm : AllMarkedFalse t) : AllMarkedFalse (SafraNode.removeStates S t) := by
  induction t using SafraNode.induction_on with
  | mk n l m cs ih =>
    rw [SafraNode.removeStates_mk, allMarkedFalse_iff]
    rw [allMarkedFalse_iff] at hm
    exact ⟨hm.1, fun c' hc' ↦ by
      rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩; exact ih c hc (hm.2 c hc)⟩

private theorem childSubset_removeStates [DecidableEq Q] (S : Finset Q) (t : SafraNode Q)
    (hcs : ChildSubset t) : ChildSubset (SafraNode.removeStates S t) := by
  induction t using SafraNode.induction_on with
  | mk n l m cs ih =>
    rw [SafraNode.removeStates_mk, childSubset_iff]
    rw [childSubset_iff] at hcs
    refine ⟨fun c' hc' ↦ ?_, fun c' hc' ↦ ?_⟩
    · rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩
      rw [SafraNode.label_removeStates]
      exact Finset.sdiff_subset_sdiff (hcs.1 c hc) Finset.Subset.rfl
    · rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩; exact ih c hc (hcs.2 c hc)

private theorem nodeOf?_removeStates [DecidableEq Q] (S : Finset Q) (t : SafraNode Q) (j : ℕ) :
    nodeOf? (SafraNode.removeStates S t) j = (nodeOf? t j).map (SafraNode.removeStates S) :=
  nodeOf?_mapChildren (fun _ _ _ _ ↦ by rw [SafraNode.removeStates_mk]) t j

/-- Internal tracking helper `childrenUnion_removeStates` for Safra determinization. -/
theorem childrenUnion_removeStates [DecidableEq Q] (S : Finset Q) (t : SafraNode Q) :
    (SafraNode.removeStates S t).childrenUnion = t.childrenUnion \ S := by
  cases t with
  | mk n l m cs =>
    rw [SafraNode.removeStates_mk]
    ext q
    simp only [SafraNode.childrenUnion_mk, mem_foldl_union, List.mem_map, Finset.mem_sdiff]
    constructor
    · rintro ⟨d, ⟨c, hc, rfl⟩, hqd⟩
      rw [SafraNode.label_removeStates, Finset.mem_sdiff] at hqd
      exact ⟨⟨c, hc, hqd.1⟩, hqd.2⟩
    · rintro ⟨⟨c, hc, hqc⟩, hqS⟩
      exact ⟨SafraNode.removeStates S c, ⟨c, hc, rfl⟩, by
        rw [SafraNode.label_removeStates, Finset.mem_sdiff]; exact ⟨hqc, hqS⟩⟩

private theorem horizMergeAux_length [DecidableEq Q] (seen : Finset Q) (cs : List (SafraNode Q)) :
    (SafraNode.horizMergeAux seen cs).length = cs.length := by
  induction cs generalizing seen with
  | nil => rw [SafraNode.horizMergeAux_nil]
  | cons c rest ih => simp [SafraNode.horizMergeAux_cons, ih]

private theorem removeStates_name [DecidableEq Q] (S : Finset Q) (t : SafraNode Q) :
    (SafraNode.removeStates S t).name = t.name := by
  cases t; rw [SafraNode.removeStates_mk]

private theorem horizontalMerge_name [DecidableEq Q] (t : SafraNode Q) :
    t.horizontalMerge.name = t.name := by
  cases t; rw [SafraNode.horizontalMerge_mk]

private theorem removeStates_empty [DecidableEq Q] (x : SafraNode Q) :
    SafraNode.removeStates ∅ x = x := by
  induction x using SafraNode.induction_on with
  | mk xn xl xm xcs ihx =>
    simp only [SafraNode.removeStates_mk, Finset.sdiff_empty]
    congr 1
    induction xcs with
    | nil => rfl
    | cons a r ihr =>
      simp only [List.map_cons, ihx a List.mem_cons_self,
        ihr (fun b hb ↦ ihx b (List.mem_cons_of_mem a hb))]

private theorem horizMergeAux_getElem_aux [DecidableEq Q] (seen : Finset Q)
    (cs : List (SafraNode Q)) :
    ∀ (i : ℕ) (hi₁ : i < (SafraNode.horizMergeAux seen cs).length) (hi₂ : i < cs.length),
      (SafraNode.horizMergeAux seen cs)[i].name = cs[i].name ∧
      (SafraNode.horizMergeAux seen cs)[i].label =
        cs[i].label \ (seen ∪ (cs.take i).foldl (fun acc d ↦ acc ∪ d.label) ∅) := by
  induction cs generalizing seen with
  | nil => intro i _ hi₂; simp at hi₂
  | cons c rest ih =>
    let c' := SafraNode.removeStates seen c.horizontalMerge
    have hc'_name : c'.name = c.name := by rw [removeStates_name, horizontalMerge_name]
    have hc'_label : c'.label = c.label \ seen := by
      rw [SafraNode.label_removeStates, SafraNode.label_horizontalMerge]
    intro i hi₁ hi₂
    cases i with
    | zero =>
      simp only [SafraNode.horizMergeAux_cons, List.getElem_cons_zero, List.take_zero,
        List.foldl_nil, Finset.union_empty]
      exact ⟨hc'_name, hc'_label⟩
    | succ k =>
      have hk₁ : k < (SafraNode.horizMergeAux (seen ∪ c'.label) rest).length := by
        rw [horizMergeAux_length]; exact Nat.lt_of_succ_lt_succ hi₂
      have hk := ih (seen ∪ c'.label) k hk₁ (Nat.lt_of_succ_lt_succ hi₂)
      simp only [SafraNode.horizMergeAux_cons, List.getElem_cons_succ]
      refine ⟨hk.1, ?_⟩
      rw [hk.2]
      congr 1
      rw [List.take_succ_cons]
      ext q
      simp only [Finset.mem_union, mem_foldl_union, List.mem_cons, hc'_label, Finset.mem_sdiff]
      constructor
      · rintro ((hq | ⟨hq, _⟩) | ⟨d, hd, hqd⟩)
        · exact Or.inl hq
        · exact Or.inr ⟨c, Or.inl rfl, hq⟩
        · exact Or.inr ⟨d, Or.inr hd, hqd⟩
      · rintro (hq | ⟨d, rfl | hd, hqd⟩)
        · exact Or.inl (Or.inl hq)
        · by_cases hqs : q ∈ seen
          · exact Or.inl (Or.inl hqs)
          · exact Or.inl (Or.inr ⟨hqd, hqs⟩)
        · exact Or.inr ⟨d, hd, hqd⟩

/-- Internal tracking helper `horizMerge_props` for Safra determinization. -/
theorem horizMerge_props [DecidableEq Q] :
    ∀ (t : SafraNode Q),
      t.horizontalMerge.names = t.names ∧
      t.horizontalMerge.name = t.name ∧
      t.horizontalMerge.marked = t.marked ∧
      t.horizontalMerge.childrenUnion = t.childrenUnion ∧
      (AllMarkedFalse t → AllMarkedFalse t.horizontalMerge) ∧
      (ChildSubset t → ChildSubset t.horizontalMerge) ∧
      (t.names.Nodup → ∀ j ∈ t.names, ∀ u, nodeOf? t j = some u →
        ∃ S_anc : Finset Q, ∃ u', nodeOf? t.horizontalMerge j = some u' ∧
          u' = SafraNode.removeStates S_anc u.horizontalMerge) := by
  intro t
  induction t using SafraNode.induction_on with
  | mk n l m cs ih =>
    have haux : ∀ (seen : Finset Q) (lcs : List (SafraNode Q)),
        (∀ c ∈ lcs,
          c.horizontalMerge.names = c.names ∧
          c.horizontalMerge.name = c.name ∧
          c.horizontalMerge.marked = c.marked ∧
          c.horizontalMerge.childrenUnion = c.childrenUnion ∧
          (AllMarkedFalse c → AllMarkedFalse c.horizontalMerge) ∧
          (ChildSubset c → ChildSubset c.horizontalMerge) ∧
          (c.names.Nodup → ∀ j ∈ c.names, ∀ u, nodeOf? c j = some u →
            ∃ S_anc : Finset Q, ∃ u', nodeOf? c.horizontalMerge j = some u' ∧
              u' = SafraNode.removeStates S_anc u.horizontalMerge)) →
        ((SafraNode.horizMergeAux seen lcs).flatMap SafraNode.names =
          lcs.flatMap SafraNode.names) ∧
        (SafraNode.horizMergeAux seen lcs).length = lcs.length ∧
        ((SafraNode.horizMergeAux seen lcs).foldl (fun acc d ↦ acc ∪ d.label) ∅ =
          (lcs.foldl (fun acc d ↦ acc ∪ d.label) ∅) \ seen) ∧
        ((∀ c ∈ lcs, AllMarkedFalse c) →
          ∀ c' ∈ SafraNode.horizMergeAux seen lcs, AllMarkedFalse c') ∧
        ((∀ c ∈ lcs, ChildSubset c) →
          (∀ c ∈ lcs, c.label ⊆ l) →
          (∀ c' ∈ SafraNode.horizMergeAux seen lcs, ChildSubset c' ∧ c'.label ⊆ l)) ∧
        ((lcs.flatMap SafraNode.names).Nodup → ∀ j ∈ lcs.flatMap SafraNode.names, ∀ u,
          lcs.findSome? (fun c ↦ nodeOf? c j) = some u →
          ∃ S_anc : Finset Q, ∃ u',
            (SafraNode.horizMergeAux seen lcs).findSome? (fun c' ↦ nodeOf? c' j) = some u' ∧
            u' = SafraNode.removeStates S_anc u.horizontalMerge) := by
      intro seen lcs
      induction lcs generalizing seen with
      | nil =>
        intro _
        rw [SafraNode.horizMergeAux_nil]
        exact ⟨rfl, rfl, by simp, fun _ _ h ↦ by simp at h,
          fun _ _ _ h ↦ by simp at h, fun _ _ h ↦ by simp at h⟩
      | cons c rest ihrest =>
        intro ih_l
        have hc := ih_l c List.mem_cons_self
        let c' := SafraNode.removeStates seen c.horizontalMerge
        have hc'_label : c'.label = c.label \ seen := by
          rw [SafraNode.label_removeStates, SafraNode.label_horizontalMerge]
        have hc'_names : c'.names = c.names := by
          rw [SafraNode.names_removeStates, hc.1]
        have hr := ihrest (seen ∪ c'.label) (fun d hd ↦ ih_l d (List.mem_cons_of_mem c hd))
        rw [SafraNode.horizMergeAux_cons]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [List.flatMap_cons, List.flatMap_cons, hc'_names, hr.1]
        · exact List.length_cons.trans (congrArg Nat.succ hr.2.1)
        · rw [foldl_union_eq_biUnion, foldl_union_eq_biUnion]
          ext q
          simp only [List.toFinset_cons, Finset.biUnion_insert, Finset.mem_union,
            Finset.mem_sdiff]
          have hru : (SafraNode.horizMergeAux (seen ∪ c'.label) rest).foldl
              (fun acc d ↦ acc ∪ d.label) ∅ =
              (rest.foldl (fun acc d ↦ acc ∪ d.label) ∅) \ (seen ∪ c'.label) := hr.2.2.1
          rw [foldl_union_eq_biUnion, foldl_union_eq_biUnion] at hru
          have hq_rest : q ∈ (SafraNode.horizMergeAux (seen ∪ c'.label) rest).toFinset.biUnion
              SafraNode.label ↔
              q ∈ rest.toFinset.biUnion SafraNode.label ∧ q ∉ seen ∧ q ∉ c'.label := by
            rw [hru]; simp [Finset.mem_sdiff, Finset.mem_union]
          rw [hq_rest, hc'_label, Finset.mem_sdiff]
          constructor
          · rintro (⟨hqc, hqs⟩ | ⟨hqrest, hqs, _⟩)
            · exact ⟨Or.inl hqc, hqs⟩
            · exact ⟨Or.inr hqrest, hqs⟩
          · rintro ⟨hqc | hqrest, hqs⟩
            · exact Or.inl ⟨hqc, hqs⟩
            · by_cases hqc : q ∈ c.label
              · exact Or.inl ⟨hqc, hqs⟩
              · exact Or.inr ⟨hqrest, hqs, fun h ↦ hqc h.1⟩
        · intro hm_l x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact allMarkedFalse_removeStates seen _ (hc.2.2.2.2.1 (hm_l c List.mem_cons_self))
          · exact hr.2.2.2.1 (fun d hd ↦ hm_l d (List.mem_cons_of_mem c hd)) x hx
        · intro hcs_l hsub_l x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · refine ⟨childSubset_removeStates seen _ (hc.2.2.2.2.2.1 (hcs_l c List.mem_cons_self)),
              ?_⟩
            rw [hc'_label]
            exact Finset.sdiff_subset.trans (hsub_l c List.mem_cons_self)
          · exact hr.2.2.2.2.1 (fun d hd ↦ hcs_l d (List.mem_cons_of_mem c hd))
              (fun d hd ↦ hsub_l d (List.mem_cons_of_mem c hd)) x hx
        · intro hnd_l j hj u hfind
          rw [List.flatMap_cons, List.nodup_append] at hnd_l
          rw [List.findSome?_cons] at hfind ⊢
          by_cases hjc : j ∈ c.names
          · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp ((nodeOf?_isSome_iff c j).mpr hjc)
            rw [hw] at hfind
            injection hfind with hwu; subst w
            obtain ⟨S_anc, u', hu', rfl⟩ := hc.2.2.2.2.2.2 hnd_l.1 j hjc u hw
            refine ⟨seen ∪ S_anc, SafraNode.removeStates seen
              (SafraNode.removeStates S_anc u.horizontalMerge), ?_, ?_⟩
            · simp only [nodeOf?_removeStates, hu', Option.map_some]
            · clear hw hu'
              induction u.horizontalMerge using SafraNode.induction_on with
              | mk un ul um ucs iha =>
                simp only [SafraNode.removeStates_mk]
                refine SafraNode.ext rfl ?_ rfl ?_
                · ext q
                  simp only [Finset.mem_sdiff, Finset.mem_union]
                  constructor
                  · rintro ⟨⟨hq, h1⟩, h2⟩; exact ⟨hq, not_or.mpr ⟨h2, h1⟩⟩
                  · rintro ⟨hq, h12⟩
                    rw [not_or] at h12
                    exact ⟨⟨hq, h12.2⟩, h12.1⟩
                · rw [List.map_map]
                  exact List.map_congr_left fun a ha ↦ by
                    simpa [Function.comp] using iha a ha
          · have hnone : nodeOf? c j = none := nodeOf?_none_of_not_mem hjc
            rw [hnone] at hfind
            have hjrest : j ∈ rest.flatMap SafraNode.names := by
              rw [List.flatMap_cons, List.mem_append] at hj; exact hj.resolve_left hjc
            have hjc' : j ∉ c'.names := by rw [hc'_names]; exact hjc
            rw [nodeOf?_none_of_not_mem hjc']
            exact hr.2.2.2.2.2 hnd_l.2.1 j hjrest u hfind
    have hh := haux ∅ cs ih
    rw [SafraNode.horizontalMerge_mk]
    refine ⟨?_, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · rw [SafraNode.names_mk, SafraNode.names_mk, hh.1]
    · rw [SafraNode.childrenUnion_mk, SafraNode.childrenUnion_mk, hh.2.2.1, Finset.sdiff_empty]
    · intro hm
      rw [allMarkedFalse_iff] at hm ⊢
      exact ⟨hm.1, hh.2.2.2.1 hm.2⟩
    · intro hcs
      rw [childSubset_iff] at hcs ⊢
      refine ⟨fun c' hc' ↦ (hh.2.2.2.2.1 hcs.2 hcs.1 c' hc').2,
        fun c' hc' ↦ (hh.2.2.2.2.1 hcs.2 hcs.1 c' hc').1⟩
    · intro hnd j hj u hu
      rw [nodeOf?_mk] at hu
      by_cases hnj : n = j
      · rcases hnj with rfl
        simp only [↓reduceIte, Option.some.injEq] at hu
        subst hu
        refine ⟨∅, ⟨n, l, m, SafraNode.horizMergeAux ∅ cs⟩, ?_, ?_⟩
        · simp [nodeOf?_mk]
        · rw [SafraNode.horizontalMerge_mk]
          exact (removeStates_empty _).symm
      · simp only [hnj, ↓reduceIte] at hu
        rw [SafraNode.names_mk, List.mem_cons] at hj
        have hjcs : j ∈ cs.flatMap SafraNode.names := hj.resolve_left (Ne.symm hnj)
        obtain ⟨S_anc, u', hu', heq⟩ := hh.2.2.2.2.2
          (by rw [SafraNode.names_mk, List.nodup_cons] at hnd; exact hnd.2) j hjcs u hu
        refine ⟨S_anc, u', ?_, heq⟩
        rw [nodeOf?_mk]; simp [hnj, hu']

/-- Internal tracking helper `horizMergeAux_getElem` for Safra determinization. -/
theorem horizMergeAux_getElem [DecidableEq Q] (seen : Finset Q)
    (cs : List (SafraNode Q)) :
    (SafraNode.horizMergeAux seen cs).length = cs.length ∧
    (∀ (i : ℕ) (hi : i < cs.length),
      ((SafraNode.horizMergeAux seen cs)[i]'(by rw [horizMergeAux_length]; exact hi)).name =
        cs[i].name ∧
      ((SafraNode.horizMergeAux seen cs)[i]'(by rw [horizMergeAux_length]; exact hi)).label =
        cs[i].label \ (seen ∪ (cs.take i).foldl (fun acc d ↦ acc ∪ d.label) ∅)) :=
  ⟨horizMergeAux_length seen cs, fun i hi ↦
    horizMergeAux_getElem_aux seen cs i (by rw [horizMergeAux_length]; exact hi) hi⟩

/-- Internal tracking helper `horizMergeAux_prefix_mem` for Safra determinization. -/
theorem horizMergeAux_prefix_mem [DecidableEq Q] (cs : List (SafraNode Q))
    (seen : Finset Q) (k : ℕ) (hk : k < cs.length) {q : Q} (hq : q ∈ cs[k].label)
    (hns : q ∉ seen) :
    ∃ (i : ℕ) (hi : i ≤ k),
      q ∈ ((SafraNode.horizMergeAux seen cs)[i]'(by
        rw [horizMergeAux_length]; exact Nat.lt_of_le_of_lt hi hk)).label := by
  induction cs generalizing seen k with
  | nil => simp at hk
  | cons c rest ih =>
    by_cases hqc : q ∈ c.label
    · refine ⟨0, Nat.zero_le _, ?_⟩
      simp [hqc, hns]
    · cases k with
      | zero => exact absurd hq hqc
      | succ k' =>
        let c' := SafraNode.removeStates seen c.horizontalMerge
        have hns' : q ∉ seen ∪ c'.label := by
          rw [Finset.mem_union, SafraNode.label_removeStates, SafraNode.label_horizontalMerge,
            Finset.mem_sdiff]
          exact not_or.mpr ⟨hns, fun h ↦ hqc h.1⟩
        obtain ⟨i', hi', hqi'⟩ := ih (seen ∪ c'.label) k' (Nat.lt_of_succ_lt_succ hk) hq hns'
        refine ⟨i' + 1, Nat.add_le_add_right hi' 1, ?_⟩
        simp only [SafraNode.horizMergeAux_cons, List.getElem_cons_succ]
        exact hqi'

/-! ### Step 5: `pruneEmpty` -/

private theorem pruneEmpty_names_sublist [DecidableEq Q] :
    ∀ (t t' : SafraNode Q), t.pruneEmpty = some t' → t'.names.Sublist t.names := by
  intro t
  induction t using SafraNode.induction_on with
  | mk n l m cs ih =>
    intro t' ht'
    rw [SafraNode.pruneEmpty_mk] at ht'
    split_ifs at ht' with hlne
    injection ht' with ht'; subst ht'
    rw [SafraNode.names_mk, SafraNode.names_mk]
    refine List.Sublist.cons_cons n ?_
    induction cs with
    | nil => simp
    | cons c rest ihrest =>
      rw [List.filterMap_cons, List.flatMap_cons]
      cases hpc : c.pruneEmpty with
      | none =>
        exact (ihrest (fun d hd ↦ ih d (List.mem_cons_of_mem c hd))).trans
          (List.sublist_append_right _ _)
      | some c' =>
        simp only [List.flatMap_cons]
        exact (ih c List.mem_cons_self c' hpc).append
          (ihrest (fun d hd ↦ ih d (List.mem_cons_of_mem c hd)))

private theorem flatMap_filterMap_pruneEmpty_sublist [DecidableEq Q] (cs : List (SafraNode Q)) :
    ((cs.filterMap SafraNode.pruneEmpty).flatMap SafraNode.names).Sublist
      (cs.flatMap SafraNode.names) := by
  induction cs with
  | nil => simp
  | cons c rest ih =>
    rw [List.filterMap_cons, List.flatMap_cons]
    cases hpc : c.pruneEmpty with
    | none => exact ih.trans (List.sublist_append_right _ _)
    | some c' =>
      rw [List.flatMap_cons]
      exact (pruneEmpty_names_sublist c c' hpc).append ih

/-- Internal tracking helper `pruneEmpty_spec_ext` for Safra determinization. -/
theorem pruneEmpty_spec_ext [DecidableEq Q] :
    ∀ (t t' : SafraNode Q), t.pruneEmpty = some t' →
      t'.name = t.name ∧ t'.label = t.label ∧ t'.marked = t.marked ∧
      t'.children = t.children.filterMap SafraNode.pruneEmpty ∧
      t'.names.Sublist t.names ∧
      (AllMarkedFalse t → AllMarkedFalse t') ∧
      (ChildSubset t → ChildSubset t') ∧
      t'.childrenUnion = t.childrenUnion ∧
      (t.names.Nodup → ChildSubset t → ∀ j,
        nodeOf? t' j = (nodeOf? t j).bind SafraNode.pruneEmpty) := by
  intro t
  induction t using SafraNode.induction_on with
  | mk n l m cs ih =>
    intro t' ht'
    have hsublist_t := pruneEmpty_names_sublist ⟨n, l, m, cs⟩ t' ht'
    rw [SafraNode.pruneEmpty_mk] at ht'
    split_ifs at ht' with hlne
    injection ht' with ht'; subst ht'
    refine ⟨rfl, rfl, rfl, rfl, hsublist_t, ?_, ?_, ?_, ?_⟩
    · intro hm
      rw [allMarkedFalse_iff] at hm ⊢
      refine ⟨hm.1, fun c' hc' ↦ ?_⟩
      rcases List.mem_filterMap.mp hc' with ⟨c, hc, hpc⟩
      exact (ih c hc c' hpc).2.2.2.2.2.1 (hm.2 c hc)
    · intro hcs
      rw [childSubset_iff] at hcs ⊢
      refine ⟨fun c' hc' ↦ ?_, fun c' hc' ↦ ?_⟩
      · rcases List.mem_filterMap.mp hc' with ⟨c, hc, hpc⟩
        rw [(ih c hc c' hpc).2.1]
        exact hcs.1 c hc
      · rcases List.mem_filterMap.mp hc' with ⟨c, hc, hpc⟩
        exact (ih c hc c' hpc).2.2.2.2.2.2.1 (hcs.2 c hc)
    · ext q
      simp only [SafraNode.childrenUnion_mk, mem_foldl_union, List.mem_filterMap]
      constructor
      · rintro ⟨c', ⟨c, hc, hpc⟩, hqc'⟩
        exact ⟨c, hc, (ih c hc c' hpc).2.1 ▸ hqc'⟩
      · rintro ⟨c, hc, hqc⟩
        have hne_c : c.label.Nonempty := ⟨q, hqc⟩
        obtain ⟨c', hpc⟩ : ∃ c', c.pruneEmpty = some c' := by
          cases c; simp [SafraNode.pruneEmpty_mk, hne_c]
        exact ⟨c', ⟨c, hc, hpc⟩, (ih c hc c' hpc).2.1.symm ▸ hqc⟩
    · intro hnd hcs j
      rw [nodeOf?_mk, nodeOf?_mk]
      by_cases hnj : n = j
      · simp [hnj, SafraNode.pruneEmpty_mk, hlne]
      · simp only [hnj, ↓reduceIte]
        rw [SafraNode.names_mk, List.nodup_cons] at hnd
        rw [childSubset_iff] at hcs
        have hnd_cs := hnd.2
        have hcs_cs := hcs.2
        clear hnj hnd hcs hsublist_t
        induction cs with
        | nil => simp
        | cons c rest ihrest =>
          rw [List.filterMap_cons, List.findSome?_cons]
          rw [List.flatMap_cons, List.nodup_append] at hnd_cs
          cases hpc : c.pruneEmpty with
          | none =>
            have hce : c.label = ∅ := (SafraNode.pruneEmpty_eq_none_iff c).mp hpc
            cases hnc : nodeOf? c j with
            | none =>
              exact ihrest (fun d hd ↦ ih d (List.mem_cons_of_mem c hd))
                hnd_cs.2.1 (fun d hd ↦ hcs_cs d (List.mem_cons_of_mem c hd))
            | some u =>
              have hu_emp : u.label = ∅ :=
                childSubset_empty_subtree (hcs_cs c List.mem_cons_self) hce hnc
              have hu_none : u.pruneEmpty = none :=
                (SafraNode.pruneEmpty_eq_none_iff u).mpr hu_emp
              have hj_c : j ∈ c.names := (nodeOf?_isSome_iff c j).mp (by simp [hnc])
              have hj_rest : j ∉ rest.flatMap SafraNode.names :=
                fun hmem ↦ hnd_cs.2.2 j hj_c j hmem rfl
              have hsub := flatMap_filterMap_pruneEmpty_sublist rest
              have hj_frest :
                  j ∉ (rest.filterMap SafraNode.pruneEmpty).flatMap SafraNode.names :=
                fun hmem ↦ hj_rest (hsub.subset hmem)
              have hrest_none : (rest.filterMap SafraNode.pruneEmpty).findSome?
                  (fun x ↦ nodeOf? x j) = none := by
                rw [List.findSome?_eq_none_iff]
                intro x hx
                apply nodeOf?_none_of_not_mem
                intro hmem
                exact hj_frest (List.mem_flatMap.mpr ⟨x, hx, hmem⟩)
              simpa [hu_none] using hrest_none
          | some c' =>
            rw [List.findSome?_cons]
            have hc'_spec := ih c List.mem_cons_self c' hpc
            have hnc' := hc'_spec.2.2.2.2.2.2.2.2 hnd_cs.1 (hcs_cs c List.mem_cons_self) j
            rw [hnc']
            cases hnc : nodeOf? c j with
            | none =>
              simpa using ihrest (fun d hd ↦ ih d (List.mem_cons_of_mem c hd))
                hnd_cs.2.1 (fun d hd ↦ hcs_cs d (List.mem_cons_of_mem c hd))
            | some u =>
              cases hpu : u.pruneEmpty with
              | some u' => simp [hpu]
              | none =>
                have hj_c : j ∈ c.names := (nodeOf?_isSome_iff c j).mp (by simp [hnc])
                have hj_rest : j ∉ rest.flatMap SafraNode.names :=
                  fun hmem ↦ hnd_cs.2.2 j hj_c j hmem rfl
                have hsub := flatMap_filterMap_pruneEmpty_sublist rest
                have hfrest_none : (rest.filterMap SafraNode.pruneEmpty).findSome?
                    (fun x ↦ nodeOf? x j) = none := by
                  rw [List.findSome?_eq_none_iff]
                  intro x hx
                  apply nodeOf?_none_of_not_mem
                  intro hmem
                  exact hj_rest (hsub.subset (List.mem_flatMap.mpr ⟨x, hx, hmem⟩))
                simp [hpu, hfrest_none]

/-- Internal tracking helper `filterMap_getElem_of_eq_some` for Safra determinization. -/
theorem filterMap_getElem_of_eq_some {α β : Type*} (f : α → Option β) :
    ∀ (l : List α) (i : ℕ) (hi : i < l.length) (y : β),
      f (l[i]'hi) = some y →
      ∃ (k' : ℕ) (_ : k' ≤ i) (hk' : k' < (l.filterMap f).length),
        (l.filterMap f)[k']'hk' = y := by
  intro l
  induction l with
  | nil => intro i hi; simp at hi
  | cons a rest ih =>
    intro i hi y hfi
    rw [List.filterMap_cons]
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at hfi
      rw [hfi]
      exact ⟨0, le_rfl, by simp, rfl⟩
    | succ j =>
      simp only [List.getElem_cons_succ] at hfi
      obtain ⟨k', hk'le, hk'len, hget⟩ := ih j (Nat.lt_of_succ_lt_succ hi) y hfi
      cases hfa : f a with
      | none => exact ⟨k', Nat.le_succ_of_le hk'le, hk'len, hget⟩
      | some b =>
        exact ⟨k' + 1, Nat.add_le_add_right hk'le 1, by simpa using Nat.succ_lt_succ hk'len, hget⟩

/-! ### Step 6: `verticalMerge` -/

/-- Internal tracking helper `verticalMerge_name_label` for Safra determinization. -/
theorem verticalMerge_name_label (t : SafraNode Q) [DecidableEq Q] :
    t.verticalMerge.name = t.name ∧ t.verticalMerge.label = t.label := by
  cases t; rw [SafraNode.verticalMerge_mk]; dsimp only; split_ifs <;> exact ⟨rfl, rfl⟩

private theorem names_verticalMerge_sublist [DecidableEq Q] (t : SafraNode Q) :
    t.verticalMerge.names.Sublist t.names := by
  induction t using SafraNode.induction_on with
  | mk n l m cs ih =>
    rw [SafraNode.verticalMerge_mk, SafraNode.names_mk]; dsimp only
    split_ifs
    · rw [SafraNode.names_mk]; exact List.Sublist.cons_cons n (List.nil_sublist _)
    · rw [SafraNode.names_mk]
      refine List.Sublist.cons_cons n ?_
      clear ‹_›
      induction cs with
      | nil => simp
      | cons c rest ihrest =>
        simp only [List.map_cons, List.flatMap_cons]
        exact (ih c List.mem_cons_self).append
          (ihrest (fun d hd ↦ ih d (List.mem_cons_of_mem c hd)))

private theorem findSome?_nodeOf?_of_pw_mem {cs : List (SafraNode Q)}
    (hpw : cs.Pairwise (fun a b ↦ List.Disjoint a.names b.names))
    {a : SafraNode Q} (ha : a ∈ cs) {k : ℕ} (hk : k ∈ a.names) :
    cs.findSome? (fun x ↦ nodeOf? x k) = nodeOf? a k := by
  induction cs with
  | nil => simp at ha
  | cons x rest ih =>
    simp only [List.findSome?_cons]
    rw [List.mem_cons] at ha
    rw [List.pairwise_cons] at hpw
    rcases ha with rfl | hrest
    · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp ((nodeOf?_isSome_iff a k).mpr hk)
      rw [hu]
    · have hdisj : k ∉ x.names := fun hkx ↦ hpw.1 a hrest hkx hk
      rw [nodeOf?_none_of_not_mem hdisj]
      exact ih hpw.2 hrest

/-- Internal tracking helper `nodeOf?_verticalMerge` for Safra determinization. -/
theorem nodeOf?_verticalMerge [DecidableEq Q] :
    ∀ (t : SafraNode Q), t.names.Nodup → ∀ j u',
      nodeOf? t.verticalMerge j = some u' →
      ∃ u, nodeOf? t j = some u ∧ u' = u.verticalMerge := by
  intro t
  induction t using SafraNode.induction_on with
  | mk n l m cs ih =>
    intro hnd j u' hu'
    rw [SafraNode.verticalMerge_mk] at hu'; dsimp only at hu'
    rw [SafraNode.names_mk, List.nodup_cons] at hnd
    split_ifs at hu' with hcond
    · rw [nodeOf?_mk] at hu'
      by_cases hnj : n = j
      · rcases hnj with rfl
        simp only [↓reduceIte, Option.some.injEq] at hu'
        subst hu'
        refine ⟨⟨n, l, m, cs⟩, ?_, ?_⟩
        · simp [nodeOf?_mk]
        · rw [SafraNode.verticalMerge_mk]; dsimp only; simp only [hcond, ↓reduceIte]
      · simp [hnj] at hu'
    · rw [nodeOf?_mk] at hu'
      by_cases hnj : n = j
      · rcases hnj with rfl
        simp only [↓reduceIte, Option.some.injEq] at hu'
        subst hu'
        refine ⟨⟨n, l, m, cs⟩, ?_, ?_⟩
        · simp [nodeOf?_mk]
        · rw [SafraNode.verticalMerge_mk]; dsimp only
          simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      · simp only [hnj, ↓reduceIte] at hu'
        obtain ⟨c', hc'mem, hc'u⟩ := List.exists_of_findSome?_eq_some hu'
        rcases List.mem_map.mp hc'mem with ⟨c, hcmem, rfl⟩
        have hnd_c : c.names.Nodup := nodup_mem_flatMap hnd.2 hcmem
        obtain ⟨u, hcu, hu'eq⟩ := ih c hcmem hnd_c j u' hc'u
        refine ⟨u, ?_, hu'eq⟩
        rw [nodeOf?_mk]
        simp only [hnj, ↓reduceIte]
        have hj_c : j ∈ c.names := (nodeOf?_isSome_iff c j).mp (by simp [hcu])
        have hpw : cs.Pairwise (fun x y ↦ List.Disjoint x.names y.names) :=
          (List.nodup_flatMap.mp hnd.2).2
        rw [findSome?_nodeOf?_of_pw_mem hpw hcmem hj_c, hcu]

end StepTracking

attribute [nolint defsWithUnderscore]
  nodeOf? childrenUnionOf childrenOf AllMarkedFalse ChildSubset

end Papers.arxiv_2204_06079

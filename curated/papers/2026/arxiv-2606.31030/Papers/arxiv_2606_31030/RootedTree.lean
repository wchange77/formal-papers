module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo Navarro, Francisco Olivares,
   "Optimal-Time Contextual Pattern Matching in Compressed Space", arXiv:2606.31030,
   https://arxiv.org/abs/2606.31030. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Rooted Trees and Weighted Ancestor Specifications

This module defines finite rooted trees `RootedTree n` on `Fin n` together with ancestor and
level-ancestor operations, subtrees, children, leaf predicates, subtree-size identities, weakly
increasing weights, and the exact weighted ancestor specification (`IsWeightedAncestor`,
`weightedAncestor`, and integer-to-natural shift `shiftIntWeight`).

## Main definitions

* `Papers.arxiv_2606_31030.RootedTree`: finite rooted tree on `Fin n`.
* `Papers.arxiv_2606_31030.RootedTree.levelAncestor`: depth-indexed ancestor.
* `Papers.arxiv_2606_31030.RootedTree.IsWeightedAncestor`: lowest ancestor of weight `≤ t`.
* `Papers.arxiv_2606_31030.RootedTree.weightedAncestor`: computable `ℕ`-weighted ancestor.

## Main results

* `Papers.arxiv_2606_31030.RootedTree.depth_lt`: every node has depth `< n`.
* `Papers.arxiv_2606_31030.RootedTree.subtreeSize_eq`: recursive subtree-size identity.
* `Papers.arxiv_2606_31030.RootedTree.weightedAncestor_eq_some_iff`: exact soundness/completeness.
* `Papers.arxiv_2606_31030.RootedTree.isWeightedAncestor_int_iff_nat`: `ℤ` to `ℕ` weight shift.
-/

public section

namespace Papers.arxiv_2606_31030

open Finset

/-- A finite rooted tree on `Fin n` specified by its `root`, `parent` pointer, and `depth`. -/
structure RootedTree (n : ℕ) where
  /-- The root vertex. -/
  root : Fin n
  /-- Parent pointer (`parent root = root`). -/
  parent : Fin n → Fin n
  /-- Depth from the root (`depth root = 0`). -/
  depth : Fin n → ℕ
  /-- The root is its own parent. -/
  parent_root : parent root = root
  /-- The root has depth `0`. -/
  depth_root : depth root = 0
  /-- Every non-root vertex has depth one more than its parent. -/
  depth_parent : ∀ u : Fin n, u ≠ root → depth (parent u) + 1 = depth u

namespace RootedTree

variable {n : ℕ} (T : RootedTree n)

/-! ## Basic depth, ancestor, and level-ancestor properties -/

/-- A node has depth `0` if and only if it is the root. -/
theorem depth_eq_zero_iff (u : Fin n) : T.depth u = 0 ↔ u = T.root := by
  constructor
  · intro h
    by_contra hne
    have := T.depth_parent u hne
    omega
  · rintro rfl; exact T.depth_root

/-- A node is its own parent if and only if it is the root. -/
theorem parent_eq_self_iff (u : Fin n) : T.parent u = u ↔ u = T.root := by
  constructor
  · intro h
    by_contra hne
    have := T.depth_parent u hne
    rw [h] at this; omega
  · rintro rfl; exact T.parent_root

/-- Taking a parent never increases depth. -/
theorem depth_parent_le (u : Fin n) : T.depth (T.parent u) ≤ T.depth u := by
  by_cases h : u = T.root
  · subst h; rw [T.parent_root]
  · have := T.depth_parent u h; omega

/-- The `k`-th ancestor of `u` (iterating `parent` `k` times). -/
def ancestor (k : ℕ) (u : Fin n) : Fin n := T.parent^[k] u

@[simp] theorem ancestor_zero (u : Fin n) : T.ancestor 0 u = u := by
  unfold ancestor; rfl

theorem ancestor_succ (k : ℕ) (u : Fin n) : T.ancestor (k + 1) u = T.ancestor k (T.parent u) :=
  Function.iterate_succ_apply T.parent k u

theorem ancestor_succ' (k : ℕ) (u : Fin n) : T.ancestor (k + 1) u = T.parent (T.ancestor k u) :=
  Function.iterate_succ_apply' T.parent k u

theorem ancestor_add (j k : ℕ) (u : Fin n) :
    T.ancestor (j + k) u = T.ancestor j (T.ancestor k u) :=
  Function.iterate_add_apply T.parent j k u

@[simp] theorem ancestor_root (k : ℕ) : T.ancestor k T.root = T.root := by
  induction k with
  | zero => exact T.ancestor_zero T.root
  | succ k ih => rw [ancestor_succ', ih, T.parent_root]

/-- Stepping up `k ≤ depth u` steps decreases depth by exactly `k`. -/
theorem depth_ancestor_of_le {k : ℕ} {u : Fin n} (hk : k ≤ T.depth u) :
    T.depth (T.ancestor k u) + k = T.depth u := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    have hne : u ≠ T.root := by
      intro h; subst h; rw [T.depth_root] at hk; omega
    have hdp := T.depth_parent u hne
    rw [ancestor_succ]
    have := ih (u := T.parent u) (by omega)
    omega

/-- Stepping up `depth u` steps from `u` reaches `root`. -/
@[simp] theorem ancestor_depth (u : Fin n) : T.ancestor (T.depth u) u = T.root := by
  rw [← T.depth_eq_zero_iff]
  have := T.depth_ancestor_of_le (u := u) (le_refl _)
  omega

/-- Stepping up at least `depth u` steps reaches `root`. -/
theorem ancestor_of_ge {k : ℕ} {u : Fin n} (hk : T.depth u ≤ k) : T.ancestor k u = T.root := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm, ancestor_add, ancestor_depth, ancestor_root]

/-- Every node in an `n`-node tree has depth strictly less than `n`. -/
theorem depth_lt (u : Fin n) : T.depth u < n := by
  let f : ℕ → Fin n := fun k => T.ancestor k u
  have hinj : Set.InjOn f (Finset.range (T.depth u + 1)) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_range] at ha hb
    have h1 := T.depth_ancestor_of_le (u := u) (by omega : a ≤ T.depth u)
    have h2 := T.depth_ancestor_of_le (u := u) (by omega : b ≤ T.depth u)
    change T.ancestor a u = T.ancestor b u at hab
    rw [hab] at h1; omega
  have hcard : ((Finset.range (T.depth u + 1)).image f).card = T.depth u + 1 := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hle : ((Finset.range (T.depth u + 1)).image f).card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ ((Finset.range (T.depth u + 1)).image f)
  omega

/-- The ancestor of `u` at depth `d` (equals `u` if `d ≥ depth u`). -/
def levelAncestor (u : Fin n) (d : ℕ) : Fin n := T.ancestor (T.depth u - d) u

theorem depth_levelAncestor {u : Fin n} {d : ℕ} (hd : d ≤ T.depth u) :
    T.depth (T.levelAncestor u d) = d := by
  unfold levelAncestor
  have := T.depth_ancestor_of_le (k := T.depth u - d) (u := u) (Nat.sub_le (T.depth u) d)
  omega

@[simp] theorem levelAncestor_zero (u : Fin n) : T.levelAncestor u 0 = T.root := by
  simp [levelAncestor]

@[simp] theorem levelAncestor_self (u : Fin n) : T.levelAncestor u (T.depth u) = u := by
  simp [levelAncestor]

theorem levelAncestor_levelAncestor {u : Fin n} {d₁ d₂ : ℕ}
    (hd₁ : d₁ ≤ d₂) (hd₂ : d₂ ≤ T.depth u) :
    T.levelAncestor (T.levelAncestor u d₂) d₁ = T.levelAncestor u d₁ := by
  have hd : T.depth (T.ancestor (T.depth u - d₂) u) = d₂ := T.depth_levelAncestor hd₂
  unfold levelAncestor
  rw [hd, ← ancestor_add]
  congr 1; omega

/-! ## Ancestor relation -/

/-- `a` is an ancestor of `u` (including `a = u`). -/
@[expose] def IsAncestor (a u : Fin n) : Prop :=
  T.depth a ≤ T.depth u ∧ T.ancestor (T.depth u - T.depth a) u = a

instance instDecidableRelIsAncestor : DecidableRel T.IsAncestor :=
  fun a u => inferInstanceAs
    (Decidable (T.depth a ≤ T.depth u ∧ T.ancestor (T.depth u - T.depth a) u = a))

theorem isAncestor_iff_exists {a u : Fin n} : T.IsAncestor a u ↔ ∃ k, T.ancestor k u = a := by
  constructor
  · rintro ⟨_, h⟩; exact ⟨_, h⟩
  · rintro ⟨k, rfl⟩
    by_cases hk : k ≤ T.depth u
    · have hd := T.depth_ancestor_of_le hk
      exact ⟨by omega, by congr 1; omega⟩
    · have hr := T.ancestor_of_ge (u := u) (by omega : T.depth u ≤ k)
      rw [hr]
      refine ⟨by rw [T.depth_root]; exact Nat.zero_le _, ?_⟩
      simp [T.depth_root]

theorem isAncestor_refl (u : Fin n) : T.IsAncestor u u := by
  simp [IsAncestor]

theorem isAncestor_trans {a b c : Fin n} (hab : T.IsAncestor a b) (hbc : T.IsAncestor b c) :
    T.IsAncestor a c := by
  rw [isAncestor_iff_exists] at hab hbc ⊢
  obtain ⟨k₁, rfl⟩ := hab
  obtain ⟨k₂, rfl⟩ := hbc
  exact ⟨k₁ + k₂, T.ancestor_add k₁ k₂ c⟩

theorem isAncestor_antisymm {a b : Fin n} (hab : T.IsAncestor a b) (hba : T.IsAncestor b a) :
    a = b := by
  have hdeq : T.depth a = T.depth b := le_antisymm hab.1 hba.1
  have := hab.2
  rw [hdeq, Nat.sub_self, ancestor_zero] at this
  exact this.symm

theorem isAncestor_root (u : Fin n) : T.IsAncestor T.root u :=
  T.isAncestor_iff_exists.mpr ⟨T.depth u, T.ancestor_depth u⟩

theorem isAncestor_parent (u : Fin n) : T.IsAncestor (T.parent u) u :=
  T.isAncestor_iff_exists.mpr ⟨1, by rw [ancestor_succ, ancestor_zero]⟩

theorem isAncestor_ancestor (k : ℕ) (u : Fin n) : T.IsAncestor (T.ancestor k u) u :=
  T.isAncestor_iff_exists.mpr ⟨k, rfl⟩

theorem isAncestor_levelAncestor (u : Fin n) (d : ℕ) : T.IsAncestor (T.levelAncestor u d) u :=
  T.isAncestor_ancestor _ u

theorem isAncestor_eq_levelAncestor {a u : Fin n} (h : T.IsAncestor a u) :
    T.levelAncestor u (T.depth a) = a := h.2

/-- Two ancestors of the same node `u` are ordered by depth. -/
theorem isAncestor_iff_depth_le_of_ancestors {a b u : Fin n}
    (ha : T.IsAncestor a u) (hb : T.IsAncestor b u) :
    T.IsAncestor a b ↔ T.depth a ≤ T.depth b := by
  constructor
  · exact fun h => h.1
  · intro hle
    refine ⟨hle, ?_⟩
    have hsub : T.depth b - T.depth a + (T.depth u - T.depth b) = T.depth u - T.depth a := by
      have := ha.1; have := hb.1; omega
    calc T.ancestor (T.depth b - T.depth a) b
        = T.ancestor (T.depth b - T.depth a) (T.ancestor (T.depth u - T.depth b) u) := by
          rw [hb.2]
      _ = T.ancestor (T.depth b - T.depth a + (T.depth u - T.depth b)) u := by
          rw [← T.ancestor_add]
      _ = T.ancestor (T.depth u - T.depth a) u := by rw [hsub]
      _ = a := ha.2

theorem isAncestor_of_ne_root_iff {a u : Fin n} (hne : u ≠ T.root) :
    T.IsAncestor a u ↔ a = u ∨ T.IsAncestor a (T.parent u) := by
  constructor
  · intro h
    by_cases heq : a = u
    · exact Or.inl heq
    · right
      rw [isAncestor_iff_exists] at h ⊢
      obtain ⟨k, hk⟩ := h
      cases k with
      | zero => rw [ancestor_zero] at hk; exact absurd hk.symm heq
      | succ k => rw [ancestor_succ] at hk; exact ⟨k, hk⟩
  · rintro (rfl | hp)
    · exact T.isAncestor_refl a
    · exact T.isAncestor_trans hp (T.isAncestor_parent u)

theorem isAncestor_parent_of_strict {a u : Fin n} (h : T.IsAncestor a u) (hne : a ≠ u) :
    T.IsAncestor a (T.parent u) := by
  have hu : u ≠ T.root := by
    intro hr; subst hr
    have h1 := h.1; rw [T.depth_root] at h1
    exact hne ((T.depth_eq_zero_iff a).mp (by omega))
  exact ((T.isAncestor_of_ne_root_iff hu).mp h).resolve_left hne

/-! ## Children, subtrees, sizes, and leaves -/

/-- The children of `u` (all non-root nodes whose parent is `u`). -/
def children (u : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun v => v ≠ T.root ∧ T.parent v = u)

theorem mem_children_iff {u v : Fin n} : v ∈ T.children u ↔ v ≠ T.root ∧ T.parent v = u := by
  simp [children]

/-- The subtree rooted at `u` (all descendants of `u`, including `u`). -/
def subtree (u : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun v => T.IsAncestor u v)

theorem mem_subtree_iff {u v : Fin n} : v ∈ T.subtree u ↔ T.IsAncestor u v := by
  simp [subtree]

theorem mem_subtree_self (u : Fin n) : u ∈ T.subtree u :=
  (T.mem_subtree_iff).mpr (T.isAncestor_refl u)

theorem subtree_root_eq_univ : T.subtree T.root = Finset.univ := by
  ext v; simp [mem_subtree_iff, isAncestor_root]

theorem subtree_disjoint_of_incomparable {u v : Fin n}
    (h1 : ¬ T.IsAncestor u v) (h2 : ¬ T.IsAncestor v u) :
    Disjoint (T.subtree u) (T.subtree v) := by
  rw [Finset.disjoint_left]
  intro w hwu hwv
  rw [mem_subtree_iff] at hwu hwv
  by_cases hd : T.depth u ≤ T.depth v
  · exact h1 ((T.isAncestor_iff_depth_le_of_ancestors hwu hwv).mpr hd)
  · exact h2 ((T.isAncestor_iff_depth_le_of_ancestors hwv hwu).mpr (by omega))

theorem subtree_disjoint_children {u c₁ c₂ : Fin n}
    (hc₁ : c₁ ∈ T.children u) (hc₂ : c₂ ∈ T.children u) (hne : c₁ ≠ c₂) :
    Disjoint (T.subtree c₁) (T.subtree c₂) := by
  rw [mem_children_iff] at hc₁ hc₂
  have hd₁ := T.depth_parent c₁ hc₁.1; rw [hc₁.2] at hd₁
  have hd₂ := T.depth_parent c₂ hc₂.1; rw [hc₂.2] at hd₂
  refine T.subtree_disjoint_of_incomparable ?_ ?_
  · intro h
    have heq := h.2
    rw [show T.depth c₂ - T.depth c₁ = 0 by omega, ancestor_zero] at heq
    exact hne heq.symm
  · intro h
    have heq := h.2
    rw [show T.depth c₁ - T.depth c₂ = 0 by omega, ancestor_zero] at heq
    exact hne heq

theorem subtree_eq_insert_biUnion_children (u : Fin n) :
    T.subtree u = insert u ((T.children u).biUnion T.subtree) := by
  ext v
  simp only [mem_subtree_iff, Finset.mem_insert, Finset.mem_biUnion, mem_children_iff]
  constructor
  · intro huv
    by_cases hvu : v = u
    · exact Or.inl hvu
    · right
      have hd_lt : T.depth u < T.depth v := by
        have hle := huv.1
        by_contra hge
        have heq : T.depth u = T.depth v := by omega
        have h2 := huv.2; rw [heq, Nat.sub_self, ancestor_zero] at h2
        exact hvu h2
      let c := T.levelAncestor v (T.depth u + 1)
      have hc_anc : T.IsAncestor c v := T.isAncestor_levelAncestor v _
      have hc_dep : T.depth c = T.depth u + 1 := T.depth_levelAncestor (by omega)
      have hc_ne : c ≠ T.root := by
        intro hr; rw [hr, T.depth_root] at hc_dep; omega
      have hc_par : T.parent c = u := by
        have h1 : T.parent c = T.levelAncestor v (T.depth u) := by
          change T.parent (T.ancestor (T.depth v - (T.depth u + 1)) v) =
            T.ancestor (T.depth v - T.depth u) v
          rw [← ancestor_succ']
          congr 1; omega
        rw [h1]; exact huv.2
      exact ⟨c, ⟨hc_ne, hc_par⟩, hc_anc⟩
  · rintro (rfl | ⟨c, ⟨_, rfl⟩, hcv⟩)
    · exact T.isAncestor_refl v
    · exact T.isAncestor_trans (T.isAncestor_parent c) hcv

/-- Number of vertices in the subtree rooted at `u`. -/
def subtreeSize (u : Fin n) : ℕ := (T.subtree u).card

theorem card_subtree (u : Fin n) : (T.subtree u).card = T.subtreeSize u := by
  unfold subtreeSize; rfl

theorem subtreeSize_eq (u : Fin n) :
    T.subtreeSize u = 1 + ∑ c ∈ T.children u, T.subtreeSize c := by
  unfold subtreeSize
  rw [T.subtree_eq_insert_biUnion_children u]
  have hnotmem : u ∉ (T.children u).biUnion T.subtree := by
    simp only [Finset.mem_biUnion, mem_children_iff, mem_subtree_iff]
    rintro ⟨c, ⟨hcne, hcpar⟩, hcu⟩
    have hd1 := T.depth_parent c hcne; rw [hcpar] at hd1
    have hd2 := hcu.1; omega
  rw [Finset.card_insert_of_notMem hnotmem, Finset.card_biUnion]
  · omega
  · intro c₁ hc₁ c₂ hc₂ hne
    exact T.subtree_disjoint_children hc₁ hc₂ hne

theorem subtreeSize_pos (u : Fin n) : 0 < T.subtreeSize u := by
  rw [T.subtreeSize_eq]; omega

theorem subtreeSize_le (u : Fin n) : T.subtreeSize u ≤ n := by
  simpa [subtreeSize, Fintype.card_fin] using Finset.card_le_univ (T.subtree u)

theorem subtreeSize_root : T.subtreeSize T.root = n := by
  simp [subtreeSize, subtree_root_eq_univ]

theorem subtreeSize_lt_parent {u : Fin n} (hne : u ≠ T.root) :
    T.subtreeSize u < T.subtreeSize (T.parent u) := by
  rw [T.subtreeSize_eq (T.parent u)]
  have hmem : u ∈ T.children (T.parent u) := (T.mem_children_iff).mpr ⟨hne, rfl⟩
  have hle : T.subtreeSize u ≤ ∑ c ∈ T.children (T.parent u), T.subtreeSize c :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
  omega

theorem subtreeSize_le_of_isAncestor {a u : Fin n} (h : T.IsAncestor a u) :
    T.subtreeSize u ≤ T.subtreeSize a := by
  refine Finset.card_le_card ?_
  intro v hv
  rw [mem_subtree_iff] at hv ⊢
  exact T.isAncestor_trans h hv

/-- Leaf predicate (`true` iff `u` has no children). -/
def isLeaf (u : Fin n) : Bool := decide (T.children u = ∅)

theorem isLeaf_iff (u : Fin n) : T.isLeaf u = true ↔ T.children u = ∅ := by
  simp [isLeaf]

theorem subtreeSize_eq_one_iff_isLeaf (u : Fin n) : T.subtreeSize u = 1 ↔ T.isLeaf u = true := by
  rw [T.subtreeSize_eq, T.isLeaf_iff]
  constructor
  · intro h
    by_contra hne
    obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hpos := T.subtreeSize_pos c
    have hle := Finset.single_le_sum (f := T.subtreeSize) (fun _ _ => Nat.zero_le _) hc
    omega
  · intro h; simp [h]

/-! ## Weights and weighted ancestor specification -/

/-- Node weights are weakly increasing from the root towards descendants. -/
@[expose] def WeaklyIncreasing {α : Type*} [LE α] (wt : Fin n → α) : Prop :=
  ∀ u : Fin n, u ≠ T.root → wt (T.parent u) ≤ wt u

theorem WeaklyIncreasing.ancestor_le {T : RootedTree n} {α : Type*} [Preorder α] {wt : Fin n → α}
    (hw : T.WeaklyIncreasing wt) {a u : Fin n} (h : T.IsAncestor a u) : wt a ≤ wt u := by
  rw [isAncestor_iff_exists] at h
  obtain ⟨k, rfl⟩ := h
  induction k generalizing u with
  | zero => rw [ancestor_zero]
  | succ k ih =>
    rw [ancestor_succ]
    by_cases hu : u = T.root
    · subst hu; rw [T.parent_root, ancestor_root]
    · exact le_trans (ih (u := T.parent u)) (hw u hu)

/-- `a` is the lowest (deepest) ancestor of `u` with `wt a ≤ t`. -/
@[expose] def IsWeightedAncestor {α : Type*} [LE α] (wt : Fin n → α) (u : Fin n) (t : α)
    (a : Fin n) : Prop :=
  T.IsAncestor a u ∧ wt a ≤ t ∧ ∀ b, T.IsAncestor b u → wt b ≤ t → T.IsAncestor b a

theorem IsWeightedAncestor.unique {T : RootedTree n} {α : Type*} [LE α] {wt : Fin n → α}
    {u : Fin n} {t : α} {a₁ a₂ : Fin n}
    (h1 : T.IsWeightedAncestor wt u t a₁) (h2 : T.IsWeightedAncestor wt u t a₂) :
    a₁ = a₂ :=
  T.isAncestor_antisymm (h2.2.2 a₁ h1.1 h1.2.1) (h1.2.2 a₂ h2.1 h2.2.1)

/-- `IsWeightedAncestor` depends only on the `≤ t` predicate on vertex weights. -/
theorem isWeightedAncestor_iff_of_le_iff {α β : Type*} [LE α] [LE β]
    {wt₁ : Fin n → α} {wt₂ : Fin n → β} {t₁ : α} {t₂ : β} {u a : Fin n}
    (hle : ∀ v : Fin n, wt₁ v ≤ t₁ ↔ wt₂ v ≤ t₂) :
    T.IsWeightedAncestor wt₁ u t₁ a ↔ T.IsWeightedAncestor wt₂ u t₂ a := by
  simp only [IsWeightedAncestor, hle]

private def weightedAncestorWalk (wt : Fin n → ℕ) (t : ℕ) : ℕ → Fin n → Option (Fin n)
  | 0, u => if wt u ≤ t then some u else none
  | k + 1, u => if wt u ≤ t then some u else weightedAncestorWalk wt t k (T.parent u)

/-- Exact computable weighted ancestor on `ℕ`-weighted rooted trees. -/
def weightedAncestor (wt : Fin n → ℕ) (u : Fin n) (t : ℕ) : Option (Fin n) :=
  T.weightedAncestorWalk wt t (T.depth u) u

private theorem weightedAncestorWalk_spec {wt : Fin n → ℕ} (t : ℕ) :
    ∀ (k : ℕ) (u : Fin n), T.depth u = k →
      match T.weightedAncestorWalk wt t k u with
      | some a => T.IsWeightedAncestor wt u t a
      | none => t < wt T.root := by
  intro k
  induction k with
  | zero =>
    intro u hu
    have hr : u = T.root := (T.depth_eq_zero_iff u).mp hu
    subst hr
    unfold weightedAncestorWalk
    split_ifs with hle
    · refine ⟨T.isAncestor_refl _, hle, fun b hb _ => ?_⟩
      have := hb.1; rw [T.depth_root] at this
      have hb0 : b = T.root := (T.depth_eq_zero_iff b).mp (by omega)
      subst hb0; exact T.isAncestor_refl _
    · omega
  | succ k ih =>
    intro u hu
    have hne : u ≠ T.root := by
      intro hr; subst hr; rw [T.depth_root] at hu; omega
    have hdp : T.depth (T.parent u) = k := by have := T.depth_parent u hne; omega
    unfold weightedAncestorWalk
    split_ifs with hle
    · exact ⟨T.isAncestor_refl u, hle, fun b hb _ => hb⟩
    · have hrec := ih (T.parent u) hdp
      cases hwalk : T.weightedAncestorWalk wt t k (T.parent u) with
      | none => rw [hwalk] at hrec; exact hrec
      | some a =>
        rw [hwalk] at hrec
        refine ⟨T.isAncestor_trans hrec.1 (T.isAncestor_parent u), hrec.2.1, fun b hbu hbt => ?_⟩
        have hbne : b ≠ u := by intro heq; subst heq; omega
        exact hrec.2.2 b (T.isAncestor_parent_of_strict hbu hbne) hbt

theorem weightedAncestor_eq_some_iff {wt : Fin n → ℕ} (hw : T.WeaklyIncreasing wt)
    {u a : Fin n} {t : ℕ} :
    T.weightedAncestor wt u t = some a ↔ T.IsWeightedAncestor wt u t a := by
  have hsp := T.weightedAncestorWalk_spec (wt := wt) t (T.depth u) u rfl
  unfold weightedAncestor
  cases h : T.weightedAncestorWalk wt t (T.depth u) u with
  | none =>
    rw [h] at hsp
    simp only [reduceCtorEq, false_iff]
    intro hwa
    have := hw.ancestor_le (T.isAncestor_root a)
    have := hwa.2.1
    omega
  | some a' =>
    rw [h] at hsp
    simp only [Option.some.injEq]
    constructor
    · rintro rfl; exact hsp
    · intro hwa; exact hsp.unique hwa

theorem weightedAncestor_eq_none_iff {wt : Fin n → ℕ} (hw : T.WeaklyIncreasing wt)
    {u : Fin n} {t : ℕ} :
    T.weightedAncestor wt u t = none ↔ t < wt T.root := by
  have hsp := T.weightedAncestorWalk_spec (wt := wt) t (T.depth u) u rfl
  unfold weightedAncestor
  cases h : T.weightedAncestorWalk wt t (T.depth u) u with
  | none => rw [h] at hsp; simp [hsp]
  | some a =>
    rw [h] at hsp
    simp only [reduceCtorEq, false_iff, not_lt]
    exact le_trans (hw.ancestor_le (T.isAncestor_root a)) hsp.2.1

/-- Shifting an integer weight function `wt : Fin n → ℤ` by `wt root` produces an equivalent
`ℕ`-valued weakly increasing weight function. -/
def shiftIntWeight (wt : Fin n → ℤ) (u : Fin n) : ℕ :=
  (wt u - wt T.root).toNat

theorem shiftIntWeight_root (wt : Fin n → ℤ) : T.shiftIntWeight wt T.root = 0 := by
  simp [shiftIntWeight]

theorem shiftIntWeight_weaklyIncreasing {wt : Fin n → ℤ} (hw : T.WeaklyIncreasing wt) :
    T.WeaklyIncreasing (T.shiftIntWeight wt) := by
  intro u hne
  have h1 : wt T.root ≤ wt (T.parent u) := hw.ancestor_le (T.isAncestor_root _)
  have h2 : wt (T.parent u) ≤ wt u := hw u hne
  unfold shiftIntWeight; omega

theorem isWeightedAncestor_int_iff_nat {wt : Fin n → ℤ} (hw : T.WeaklyIncreasing wt)
    {u a : Fin n} {t : ℤ} (ht : wt T.root ≤ t) :
    T.IsWeightedAncestor wt u t a ↔
      T.IsWeightedAncestor (T.shiftIntWeight wt) u (t - wt T.root).toNat a := by
  have hle : ∀ v : Fin n, wt v ≤ t ↔ T.shiftIntWeight wt v ≤ (t - wt T.root).toNat := by
    intro v
    have hrv : wt T.root ≤ wt v := hw.ancestor_le (T.isAncestor_root v)
    unfold shiftIntWeight; omega
  simp only [IsWeightedAncestor, hle]

end RootedTree

end Papers.arxiv_2606_31030

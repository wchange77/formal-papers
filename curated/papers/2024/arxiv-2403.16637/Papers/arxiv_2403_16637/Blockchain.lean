module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Praveen, Raghavendra Ramesh, Isaac
   Doidge, "Formally Verifying the Safety of Pipelined Moonshot Consensus Protocol",
   arXiv:2403.16637, https://arxiv.org/abs/2403.16637. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.List.Basic
public import Mathlib.Logic.Relation
import Mathlib.Data.List.Infix

/-!
# Blockchain Tree, Parent Relation, and Ancestor Transitive Closure

This module formalizes the block-tree carrier and ancestor/prefix relations underlying the safety
proof of Pipelined Moonshot in M. Praveen, Raghavendra Ramesh, and Isaac Doidge,
*Formally Verifying the Safety of Pipelined Moonshot Consensus Protocol* (`arXiv:2403.16637`,
Sections 3, 4.2, 4.3, and 5).

## Main definitions

* `Papers.arxiv_2403_16637.Block`: inductive block tree rooted at `genesis`, where each
  non-genesis block records its view number, unique parent block (modeling collision-resistant
  parent hash pointers), and payload.
* `Papers.arxiv_2403_16637.Block.view`, `Block.height`, `Block.parent?`: view number,
  height in the chain, and immediate parent of a block.
* `Papers.arxiv_2403_16637.DirectlyExtends`: immediate parent-child extension relation.
* `Papers.arxiv_2403_16637.IsAncestor`, `Papers.arxiv_2403_16637.IsProperAncestor`:
  reflexive-transitive and transitive closures of the parent relation.
* `Papers.arxiv_2403_16637.Block.chain`, `Papers.arxiv_2403_16637.Block.ancestors`:
  canonical root-to-block list and finite set of all ancestors of a block.

## Main results

* `Papers.arxiv_2403_16637.isAncestor_iff_chain_isPrefix`: a block `a` is an ancestor of `b`
  if and only if `a.chain` is a prefix of `b.chain`.
* `Papers.arxiv_2403_16637.isAncestor_or_of_common_descendant`: any two ancestors of a common
  block are ancestor-comparable.
* `Papers.arxiv_2403_16637.directlyExtends_iff_cover`: first-order definability of the base
  parent relation as the Hasse cover relation of its transitive closure (`arXiv:2403.16637`,
  Section 5, *Transitive closure*).
-/

public section

namespace Papers.arxiv_2403_16637

/-- A block in the blockchain tree, rooted at `genesis`. Each non-genesis block carries its
proposal `view`, its unique immediate `parent` block (modeling collision-resistant hash pointers),
and an opaque transaction `payload` (`arXiv:2403.16637`, Section 3). -/
inductive Block (Payload : Type*) where
  /-- The unique genesis block at view `0` and height `0`. -/
  | genesis : Block Payload
  /-- A non-genesis block proposed in `view`, directly extending `parent`, carrying `payload`. -/
  | mk (view : ℕ) (parent : Block Payload) (payload : Payload) : Block Payload
  deriving @[expose] DecidableEq

namespace Block

/-- The view (round) number in which a block was proposed (`0` for `genesis`). -/
@[expose] def view {Payload : Type*} : Block Payload → ℕ
  | .genesis => 0
  | .mk v _ _ => v

/-- The height (chain depth) of a block (`0` for `genesis`, `parent.height + 1` otherwise). -/
@[expose] def height {Payload : Type*} : Block Payload → ℕ
  | .genesis => 0
  | .mk _ p _ => p.height + 1

/-- The immediate parent of a block (`none` for `genesis`, `some p` for `mk v p d`). -/
@[expose] def parent? {Payload : Type*} : Block Payload → Option (Block Payload)
  | .genesis => none
  | .mk _ p _ => some p

/-- The ordered blockchain from `genesis` up to and including `b`. -/
@[expose] def chain {Payload : Type*} : Block Payload → List (Block Payload)
  | .genesis => [.genesis]
  | .mk v p d => p.chain ++ [.mk v p d]

/-- The finite set of all ancestors of `b` (including `b` itself and `genesis`). -/
@[expose] def ancestors {Payload : Type*} [DecidableEq Payload] :
    Block Payload → Finset (Block Payload)
  | .genesis => {.genesis}
  | .mk v p d => insert (.mk v p d) p.ancestors

@[simp]
theorem view_genesis {Payload : Type*} : (Block.genesis : Block Payload).view = 0 := rfl

@[simp]
theorem view_mk {Payload : Type*} (v : ℕ) (p : Block Payload) (d : Payload) :
    (Block.mk v p d).view = v := rfl

@[simp]
theorem height_genesis {Payload : Type*} : (Block.genesis : Block Payload).height = 0 := rfl

@[simp]
theorem height_mk {Payload : Type*} (v : ℕ) (p : Block Payload) (d : Payload) :
    (Block.mk v p d).height = p.height + 1 := rfl

@[simp]
theorem parent?_genesis {Payload : Type*} :
    (Block.genesis : Block Payload).parent? = none := rfl

@[simp]
theorem parent?_mk {Payload : Type*} (v : ℕ) (p : Block Payload) (d : Payload) :
    (Block.mk v p d).parent? = some p := rfl

@[simp]
theorem chain_genesis {Payload : Type*} :
    (Block.genesis : Block Payload).chain = [.genesis] := rfl

@[simp]
theorem chain_mk {Payload : Type*} (v : ℕ) (p : Block Payload) (d : Payload) :
    (Block.mk v p d).chain = p.chain ++ [.mk v p d] := rfl

@[simp]
theorem ancestors_genesis {Payload : Type*} [DecidableEq Payload] :
    (Block.genesis : Block Payload).ancestors = {.genesis} := rfl

@[simp]
theorem ancestors_mk {Payload : Type*} [DecidableEq Payload]
    (v : ℕ) (p : Block Payload) (d : Payload) :
    (Block.mk v p d).ancestors = insert (.mk v p d) p.ancestors := rfl

/-- The length of `b.chain` is `b.height + 1`. -/
@[simp]
theorem length_chain {Payload : Type*} (b : Block Payload) :
    b.chain.length = b.height + 1 := by
  induction b with
  | genesis => rfl
  | mk v p d ih => simp [ih]

/-- Every block's chain is nonempty. -/
theorem chain_ne_nil {Payload : Type*} (b : Block Payload) : b.chain ≠ [] := by
  cases b <;> simp

/-- The last element of `b.chain` is `b` itself. -/
@[simp]
theorem getLast_chain {Payload : Type*} (b : Block Payload) :
    b.chain.getLast (chain_ne_nil b) = b := by
  cases b <;> simp

/-- `b.chain` uniquely determines `b`. -/
theorem chain_injective {Payload : Type*} : Function.Injective (@Block.chain Payload) := by
  intro a b h
  have hlast : a.chain.getLast (chain_ne_nil a) = b.chain.getLast (chain_ne_nil b) := by
    simp [h]
  simpa using hlast

/-- The block itself belongs to its own chain. -/
theorem mem_chain_self {Payload : Type*} (b : Block Payload) : b ∈ b.chain := by
  cases b <;> simp

end Block

/-- `child` directly extends `parent` when `parent` is the immediate parent of `child`. -/
@[expose] def DirectlyExtends {Payload : Type*} (child parent : Block Payload) : Prop :=
  child.parent? = some parent

instance instDecidableDirectlyExtends {Payload : Type*} [DecidableEq Payload]
    (child parent : Block Payload) : Decidable (DirectlyExtends child parent) :=
  inferInstanceAs (Decidable (child.parent? = some parent))

/-- `Block.mk v p d` directly extends `q` if and only if `p = q`. -/
@[simp]
theorem directlyExtends_mk_iff {Payload : Type*} (v : ℕ) (p q : Block Payload) (d : Payload) :
    DirectlyExtends (Block.mk v p d) q ↔ p = q := by
  simp [DirectlyExtends]

/-- `Block.mk v p d` directly extends `p`. -/
theorem directlyExtends_mk {Payload : Type*} (v : ℕ) (p : Block Payload) (d : Payload) :
    DirectlyExtends (Block.mk v p d) p := rfl

/-- `DirectlyExtends child parent` holds iff `child` is `Block.mk v parent d` for some `v, d`. -/
theorem directlyExtends_iff_exists {Payload : Type*} {child parent : Block Payload} :
    DirectlyExtends child parent ↔ ∃ v d, child = Block.mk v parent d := by
  cases child with
  | genesis => simp [DirectlyExtends]
  | mk v p d =>
    simp only [DirectlyExtends, Block.parent?_mk, Option.some.injEq]
    constructor
    · rintro rfl; exact ⟨v, d, rfl⟩
    · rintro ⟨_, _, h⟩; exact (Block.mk.inj h).2.1

/-- Every block has at most one immediate parent. -/
theorem DirectlyExtends.unique_parent {Payload : Type*} {child p₁ p₂ : Block Payload}
    (h₁ : DirectlyExtends child p₁) (h₂ : DirectlyExtends child p₂) : p₁ = p₂ := by
  rw [DirectlyExtends] at h₁ h₂
  exact Option.some.inj (h₁.symm.trans h₂)

/-- Direct extension strictly increases block height by `1`. -/
theorem DirectlyExtends.height_eq {Payload : Type*} {child parent : Block Payload}
    (h : DirectlyExtends child parent) : child.height = parent.height + 1 := by
  obtain ⟨v, d, rfl⟩ := directlyExtends_iff_exists.mp h
  rfl

/-- `genesis` does not directly extend any block. -/
@[simp]
theorem not_directlyExtends_genesis {Payload : Type*} (p : Block Payload) :
    ¬ DirectlyExtends (Block.genesis : Block Payload) p := by
  simp [DirectlyExtends]

/-- `a` is an ancestor of `b` (not necessarily strict): the reflexive-transitive closure of the
immediate parent-to-child relation (`arXiv:2403.16637`, Section 4.3). -/
@[expose] def IsAncestor {Payload : Type*} (a b : Block Payload) : Prop :=
  Relation.ReflTransGen (fun p c => DirectlyExtends c p) a b

/-- `a` is a proper (strict) ancestor of `b`: the transitive closure of the immediate
parent-to-child relation (`arXiv:2403.16637`, Section 5, *Transitive closure*). -/
@[expose] def IsProperAncestor {Payload : Type*} (a b : Block Payload) : Prop :=
  Relation.TransGen (fun p c => DirectlyExtends c p) a b

/-- Every block is an ancestor of itself. -/
theorem IsAncestor.refl {Payload : Type*} (b : Block Payload) : IsAncestor b b :=
  Relation.ReflTransGen.refl

/-- Transitivity of `IsAncestor`. -/
theorem IsAncestor.trans {Payload : Type*} {a b c : Block Payload}
    (hab : IsAncestor a b) (hbc : IsAncestor b c) : IsAncestor a c :=
  Relation.ReflTransGen.trans hab hbc

/-- Direct extension implies the ancestor relation. -/
theorem DirectlyExtends.isAncestor {Payload : Type*} {child parent : Block Payload}
    (h : DirectlyExtends child parent) : IsAncestor parent child :=
  Relation.ReflTransGen.single h

/-- Direct extension implies the proper ancestor relation. -/
theorem DirectlyExtends.isProperAncestor {Payload : Type*} {child parent : Block Payload}
    (h : DirectlyExtends child parent) : IsProperAncestor parent child :=
  Relation.TransGen.single h

/-- Proper ancestry implies ancestry. -/
theorem IsProperAncestor.isAncestor {Payload : Type*} {a b : Block Payload}
    (h : IsProperAncestor a b) : IsAncestor a b :=
  h.to_reflTransGen

/-- Transitivity of `IsProperAncestor`. -/
theorem IsProperAncestor.trans {Payload : Type*} {a b c : Block Payload}
    (hab : IsProperAncestor a b) (hbc : IsProperAncestor b c) : IsProperAncestor a c :=
  Relation.TransGen.trans hab hbc

/-- `genesis` is an ancestor of every block. -/
theorem isAncestor_genesis {Payload : Type*} (b : Block Payload) :
    IsAncestor Block.genesis b := by
  induction b with
  | genesis => exact IsAncestor.refl _
  | mk v p d ih =>
    exact ih.trans (DirectlyExtends.isAncestor (by simp [DirectlyExtends]))

/-- Ancestry implies non-decreasing height. -/
theorem IsAncestor.height_le {Payload : Type*} {a b : Block Payload}
    (h : IsAncestor a b) : a.height ≤ b.height := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih =>
    rw [hstep.height_eq]
    omega

/-- Proper ancestry strictly increases height. -/
theorem IsProperAncestor.height_lt {Payload : Type*} {a b : Block Payload}
    (h : IsProperAncestor a b) : a.height < b.height := by
  induction h with
  | single hstep =>
    rw [hstep.height_eq]
    omega
  | tail _ hstep ih =>
    rw [hstep.height_eq]
    omega

/-- Antisymmetry of `IsAncestor`. -/
theorem IsAncestor.antisymm {Payload : Type*} {a b : Block Payload}
    (hab : IsAncestor a b) (hba : IsAncestor b a) : a = b := by
  cases hab using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | head hstep hrest =>
    have hlt : a.height < b.height :=
      lt_of_lt_of_le (by rw [hstep.height_eq]; omega) (IsAncestor.height_le hrest)
    have hle := hba.height_le
    omega

/-- Equal heights among ancestor-related blocks imply equality. -/
theorem IsAncestor.eq_of_height_eq {Payload : Type*} {a b : Block Payload}
    (hab : IsAncestor a b) (heq : a.height = b.height) : a = b := by
  cases hab using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | head hstep hrest =>
    have hlt : a.height < b.height :=
      lt_of_lt_of_le (by rw [hstep.height_eq]; omega) (IsAncestor.height_le hrest)
    omega

/-- `IsProperAncestor` is irreflexive (no cycles in the block tree). -/
theorem IsProperAncestor.irrefl {Payload : Type*} (b : Block Payload) :
    ¬ IsProperAncestor b b := fun h => by
  have := h.height_lt
  omega

/-- `IsProperAncestor a b` iff `IsAncestor a b ∧ a ≠ b`. -/
theorem isProperAncestor_iff_isAncestor_ne {Payload : Type*} {a b : Block Payload} :
    IsProperAncestor a b ↔ IsAncestor a b ∧ a ≠ b := by
  constructor
  · intro h
    exact ⟨h.isAncestor, fun heq => IsProperAncestor.irrefl b (heq ▸ h)⟩
  · rintro ⟨hab, hne⟩
    cases hab using Relation.ReflTransGen.head_induction_on with
    | refl => exact absurd rfl hne
    | head hstep hrest =>
      exact Relation.TransGen.head' hstep hrest

/-- Characterization of `IsAncestor` on a non-genesis child `Block.mk v p d`. -/
theorem isAncestor_mk_iff {Payload : Type*} {a p : Block Payload} {v : ℕ} {d : Payload} :
    IsAncestor a (Block.mk v p d) ↔ a = Block.mk v p d ∨ IsAncestor a p := by
  constructor
  · intro h
    cases h with
    | refl => exact Or.inl rfl
    | @tail c _ hac hstep =>
      have hcp : c = p := hstep.unique_parent (by simp [DirectlyExtends])
      exact Or.inr (hcp ▸ hac)
  · rintro (rfl | hap)
    · exact IsAncestor.refl _
    · exact hap.trans (DirectlyExtends.isAncestor (by simp [DirectlyExtends]))

/-- Characterization of `IsAncestor` into `genesis`: only `genesis` is an ancestor of `genesis`. -/
@[simp]
theorem isAncestor_genesis_iff {Payload : Type*} {a : Block Payload} :
    IsAncestor a Block.genesis ↔ a = Block.genesis := by
  constructor
  · intro h
    exact h.antisymm (isAncestor_genesis a)
  · rintro rfl
    exact IsAncestor.refl _

/-- Membership in `b.ancestors` is equivalent to `IsAncestor a b`. -/
theorem mem_ancestors_iff {Payload : Type*} [DecidableEq Payload] {a b : Block Payload} :
    a ∈ b.ancestors ↔ IsAncestor a b := by
  induction b with
  | genesis => simp
  | mk v p d ih =>
    simp only [Block.ancestors_mk, Finset.mem_insert, ih, isAncestor_mk_iff]

/-- If `IsAncestor a b`, then `a.ancestors ⊆ b.ancestors`. -/
theorem IsAncestor.ancestors_subset {Payload : Type*} [DecidableEq Payload]
    {a b : Block Payload} (hab : IsAncestor a b) : a.ancestors ⊆ b.ancestors := by
  intro x hx
  rw [mem_ancestors_iff] at hx ⊢
  exact hx.trans hab

/-- `a.ancestors ⊆ b.ancestors` iff `IsAncestor a b`. -/
theorem ancestors_subset_iff_isAncestor {Payload : Type*} [DecidableEq Payload]
    {a b : Block Payload} : a.ancestors ⊆ b.ancestors ↔ IsAncestor a b := by
  constructor
  · intro hsub
    exact mem_ancestors_iff.mp (hsub (mem_ancestors_iff.mpr (IsAncestor.refl a)))
  · exact IsAncestor.ancestors_subset

/-- Membership in `b.chain` is equivalent to `IsAncestor a b`. -/
theorem mem_chain_iff_isAncestor {Payload : Type*} {a b : Block Payload} :
    a ∈ b.chain ↔ IsAncestor a b := by
  induction b with
  | genesis => simp
  | mk v p d ih =>
    simp only [Block.chain_mk, List.mem_append, List.mem_singleton, ih, isAncestor_mk_iff,
      or_comm]

/-- A block `a` is an ancestor of `b` if and only if `a.chain` is a prefix of `b.chain`. -/
theorem isAncestor_iff_chain_isPrefix {Payload : Type*} {a b : Block Payload} :
    IsAncestor a b ↔ a.chain <+: b.chain := by
  constructor
  · intro h
    induction h with
    | refl => exact List.prefix_rfl
    | @tail c d _ hstep ih =>
      obtain ⟨v, dat, rfl⟩ := directlyExtends_iff_exists.mp hstep
      rw [Block.chain_mk]
      exact ih.trans (List.prefix_append _ _)
  · intro hpre
    have ha : a ∈ b.chain := hpre.subset (Block.mem_chain_self a)
    exact mem_chain_iff_isAncestor.mp ha

/-- Any two prefixes of the same list are prefix-comparable. -/
private theorem list_prefix_or_prefix {α : Type*} {l₁ l₂ l : List α}
    (h₁ : l₁ <+: l) (h₂ : l₂ <+: l) : l₁ <+: l₂ ∨ l₂ <+: l₁ := by
  obtain ⟨t₁, rfl⟩ := h₁
  obtain ⟨t₂, ht₂⟩ := h₂
  rcases List.append_eq_append_iff.mp ht₂ with ⟨u, rfl, _⟩ | ⟨u, rfl, _⟩
  · exact Or.inr ⟨u, rfl⟩
  · exact Or.inl ⟨u, rfl⟩

/-- Any two ancestors of a common block are ancestor-comparable
(`arXiv:2403.16637`, Section 4.3). -/
theorem isAncestor_or_of_common_descendant {Payload : Type*} {a b c : Block Payload}
    (hac : IsAncestor a c) (hbc : IsAncestor b c) :
    IsAncestor a b ∨ IsAncestor b a := by
  rw [isAncestor_iff_chain_isPrefix] at hac hbc ⊢
  rw [isAncestor_iff_chain_isPrefix]
  exact list_prefix_or_prefix hac hbc

/-- Decidable instance for `IsAncestor` via `Block.ancestors`. -/
instance instDecidableIsAncestor {Payload : Type*} [DecidableEq Payload]
    (a b : Block Payload) : Decidable (IsAncestor a b) :=
  decidable_of_iff (a ∈ b.ancestors) mem_ancestors_iff

/-- First-order definability of the base parent relation from its transitive closure
(`arXiv:2403.16637`, Section 5, *Transitive closure* / `certified_block_ancestor_m5`): in the block
tree, `child` directly extends `parent` if and only if `parent` is a proper ancestor of `child`
with no strictly intermediate block `m` between `parent` and `child`. -/
theorem directlyExtends_iff_cover {Payload : Type*} {child parent : Block Payload} :
    DirectlyExtends child parent ↔
      IsProperAncestor parent child ∧
        ∀ m : Block Payload, IsProperAncestor parent m → ¬ IsProperAncestor m child := by
  constructor
  · intro h
    refine ⟨h.isProperAncestor, fun m hpm hmc => ?_⟩
    have h1 := hpm.height_lt
    have h2 := hmc.height_lt
    have h3 := h.height_eq
    omega
  · rintro ⟨hpc, hcover⟩
    cases hpc with
    | single hstep => exact hstep
    | @tail b _ hpb hbc => exact absurd hbc.isProperAncestor (hcover b hpb)

end Papers.arxiv_2403_16637

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Bolotov, "On the Expressive Power
   of the Normal Form for Branching-Time Temporal Logics", arXiv:2204.06736,
   https://arxiv.org/abs/2204.06736, DOI: https://doi.org/10.4204/EPTCS.358.19. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.OmegaSequence.Defs
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Set.Countable
public import Mathlib.Logic.Relation
public import Mathlib.SetTheory.Descriptive.Tree

import Cslib.Foundations.Data.OmegaSequence.Init
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# Tree Structure Notation

Formalizes Section 2 (`sec:tree-notation`) of Alexander Bolotov,
"On the Expressive Power of the Normal Form for Branching-Time Temporal Logics"
(`arXiv:2204.06736`, `main.tex:198-314`).

## Main definitions

- `RootedTree`: rooted directed trees (`def:tree`, `main.tex:203-212`) with paths, fullpaths,
  prefixes, suffixes (`def:prefix-suffix`, `main.tex:221-233`), and canonical depth.
- `LabelledTree`: `Alpha`-labelled trees (`Labelled Tree`, `main.tex:260-264`).
- `OmegaTree`: serial, at-most-countably-branching trees (`omega-tree-def`, `main.tex:291-304`).
- `BranchingTree`: ordered infinite trees with branching degrees in a finite set `D`, built on
  `Descriptive.tree ℕ`, together with the regular `d`-ary tree `regularTree`.

## Main results

- `RootedTree.suffix_closure`, `RootedTree.fusion_closure`, `RootedTree.limit_closure`:
  suffix, fusion, and limit closure properties (`main.tex:237-258`).
- `RootedTree.edge_depth_eq` and `OmegaTree.connected`: natural depth ordering and connectivity
  of `ω`-trees (`main.tex:214-219`, `main.tex:291-304`).
-/

public section

namespace Papers.arxiv_2204_06736

open Cslib

universe u v

/-- A rooted directed tree `T = (N, E)` with root `root`, matching Definition 1
(`def:tree`, `main.tex:203-212`) together with the tree parent/reachability invariants. -/
@[ext]
structure RootedTree (N : Type u) where
  /-- The distinguished root node `x₀ ∈ N`. -/
  root : N
  /-- The directed edge relation `E ⊆ N × N`. -/
  edge : Set (N × N)
  /-- The root has no incoming edges. -/
  no_parent_root : ∀ x, (x, root) ∉ edge
  /-- Every non-root node has a unique immediate predecessor (parent). -/
  unique_parent : ∀ y, y ≠ root → ∃! x, (x, y) ∈ edge
  /-- Every node is reachable from the root in finitely many steps. -/
  reachable : ∀ y, Relation.ReflTransGen (fun u v ↦ (u, v) ∈ edge) root y

namespace RootedTree

variable {N : Type u} (T : RootedTree N)

/-- An infinite path in `T`: a sequence `π` with `(π i, π (i + 1)) ∈ E` for all `i`
(`def:tree`, `main.tex:207-208`). -/
def IsPath (π : ωSequence N) : Prop :=
  ∀ i : ℕ, (π i, π (i + 1)) ∈ T.edge

/-- A fullpath in `T`: an infinite path originating at `T.root`
(`def:tree`, `main.tex:209-210`). -/
def IsFullpath (π : ωSequence N) : Prop :=
  π 0 = T.root ∧ T.IsPath π

/-- The set `Π_T` of all infinite paths of `T` (`def:tree`, `main.tex:210-211`). -/
def paths : Set (ωSequence N) :=
  { π | T.IsPath π }

/-- The set `X_T` of all fullpaths of `T` (`def:tree`, `main.tex:211`). -/
def fullpaths : Set (ωSequence N) :=
  { π | T.IsFullpath π }

/-- Connectivity of a tree: every node belongs to some fullpath
(`connectivity-tree`, `main.tex:214-219`). -/
def IsConnected : Prop :=
  ∀ x : N, ∃ π : ωSequence N, T.IsFullpath π ∧ ∃ i : ℕ, π i = x

/-- The finite prefix `[x₀, x_j]` of length `j + 1` of a path `π`
(`def:prefix-suffix`, `main.tex:224-228`). -/
def pathPrefix (π : ωSequence N) (j : ℕ) : List N :=
  π.take (j + 1)

/-- The infinite suffix `x_j, x_{j+1}, …` of a path `π` starting at index `j`
(`def:prefix-suffix`, `main.tex:228-230`). -/
def pathSuffix (π : ωSequence N) (j : ℕ) : ωSequence N :=
  π.drop j

/-- Suffix closure: every suffix of a path in `T` is itself a path in `T`
(`main.tex:239-241`). -/
theorem suffix_closure {π : ωSequence N} (hπ : T.IsPath π) (j : ℕ) :
    T.IsPath (pathSuffix π j) := by
  intro i
  simpa [pathSuffix, ωSequence.get_drop, Nat.add_assoc] using hπ (j + i)

/-- Fusion closure: following the prefix of `γ` up to position `j` and then following any
path `π` starting at `γ j` produces a valid path in `T` (`main.tex:241-245`). -/
theorem fusion_closure {γ π : ωSequence N} (hγ : T.IsPath γ) (hπ : T.IsPath π)
    (j : ℕ) (hmatch : π 0 = γ j) :
    T.IsPath (ωSequence.mk fun i ↦ if i < j then γ i else π (i - j)) := by
  intro i
  change (if i < j then γ i else π (i - j),
    if i + 1 < j then γ (i + 1) else π (i + 1 - j)) ∈ T.edge
  by_cases h1 : i + 1 < j
  · have h0 : i < j := by omega
    simp only [h0, h1, ↓reduceIte]
    exact hγ i
  · by_cases h0 : i < j
    · have hij : i + 1 = j := by omega
      simp only [h0, ↓reduceIte, hij, Nat.sub_self, lt_irrefl, hmatch]
      simpa [hij] using hγ i
    · simp only [h0, h1, ↓reduceIte]
      have hsub : i + 1 - j = (i - j) + 1 := by omega
      rw [hsub]
      exact hπ (i - j)

/-- Fusion of a fullpath prefix with a matching path remains a fullpath. -/
theorem fusion_closure_fullpath {γ π : ωSequence N} (hγ : T.IsFullpath γ) (hπ : T.IsPath π)
    (j : ℕ) (hmatch : π 0 = γ j) :
    T.IsFullpath (ωSequence.mk fun i ↦ if i < j then γ i else π (i - j)) := by
  refine ⟨?_, T.fusion_closure hγ.2 hπ j hmatch⟩
  change (if 0 < j then γ 0 else π (0 - j)) = T.root
  by_cases hj : 0 < j
  · simp [hj, hγ.1]
  · have hj0 : j = 0 := by omega
    subst hj0
    simp [hmatch, hγ.1]

/-- Cumulative offset for gluing finite path segments of lengths `steps 0, steps 1, …` in
limit closure. -/
def segStart (steps : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => segStart steps k + steps k

private lemma segStart_strictMono {steps : ℕ → ℕ} (hpos : ∀ k, 0 < steps k) :
    StrictMono (segStart steps) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  change segStart steps k < segStart steps k + steps k
  exact Nat.lt_add_of_pos_right (hpos k)

private lemma exists_seg {steps : ℕ → ℕ} (hpos : ∀ k, 0 < steps k) (i : ℕ) :
    ∃ k, segStart steps k ≤ i ∧ i < segStart steps (k + 1) := by
  induction i with
  | zero =>
    exact ⟨0, le_rfl, by simpa [segStart] using hpos 0⟩
  | succ i ih =>
    rcases ih with ⟨k, hk1, hk2⟩
    by_cases h : i + 1 < segStart steps (k + 1)
    · exact ⟨k, by omega, h⟩
    · have heq : i + 1 = segStart steps (k + 1) := by omega
      exact ⟨k + 1, heq.ge, by rw [heq]; exact segStart_strictMono hpos (Nat.lt_succ_self _)⟩

private lemma seg_unique {steps : ℕ → ℕ} (hpos : ∀ k, 0 < steps k) {i k₁ k₂ : ℕ}
    (h1 : segStart steps k₁ ≤ i ∧ i < segStart steps (k₁ + 1))
    (h2 : segStart steps k₂ ≤ i ∧ i < segStart steps (k₂ + 1)) :
    k₁ = k₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : segStart steps (k₁ + 1) ≤ segStart steps k₂ :=
      (segStart_strictMono hpos).monotone (Nat.succ_le_of_lt hlt)
    omega
  · have hle : segStart steps (k₂ + 1) ≤ segStart steps k₁ :=
      (segStart_strictMono hpos).monotone (Nat.succ_le_of_lt hgt)
    omega

/-- Limit closure: given a chain of paths `πs k` where each `πs (k + 1)` begins at node
`πs k (steps k)` (`0 < steps k`), there exists a fullpath `α` agreeing on every segment
`[segStart k, segStart (k + 1)]` with `πs k` (`main.tex:246-258`). -/
theorem limit_closure (πs : ℕ → ωSequence N) (steps : ℕ → ℕ)
    (hpos : ∀ k, 0 < steps k) (hroot : πs 0 0 = T.root)
    (hpaths : ∀ k, T.IsPath (πs k))
    (hglue : ∀ k, πs (k + 1) 0 = πs k (steps k)) :
    ∃ α : ωSequence N, T.IsFullpath α ∧
      ∀ k j, j ≤ steps k → α (segStart steps k + j) = πs k j := by
  classical
  let idx : ℕ → ℕ := fun i ↦ Classical.choose (exists_seg hpos i)
  have hidx : ∀ i, segStart steps (idx i) ≤ i ∧ i < segStart steps (idx i + 1) :=
    fun i ↦ Classical.choose_spec (exists_seg hpos i)
  let α : ωSequence N := ωSequence.mk fun i ↦ πs (idx i) (i - segStart steps (idx i))
  have hseg_eq : ∀ k j, j < steps k → α (segStart steps k + j) = πs k j := by
    intro k j hj
    have hlt : segStart steps k + j < segStart steps (k + 1) := by
      simpa [segStart] using Nat.add_lt_add_left hj (segStart steps k)
    have hk : idx (segStart steps k + j) = k :=
      seg_unique hpos (hidx (segStart steps k + j)) ⟨Nat.le_add_right _ _, hlt⟩
    change πs (idx (segStart steps k + j))
      ((segStart steps k + j) - segStart steps (idx (segStart steps k + j))) = πs k j
    rw [hk, Nat.add_sub_cancel_left]
  have hseg_le : ∀ k j, j ≤ steps k → α (segStart steps k + j) = πs k j := by
    intro k j hj
    rcases eq_or_lt_of_le hj with rfl | hlt
    · have h0 := hseg_eq (k + 1) 0 (hpos (k + 1))
      simpa [segStart, hglue k] using h0
    · exact hseg_eq k j hlt
  refine ⟨α, ⟨?_, ?_⟩, hseg_le⟩
  · have h0 := hseg_le 0 0 (Nat.zero_le _)
    simpa [segStart, hroot] using h0
  · intro i
    have hi := hidx i
    set k := idx i
    have hlt : i < segStart steps k + steps k := by
      simpa [segStart] using hi.2
    have hj : i - segStart steps k < steps k := by omega
    have heq1 : segStart steps k + (i - segStart steps k) = i := Nat.add_sub_of_le hi.1
    have heq2 : segStart steps k + ((i - segStart steps k) + 1) = i + 1 := by omega
    have h1 := hseg_le k (i - segStart steps k) (Nat.le_of_lt hj)
    have h2 := hseg_le k ((i - segStart steps k) + 1) (Nat.succ_le_of_lt hj)
    rw [heq1] at h1
    rw [heq2] at h2
    rw [h1, h2]
    exact hpaths k (i - segStart steps k)

/-- The set of immediate successors (children) of node `x` in `T`. -/
def children (x : N) : Set N :=
  { y | (x, y) ∈ T.edge }

/-- A node `x` has branching degree `d` when its set of immediate successors has cardinality `d`
(`def:branching-degree-of-state`, `main.tex:266-271`). -/
def HasBranchingDegree (x : N) (d : ℕ) : Prop :=
  Nonempty (T.children x ≃ Fin d)

/-- `T` has branching factor `d` when every node has a finite branching degree `≤ d` and at
least one node attains degree `d` (`def:branching-degree-of-state`, `main.tex:276-281`). -/
def HasBranchingFactor (d : ℕ) : Prop :=
  (∀ x, ∃ k ≤ d, T.HasBranchingDegree x k) ∧ ∃ x, T.HasBranchingDegree x d

/-- A finite path of length `n` from `T.root` to `y`. -/
private inductive HasDepth : N → ℕ → Prop
  | root : HasDepth T.root 0
  | step {x y n} : HasDepth x n → (x, y) ∈ T.edge → HasDepth y (n + 1)

private lemma exists_hasDepth (y : N) : ∃ n, T.HasDepth y n := by
  induction T.reachable y with
  | refl => exact ⟨0, .root⟩
  | tail _ hxy ih =>
    rcases ih with ⟨n, hn⟩
    exact ⟨n + 1, .step hn hxy⟩

private lemma hasDepth_unique : ∀ {n₁ n₂ y}, T.HasDepth y n₁ → T.HasDepth y n₂ → n₁ = n₂ := by
  intro n₁
  induction n₁ with
  | zero =>
    intro n₂ y h1 h2
    cases h1
    cases h2 with
    | root => rfl
    | step _ hxy => exact False.elim (T.no_parent_root _ hxy)
  | succ n₁ ih =>
    intro n₂ y h1 h2
    cases h1 with
    | step hx1 hxy1 =>
      cases h2 with
      | root => exact False.elim (T.no_parent_root _ hxy1)
      | step hx2 hxy2 =>
        have hyne : y ≠ T.root := by
          intro heq
          subst heq
          exact T.no_parent_root _ hxy1
        obtain ⟨p, _, hp⟩ := T.unique_parent y hyne
        have heqx : _ = _ := (hp _ hxy1).trans (hp _ hxy2).symm
        subst heqx
        exact congrArg Nat.succ (ih hx1 hx2)

/-- The canonical depth of a node `y` in `T`, equal to the unique path length from `T.root`. -/
noncomputable def depth (y : N) : ℕ :=
  Classical.choose (T.exists_hasDepth y)

private lemma hasDepth_depth (y : N) : T.HasDepth y (T.depth y) :=
  Classical.choose_spec (T.exists_hasDepth y)

/-- The root has depth `0`. -/
@[simp]
theorem depth_root : T.depth T.root = 0 :=
  T.hasDepth_unique (T.hasDepth_depth T.root) .root

/-- Every directed edge increments depth by `1`. -/
theorem edge_depth_eq {x y : N} (h : (x, y) ∈ T.edge) : T.depth y = T.depth x + 1 :=
  T.hasDepth_unique (T.hasDepth_depth y) (.step (T.hasDepth_depth x) h)

/-- Every directed edge respects the natural depth ordering `depth x ≤ depth y`
(`omega-tree-def`, condition 3, `main.tex:299-302`). -/
theorem edge_depth_le {x y : N} (h : (x, y) ∈ T.edge) : T.depth x ≤ T.depth y := by
  rw [T.edge_depth_eq h]
  exact Nat.le_succ _

end RootedTree

/-- An `Alpha`-labelled tree `(T, L)` (`Labelled Tree`, `main.tex:260-264`). -/
@[ext]
structure LabelledTree (N : Type u) (Alpha : Type v) where
  /-- The underlying rooted tree `T = (N, E)`. -/
  tree : RootedTree N
  /-- The node labelling map `L : N → Alpha`. -/
  label : N → Alpha

/-- An `ω`-tree `(N, E^ω)`: a rooted tree with at most countable branching and a serial edge
relation (`omega-tree-def`, `main.tex:291-304`; condition 3 holds automatically via
`RootedTree.edge_depth_le`). -/
@[ext]
structure OmegaTree (N : Type u) extends RootedTree N where
  /-- Every node has at most countably many immediate successors. -/
  countable_branching : ∀ x, (toRootedTree.children x).Countable
  /-- The edge relation is serial: every node has at least one immediate successor. -/
  serial : ∀ x, ∃ y, (x, y) ∈ edge

namespace OmegaTree

variable {N : Type u} (T : OmegaTree N)

/-- Every node in an `ω`-tree is the origin of an infinite path. -/
theorem exists_path_from (x : N) : ∃ π : ωSequence N, π 0 = x ∧ T.toRootedTree.IsPath π := by
  classical
  let next : N → N := fun y ↦ Classical.choose (T.serial y)
  have hnext : ∀ y, (y, next y) ∈ T.edge := fun y ↦ Classical.choose_spec (T.serial y)
  let π : ωSequence N := ωSequence.iterate next x
  refine ⟨π, rfl, fun i ↦ ?_⟩
  change (next^[i] x, next^[i + 1] x) ∈ T.edge
  rw [Function.iterate_succ_apply']
  exact hnext _

/-- Every `ω`-tree is connected: every node lies on some fullpath
(`connectivity-tree`, `main.tex:214-219`). -/
theorem connected : T.toRootedTree.IsConnected := by
  intro x
  have hreach := T.reachable x
  have hseg : ∀ y, Relation.ReflTransGen (fun u v ↦ (u, v) ∈ T.edge) T.root y →
      ∃ (l : List N) (hne : l ≠ []), l.head hne = T.root ∧ l.getLast hne = y ∧
        ∀ i (hi : i + 1 < l.length), (l[i], l[i + 1]) ∈ T.edge := by
    intro y hr
    induction hr with
    | refl =>
      exact ⟨[T.root], by simp, rfl, rfl, fun i hi ↦ by simp at hi⟩
    | @tail b c _ hbc ih =>
      rcases ih with ⟨l, hne, hhd, hlast, hedges⟩
      refine ⟨l ++ [c], by simp, ?_, ?_, ?_⟩
      · cases l with
        | nil => contradiction
        | cons a tl => simpa using hhd
      · simp
      · intro i hi
        have hlen : (l ++ [c]).length = l.length + 1 := by simp
        by_cases hlt : i + 1 < l.length
        · have hi' : i < l.length := by omega
          rw [List.getElem_append_left hi', List.getElem_append_left hlt]
          exact hedges i hlt
        · have hi' : i < l.length := by omega
          rw [List.getElem_append_left hi', List.getElem_append_right (by omega)]
          have hidx : i + 1 - l.length = 0 := by omega
          simp only [hidx, List.getElem_cons_zero]
          have hget : l[i] = l.getLast hne := by
            rw [List.getLast_eq_getElem]
            congr 1
            omega
          rw [hget, hlast]
          exact hbc
  rcases hseg x hreach with ⟨l, hne, hhd, hlast, hedges⟩
  rcases T.exists_path_from x with ⟨tailπ, htail0, htailp⟩
  let m := l.length - 1
  have hm : m + 1 = l.length := Nat.sub_add_cancel (List.length_pos_of_ne_nil hne)
  let π : ωSequence N := ωSequence.mk fun i ↦
    if hi : i < l.length then l[i] else tailπ (i - m)
  refine ⟨π, ⟨?_, ?_⟩, m, ?_⟩
  · change (if hi : 0 < l.length then l[0] else tailπ (0 - m)) = T.root
    have h0 : 0 < l.length := List.length_pos_of_ne_nil hne
    simp only [h0, ↓reduceDIte]
    cases l with
    | nil => contradiction
    | cons a tl => simpa using hhd
  · intro i
    change (if hi : i < l.length then l[i] else tailπ (i - m),
      if hi : i + 1 < l.length then l[i + 1] else tailπ (i + 1 - m)) ∈ T.edge
    by_cases h1 : i + 1 < l.length
    · have h0 : i < l.length := by omega
      simp only [h0, h1, ↓reduceDIte]
      exact hedges i h1
    · by_cases h0 : i < l.length
      · have hi_eq : i = m := by omega
        have hsub : i + 1 - m = 1 := by omega
        simp only [h0, h1, ↓reduceDIte, hsub]
        have hget : l[i] = x := by
          rw [← hlast, List.getLast_eq_getElem]
          congr 1
        rw [hget, ← htail0]
        exact htailp 0
      · simp only [h0, h1, ↓reduceDIte]
        have hsub : i + 1 - m = (i - m) + 1 := by omega
        rw [hsub]
        exact htailp (i - m)
  · change (if hi : m < l.length then l[m] else tailπ (m - m)) = x
    have hmlt : m < l.length := by omega
    simp only [hmlt, ↓reduceDIte]
    rw [← hlast, List.getLast_eq_getElem]

end OmegaTree

/-- An ordered infinite tree whose node branching degrees all lie in a finite set `D` of positive
natural numbers, built directly on `Mathlib`'s `Descriptive.tree ℕ`. This provides the ordered
child indexing `x · k` (`def:branching-degree-of-state`, `main.tex:270-271`) used by Büchi tree
automata (`buchi-automaton-def`, `main.tex:548-587`). -/
@[ext]
structure BranchingTree (D : Finset ℕ) where
  /-- The underlying prefix-closed set of finite paths `w : List ℕ`. -/
  tree : Descriptive.tree ℕ
  /-- The root `[]` belongs to the tree. -/
  root_mem : ([] : List ℕ) ∈ tree
  /-- Every node `w ∈ tree` has a positive branching degree `d ∈ D` whose children are exactly
  `w ++ [k]` for `k < d`. -/
  deg_spec : ∀ w ∈ tree, ∃ d ∈ D, 0 < d ∧ ∀ k : ℕ, w ++ [k] ∈ tree ↔ k < d

namespace BranchingTree

variable {D : Finset ℕ} (T : BranchingTree D)

/-- The type of nodes of `T`. -/
abbrev Node : Type :=
  { w : List ℕ // w ∈ T.tree }

/-- The root node `[]` of `T`. -/
def root : T.Node :=
  ⟨[], T.root_mem⟩

/-- The underlying list path of `T.root` is `[]`. -/
@[simp]
theorem root_val : T.root.1 = [] := by
  rfl

/-- The branching degree of a node `x` in `T`. -/
noncomputable def deg (x : T.Node) : ℕ :=
  Classical.choose (T.deg_spec x.1 x.2)

/-- The branching degree of `x` lies in `D`. -/
theorem deg_mem (x : T.Node) : T.deg x ∈ D :=
  (Classical.choose_spec (T.deg_spec x.1 x.2)).1

/-- Every node of `T` has strictly positive branching degree. -/
theorem deg_pos (x : T.Node) : 0 < T.deg x :=
  (Classical.choose_spec (T.deg_spec x.1 x.2)).2.1

/-- `x.1 ++ [k]` belongs to `T.tree` if and only if `k < T.deg x`. -/
theorem child_mem_iff (x : T.Node) (k : ℕ) : x.1 ++ [k] ∈ T.tree ↔ k < T.deg x :=
  (Classical.choose_spec (T.deg_spec x.1 x.2)).2.2 k

/-- Uniqueness characterization of `T.deg x`. -/
theorem deg_eq_of_iff (x : T.Node) {d : ℕ} (h : ∀ k : ℕ, x.1 ++ [k] ∈ T.tree ↔ k < d) :
    T.deg x = d := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := (h (T.deg x)).2 hlt
    have h2 := (T.child_mem_iff x (T.deg x)).1 h1
    exact lt_irrefl _ h2
  · have h1 := (T.child_mem_iff x d).2 hgt
    have h2 := (h d).1 h1
    exact lt_irrefl _ h2

/-- The `k`-th immediate successor `x · k` of node `x` (`0 ≤ k < T.deg x`). -/
def child (x : T.Node) (k : Fin (T.deg x)) : T.Node :=
  ⟨x.1 ++ [k.1], (T.child_mem_iff x k.1).2 k.2⟩

/-- Child coordinates determine the underlying list path. -/
@[simp]
theorem child_val (x : T.Node) (k : Fin (T.deg x)) : (T.child x k).1 = x.1 ++ [k.1] := by
  rfl

/-- An infinite branch (fullpath) of `T`: a sequence starting at `T.root` that moves to a valid
child at each step. -/
def IsFullpath (π : ωSequence T.Node) : Prop :=
  π 0 = T.root ∧ ∀ i : ℕ, ∃ k : Fin (T.deg (π i)), π (i + 1) = T.child (π i) k

/-- The underlying rooted tree induced by `T`. -/
def toRootedTree : RootedTree T.Node where
  root := T.root
  edge := { p | ∃ k : Fin (T.deg p.1), p.2 = T.child p.1 k }
  no_parent_root x h := by
    rcases h with ⟨k, hk⟩
    have hval := congrArg Subtype.val hk
    simp at hval
  unique_parent y hy := by
    cases hlist : y.1 using List.reverseRecOn with
    | nil =>
      exact False.elim (hy (Subtype.ext hlist))
    | append_singleton w k =>
      have hw : w ∈ T.tree := Descriptive.Tree.mem_of_append (hlist ▸ y.2)
      let p : T.Node := ⟨w, hw⟩
      have hk : k < T.deg p := (T.child_mem_iff p k).1 (hlist ▸ y.2)
      refine ⟨p, ⟨⟨k, hk⟩, Subtype.ext hlist⟩, ?_⟩
      rintro q ⟨j, hq⟩
      have hval : w ++ [k] = q.1 ++ [j.1] := hlist ▸ congrArg Subtype.val hq
      have hwp : w = q.1 := List.append_inj_left' hval rfl
      exact Subtype.ext hwp.symm
  reachable y := by
    rcases y with ⟨w, hw⟩
    induction w using List.reverseRecOn with
    | nil => exact Relation.ReflTransGen.refl
    | append_singleton w k ih =>
      have hw' : w ∈ T.tree := Descriptive.Tree.mem_of_append hw
      have hk : k < T.deg ⟨w, hw'⟩ := (T.child_mem_iff ⟨w, hw'⟩ k).1 hw
      exact Relation.ReflTransGen.tail (ih hw') ⟨⟨k, hk⟩, rfl⟩

/-- Every `BranchingTree` induces an `OmegaTree`. -/
def toOmegaTree : OmegaTree T.Node where
  toRootedTree := T.toRootedTree
  countable_branching x := by
    have hsub : T.toRootedTree.children x ⊆ Set.range (T.child x) := by
      rintro y ⟨k, hk⟩
      exact ⟨k, hk.symm⟩
    exact (Set.countable_range (T.child x)).mono hsub
  serial x := ⟨T.child x ⟨0, T.deg_pos x⟩, ⟨⟨0, T.deg_pos x⟩, rfl⟩⟩

/-- Characterization of `BranchingTree.IsFullpath`. -/
theorem isFullpath_iff (π : ωSequence T.Node) :
    T.IsFullpath π ↔
      π 0 = T.root ∧ ∀ i : ℕ, ∃ k : Fin (T.deg (π i)), π (i + 1) = T.child (π i) k :=
  Iff.rfl

/-- Fullpaths of `T` coincide with fullpaths of `T.toRootedTree`. -/
theorem isFullpath_iff_toRootedTree (π : ωSequence T.Node) :
    T.IsFullpath π ↔ T.toRootedTree.IsFullpath π :=
  Iff.rfl

/-- The canonical prefix of a node `x` of length `m ≤ x.1.length` lies in `T`. -/
def ancestor (x : T.Node) (m : ℕ) : T.Node :=
  ⟨x.1.take m, Descriptive.Tree.take_mem x⟩

/-- Underlying path of `ancestor x m`. -/
@[simp]
theorem ancestor_val (x : T.Node) (m : ℕ) : (T.ancestor x m).1 = x.1.take m := by
  rfl

/-- Prepending the root-to-`x` prefix onto any infinite path starting at `x` yields a fullpath
of `T`. -/
theorem prepend_prefix_fullpath (x : T.Node) (π : ωSequence T.Node)
    (hπ0 : π 0 = x) (hπ : ∀ i, ∃ k : Fin (T.deg (π i)), π (i + 1) = T.child (π i) k) :
    ∃ γ : ωSequence T.Node, T.IsFullpath γ ∧ ∀ i, γ (x.1.length + i) = π i := by
  let γ : ωSequence T.Node := ωSequence.mk fun n ↦
    if n < x.1.length then T.ancestor x n else π (n - x.1.length)
  have hγ_lt : ∀ n, n < x.1.length → γ n = T.ancestor x n := by
    intro n hn
    change (if n < x.1.length then T.ancestor x n else π (n - x.1.length)) = T.ancestor x n
    simp [hn]
  have hγ_ge : ∀ n, x.1.length ≤ n → γ n = π (n - x.1.length) := by
    intro n hn
    have hnot : ¬ (n < x.1.length) := by omega
    change (if n < x.1.length then T.ancestor x n else π (n - x.1.length)) = π (n - x.1.length)
    simp [hnot]
  refine ⟨γ, ⟨?_, ?_⟩, ?_⟩
  · by_cases h0 : 0 < x.1.length
    · rw [hγ_lt 0 h0]
      exact Subtype.ext (by simp)
    · have hlen : x.1.length = 0 := by omega
      have hx : x = T.root := Subtype.ext (List.eq_nil_of_length_eq_zero hlen)
      rw [hγ_ge 0 (by omega)]
      simp [hπ0, hx]
  · intro i
    by_cases h1 : i + 1 < x.1.length
    · have h0 : i < x.1.length := by omega
      rw [hγ_lt i h0, hγ_lt (i + 1) h1]
      have htake : x.1.take (i + 1) = x.1.take i ++ [x.1[i]] := List.take_succ_eq_append_getElem h0
      have hmem : (T.ancestor x i).1 ++ [x.1[i]] ∈ T.tree := by
        have := (T.ancestor x (i + 1)).2
        rw [ancestor_val, htake] at this
        exact this
      have hk : x.1[i] < T.deg (T.ancestor x i) := (T.child_mem_iff (T.ancestor x i) _).1 hmem
      exact ⟨⟨x.1[i], hk⟩, Subtype.ext htake⟩
    · by_cases h0 : i < x.1.length
      · have hi_eq : i + 1 = x.1.length := by omega
        rw [hγ_lt i h0, hγ_ge (i + 1) (by omega), hi_eq, Nat.sub_self, hπ0]
        have htake : x.1 = x.1.take i ++ [x.1[i]] := by
          have := List.take_succ_eq_append_getElem h0
          rw [hi_eq, List.take_length] at this
          exact this
        have hmem : (T.ancestor x i).1 ++ [x.1[i]] ∈ T.tree := by
          have := x.2
          rw [htake] at this
          exact this
        have hk : x.1[i] < T.deg (T.ancestor x i) := (T.child_mem_iff (T.ancestor x i) _).1 hmem
        exact ⟨⟨x.1[i], hk⟩, Subtype.ext htake⟩
      · rw [hγ_ge i (by omega), hγ_ge (i + 1) (by omega)]
        have hsub : i + 1 - x.1.length = (i - x.1.length) + 1 := by omega
        rw [hsub]
        exact hπ (i - x.1.length)
  · intro i
    rw [hγ_ge (x.1.length + i) (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

/-- Construct a `BranchingTree D` from a prefix-closed predicate `P : List ℕ → Prop`. -/
def ofPred {D : Finset ℕ} (P : List ℕ → Prop)
    (hpref : ∀ w k, P (w ++ [k]) → P w)
    (hroot : P [])
    (hdeg : ∀ w, P w → ∃ d ∈ D, 0 < d ∧ ∀ k : ℕ, P (w ++ [k]) ↔ k < d) :
    BranchingTree D where
  tree := ⟨{ w : List ℕ | P w }, fun _ _ hwk ↦ hpref _ _ hwk⟩
  root_mem := hroot
  deg_spec := fun w hw ↦ hdeg w hw

/-- Membership in `ofPred P ...` is `P w`. -/
@[simp]
theorem mem_ofPred {D : Finset ℕ} (P : List ℕ → Prop)
    (hpref : ∀ w k, P (w ++ [k]) → P w)
    (hroot : P [])
    (hdeg : ∀ w, P w → ∃ d ∈ D, 0 < d ∧ ∀ k : ℕ, P (w ++ [k]) ↔ k < d)
    (w : List ℕ) :
    w ∈ (ofPred P hpref hroot hdeg).tree ↔ P w := by
  rfl

/-- The canonical regular `d`-ary infinite tree (`d > 0`), whose nodes are all finite lists of
natural numbers strictly less than `d`. -/
def regularTree (d : ℕ) (hd : 0 < d) : BranchingTree {d} where
  tree := ⟨{ w : List ℕ | ∀ k ∈ w, k < d }, by
    intro w k hwk m hm
    exact hwk m (List.mem_append_left [k] hm)⟩
  root_mem := by intro k hk; simp at hk
  deg_spec w hw := by
    refine ⟨d, Finset.mem_singleton_self d, hd, fun k ↦ ?_⟩
    constructor
    · intro hmem
      exact hmem k (by simp)
    · intro hk m hm
      rcases List.mem_append.1 hm with hmw | hmk
      · exact hw m hmw
      · simp only [List.mem_singleton] at hmk
        exact hmk ▸ hk

/-- Every node in `regularTree d hd` has branching degree `d`. -/
@[simp]
theorem regularTree_deg (d : ℕ) (hd : 0 < d) (x : (regularTree d hd).Node) :
    (regularTree d hd).deg x = d := by
  apply deg_eq_of_iff
  intro k
  constructor
  · intro hmem
    exact hmem k (by simp)
  · intro hk m hm
    rcases List.mem_append.1 hm with hmw | hmk
    · exact x.2 m hmw
    · simp only [List.mem_singleton] at hmk
      exact hmk ▸ hk

/-- Every node in `regularTree d hd` has branching degree `d` in the induced `RootedTree`. -/
theorem regularTree_hasBranchingDegree (d : ℕ) (hd : 0 < d) (x : (regularTree d hd).Node) :
    (regularTree d hd).toRootedTree.HasBranchingDegree x d := by
  let T := regularTree d hd
  refine ⟨⟨fun y ↦ ⟨(Classical.choose y.2).1,
      lt_of_lt_of_eq (Classical.choose y.2).2 (regularTree_deg d hd x)⟩,
    fun k ↦ ⟨T.child x ⟨k.1, by rw [regularTree_deg]; exact k.2⟩,
      ⟨⟨k.1, by rw [regularTree_deg]; exact k.2⟩, rfl⟩⟩, ?_, ?_⟩⟩
  · intro y
    apply Subtype.ext
    exact (Classical.choose_spec y.2).symm
  · intro k
    apply Fin.ext
    have hspec := Classical.choose_spec
      (⟨⟨k.1, by rw [regularTree_deg]; exact k.2⟩, rfl⟩ :
        (x, T.child x ⟨k.1, by rw [regularTree_deg]; exact k.2⟩) ∈ T.toRootedTree.edge)
    have hval := congrArg Subtype.val hspec
    simp only [child_val] at hval
    exact List.singleton_injective (List.append_cancel_left hval).symm

/-- Non-degenerate witness: the full binary `ω`-tree (`d = 2`) has branching factor `2` and is
connected. -/
theorem binaryTree_witness :
    let T := regularTree 2 (by omega)
    T.toRootedTree.HasBranchingFactor 2 ∧ T.toOmegaTree.toRootedTree.IsConnected := by
  intro T
  exact ⟨⟨fun x ↦ ⟨2, le_rfl, regularTree_hasBranchingDegree 2 (by omega) x⟩,
    T.root, regularTree_hasBranchingDegree 2 (by omega) T.root⟩, T.toOmegaTree.connected⟩

end BranchingTree

attribute [nolint defsWithUnderscore]
  RootedTree.root RootedTree.edge RootedTree.IsPath RootedTree.IsFullpath RootedTree.paths
  RootedTree.fullpaths RootedTree.IsConnected RootedTree.pathPrefix RootedTree.pathSuffix
  RootedTree.segStart RootedTree.children RootedTree.HasBranchingDegree
  RootedTree.HasBranchingFactor RootedTree.depth LabelledTree.tree LabelledTree.label
  BranchingTree.tree BranchingTree.Node BranchingTree.root BranchingTree.deg BranchingTree.child
  BranchingTree.IsFullpath BranchingTree.toRootedTree BranchingTree.toOmegaTree
  BranchingTree.ancestor BranchingTree.ofPred BranchingTree.regularTree

end Papers.arxiv_2204_06736

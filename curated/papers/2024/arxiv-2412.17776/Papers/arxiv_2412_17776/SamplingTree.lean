module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Bilò, Keerti Choudhary, Sarel Cohen,
   Tobias Friedrich, Martin Schirneck, "Efficient Fault-Tolerant Search by Fast Indexing of
   Subnetworks", arXiv:2412.17776, https://arxiv.org/abs/2412.17776. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.IID
public import CslibFrontier.Probability.PMF.Coin
public import CslibFrontier.Probability.Product
public import Mathlib.Data.Finset.Card
public import Mathlib.Topology.UnitInterval

import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.Product.Event
import CslibFrontier.Probability.Product.Split
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.FinRange
import Mathlib.Logic.Function.DependsOn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sampling Trees and Query Algorithm (`arXiv:2412.17776`, Section 2)

This module formalizes the core sampling tree construction, the deterministic tree query
algorithm (Algorithm 1, `alg:tree-exact`), the marginal distribution and pairwise/mutual
independence properties (Lemma 1 `lem:tree-property` and Lemma 4
`lem:tree-property_node_failure`), and the parent-to-child traversal and path-retention
probability bounds (Lemma 2 `lem:parent-to-child`) from Bilò, Choudhary, Cohen, Friedrich,
and Schirneck (`arXiv:2412.17776`).

## Main definitions

* `Papers.arxiv_2412_17776.SamplingTree`: complete `α`-ary tree of height `h` with labels
  of type `X`.
* `Papers.arxiv_2412_17776.subsample`: independent Bernoulli(`p`) subsampling of a finite
  set `A`.
* `Papers.arxiv_2412_17776.sampleTreeFrom`, `sampleForest`: random sampling tree and forest
  distributions over `SamplingTree α (Finset U) h`.
* `Papers.arxiv_2412_17776.queryTreePath`, `queryForest`: Algorithm 1 (`alg:tree-exact`)
  returning leaf addresses and avoided failure sets.

## Main results

* `Papers.arxiv_2412_17776.lem_tree_property_prob`, `lem_tree_property_indep`,
  `lem_tree_property_forest`: Lemma 1 (`lem:tree-property`) and Lemma 4
  (`lem:tree-property_node_failure`) on arbitrary finite ground sets `U`.
* `Papers.arxiv_2412_17776.queryForest_card_le`, `queryForest_avoids_failures`,
  `queryForestSteps_le`: deterministic size, avoidance, and `O(f K α h)` step bounds for
  Algorithm 1.
* `Papers.arxiv_2412_17776.lem_parent_to_child_reach`,
  `lem_parent_to_child_retain_joint`, `lem_parent_to_child_retain_cond`: Lemma 2
  (`lem:parent-to-child`), parts `(i)` and `(ii)`.
-/

public section

namespace Papers.arxiv_2412_17776

open scoped ENNReal unitInterval
open Cslib.Probability.PMF

/-- Complete `α`-ary tree of height `h` whose nodes carry labels of type `X`. -/
inductive SamplingTree (α : ℕ) (X : Type*) : ℕ → Type _ where
  /-- Leaf node at remaining height `0`. -/
  | leaf (label : X) : SamplingTree α X 0
  /-- Internal node at remaining height `h + 1` with `α` children. -/
  | node {h : ℕ} (label : X) (children : Fin α → SamplingTree α X h) :
      SamplingTree α X (h + 1)

namespace SamplingTree

/-- Label stored at the root of a sampling tree. -/
@[expose] def rootLabel {α : ℕ} {X : Type*} : {h : ℕ} → SamplingTree α X h → X
  | 0, .leaf x => x
  | _ + 1, .node x _ => x

/-- Label stored at the node addressed by `addr : Fin r → Fin α` at depth `r ≤ h`. -/
@[expose] def labelAt {α : ℕ} {X : Type*} :
    {h r : ℕ} → r ≤ h → SamplingTree α X h → (Fin r → Fin α) → X
  | _, 0, _, t, _ => t.rootLabel
  | _ + 1, _ + 1, hr, .node _ cs, addr =>
    labelAt (Nat.le_of_succ_le_succ hr) (cs (addr 0)) (fun i ↦ addr i.succ)

/-- Leaf label at address `addr : Fin h → Fin α`. -/
@[expose] def leafLabel {α : ℕ} {X : Type*} {h : ℕ} (t : SamplingTree α X h)
    (addr : Fin h → Fin α) : X :=
  t.labelAt le_rfl addr

/-- Total number of nodes in a complete `α`-ary tree of height `h`. -/
@[expose] def nodeCount (α : ℕ) : ℕ → ℕ
  | 0 => 1
  | h + 1 => 1 + α * nodeCount α h

/-- Total number of leaves in a complete `α`-ary tree of height `h`. -/
@[expose] def leafCount (α h : ℕ) : ℕ :=
  α ^ h

/-- Equivalence unfolding a height-`0` sampling tree to its leaf label. -/
def equivLeaf (α : ℕ) (X : Type*) : SamplingTree α X 0 ≃ X where
  toFun | .leaf x => x
  invFun x := .leaf x
  left_inv | .leaf _ => rfl
  right_inv _ := rfl

/-- Equivalence unfolding a height-`(h + 1)` sampling tree to its root label and children. -/
def equivNode (α : ℕ) (X : Type*) (h : ℕ) :
    SamplingTree α X (h + 1) ≃ X × (Fin α → SamplingTree α X h) where
  toFun | .node x cs => (x, cs)
  invFun p := .node p.1 p.2
  left_inv | .node _ _ => rfl
  right_inv _ := rfl

/-- Decidable equality on `SamplingTree` when labels have decidable equality. -/
@[instance_reducible] def decEq {α : ℕ} {X : Type*} [DecidableEq X] :
    {h : ℕ} → DecidableEq (SamplingTree α X h)
  | 0 => (equivLeaf α X).decidableEq
  | h + 1 =>
    let _ : DecidableEq (SamplingTree α X h) := decEq (α := α) (X := X) (h := h)
    (equivNode α X h).decidableEq

instance instDecidableEq {α : ℕ} {X : Type*} [DecidableEq X] {h : ℕ} :
    DecidableEq (SamplingTree α X h) :=
  decEq

/-- Finiteness of `SamplingTree α X h` for finite label types `X`. -/
@[instance_reducible] def fintypeTree {α : ℕ} {X : Type*} [Fintype X] :
    {h : ℕ} → Fintype (SamplingTree α X h)
  | 0 => Fintype.ofEquiv X (equivLeaf α X).symm
  | h + 1 =>
    let _ : Fintype (SamplingTree α X h) := fintypeTree (α := α) (X := X) (h := h)
    Fintype.ofEquiv (X × (Fin α → SamplingTree α X h)) (equivNode α X h).symm

instance instFintype {α : ℕ} {X : Type*} [Fintype X] {h : ℕ} :
    Fintype (SamplingTree α X h) :=
  fintypeTree

@[simp] theorem rootLabel_leaf {α : ℕ} {X : Type*} (x : X) :
    (SamplingTree.leaf (α := α) x).rootLabel = x := rfl

@[simp] theorem rootLabel_node {α h : ℕ} {X : Type*} (x : X)
    (cs : Fin α → SamplingTree α X h) :
    (SamplingTree.node x cs).rootLabel = x := rfl

@[simp] theorem labelAt_zero {α h : ℕ} {X : Type*} (t : SamplingTree α X h)
    (addr : Fin 0 → Fin α) :
    t.labelAt (Nat.zero_le h) addr = t.rootLabel := rfl

@[simp] theorem labelAt_succ {α h r : ℕ} {X : Type*} (hr : r + 1 ≤ h + 1)
    (x : X) (cs : Fin α → SamplingTree α X h) (addr : Fin (r + 1) → Fin α) :
    (SamplingTree.node x cs).labelAt hr addr =
      (cs (addr 0)).labelAt (Nat.le_of_succ_le_succ hr) (fun i ↦ addr i.succ) := rfl

/-- Closed geometric-series identity `(α - 1) * nodeCount α h + 1 = α ^ (h + 1)` for `1 ≤ α`. -/
theorem mul_nodeCount_add_one {α : ℕ} (hα : 1 ≤ α) (h : ℕ) :
    (α - 1) * nodeCount α h + 1 = α ^ (h + 1) := by
  induction h with
  | zero =>
    simp only [nodeCount, mul_one, zero_add, pow_one]
    exact Nat.sub_add_cancel hα
  | succ h ih =>
    simp only [nodeCount]
    have h1 : (α - 1) * (1 + α * nodeCount α h) + 1 =
        α * ((α - 1) * nodeCount α h + 1) := by
      have : α - 1 + 1 = α := Nat.sub_add_cancel hα
      zify [hα] at this ⊢
      ring
    rw [h1, ih, ← pow_succ']

/-- For `α ≥ 2`, the total number of nodes is at most `2 * α ^ h`. -/
theorem nodeCount_le_two_mul_pow {α : ℕ} (hα : 2 ≤ α) (h : ℕ) :
    nodeCount α h ≤ 2 * α ^ h := by
  have h1 : 1 ≤ α - 1 := by omega
  have h2 : (α - 1) * nodeCount α h ≤ α ^ (h + 1) := by
    have hEq := mul_nodeCount_add_one (by omega : 1 ≤ α) h
    exact Nat.le_of_add_right_le hEq.le
  have h3 : α ≤ 2 * (α - 1) := by omega
  have h4 : (α - 1) * nodeCount α h ≤ (α - 1) * (2 * α ^ h) := by
    calc (α - 1) * nodeCount α h
        ≤ α * α ^ h := by simpa [pow_succ'] using h2
      _ ≤ (2 * (α - 1)) * α ^ h := Nat.mul_le_mul_right _ h3
      _ = (α - 1) * (2 * α ^ h) := by ring
  exact Nat.le_of_mul_le_mul_left h4 h1

/-- For any `α ≥ 1`, `nodeCount α h ≤ (h + 1) * α ^ h`. -/
theorem nodeCount_le_succ_mul_pow {α : ℕ} (hα : 1 ≤ α) (h : ℕ) :
    nodeCount α h ≤ (h + 1) * α ^ h := by
  induction h with
  | zero => simp [nodeCount]
  | succ h ih =>
    simp only [nodeCount]
    have hpow : 1 ≤ α ^ (h + 1) := Nat.one_le_pow _ _ (by omega)
    calc 1 + α * nodeCount α h
        ≤ α ^ (h + 1) + α * ((h + 1) * α ^ h) :=
          Nat.add_le_add hpow (Nat.mul_le_mul_left α ih)
      _ = (h + 1 + 1) * α ^ (h + 1) := by
          rw [pow_succ']
          ring

/-- Every leaf is a tree node, so `leafCount α h ≤ nodeCount α h`. -/
theorem leafCount_le_nodeCount (α h : ℕ) :
    leafCount α h ≤ nodeCount α h := by
  unfold leafCount
  induction h with
  | zero => simp [nodeCount]
  | succ h ih =>
    simp only [nodeCount, pow_succ']
    have := Nat.mul_le_mul_left α ih
    omega

end SamplingTree

/-! ### Independent subsampling and sampling tree distributions -/

/-- Independent Bernoulli(`p`) subsampling of a finite set `A ⊆ U`: each element of `A` is
retained independently with probability `p`, and elements outside `A` are absent. -/
@[expose] noncomputable def subsample {U : Type*} [Fintype U] [DecidableEq U]
    (p : I) (A : Finset U) : PMF (Finset U) :=
  (pi fun u : U ↦ if u ∈ A then coin p else PMF.pure false).map
    (fun b ↦ Finset.univ.filter fun u ↦ b u = true)

/-- Product-Bernoulli pushforward representation of `subsample p A`. -/
theorem subsample_eq_map_pi {U : Type*} [Fintype U] [DecidableEq U]
    (p : I) (A : Finset U) :
    subsample p A =
      (pi fun u : U ↦ if u ∈ A then coin p else PMF.pure false).map
        (fun b ↦ Finset.univ.filter fun u ↦ b u = true) :=
  rfl

/-- Outer-measure pullback characterization of `subsample p A`. -/
theorem subsample_toOuterMeasure {U : Type*} [Fintype U] [DecidableEq U]
    (p : I) (A : Finset U) (S : Set (Finset U)) :
    (subsample p A).toOuterMeasure S =
      (pi fun u : U ↦ if u ∈ A then coin p else PMF.pure false).toOuterMeasure
        ((fun b : U → Bool ↦ Finset.univ.filter fun u ↦ b u = true) ⁻¹' S) := by
  rw [subsample, PMF.toOuterMeasure_map_apply]

/-- Every set in the support of `subsample p A` is a subset of `A`. -/
theorem subset_of_mem_support_subsample {U : Type*} [Fintype U] [DecidableEq U]
    {p : I} {A B : Finset U} (hB : B ∈ (subsample p A).support) :
    B ⊆ A := by
  simp only [subsample, PMF.mem_support_map_iff, mem_support_pi_iff] at hB
  rcases hB with ⟨b, hb, rfl⟩
  intro u hu
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
  by_contra hnot
  have hbu := hb u
  simp only [hnot, ↓reduceIte, PMF.mem_support_pure_iff] at hbu
  rw [hbu] at hu
  exact Bool.noConfusion hu

/-- Single-element sampling tree: starting from indicator `present : Bool` at the root, each
element present in a parent survives independently into each of the `α` children with
probability `p`. -/
noncomputable def sampleBitTree (α : ℕ) (p : I) :
    Bool → (h : ℕ) → PMF (SamplingTree α Bool h)
  | present, 0 => PMF.pure (.leaf present)
  | present, h + 1 =>
    let childDist : PMF (SamplingTree α Bool h) :=
      (if present then coin p else PMF.pure false).bind
        (fun b ↦ sampleBitTree α p b h)
    (pi fun _ : Fin α ↦ childDist).map (.node present)

/-- Assemble per-element boolean sampling trees into a set-valued sampling tree. -/
@[expose] def assembleTree {U : Type*} [Fintype U] {α : ℕ} :
    {h : ℕ} → (U → SamplingTree α Bool h) → SamplingTree α (Finset U) h
  | 0, bits => .leaf (Finset.univ.filter fun u ↦ (bits u).rootLabel = true)
  | _ + 1, bits =>
    .node (Finset.univ.filter fun u ↦ (bits u).rootLabel = true)
      (fun j ↦ assembleTree (fun u ↦ match bits u with | .node _ cs => cs j))

/-- Set-valued sampling tree distribution starting from root set `A` with branching factor `α`,
survival probability `p`, and height `h` (`main.tex:500-514`). -/
noncomputable def sampleTreeFrom {U : Type*} [Fintype U] [DecidableEq U]
    (α : ℕ) (p : I) :
    Finset U → (h : ℕ) → PMF (SamplingTree α (Finset U) h)
  | A, 0 => PMF.pure (.leaf A)
  | A, h + 1 =>
    (pi fun _ : Fin α ↦ (subsample p A).bind (fun A' ↦ sampleTreeFrom α p A' h)).map
      (.node A)

/-- Forest of `K` independent sampling trees, each rooted at the full ground set `A`. -/
noncomputable def sampleForest {U : Type*} [Fintype U] [DecidableEq U]
    (K α : ℕ) (p : I) (A : Finset U) (h : ℕ) :
    PMF (Fin K → SamplingTree α (Finset U) h) :=
  iid (sampleTreeFrom α p A h) K

/-! ### Auxiliary PMF algebra for the product decomposition -/

private theorem pi_pure {ι : Type*} [Fintype ι] {γ : ι → Type*} [∀ i, Finite (γ i)]
    (f : ∀ i, γ i) :
    pi (fun i ↦ PMF.pure (f i)) = PMF.pure f := by
  ext g
  rw [pi_apply, PMF.pure_apply]
  by_cases hg : g = f
  · subst hg
    simp [PMF.pure_apply]
  · simp only [hg, ↓reduceIte]
    obtain ⟨i, hi⟩ : ∃ i, g i ≠ f i := Function.ne_iff.mp hg
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [PMF.pure_apply, hi])

private theorem pi_comm_map {ι κ : Type*} [Fintype ι] [Fintype κ]
    {γ : Type*} [Finite γ] (q : ι → κ → PMF γ) :
    (pi fun i ↦ pi fun k ↦ q i k).map (fun f k i ↦ f i k) =
      pi fun k ↦ pi fun i ↦ q i k := by
  let e : (ι → κ → γ) ≃ (κ → ι → γ) := Equiv.piComm (fun _ _ ↦ γ)
  change (pi fun i ↦ pi fun k ↦ q i k).map e = pi fun k ↦ pi fun i ↦ q i k
  ext g
  rw [map_equiv_apply, pi_apply, pi_apply]
  simp only [pi_apply]
  rw [Finset.prod_comm]
  rfl

private theorem mem_assembleTree_labelAt {U : Type*} [Fintype U] {α h r : ℕ}
    (hr : r ≤ h) (bits : U → SamplingTree α Bool h) (addr : Fin r → Fin α) (u : U) :
    u ∈ (assembleTree bits).labelAt hr addr ↔ (bits u).labelAt hr addr = true := by
  induction r generalizing h with
  | zero =>
    cases h <;> simp [assembleTree]
  | succ r ih =>
    cases h with
    | zero => omega
    | succ h =>
      simp only [assembleTree, SamplingTree.labelAt_succ]
      rw [ih (Nat.le_of_succ_le_succ hr)]
      cases hbu : bits u with
      | node b cs => rfl

/-- Key structural theorem: sampling a set-valued tree recursively is identical to sampling
independent per-element boolean trees and assembling them. -/
theorem sampleTreeFrom_eq_map_pi {U : Type*} [Fintype U] [DecidableEq U]
    (α : ℕ) (p : I) (A : Finset U) (h : ℕ) :
    sampleTreeFrom α p A h =
      (pi fun u : U ↦ sampleBitTree α p (decide (u ∈ A)) h).map assembleTree := by
  induction h generalizing A with
  | zero =>
    simp only [sampleTreeFrom, sampleBitTree]
    rw [pi_pure, PMF.pure_map]
    congr 1
    simp only [assembleTree, SamplingTree.rootLabel_leaf]
    congr 1
    ext u
    simp
  | succ h ih =>
    have hchild :
        (subsample p A).bind (fun A' ↦ sampleTreeFrom α p A' h) =
          (pi fun u : U ↦
            (if decide (u ∈ A) then coin p else PMF.pure false).bind
              (fun b ↦ sampleBitTree α p b h)).map assembleTree := by
      unfold subsample
      rw [PMF.bind_map]
      have hsub :
          ((fun A' ↦ sampleTreeFrom α p A' h) ∘
            (fun b : U → Bool ↦ Finset.univ.filter fun u ↦ b u = true)) =
          (fun b : U → Bool ↦
            (pi fun u : U ↦ sampleBitTree α p (b u) h).map assembleTree) := by
        funext b
        simp only [Function.comp_apply]
        rw [ih]
        congr 1
        refine congrArg pi (funext fun u ↦ ?_)
        by_cases hbu : b u = true <;> simp [hbu]
      rw [hsub, ← PMF.map_bind]
      congr 1
      have hite :
          (fun u : U ↦ if u ∈ A then coin p else PMF.pure false) =
          (fun u : U ↦ if decide (u ∈ A) then coin p else PMF.pure false) := by
        funext u
        by_cases hu : u ∈ A <;> simp [hu]
      rw [hite]
      exact (pi_bind (fun u : U ↦ if decide (u ∈ A) = true then coin p else PMF.pure false)
        (fun _ b ↦ sampleBitTree α p b h)).symm
    simp only [sampleTreeFrom, sampleBitTree]
    rw [hchild, pi_map, PMF.map_comp]
    rw [pi_map, PMF.map_comp, ← pi_comm_map, PMF.map_comp]
    congr 1
    funext f
    simp only [Function.comp_apply, assembleTree, SamplingTree.rootLabel_node]
    congr 1
    ext u
    simp

/-! ### Lemma 1 (`lem:tree-property`) and Lemma 4 (`lem:tree-property_node_failure`) -/

private theorem sampleBitTree_false_labelAt {α : ℕ} (p : I)
    {h r : ℕ} (hr : r ≤ h) (addr : Fin r → Fin α) :
    (sampleBitTree α p false h).map (fun t ↦ t.labelAt hr addr) = PMF.pure false := by
  induction r generalizing h with
  | zero =>
    cases h with
    | zero => simp [sampleBitTree, SamplingTree.labelAt]
    | succ h =>
      simp only [sampleBitTree, SamplingTree.labelAt_zero, PMF.map_comp]
      change ((pi _).map (Function.const _ false)) = _
      exact PMF.map_const _ _
  | succ r ih =>
    cases h with
    | zero => omega
    | succ h =>
      simp only [sampleBitTree, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind, PMF.map_comp]
      have hcomp :
          ((fun t : SamplingTree α Bool (h + 1) ↦ t.labelAt hr addr) ∘
            SamplingTree.node false) =
          (fun t : SamplingTree α Bool h ↦
            t.labelAt (Nat.le_of_succ_le_succ hr) (fun i ↦ addr i.succ)) ∘
            (fun cs : Fin α → SamplingTree α Bool h ↦ cs (addr 0)) := rfl
      rw [hcomp, ← PMF.map_comp, pi_map_eval]
      exact ih (Nat.le_of_succ_le_succ hr) (fun i ↦ addr i.succ)

private theorem coin_bind_coin (p q : I) :
    (coin p).bind (fun b ↦ if b then coin q else PMF.pure false) = coin (p * q) := by
  apply ext_bool
  rw [PMF.bind_apply, tsum_fintype]
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, PMF.pure_apply,
    Bool.true_eq_false, mul_zero, add_zero, coin_apply]
  rw [← ENNReal.ofReal_mul p.2.1]
  rfl

/-- Exact marginal distribution of a single element's indicator at depth `r` in a sampling tree. -/
theorem sampleBitTree_true_map_labelAt {α : ℕ} (p : I)
    {h r : ℕ} (hr : r ≤ h) (addr : Fin r → Fin α) :
    (sampleBitTree α p true h).map (fun t ↦ t.labelAt hr addr) = coin (p ^ r) := by
  induction r generalizing h with
  | zero =>
    cases h with
    | zero =>
      apply ext_bool
      simp [sampleBitTree, coin_apply]
    | succ h =>
      simp only [sampleBitTree, SamplingTree.labelAt_zero, PMF.map_comp]
      change ((pi _).map (Function.const _ true)) = _
      rw [PMF.map_const]
      apply ext_bool
      simp [coin_apply]
  | succ r ih =>
    cases h with
    | zero => omega
    | succ h =>
      simp only [sampleBitTree, ↓reduceIte, PMF.map_comp]
      have hcomp :
          ((fun t : SamplingTree α Bool (h + 1) ↦ t.labelAt hr addr) ∘
            SamplingTree.node true) =
          (fun t : SamplingTree α Bool h ↦
            t.labelAt (Nat.le_of_succ_le_succ hr) (fun i ↦ addr i.succ)) ∘
            (fun cs : Fin α → SamplingTree α Bool h ↦ cs (addr 0)) := rfl
      rw [hcomp, ← PMF.map_comp, pi_map_eval, PMF.map_bind]
      have hinner :
          (fun b : Bool ↦
            (sampleBitTree α p b h).map
              (fun t ↦ t.labelAt (Nat.le_of_succ_le_succ hr) (fun i ↦ addr i.succ))) =
          (fun b : Bool ↦ if b then coin (p ^ r) else PMF.pure false) := by
        funext b
        cases b
        · simpa using sampleBitTree_false_labelAt p (Nat.le_of_succ_le_succ hr)
            (fun i ↦ addr i.succ)
        · simpa using ih (Nat.le_of_succ_le_succ hr) (fun i ↦ addr i.succ)
      rw [hinner, coin_bind_coin, pow_succ']

/-- Marginal probability that element `u ∈ A` lies in `A_x` at depth `r` equals `p ^ r`
(Lemma 1 `lem:tree-property` and Lemma 4 `lem:tree-property_node_failure`, marginal part). -/
theorem lem_tree_property_prob {U : Type*} [Fintype U] [DecidableEq U]
    (α : ℕ) (p : I) (A : Finset U) {h r : ℕ} (hr : r ≤ h)
    (addr : Fin r → Fin α) {u : U} (hu : u ∈ A) :
    ((sampleTreeFrom α p A h).toOuterMeasure {t | u ∈ t.labelAt hr addr}).toReal =
      (p : ℝ) ^ r := by
  rw [sampleTreeFrom_eq_map_pi, PMF.toOuterMeasure_map_apply]
  have hpre :
      assembleTree ⁻¹' {t | u ∈ t.labelAt hr addr} =
        {bits : U → SamplingTree α Bool h | (bits u).labelAt hr addr = true} := by
    ext bits
    exact mem_assembleTree_labelAt hr bits addr u
  rw [hpre]
  have hmap :
      (pi fun v : U ↦ sampleBitTree α p (decide (v ∈ A)) h).toOuterMeasure
          {bits | (bits u).labelAt hr addr = true} =
        ((sampleBitTree α p (decide (u ∈ A)) h).map
          (fun t ↦ t.labelAt hr addr)).toOuterMeasure {true} := by
    rw [← pi_map_eval (fun v : U ↦ sampleBitTree α p (decide (v ∈ A)) h) u,
      PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
    rfl
  rw [hmap, decide_eq_true hu, sampleBitTree_true_map_labelAt, PMF.toOuterMeasure_apply_singleton,
    coin_apply_toReal]
  simp

/-- Pairwise independence of `u ∈ A_x` and `v ∈ A_x` for distinct `u ≠ v` at depth `r`
(Lemma 1 `lem:tree-property` and Lemma 4 `lem:tree-property_node_failure`, independence part). -/
theorem lem_tree_property_indep {U : Type*} [Fintype U] [DecidableEq U]
    (α : ℕ) (p : I) (A : Finset U) {h r : ℕ} (hr : r ≤ h)
    (addr : Fin r → Fin α) {u v : U} (huv : u ≠ v) :
    (sampleTreeFrom α p A h).toOuterMeasure
        ({t | u ∈ t.labelAt hr addr} ∩ {t | v ∈ t.labelAt hr addr}) =
      (sampleTreeFrom α p A h).toOuterMeasure {t | u ∈ t.labelAt hr addr} *
        (sampleTreeFrom α p A h).toOuterMeasure {t | v ∈ t.labelAt hr addr} := by
  rw [sampleTreeFrom_eq_map_pi, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_map_apply]
  have hpreU :
      assembleTree ⁻¹' {t | u ∈ t.labelAt hr addr} =
        {bits : U → SamplingTree α Bool h | (bits u).labelAt hr addr = true} := by
    ext bits
    exact mem_assembleTree_labelAt hr bits addr u
  have hpreV :
      assembleTree ⁻¹' {t | v ∈ t.labelAt hr addr} =
        {bits : U → SamplingTree α Bool h | (bits v).labelAt hr addr = true} := by
    ext bits
    exact mem_assembleTree_labelAt hr bits addr v
  rw [Set.preimage_inter, hpreU, hpreV]
  exact toOuterMeasure_pi_inter_eq_mul
    (fun w : U ↦ sampleBitTree α p (decide (w ∈ A)) h)
    (Set.disjoint_singleton.mpr huv)
    (fun f g hfg ↦ by simp [hfg u rfl])
    (fun f g hfg ↦ by simp [hfg v rfl])

private theorem toOuterMeasure_univ {γ : Type*} (μ : PMF γ) :
    μ.toOuterMeasure Set.univ = 1 := by
  rw [PMF.toOuterMeasure_apply]
  simp [Set.indicator]

private theorem toOuterMeasure_iUnion_fintype {ι γ : Type*} [Fintype ι] [Finite γ]
    (μ : PMF γ) {S : ι → Set γ} (hpair : Pairwise fun i j ↦ Disjoint (S i) (S j)) :
    μ.toOuterMeasure (⋃ i, S i) = ∑ i, μ.toOuterMeasure (S i) := by
  classical
  let _ := Fintype.ofFinite γ
  simp only [PMF.toOuterMeasure_apply, tsum_fintype]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : ∃ i, x ∈ S i
  · rcases hx with ⟨i, hi⟩
    have hmem : x ∈ ⋃ j, S j := Set.mem_iUnion.mpr ⟨i, hi⟩
    rw [Set.indicator_of_mem hmem, Finset.sum_eq_single i]
    · rw [Set.indicator_of_mem hi]
    · intro j _ hji
      have hnot : x ∉ S j := fun hj ↦ Set.disjoint_left.mp (hpair hji) hj hi
      rw [Set.indicator_of_notMem hnot]
    · intro hni; exact absurd (Finset.mem_univ i) hni
  · have hnot : x ∉ ⋃ j, S j := by simpa [Set.mem_iUnion] using hx
    rw [Set.indicator_of_notMem hnot, Finset.sum_eq_zero]
    intro j _
    rw [Set.indicator_of_notMem (fun hj ↦ hx ⟨j, hj⟩)]

/-- Mutual independence for avoidance of a subset `S ⊆ A` at depth `r`:
`P[Disjoint S (A_x)] = (1 - p ^ r) ^ |S|`. -/
theorem tree_disjoint_subset_prob {U : Type*} [Fintype U] [DecidableEq U]
    (α : ℕ) (p : I) (A S : Finset U) (hSA : S ⊆ A)
    {h r : ℕ} (hr : r ≤ h) (addr : Fin r → Fin α) :
    ((sampleTreeFrom α p A h).toOuterMeasure {t | Disjoint S (t.labelAt hr addr)}).toReal =
      (1 - (p : ℝ) ^ r) ^ S.card := by
  rw [sampleTreeFrom_eq_map_pi, PMF.toOuterMeasure_map_apply]
  have hpre :
      assembleTree ⁻¹' {t | Disjoint S (t.labelAt hr addr)} =
        {bits : U → SamplingTree α Bool h |
          ∀ u : U, bits u ∈ if u ∈ S then {t | t.labelAt hr addr = false} else Set.univ} := by
    ext bits
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Finset.disjoint_left,
      mem_assembleTree_labelAt]
    constructor
    · intro hdisj u
      by_cases hu : u ∈ S
      · simp only [hu, ↓reduceIte, Set.mem_ofPred_eq]
        exact Bool.eq_false_iff.mpr (hdisj hu)
      · simp [hu]
    · intro hall u hu htrue
      have := hall u
      simp only [hu, ↓reduceIte, Set.mem_ofPred_eq] at this
      rw [htrue] at this
      exact Bool.noConfusion this
  rw [hpre, toOuterMeasure_pi_forall, ENNReal.toReal_prod]
  have hprod :
      ∏ u : U, ((sampleBitTree α p (decide (u ∈ A)) h).toOuterMeasure
          (if u ∈ S then {t | t.labelAt hr addr = false} else Set.univ)).toReal =
        ∏ u ∈ S, (1 - (p : ℝ) ^ r) := by
    rw [← Finset.prod_subset (Finset.subset_univ S)]
    · apply Finset.prod_congr rfl
      intro u hu
      simp only [hu, ↓reduceIte, decide_eq_true (hSA hu)]
      have hmap :
          (sampleBitTree α p true h).toOuterMeasure {t | t.labelAt hr addr = false} =
            ((sampleBitTree α p true h).map (fun t ↦ t.labelAt hr addr)).toOuterMeasure
              {false} := by
        rw [PMF.toOuterMeasure_map_apply]
        rfl
      rw [hmap, sampleBitTree_true_map_labelAt, PMF.toOuterMeasure_apply_singleton,
        coin_apply_toReal]
      simp
    · intro u _ hu
      simp only [hu, ↓reduceIte, toOuterMeasure_univ, ENNReal.toReal_one]
  rw [hprod, Finset.prod_const]

/-- Forest-indexed version of Lemma 1 (`lem:tree-property`) and Lemma 4
(`lem:tree-property_node_failure`): for every tree index `i : Fin K`, node `addr` at depth
`r ≤ h`, element `u ∈ A`, and distinct `u₁ ≠ u₂`, `P[u ∈ A_x] = p ^ r` and the events
`u₁ ∈ A_x` and `u₂ ∈ A_x` are independent. -/
theorem lem_tree_property_forest {U : Type*} [Fintype U] [DecidableEq U]
    (K α : ℕ) (p : I) (A : Finset U) (i : Fin K)
    {h r : ℕ} (hr : r ≤ h) (addr : Fin r → Fin α) :
    (∀ u ∈ A,
      ((sampleForest K α p A h).toOuterMeasure {F | u ∈ (F i).labelAt hr addr}).toReal =
        (p : ℝ) ^ r) ∧
    (∀ u₁ u₂ : U, u₁ ≠ u₂ →
      (sampleForest K α p A h).toOuterMeasure
          ({F | u₁ ∈ (F i).labelAt hr addr} ∩ {F | u₂ ∈ (F i).labelAt hr addr}) =
        (sampleForest K α p A h).toOuterMeasure {F | u₁ ∈ (F i).labelAt hr addr} *
          (sampleForest K α p A h).toOuterMeasure {F | u₂ ∈ (F i).labelAt hr addr}) := by
  have heval : (sampleForest K α p A h).map (fun F ↦ F i) = sampleTreeFrom α p A h := by
    simpa [sampleForest] using iid_map_eval (sampleTreeFrom α p A h) i
  have hpre_eq : ∀ s : Set (SamplingTree α (Finset U) h),
      (sampleForest K α p A h).toOuterMeasure {F | F i ∈ s} =
        (sampleTreeFrom α p A h).toOuterMeasure s := by
    intro s
    have h1 := congrArg (fun μ : PMF (SamplingTree α (Finset U) h) ↦ μ.toOuterMeasure s) heval
    rw [PMF.toOuterMeasure_map_apply] at h1
    exact h1
  constructor
  · intro u hu
    have h1 := hpre_eq {t | u ∈ t.labelAt hr addr}
    change (sampleForest K α p A h).toOuterMeasure {F | u ∈ (F i).labelAt hr addr} = _ at h1
    rw [h1]
    exact lem_tree_property_prob α p A hr addr hu
  · intro u₁ u₂ hne
    have h1 := hpre_eq ({t | u₁ ∈ t.labelAt hr addr} ∩ {t | u₂ ∈ t.labelAt hr addr})
    change (sampleForest K α p A h).toOuterMeasure
        ({F | u₁ ∈ (F i).labelAt hr addr} ∩ {F | u₂ ∈ (F i).labelAt hr addr}) = _ at h1
    have h2 := hpre_eq {t | u₁ ∈ t.labelAt hr addr}
    change (sampleForest K α p A h).toOuterMeasure {F | u₁ ∈ (F i).labelAt hr addr} = _ at h2
    have h3 := hpre_eq {t | u₂ ∈ t.labelAt hr addr}
    change (sampleForest K α p A h).toOuterMeasure {F | u₂ ∈ (F i).labelAt hr addr} = _ at h3
    rw [h1, h2, h3]
    exact lem_tree_property_indep α p A hr addr hne

/-! ### Algorithm 1 (`alg:tree-exact`): deterministic query procedure -/

/-- Algorithm 1 (`alg:tree-exact`) on a single sampling tree: starting from the root, repeatedly
picks the first child `y` whose set `A_y` contains `F`, returning the reached leaf address if
a leaf is reached and `none` otherwise. -/
def queryTreePath {U : Type*} [DecidableEq U] {α : ℕ} (F : Finset U) :
    {h : ℕ} → SamplingTree α (Finset U) h → Option (Fin h → Fin α)
  | 0, .leaf A => if F ⊆ A then some Fin.elim0 else none
  | _ + 1, .node A cs =>
    if F ⊆ A then
      match (List.finRange α).find? (fun j ↦ decide (F ⊆ (cs j).rootLabel)) with
      | some j => (queryTreePath F (cs j)).map (Fin.cons j)
      | none => none
    else none

/-- Number of containment checks `F ⊆ A_y` (each scanning `|F|` elements) executed by
Algorithm 1 on a single tree. -/
def queryTreeSteps {U : Type*} [DecidableEq U] {α : ℕ} (F : Finset U) :
    {h : ℕ} → SamplingTree α (Finset U) h → ℕ
  | 0, _ => 0
  | _ + 1, .node A cs =>
    if F ⊆ A then
      let scanCost := α * F.card
      match (List.finRange α).find? (fun j ↦ decide (F ⊆ (cs j).rootLabel)) with
      | some j => scanCost + queryTreeSteps F (cs j)
      | none => scanCost
    else 0

/-- Leaf label returned by Algorithm 1 on a single tree, if a leaf is reached. -/
def queryTreeLeaf {U : Type*} [DecidableEq U] {α h : ℕ} (F : Finset U)
    (t : SamplingTree α (Finset U) h) : Option (Finset U) :=
  (queryTreePath F t).map t.leafLabel

/-- Full Algorithm 1 (`alg:tree-exact`) across a forest of `K` sampling trees: collects the
missing-element sets `A_x` (equivalently subnetworks `G_x = G - A_x`) of all reached leaves. -/
def queryForest {U : Type*} [DecidableEq U] {K α h : ℕ} (F : Finset U)
    (forest : Fin K → SamplingTree α (Finset U) h) : Finset (Finset U) :=
  (Finset.univ : Finset (Fin K)).biUnion fun i ↦
    match queryTreeLeaf F (forest i) with
    | some A => {A}
    | none => ∅

/-- Total worst-case step count of Algorithm 1 across a forest of `K` trees. -/
def queryForestSteps {U : Type*} [DecidableEq U] {K α h : ℕ} (F : Finset U)
    (forest : Fin K → SamplingTree α (Finset U) h) : ℕ :=
  ∑ i : Fin K, queryTreeSteps F (forest i)

/-- Every leaf reached by `queryTreePath F t` satisfies `F ⊆ A_x` (`main.tex:579-580`). -/
theorem queryTreePath_subset {U : Type*} [DecidableEq U] {α h : ℕ} (F : Finset U)
    (t : SamplingTree α (Finset U) h) {addr : Fin h → Fin α}
    (hres : queryTreePath F t = some addr) :
    F ⊆ t.leafLabel addr := by
  induction h with
  | zero =>
    cases t with
    | leaf A =>
      simp only [queryTreePath] at hres
      split_ifs at hres with hFA
      simpa [SamplingTree.leafLabel] using hFA
  | succ h ih =>
    cases t with
    | node A cs =>
      simp only [queryTreePath] at hres
      split_ifs at hres with hFA
      cases hfind : (List.finRange α).find? (fun j ↦ decide (F ⊆ (cs j).rootLabel)) with
      | none => simp [hfind] at hres
      | some j =>
        simp only [hfind, Option.map_eq_some_iff] at hres
        rcases hres with ⟨addr', hrec, rfl⟩
        simpa [SamplingTree.leafLabel] using ih (cs j) hrec

/-- Algorithm 1 outputs at most `K` relevant subnetworks (`main.tex:573`). -/
theorem queryForest_card_le {U : Type*} [DecidableEq U] {K α h : ℕ} (F : Finset U)
    (forest : Fin K → SamplingTree α (Finset U) h) :
    (queryForest F forest).card ≤ K := by
  unfold queryForest
  calc ((Finset.univ : Finset (Fin K)).biUnion fun i ↦
          match queryTreeLeaf F (forest i) with | some A => {A} | none => ∅).card
      ≤ ∑ i : Fin K, (match queryTreeLeaf F (forest i) with
          | some A => ({A} : Finset (Finset U)) | none => ∅).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin K, 1 := by
        apply Finset.sum_le_sum
        intro i _
        cases queryTreeLeaf F (forest i) <;> simp
    _ = K := by simp

/-- Every subnetwork returned by Algorithm 1 avoids all failures in `F` (`main.tex:579-580`). -/
theorem queryForest_avoids_failures {U : Type*} [DecidableEq U] {K α h : ℕ} (F : Finset U)
    (forest : Fin K → SamplingTree α (Finset U) h) {A : Finset U}
    (hA : A ∈ queryForest F forest) :
    F ⊆ A := by
  simp only [queryForest, Finset.mem_biUnion, Finset.mem_univ, true_and] at hA
  rcases hA with ⟨i, hi⟩
  cases hq : queryTreeLeaf F (forest i) with
  | none => simp [hq] at hi
  | some A' =>
    simp only [hq, Finset.mem_singleton] at hi
    subst hi
    simp only [queryTreeLeaf, Option.map_eq_some_iff] at hq
    rcases hq with ⟨addr, haddr, rfl⟩
    exact queryTreePath_subset F (forest i) haddr

/-- Step bound on a single tree: `queryTreeSteps F t ≤ h * α * F.card`. -/
theorem queryTreeSteps_le {U : Type*} [DecidableEq U] {α h : ℕ} (F : Finset U)
    (t : SamplingTree α (Finset U) h) :
    queryTreeSteps F t ≤ h * α * F.card := by
  induction h with
  | zero => simp [queryTreeSteps]
  | succ h ih =>
    cases t with
    | node A cs =>
      simp only [queryTreeSteps]
      split_ifs with hFA
      · cases hfind : (List.finRange α).find? (fun j ↦ decide (F ⊆ (cs j).rootLabel)) with
        | none =>
          simp only []
          have hle : (h + 1) * α * F.card = h * α * F.card + α * F.card := by ring
          omega
        | some j =>
          simp only []
          have hrec := ih (cs j)
          have hle : (h + 1) * α * F.card = h * α * F.card + α * F.card := by ring
          omega
      · exact Nat.zero_le _

/-- Total query time bound for Algorithm 1 across `K` trees: at most `K * h * α * |F|`
(`O(f K α h)` in `main.tex:573`). -/
theorem queryForestSteps_le {U : Type*} [DecidableEq U] {K α h : ℕ} (F : Finset U)
    (forest : Fin K → SamplingTree α (Finset U) h) :
    queryForestSteps F forest ≤ K * h * α * F.card := by
  calc queryForestSteps F forest
      = ∑ i : Fin K, queryTreeSteps F (forest i) := rfl
    _ ≤ ∑ _i : Fin K, h * α * F.card :=
        Finset.sum_le_sum fun i _ ↦ queryTreeSteps_le F (forest i)
    _ = K * h * α * F.card := by
        simp [Finset.sum_const, mul_assoc]

/-! ### Lemma 2 (`lem:parent-to-child`): reaching a leaf and retaining a replacement path -/

/-- Probability that an independent Bernoulli(`p`) subsample `A' ⊆ A` contains a fixed
subset `F ⊆ A` is `p ^ |F|`. -/
theorem subsample_subset_prob {U : Type*} [Fintype U] [DecidableEq U]
    (p : I) {A F : Finset U} (hFA : F ⊆ A) :
    ((subsample p A).toOuterMeasure {A' | F ⊆ A'}).toReal = (p : ℝ) ^ F.card := by
  unfold subsample
  rw [PMF.toOuterMeasure_map_apply]
  have hpre :
      (fun b : U → Bool ↦ Finset.univ.filter fun u ↦ b u = true) ⁻¹' {A' | F ⊆ A'} =
        {b : U → Bool | ∀ u : U, b u ∈ if u ∈ F then ({true} : Set Bool) else Set.univ} := by
    ext b
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Finset.subset_iff, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro h u
      by_cases hu : u ∈ F
      · simpa [hu] using h hu
      · simp [hu]
    · intro h u hu
      simpa [hu] using h u
  rw [hpre, toOuterMeasure_pi_forall, ENNReal.toReal_prod]
  have hprod :
      ∏ u : U, ((if u ∈ A then coin p else PMF.pure false).toOuterMeasure
          (if u ∈ F then {true} else Set.univ)).toReal =
        ∏ u ∈ F, (p : ℝ) := by
    rw [← Finset.prod_subset (Finset.subset_univ F)]
    · apply Finset.prod_congr rfl
      intro u hu
      simp only [hu, ↓reduceIte, hFA hu, PMF.toOuterMeasure_apply_singleton, coin_apply_toReal]
    · intro u _ hu
      simp only [hu, ↓reduceIte, toOuterMeasure_univ, ENNReal.toReal_one]
  rw [hprod, Finset.prod_const]

private theorem sampleTreeFrom_rootLabel_eq {U : Type*} [Fintype U] [DecidableEq U]
    (α : ℕ) (p : I) (A : Finset U) (h : ℕ)
    {t : SamplingTree α (Finset U) h} (ht : t ∈ (sampleTreeFrom α p A h).support) :
    t.rootLabel = A := by
  cases h with
  | zero =>
    simp only [sampleTreeFrom, PMF.mem_support_pure_iff] at ht
    subst ht
    rfl
  | succ h =>
    simp only [sampleTreeFrom, PMF.mem_support_map_iff] at ht
    rcases ht with ⟨cs, _, rfl⟩
    rfl

private theorem find?_finRange_some_iff {α : ℕ} (P : Fin α → Bool) (j : Fin α) :
    (List.finRange α).find? P = some j ↔ (∀ i : Fin α, i < j → P i = false) ∧ P j = true := by
  constructor
  · intro hfind
    have hj_true : P j = true := List.find?_some hfind
    refine ⟨?_, hj_true⟩
    intro i hi
    rcases List.find?_eq_some_iff_append.mp hfind with ⟨_, l₁, l₂, hsplit, hnot⟩
    have hj_len : l₁.length = j.val := by
      have hgetj : (List.finRange α)[l₁.length]'(by rw [hsplit]; simp) = j := by
        simp [hsplit]
      have hval : (List.finRange α)[l₁.length]'(by rw [hsplit]; simp) =
          ⟨l₁.length, by have := congrArg List.length hsplit; simp at this; omega⟩ :=
        List.getElem_finRange _
      rw [hgetj] at hval
      exact (Fin.ext_iff.mp hval).symm
    have hi_in : i ∈ l₁ := by
      have hlt : i.val < l₁.length := by
        have : i.val < j.val := hi
        omega
      have hget : (List.finRange α)[i.val]'(by simp) = i := List.getElem_finRange _
      have h1 : (List.finRange α)[i.val]'(by simp) =
          (l₁ ++ j :: l₂)[i.val]'(by rw [← hsplit]; simp) := by simp [hsplit]
      rw [hget, List.getElem_append_left hlt] at h1
      rw [h1]
      exact List.getElem_mem hlt
    simpa using hnot i hi_in
  · rintro ⟨hprev, hj⟩
    cases hfind : (List.finRange α).find? P with
    | none =>
      have := List.find?_eq_none.mp hfind j (List.mem_finRange j)
      exact absurd hj this
    | some j' =>
      have hj'_true : P j' = true := List.find?_some hfind
      rcases List.find?_eq_some_iff_append.mp hfind with ⟨_, l₁, l₂, hsplit, hnot⟩
      have hj'_len : l₁.length = j'.val := by
        have hgetj : (List.finRange α)[l₁.length]'(by rw [hsplit]; simp) = j' := by
          simp [hsplit]
        have hval : (List.finRange α)[l₁.length]'(by rw [hsplit]; simp) =
            ⟨l₁.length, by have := congrArg List.length hsplit; simp at this; omega⟩ :=
          List.getElem_finRange _
        rw [hgetj] at hval
        exact (Fin.ext_iff.mp hval).symm
      rcases lt_trichotomy j' j with hlt | rfl | hgt
      · have := hprev j' hlt
        rw [hj'_true] at this
        exact Bool.noConfusion this
      · rfl
      · have hj_in : j ∈ l₁ := by
          have hlt : j.val < l₁.length := by
            have : j.val < j'.val := hgt
            omega
          have hget : (List.finRange α)[j.val]'(by simp) = j := List.getElem_finRange _
          have h1 : (List.finRange α)[j.val]'(by simp) =
              (l₁ ++ j' :: l₂)[j.val]'(by rw [← hsplit]; simp) := by simp [hsplit]
          rw [hget, List.getElem_append_left hlt] at h1
          rw [h1]
          exact List.getElem_mem hlt
        have hfalse : P j = false := by simpa using hnot j hj_in
        rw [hj] at hfalse
        exact Bool.noConfusion hfalse

/-- Exact probability that Algorithm 1 reaches a leaf in a single tree of height `h` starting
from `A ⊇ F`: `P[reach leaf] = (1 - (1 - p ^ |F|) ^ α) ^ h`. -/
theorem queryTreePath_isSome_prob {U : Type*} [Fintype U] [DecidableEq U]
    (α : ℕ) (p : I) {A F : Finset U} (hFA : F ⊆ A) (h : ℕ) :
    ((sampleTreeFrom α p A h).toOuterMeasure
        {t | (queryTreePath F t).isSome}).toReal =
      (1 - (1 - (p : ℝ) ^ F.card) ^ α) ^ h := by
  induction h generalizing A with
  | zero =>
    simp only [sampleTreeFrom, pow_zero]
    rw [PMF.toOuterMeasure_pure_apply]
    simp [queryTreePath, hFA]
  | succ h ih =>
    let childDist : PMF (SamplingTree α (Finset U) h) :=
      (subsample p A).bind (fun A' ↦ sampleTreeFrom α p A' h)
    have hstep :
        (sampleTreeFrom α p A (h + 1)).toOuterMeasure {t | (queryTreePath F t).isSome} =
          (pi fun _ : Fin α ↦ childDist).toOuterMeasure
            {cs | match (List.finRange α).find? (fun j ↦ decide (F ⊆ (cs j).rootLabel)) with
              | some j => (queryTreePath F (cs j)).isSome
              | none => false} := by
      simp only [sampleTreeFrom, PMF.toOuterMeasure_map_apply]
      congr 1
      ext cs
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, queryTreePath, hFA, ↓reduceIte]
      cases (List.finRange α).find? (fun j ↦ decide (F ⊆ (cs j).rootLabel)) <;> simp
    rw [hstep]
    have hdisj :
        {cs : Fin α → SamplingTree α (Finset U) h |
          match (List.finRange α).find? (fun j ↦ decide (F ⊆ (cs j).rootLabel)) with
          | some j => (queryTreePath F (cs j)).isSome
          | none => false} =
        ⋃ j : Fin α,
          {cs | (∀ i : Fin α, i < j → ¬ F ⊆ (cs i).rootLabel) ∧
            F ⊆ (cs j).rootLabel ∧ (queryTreePath F (cs j)).isSome} := by
      ext cs
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      cases hfind : (List.finRange α).find? (fun j ↦ decide (F ⊆ (cs j).rootLabel)) with
      | none =>
        simp only [Bool.false_eq_true, false_iff, not_exists]
        intro j ⟨_, hj, _⟩
        have hnone := List.find?_eq_none.mp hfind j (List.mem_finRange j)
        simp [hj] at hnone
      | some j =>
        have ⟨hj_prev, hj_sub⟩ := (find?_finRange_some_iff
          (fun j ↦ decide (F ⊆ (cs j).rootLabel)) j).mp hfind
        have hj_sub' : F ⊆ (cs j).rootLabel := of_decide_eq_true hj_sub
        have hj_first : ∀ i : Fin α, i < j → ¬ F ⊆ (cs i).rootLabel := by
          intro i hi hsub
          have := hj_prev i hi
          simp [hsub] at this
        constructor
        · intro hq
          exact ⟨j, hj_first, hj_sub', hq⟩
        · rintro ⟨j', hj'_first, hj'_sub, hj'_q⟩
          have hjj : j' = j := by
            rcases lt_trichotomy j' j with hlt | rfl | hgt
            · exact absurd hj'_sub (hj_first j' hlt)
            · rfl
            · exact absurd hj_sub' (hj'_first j hgt)
          subst hjj
          exact hj'_q
    rw [hdisj]
    have hpair : Pairwise fun j₁ j₂ : Fin α ↦
        Disjoint
          {cs : Fin α → SamplingTree α (Finset U) h |
            (∀ i : Fin α, i < j₁ → ¬ F ⊆ (cs i).rootLabel) ∧
            F ⊆ (cs j₁).rootLabel ∧ (queryTreePath F (cs j₁)).isSome}
          {cs | (∀ i : Fin α, i < j₂ → ¬ F ⊆ (cs i).rootLabel) ∧
            F ⊆ (cs j₂).rootLabel ∧ (queryTreePath F (cs j₂)).isSome} := by
      intro j₁ j₂ hne
      rw [Set.disjoint_left]
      rintro cs ⟨h1a, h1b, _⟩ ⟨h2a, h2b, _⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact h2a j₁ hlt h1b
      · exact h1a j₂ hgt h2b
    have hsum_enn :
        (pi fun _ : Fin α ↦ childDist).toOuterMeasure
            (⋃ j : Fin α,
              {cs | (∀ i : Fin α, i < j → ¬ F ⊆ (cs i).rootLabel) ∧
                F ⊆ (cs j).rootLabel ∧ (queryTreePath F (cs j)).isSome}) =
          ∑ j : Fin α,
            (pi fun _ : Fin α ↦ childDist).toOuterMeasure
              {cs | (∀ i : Fin α, i < j → ¬ F ⊆ (cs i).rootLabel) ∧
                F ⊆ (cs j).rootLabel ∧ (queryTreePath F (cs j)).isSome} :=
      toOuterMeasure_iUnion_fintype _ hpair
    rw [hsum_enn, ENNReal.toReal_sum (fun j _ ↦ toOuterMeasure_ne_top _ _)]
    have hroot : (childDist.toOuterMeasure {t | F ⊆ t.rootLabel}).toReal =
        (p : ℝ) ^ F.card := by
      have hbind :
          childDist.toOuterMeasure {t | F ⊆ t.rootLabel} =
            (subsample p A).toOuterMeasure {A' | F ⊆ A'} := by
        rw [PMF.toOuterMeasure_bind_apply]
        have hts :
            (fun A' ↦ (subsample p A) A' *
              (sampleTreeFrom α p A' h).toOuterMeasure {t | F ⊆ t.rootLabel}) =
            (fun A' ↦ (subsample p A) A' * ({A' | F ⊆ A'} : Set _).indicator 1 A') := by
          funext A'
          by_cases hsub : F ⊆ A'
          · have hmem : A' ∈ ({A' | F ⊆ A'} : Set _) := hsub
            rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
            have h1 : (sampleTreeFrom α p A' h).toOuterMeasure {t | F ⊆ t.rootLabel} = 1 := by
              rw [← toOuterMeasure_add_compl_ennreal (sampleTreeFrom α p A' h)
                  {t | F ⊆ t.rootLabel}]
              have hzero : (sampleTreeFrom α p A' h).toOuterMeasure
                  {t | F ⊆ t.rootLabel}ᶜ = 0 := by
                rw [PMF.toOuterMeasure_apply, tsum_eq_zero_iff]
                intro t
                by_cases ht : t ∈ (sampleTreeFrom α p A' h).support
                · have hrt : F ⊆ t.rootLabel := by
                    simpa [sampleTreeFrom_rootLabel_eq α p A' h ht] using hsub
                  simp [Set.indicator, hrt]
                · simp only [PMF.mem_support_iff, not_not] at ht
                  simp [Set.indicator, ht]
              rw [hzero, add_zero]
            rw [h1, mul_one]
          · have hnot : A' ∉ ({A' | F ⊆ A'} : Set _) := hsub
            rw [Set.indicator_of_notMem hnot, mul_zero]
            have h0 : (sampleTreeFrom α p A' h).toOuterMeasure {t | F ⊆ t.rootLabel} = 0 := by
              rw [PMF.toOuterMeasure_apply, tsum_eq_zero_iff]
              intro t
              by_cases ht : t ∈ (sampleTreeFrom α p A' h).support
              · have hne : ¬ F ⊆ t.rootLabel := by
                  simpa [sampleTreeFrom_rootLabel_eq α p A' h ht] using hsub
                simp [Set.indicator, hne]
              · simp only [PMF.mem_support_iff, not_not] at ht
                simp [Set.indicator, ht]
            rw [h0, mul_zero]
        rw [hts, ← toOuterMeasure_eq_tsum_mul_indicator]
      rw [hbind, subsample_subset_prob p hFA]
    have hnotroot : (childDist.toOuterMeasure {t | ¬ F ⊆ t.rootLabel}).toReal =
        1 - (p : ℝ) ^ F.card := by
      have hadd := toOuterMeasure_toReal_add_compl childDist {t | F ⊆ t.rootLabel}
      have hcompl : ({t : SamplingTree α (Finset U) h | F ⊆ t.rootLabel})ᶜ =
          {t | ¬ F ⊆ t.rootLabel} := rfl
      rw [hcompl, hroot] at hadd
      linarith
    have hgood :
        (childDist.toOuterMeasure {t | F ⊆ t.rootLabel ∧ (queryTreePath F t).isSome}).toReal =
          (p : ℝ) ^ F.card * (1 - (1 - (p : ℝ) ^ F.card) ^ α) ^ h := by
      rw [toOuterMeasure_bind_toReal]
      have hterm :
          ∀ A' : Finset U,
            ((subsample p A) A').toReal *
              ((sampleTreeFrom α p A' h).toOuterMeasure
                {t | F ⊆ t.rootLabel ∧ (queryTreePath F t).isSome}).toReal =
            if F ⊆ A' then
              ((subsample p A) A').toReal * (1 - (1 - (p : ℝ) ^ F.card) ^ α) ^ h
            else 0 := by
        intro A'
        by_cases hsub : F ⊆ A'
        · simp only [hsub, ↓reduceIte]
          congr 1
          have heq :
              (sampleTreeFrom α p A' h).toOuterMeasure
                  {t | F ⊆ t.rootLabel ∧ (queryTreePath F t).isSome} =
                (sampleTreeFrom α p A' h).toOuterMeasure {t | (queryTreePath F t).isSome} := by
            rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
            congr 1
            funext t
            by_cases ht : t ∈ (sampleTreeFrom α p A' h).support
            · have hrt := sampleTreeFrom_rootLabel_eq α p A' h ht
              by_cases hq : (queryTreePath F t).isSome <;> simp [Set.indicator, hrt, hsub, hq]
            · simp only [PMF.mem_support_iff, not_not] at ht
              simp [Set.indicator, ht]
          rw [heq, ih hsub]
        · simp only [hsub, ↓reduceIte]
          have h0 : (sampleTreeFrom α p A' h).toOuterMeasure
              {t | F ⊆ t.rootLabel ∧ (queryTreePath F t).isSome} = 0 := by
            rw [PMF.toOuterMeasure_apply, tsum_eq_zero_iff]
            intro t
            by_cases ht : t ∈ (sampleTreeFrom α p A' h).support
            · have hrt := sampleTreeFrom_rootLabel_eq α p A' h ht
              simp [Set.indicator, hrt, hsub]
            · simp only [PMF.mem_support_iff, not_not] at ht
              simp [Set.indicator, ht]
          rw [h0]
          simp
      simp_rw [hterm]
      rw [← Finset.sum_filter, ← Finset.sum_mul]
      have hsum_sub :
          ∑ A' ∈ Finset.univ.filter (fun A' : Finset U ↦ F ⊆ A'),
              ((subsample p A) A').toReal = (p : ℝ) ^ F.card := by
        have happly := toOuterMeasure_apply_toReal (subsample p A) {A' | F ⊆ A'}
        rw [subsample_subset_prob p hFA] at happly
        rw [Finset.sum_filter]
        convert happly.symm using 2
        simp
      rw [hsum_sub]
    have hterm_j :
        ∀ j : Fin α,
          ((pi fun _ : Fin α ↦ childDist).toOuterMeasure
              {cs | (∀ i : Fin α, i < j → ¬ F ⊆ (cs i).rootLabel) ∧
                F ⊆ (cs j).rootLabel ∧ (queryTreePath F (cs j)).isSome}).toReal =
            (1 - (p : ℝ) ^ F.card) ^ j.val *
              ((p : ℝ) ^ F.card * (1 - (1 - (p : ℝ) ^ F.card) ^ α) ^ h) := by
      intro j
      have hset :
          {cs : Fin α → SamplingTree α (Finset U) h |
            (∀ i : Fin α, i < j → ¬ F ⊆ (cs i).rootLabel) ∧
            F ⊆ (cs j).rootLabel ∧ (queryTreePath F (cs j)).isSome} =
          {cs | ∀ i : Fin α, cs i ∈
            if i < j then {t | ¬ F ⊆ t.rootLabel}
            else if i = j then {t | F ⊆ t.rootLabel ∧ (queryTreePath F t).isSome}
            else Set.univ} := by
        ext cs
        simp only [Set.mem_ofPred_eq]
        constructor
        · rintro ⟨h1, h2, h3⟩ i
          by_cases hlt : i < j
          · simp [hlt, h1 i hlt]
          · by_cases heq : i = j
            · subst heq; simp [h2, h3]
            · simp [hlt, heq]
        · intro hall
          refine ⟨fun i hi ↦ ?_, ?_, ?_⟩
          · simpa [hi] using hall i
          · have := hall j
            simp only [lt_irrefl, ↓reduceIte, Set.mem_ofPred_eq] at this
            exact this.1
          · have := hall j
            simp only [lt_irrefl, ↓reduceIte, Set.mem_ofPred_eq] at this
            exact this.2
      rw [hset, toOuterMeasure_pi_forall, ENNReal.toReal_prod]
      have hsplit :
          ∏ i : Fin α,
              (childDist.toOuterMeasure
                (if i < j then {t | ¬ F ⊆ t.rootLabel}
                 else if i = j then {t | F ⊆ t.rootLabel ∧ (queryTreePath F t).isSome}
                 else Set.univ)).toReal =
            (∏ i ∈ Finset.univ.filter (· < j),
              (childDist.toOuterMeasure {t | ¬ F ⊆ t.rootLabel}).toReal) *
            (childDist.toOuterMeasure
              {t | F ⊆ t.rootLabel ∧ (queryTreePath F t).isSome}).toReal := by
        rw [← Finset.prod_subset (Finset.subset_univ (insert j (Finset.univ.filter (· < j))))]
        · rw [Finset.prod_insert (by simp)]
          rw [mul_comm]
          congr 1
          · apply Finset.prod_congr rfl
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            simp [hi]
          · simp
        · intro i _ hi
          simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
            not_or] at hi
          simp only [hi.1, hi.2, ↓reduceIte, toOuterMeasure_univ, ENNReal.toReal_one]
      rw [hsplit, hgood]
      simp_rw [hnotroot]
      rw [Finset.prod_const]
      have hcard : (Finset.univ.filter (· < j)).card = j.val := by
        have hbij : (Finset.univ.filter (fun i : Fin α ↦ i < j)).card =
            (Finset.range j.val).card := by
          apply Finset.card_bij (fun i _ ↦ i.val)
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact Finset.mem_range.mpr hi
          · intro a _ b _ h
            exact Fin.ext h
          · intro k hk
            rw [Finset.mem_range] at hk
            refine ⟨⟨k, lt_trans hk j.isLt⟩, ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact hk
        rw [hbij, Finset.card_range]
      rw [hcard]
    simp_rw [hterm_j]
    rw [← Finset.sum_mul]
    have hgeom :
        (∑ j : Fin α, (1 - (p : ℝ) ^ F.card) ^ j.val) * (p : ℝ) ^ F.card =
          1 - (1 - (p : ℝ) ^ F.card) ^ α := by
      have h1 : ∑ j : Fin α, (1 - (p : ℝ) ^ F.card) ^ j.val =
          ∑ j ∈ Finset.range α, (1 - (p : ℝ) ^ F.card) ^ j :=
        Fin.sum_univ_eq_sum_range (fun k ↦ (1 - (p : ℝ) ^ F.card) ^ k) α
      rw [h1]
      have htele := geom_sum_mul_neg (1 - (p : ℝ) ^ F.card) α
      have hsub : 1 - (1 - (p : ℝ) ^ F.card) = (p : ℝ) ^ F.card := by ring
      rw [hsub] at htele
      exact htele
    calc (∑ j : Fin α, (1 - (p : ℝ) ^ F.card) ^ j.val) *
            ((p : ℝ) ^ F.card * (1 - (1 - (p : ℝ) ^ F.card) ^ α) ^ h)
        = ((∑ j : Fin α, (1 - (p : ℝ) ^ F.card) ^ j.val) * (p : ℝ) ^ F.card) *
            (1 - (1 - (p : ℝ) ^ F.card) ^ α) ^ h := by ring
      _ = (1 - (1 - (p : ℝ) ^ F.card) ^ α) *
            (1 - (1 - (p : ℝ) ^ F.card) ^ α) ^ h := by rw [hgeom]
      _ = (1 - (1 - (p : ℝ) ^ F.card) ^ α) ^ (h + 1) := by rw [pow_succ']

/-- Lemma 2 (`lem:parent-to-child`), Part `(i)`: for `|F| ≤ f`, Algorithm 1 reaches a leaf of
a sampling tree with probability at least `(1 - (1 - p ^ f) ^ α) ^ h`. -/
theorem lem_parent_to_child_reach {U : Type*} [Fintype U] [DecidableEq U]
    (α f h : ℕ) (p : I) {A F : Finset U} (hFA : F ⊆ A) (hFf : F.card ≤ f) :
    (1 - (1 - (p : ℝ) ^ f) ^ α) ^ h ≤
      ((sampleTreeFrom α p A h).toOuterMeasure {t | (queryTreePath F t).isSome}).toReal := by
  rw [queryTreePath_isSome_prob α p hFA h]
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := p.2.1
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  have hpow : (p : ℝ) ^ f ≤ (p : ℝ) ^ F.card := pow_le_pow_of_le_one hp0 hp1 hFf
  have hsub : 0 ≤ 1 - (p : ℝ) ^ F.card := by linarith [pow_le_one₀ hp0 hp1 (n := F.card)]
  have hbase : 1 - (1 - (p : ℝ) ^ f) ^ α ≤ 1 - (1 - (p : ℝ) ^ F.card) ^ α := by
    have : (1 - (p : ℝ) ^ F.card) ^ α ≤ (1 - (p : ℝ) ^ f) ^ α :=
      pow_le_pow_left₀ hsub (by linarith) α
    linarith
  have hnonneg : 0 ≤ 1 - (1 - (p : ℝ) ^ f) ^ α := by
    have h1 : 0 ≤ 1 - (p : ℝ) ^ f := by linarith [pow_le_one₀ hp0 hp1 (n := f)]
    have h2 : 1 - (p : ℝ) ^ f ≤ 1 := by linarith [pow_nonneg hp0 f]
    linarith [pow_le_one₀ h1 h2 (n := α)]
  exact pow_le_pow_left₀ hnonneg hbase h

private theorem queryTreePath_assembleTree_dependsOn {U : Type*} [Fintype U] [DecidableEq U]
    {α h : ℕ} (F : Finset U) (addr : Fin h → Fin α) :
    DependsOn
      (· ∈ {bits : U → SamplingTree α Bool h | queryTreePath F (assembleTree bits) = some addr})
      (F : Set U) := by
  suffices hfun : ∀ {h' : ℕ} (b₁ b₂ : U → SamplingTree α Bool h'),
      (∀ u ∈ F, b₁ u = b₂ u) →
      queryTreePath F (assembleTree b₁) = queryTreePath F (assembleTree b₂) by
    intro b₁ b₂ hagree
    have heq := hfun b₁ b₂ (fun u hu ↦ hagree u hu)
    simp only [Set.mem_ofPred_eq, heq]
  intro h'
  induction h' with
  | zero =>
    intro b₁ b₂ hagree
    simp only [assembleTree, queryTreePath]
    have hiff : F ⊆ Finset.univ.filter (fun u ↦ (b₁ u).rootLabel = true) ↔
        F ⊆ Finset.univ.filter (fun u ↦ (b₂ u).rootLabel = true) := by
      simp only [Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h u hu ↦ by rw [← hagree u hu]; exact h hu,
        fun h u hu ↦ by rw [hagree u hu]; exact h hu⟩
    simp [hiff]
  | succ h' ih =>
    intro b₁ b₂ hagree
    simp only [assembleTree, queryTreePath]
    have hroot : F ⊆ Finset.univ.filter (fun u ↦ (b₁ u).rootLabel = true) ↔
        F ⊆ Finset.univ.filter (fun u ↦ (b₂ u).rootLabel = true) := by
      simp only [Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h u hu ↦ by rw [← hagree u hu]; exact h hu,
        fun h u hu ↦ by rw [hagree u hu]; exact h hu⟩
    have hchild_pred : ∀ j : Fin α,
        (F ⊆ (assembleTree fun u ↦ match b₁ u with | .node _ cs => cs j).rootLabel) ↔
        (F ⊆ (assembleTree fun u ↦ match b₂ u with | .node _ cs => cs j).rootLabel) := by
      intro j
      simp only [Finset.subset_iff]
      have hmem : ∀ (b : U → SamplingTree α Bool (h' + 1)) (u : U),
          u ∈ (assembleTree fun v ↦ match b v with | .node _ cs => cs j).rootLabel ↔
            (match b u with | .node _ cs => cs j).rootLabel = true := by
        intro b u
        cases h' <;> simp [assembleTree]
      simp_rw [hmem]
      exact ⟨fun h u hu ↦ by rw [← hagree u hu]; exact h hu,
        fun h u hu ↦ by rw [hagree u hu]; exact h hu⟩
    have hfind :
        (List.finRange α).find?
            (fun j ↦ decide (F ⊆ (assembleTree fun u ↦
              match b₁ u with | .node _ cs => cs j).rootLabel)) =
        (List.finRange α).find?
            (fun j ↦ decide (F ⊆ (assembleTree fun u ↦
              match b₂ u with | .node _ cs => cs j).rootLabel)) := by
      congr 1
      funext j
      exact decide_eq_decide.mpr (hchild_pred j)
    by_cases h1 : F ⊆ Finset.univ.filter (fun u ↦ (b₁ u).rootLabel = true)
    · have h2 : F ⊆ Finset.univ.filter (fun u ↦ (b₂ u).rootLabel = true) := hroot.mp h1
      simp only [h1, h2, ↓reduceIte, hfind]
      cases (List.finRange α).find?
          (fun j ↦ decide (F ⊆ (assembleTree fun u ↦
            match b₂ u with | .node _ cs => cs j).rootLabel)) with
      | none => rfl
      | some j =>
        simp only []
        congr 1
        exact ih _ _ (fun u hu ↦ by rw [hagree u hu])
    · have h2 : ¬ F ⊆ Finset.univ.filter (fun u ↦ (b₂ u).rootLabel = true) :=
        fun h ↦ h1 (hroot.mpr h)
      simp [h1, h2]

/-- Exact factorization of reaching a leaf AND retaining a disjoint subset `S ⊆ A \ F`:
`P[queryTreeLeaf F t = some A_x ∧ Disjoint S A_x] = P[reach leaf] * (1 - p ^ h) ^ |S|`. -/
theorem queryTreeLeaf_retains_exact {U : Type*} [Fintype U] [DecidableEq U]
    (α h : ℕ) (p : I) {A F S : Finset U}
    (hSA : S ⊆ A) (hFS : Disjoint F S) :
    ((sampleTreeFrom α p A h).toOuterMeasure
        {t | ∃ A', queryTreeLeaf F t = some A' ∧ Disjoint S A'}).toReal =
      ((sampleTreeFrom α p A h).toOuterMeasure {t | (queryTreePath F t).isSome}).toReal *
        (1 - (p : ℝ) ^ h) ^ S.card := by
  let E_all : Set (SamplingTree α (Finset U) h) :=
    {t | ∃ A', queryTreeLeaf F t = some A' ∧ Disjoint S A'}
  have hunion :
      E_all = ⋃ addr : Fin h → Fin α,
        ({t | queryTreePath F t = some addr} ∩ {t | Disjoint S (t.leafLabel addr)}) := by
    ext t
    simp only [E_all, queryTreeLeaf, Option.map_eq_some_iff, Set.mem_ofPred_eq, Set.mem_iUnion,
      Set.mem_inter_iff]
    constructor
    · rintro ⟨A', ⟨addr, hq, rfl⟩, hdisj⟩
      exact ⟨addr, hq, hdisj⟩
    · rintro ⟨addr, hq, hdisj⟩
      exact ⟨t.leafLabel addr, ⟨addr, hq, rfl⟩, hdisj⟩
  have hreach_union :
      {t : SamplingTree α (Finset U) h | (queryTreePath F t).isSome} =
        ⋃ addr : Fin h → Fin α, {t | queryTreePath F t = some addr} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Option.isSome_iff_exists]
  have hpair1 : Pairwise fun a₁ a₂ : Fin h → Fin α ↦
      Disjoint
        ({t : SamplingTree α (Finset U) h | queryTreePath F t = some a₁} ∩
          {t | Disjoint S (t.leafLabel a₁)})
        ({t | queryTreePath F t = some a₂} ∩ {t | Disjoint S (t.leafLabel a₂)}) := by
    intro a₁ a₂ hne
    rw [Set.disjoint_left]
    rintro t ⟨h1, _⟩ ⟨h2, _⟩
    exact hne (Option.some.inj (h1.symm.trans h2))
  have hpair2 : Pairwise fun a₁ a₂ : Fin h → Fin α ↦
      Disjoint {t : SamplingTree α (Finset U) h | queryTreePath F t = some a₁}
        {t | queryTreePath F t = some a₂} := by
    intro a₁ a₂ hne
    rw [Set.disjoint_left]
    intro t h1 h2
    exact hne (Option.some.inj (h1.symm.trans h2))
  have hsum1 :
      (sampleTreeFrom α p A h).toOuterMeasure E_all =
        ∑ addr : Fin h → Fin α,
          (sampleTreeFrom α p A h).toOuterMeasure
            ({t | queryTreePath F t = some addr} ∩ {t | Disjoint S (t.leafLabel addr)}) := by
    rw [hunion]
    exact toOuterMeasure_iUnion_fintype _ hpair1
  have hsum2 :
      (sampleTreeFrom α p A h).toOuterMeasure {t | (queryTreePath F t).isSome} =
        ∑ addr : Fin h → Fin α,
          (sampleTreeFrom α p A h).toOuterMeasure {t | queryTreePath F t = some addr} := by
    rw [hreach_union]
    exact toOuterMeasure_iUnion_fintype _ hpair2
  change ((sampleTreeFrom α p A h).toOuterMeasure E_all).toReal = _
  rw [hsum1, hsum2, ENNReal.toReal_sum (fun _ _ ↦ toOuterMeasure_ne_top _ _),
    ENNReal.toReal_sum (fun _ _ ↦ toOuterMeasure_ne_top _ _), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro addr _
  have hindep :
      (sampleTreeFrom α p A h).toOuterMeasure
          ({t | queryTreePath F t = some addr} ∩ {t | Disjoint S (t.leafLabel addr)}) =
        (sampleTreeFrom α p A h).toOuterMeasure {t | queryTreePath F t = some addr} *
          (sampleTreeFrom α p A h).toOuterMeasure {t | Disjoint S (t.leafLabel addr)} := by
    rw [sampleTreeFrom_eq_map_pi, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply,
      PMF.toOuterMeasure_map_apply, Set.preimage_inter]
    refine toOuterMeasure_pi_inter_eq_mul
      (fun u : U ↦ sampleBitTree α p (decide (u ∈ A)) h)
      (Finset.disjoint_coe.mpr hFS)
      (queryTreePath_assembleTree_dependsOn F addr) ?_
    intro b₁ b₂ hagree
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Finset.disjoint_left,
      SamplingTree.leafLabel, mem_assembleTree_labelAt]
    exact propext ⟨fun h u hu ↦ by rw [← hagree u hu]; exact h hu,
      fun h u hu ↦ by rw [hagree u hu]; exact h hu⟩
  rw [hindep, ENNReal.toReal_mul]
  congr 1
  exact tree_disjoint_subset_prob α p A S hSA le_rfl addr

/-- Lemma 2 (`lem:parent-to-child`), Part `(ii)` (joint probability form): for `|F| ≤ f` and
any subset `S ⊆ A` disjoint from `F` of size `|S| ≤ L` (e.g. the edges or nodes of a
replacement path `π(s, t, F)`), the probability that Algorithm 1 reaches a leaf `x` whose
subnetwork retains `S` is at least `(1 - (1 - p ^ f) ^ α) ^ h * (1 - p ^ h) ^ L`. -/
theorem lem_parent_to_child_retain_joint {U : Type*} [Fintype U] [DecidableEq U]
    (α f h L : ℕ) (p : I) {A F S : Finset U}
    (hFA : F ⊆ A) (hSA : S ⊆ A) (hFS : Disjoint F S) (hFf : F.card ≤ f) (hSL : S.card ≤ L) :
    (1 - (1 - (p : ℝ) ^ f) ^ α) ^ h * (1 - (p : ℝ) ^ h) ^ L ≤
      ((sampleTreeFrom α p A h).toOuterMeasure
        {t | ∃ A', queryTreeLeaf F t = some A' ∧ Disjoint S A'}).toReal := by
  rw [queryTreeLeaf_retains_exact α h p hSA hFS]
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := p.2.1
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  have hreach := lem_parent_to_child_reach α f h p hFA hFf
  have hret : (1 - (p : ℝ) ^ h) ^ L ≤ (1 - (p : ℝ) ^ h) ^ S.card :=
    pow_le_pow_of_le_one (by linarith [pow_le_one₀ hp0 hp1 (n := h)])
      (by linarith [pow_nonneg hp0 h]) hSL
  have hnonneg1 : 0 ≤ (1 - (1 - (p : ℝ) ^ f) ^ α) ^ h := by
    apply pow_nonneg
    have h1 : 0 ≤ 1 - (p : ℝ) ^ f := by linarith [pow_le_one₀ hp0 hp1 (n := f)]
    have h2 : 1 - (p : ℝ) ^ f ≤ 1 := by linarith [pow_nonneg hp0 f]
    linarith [pow_le_one₀ h1 h2 (n := α)]
  have hnonneg2 : 0 ≤ (1 - (p : ℝ) ^ h) ^ L :=
    pow_nonneg (by linarith [pow_le_one₀ hp0 hp1 (n := h)]) L
  exact mul_le_mul hreach hret hnonneg2 (le_trans hnonneg1 hreach)

/-- Lemma 2 (`lem:parent-to-child`), Part `(ii)` (conditional probability form): conditioned on
Algorithm 1 reaching a leaf of `T_i`, the probability that `S` (with `|S| ≤ L` and
`Disjoint F S`) survives in `G_x` is at least `(1 - p ^ h) ^ L`. -/
theorem lem_parent_to_child_retain_cond {U : Type*} [Fintype U] [DecidableEq U]
    (α h L : ℕ) (p : I) {A F S : Finset U}
    (hSA : S ⊆ A) (hFS : Disjoint F S) (hSL : S.card ≤ L)
    (hreach_pos :
      0 < ((sampleTreeFrom α p A h).toOuterMeasure {t | (queryTreePath F t).isSome}).toReal) :
    (1 - (p : ℝ) ^ h) ^ L ≤
      ((sampleTreeFrom α p A h).toOuterMeasure
          {t | ∃ A', queryTreeLeaf F t = some A' ∧ Disjoint S A'}).toReal /
        ((sampleTreeFrom α p A h).toOuterMeasure {t | (queryTreePath F t).isSome}).toReal := by
  rw [queryTreeLeaf_retains_exact α h p hSA hFS, mul_div_cancel_left₀ _ (ne_of_gt hreach_pos)]
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := p.2.1
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  exact pow_le_pow_of_le_one (by linarith [pow_le_one₀ hp0 hp1 (n := h)])
    (by linarith [pow_nonneg hp0 h]) hSL

/-- Failure probability across `K` independent trees for a single `(F, S)` pair:
`P[∀ i, ¬ (leaf reached in T_i retains S)] ≤ (1 - (1 - (1 - p^f)^α)^h * (1 - p^h)^L)^K`. -/
theorem queryForest_miss_single_le {U : Type*} [Fintype U] [DecidableEq U]
    (K α f h L : ℕ) (p : I) {A F S : Finset U}
    (hFA : F ⊆ A) (hSA : S ⊆ A) (hFS : Disjoint F S) (hFf : F.card ≤ f) (hSL : S.card ≤ L) :
    ((sampleForest K α p A h).toOuterMeasure
        {forest | ∀ A' ∈ queryForest F forest, ¬ Disjoint S A'}).toReal ≤
      (1 - (1 - (1 - (p : ℝ) ^ f) ^ α) ^ h * (1 - (p : ℝ) ^ h) ^ L) ^ K := by
  let good : Set (SamplingTree α (Finset U) h) :=
    {t | ∃ A', queryTreeLeaf F t = some A' ∧ Disjoint S A'}
  have hsub :
      {forest : Fin K → SamplingTree α (Finset U) h |
          ∀ A' ∈ queryForest F forest, ¬ Disjoint S A'} ⊆
        {forest | ∀ i : Fin K, forest i ∈ goodᶜ} := by
    intro forest hmiss i hgood
    rcases hgood with ⟨A', hleaf, hdisj⟩
    have hmem : A' ∈ queryForest F forest := by
      simp only [queryForest, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨i, by simp [hleaf]⟩
    exact hmiss A' hmem hdisj
  have hmono :
      ((sampleForest K α p A h).toOuterMeasure
          {forest | ∀ A' ∈ queryForest F forest, ¬ Disjoint S A'}).toReal ≤
        ((sampleForest K α p A h).toOuterMeasure
          {forest | ∀ i : Fin K, forest i ∈ goodᶜ}).toReal :=
    ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
      ((sampleForest K α p A h).toOuterMeasure.mono hsub)
  refine le_trans hmono ?_
  unfold sampleForest
  rw [toOuterMeasure_iid_forall, ENNReal.toReal_pow]
  have hcompl :
      ((sampleTreeFrom α p A h).toOuterMeasure goodᶜ).toReal =
        1 - ((sampleTreeFrom α p A h).toOuterMeasure good).toReal := by
    linarith [toOuterMeasure_toReal_add_compl (sampleTreeFrom α p A h) good]
  rw [hcompl]
  have hle1 : ((sampleTreeFrom α p A h).toOuterMeasure good).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top
      (toOuterMeasure_le_one (sampleTreeFrom α p A h) good)
  have hjoint := lem_parent_to_child_retain_joint α f h L p hFA hSA hFS hFf hSL
  exact pow_le_pow_left₀ (by linarith) (by linarith) K

end Papers.arxiv_2412_17776

end

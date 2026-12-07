module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohit Tekriwal, Avi Tachna-Fram,
   Jean-Baptiste Jeannin, Manos Kapritsos, Dimitra Panagou, "Formally verified asymptotic
   consensus in robust networks", arXiv:2202.13833 (v1), https://arxiv.org/abs/2202.13833.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Finset.Card

/-!
# Network Model, Threat Bounds, and $(r, s)$-Robustness

This module formalizes the directed network model, node partition into normal and adversarial
agents, $F$-total threat bounds, and topological $(r, s)$-robustness from
Tekriwal, Tachna-Fram, Jeannin, Kapritsos, and Panagou,
*Formally verified asymptotic consensus in robust networks* (`arXiv:2202.13833v1`).

## Main declarations

- `Papers.arxiv_2202_13833.inNeighbors`, `Papers.arxiv_2202_13833.inclusiveNeighbors`,
  `Papers.arxiv_2202_13833.normalNodes`
- `Papers.arxiv_2202_13833.IsFTotal`, `Papers.arxiv_2202_13833.IsFTotallyBounded`
- `Papers.arxiv_2202_13833.boundarySet`, `Papers.arxiv_2202_13833.IsRSRobust`
- `Papers.arxiv_2202_13833.completeFourDigraph`,
  `Papers.arxiv_2202_13833.completeFourDigraph_isRSRobust`

## Source correspondence

- `samplepaper.tex`:
  - Section 2.1: `inNeighbors`, `inclusiveNeighbors`,
    `normalNodes`.
  - Section 2.2 (Definitions 2 and 3): `IsFTotal`, `IsFTotallyBounded`.
  - Section 2.3 (Definition 4 and Figure 1(a)): `boundarySet`, `IsRSRobust`,
    `completeFourDigraph_isRSRobust`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2202_13833

open Finset

section ThreatBounds

variable {V : Type*}

/-- A vertex subset `S` is $F$-total if it contains at most $F$ nodes (`|S| ≤ F`). -/
def IsFTotal (F : ℕ) (S : Finset V) : Prop :=
  S.card ≤ F

/-- Definitional unfolding of `IsFTotal`. -/
lemma isFTotal_def (F : ℕ) (S : Finset V) : IsFTotal F S = (S.card ≤ F) := rfl

/-- Characterization of `IsFTotal`. -/
@[simp, grind =] theorem isFTotal_iff {F : ℕ} {S : Finset V} :
    IsFTotal F S ↔ S.card ≤ F := .rfl

/-- A set of adversary nodes is $F$-totally bounded if it is an $F$-total set. -/
def IsFTotallyBounded (F : ℕ) (adv : Finset V) : Prop :=
  IsFTotal F adv

/-- Definitional unfolding of `IsFTotallyBounded`. -/
lemma isFTotallyBounded_def (F : ℕ) (adv : Finset V) :
    IsFTotallyBounded F adv = IsFTotal F adv := rfl

/-- Characterization of `IsFTotallyBounded`. -/
@[simp, grind =] theorem isFTotallyBounded_iff {F : ℕ} {adv : Finset V} :
    IsFTotallyBounded F adv ↔ adv.card ≤ F := .rfl

end ThreatBounds

section NetworkModel

variable {V : Type*} [Fintype V]

/-- The finite set of in-neighbors $\mathcal{V}_i = \{j \in V \mid (j, i) \in E\}$ of node `i` in
a directed graph `D`. -/
noncomputable def inNeighbors (D : Digraph V) (i : V) : Finset V := by
  classical exact Finset.univ.filter (fun j ↦ D.Adj j i)

/-- Definitional characterization of `inNeighbors`. -/
lemma inNeighbors_def (D : Digraph V) (i : V) :
    inNeighbors D i = by classical exact Finset.univ.filter (fun j ↦ D.Adj j i) := rfl

/-- Membership in `inNeighbors D i` is adjacency `D.Adj j i`. -/
@[simp, grind =] theorem mem_inNeighbors_iff {D : Digraph V} {i j : V} :
    j ∈ inNeighbors D i ↔ D.Adj j i := by
  classical simp [inNeighbors]

/-- The cardinality of `inNeighbors D i` coincides with `D.inDegree i`. -/
@[simp] theorem card_inNeighbors_eq_inDegree (D : Digraph V) (i : V) :
    (inNeighbors D i).card = D.inDegree i := by
  classical
  rw [Digraph.inDegree_eq_card_filter]
  congr 1

/-- The inclusive in-neighborhood $\mathcal{J}_i = \mathcal{V}_i \cup \{i\}$ of node `i`. -/
noncomputable def inclusiveNeighbors (D : Digraph V) (i : V) : Finset V := by
  classical exact insert i (inNeighbors D i)

/-- Definitional characterization of `inclusiveNeighbors`. -/
lemma inclusiveNeighbors_def (D : Digraph V) (i : V) :
    inclusiveNeighbors D i = by classical exact insert i (inNeighbors D i) := rfl

/-- Membership in `inclusiveNeighbors D i` is `j = i ∨ D.Adj j i`. -/
@[simp, grind =] theorem mem_inclusiveNeighbors_iff {D : Digraph V} {i j : V} :
    j ∈ inclusiveNeighbors D i ↔ j = i ∨ D.Adj j i := by
  classical simp [inclusiveNeighbors]

/-- Every node belongs to its own inclusive in-neighborhood. -/
theorem mem_inclusiveNeighbors_self (D : Digraph V) (i : V) :
    i ∈ inclusiveNeighbors D i :=
  mem_inclusiveNeighbors_iff.mpr (Or.inl rfl)

/-- Every node's inclusive in-neighborhood is nonempty. -/
theorem inclusiveNeighbors_nonempty (D : Digraph V) (i : V) :
    (inclusiveNeighbors D i).Nonempty :=
  ⟨i, mem_inclusiveNeighbors_self D i⟩

/-- The set of normal (non-adversarial) nodes $\mathcal{N} = V \setminus \mathcal{A}$. -/
noncomputable def normalNodes (adv : Finset V) : Finset V := by
  classical exact Finset.univ \ adv

/-- Definitional unfolding of `normalNodes`. -/
lemma normalNodes_def (adv : Finset V) :
    normalNodes adv = by classical exact Finset.univ \ adv := rfl

/-- A node belongs to `normalNodes adv` if and only if it is not in `adv`. -/
@[simp, grind =] theorem mem_normalNodes_iff {adv : Finset V} {i : V} :
    i ∈ normalNodes adv ↔ i ∉ adv := by
  classical simp [normalNodes]

/-- The cardinality of `normalNodes adv` is `Fintype.card V - adv.card`. -/
@[simp] theorem card_normalNodes (adv : Finset V) :
    (normalNodes adv).card = Fintype.card V - adv.card := by
  classical
  rw [normalNodes_def, Finset.card_sdiff]
  simp

/-- When `adv.card ≤ F` and `F + 1 ≤ Fintype.card V`, there is at least one normal node. -/
theorem normalNodes_nonempty {adv : Finset V} {F : ℕ}
    (hadv : adv.card ≤ F) (hcard : F + 1 ≤ Fintype.card V) :
    (normalNodes adv).Nonempty := by
  rw [← Finset.card_pos, card_normalNodes]
  omega

/-- The $r$-boundary subset $\mathcal{X}_S^r = \{i \in S \mid |\mathcal{V}_i \setminus S| \geq r\}$
consisting of nodes in `S` having at least `r` in-neighbors outside `S`. -/
noncomputable def boundarySet (D : Digraph V) (S : Finset V) (r : ℕ) : Finset V := by
  classical exact S.filter (fun i ↦ r ≤ ((inNeighbors D i : Set V) \ (S : Set V)).ncard)

/-- Definitional characterization of `boundarySet`. -/
lemma boundarySet_def (D : Digraph V) (S : Finset V) (r : ℕ) :
    boundarySet D S r =
      (by classical exact S.filter (fun i ↦ r ≤ ((inNeighbors D i : Set V) \ (S : Set V)).ncard)) :=
  rfl

/-- Membership characterization for `boundarySet D S r`. -/
@[simp, grind =] theorem mem_boundarySet_iff {D : Digraph V} {S : Finset V} {r : ℕ} {i : V} :
    i ∈ boundarySet D S r ↔ i ∈ S ∧ r ≤ ((inNeighbors D i : Set V) \ (S : Set V)).ncard := by
  classical simp [boundarySet]

/-- `boundarySet D S r` is a subset of `S`. -/
theorem boundarySet_subset (D : Digraph V) (S : Finset V) (r : ℕ) :
    boundarySet D S r ⊆ S := by
  intro i hi
  exact (mem_boundarySet_iff.mp hi).1

/-- A digraph `D` on $n \geq 2$ nodes is $(r, s)$-robust ($1 \leq s \leq n$) if for every pair of
nonempty disjoint subsets `S₁, S₂` of vertices, at least one of $|\mathcal{X}_{S_1}^r| = |S_1|$,
$|\mathcal{X}_{S_2}^r| = |S_2|$, or $|\mathcal{X}_{S_1}^r| + |\mathcal{X}_{S_2}^r| \geq s$ holds. -/
def IsRSRobust (D : Digraph V) (r s : ℕ) : Prop :=
  2 ≤ Fintype.card V ∧ 1 ≤ s ∧ s ≤ Fintype.card V ∧
    ∀ S₁ S₂ : Finset V, S₁.Nonempty → S₂.Nonempty → Disjoint S₁ S₂ →
      (boundarySet D S₁ r).card = S₁.card ∨
      (boundarySet D S₂ r).card = S₂.card ∨
      s ≤ (boundarySet D S₁ r).card + (boundarySet D S₂ r).card

/-- Definitional unfolding of `IsRSRobust`. -/
lemma isRSRobust_def (D : Digraph V) (r s : ℕ) :
    IsRSRobust D r s = (2 ≤ Fintype.card V ∧ 1 ≤ s ∧ s ≤ Fintype.card V ∧
      ∀ S₁ S₂ : Finset V, S₁.Nonempty → S₂.Nonempty → Disjoint S₁ S₂ →
        (boundarySet D S₁ r).card = S₁.card ∨
        (boundarySet D S₂ r).card = S₂.card ∨
        s ≤ (boundarySet D S₁ r).card + (boundarySet D S₂ r).card) := rfl

end NetworkModel

section ConcreteWitness

/-- The complete loopless digraph on `Fin 4`, a canonical $(2, 2)$-robust network (corresponding
to $F = 1$ in the $(F + 1, F + 1)$-robustness condition). -/
def completeFourDigraph : Digraph (Fin 4) where
  Adj u v := u ≠ v

/-- Adjacency in `completeFourDigraph` is inequality of vertices. -/
@[simp, grind =] theorem completeFourDigraph_adj (u v : Fin 4) :
    completeFourDigraph.Adj u v ↔ u ≠ v := .rfl

private lemma singleton_boundary_completeFour (x : Fin 4) :
    (boundarySet completeFourDigraph {x} 2).card = ({x} : Finset (Fin 4)).card := by
  suffices hmem : x ∈ boundarySet completeFourDigraph {x} 2 by
    exact le_antisymm (Finset.card_le_card (boundarySet_subset _ _ _))
      (Finset.one_le_card.mpr ⟨x, hmem⟩)
  rw [mem_boundarySet_iff]
  refine ⟨Finset.mem_singleton_self x, ?_⟩
  have hsub : ((Finset.univ.erase x : Finset (Fin 4)) : Set (Fin 4)) ⊆
      (inNeighbors completeFourDigraph x : Set (Fin 4)) \
        (({x} : Finset (Fin 4)) : Set (Fin 4)) := by
    intro y hy
    rw [Finset.mem_coe, Finset.mem_erase] at hy
    rw [Set.mem_sdiff, Finset.mem_coe, mem_inNeighbors_iff, completeFourDigraph_adj,
      Finset.mem_coe, Finset.mem_singleton]
    exact ⟨hy.1, hy.1⟩
  have herase : ((Finset.univ.erase x : Finset (Fin 4)) : Set (Fin 4)).ncard = 3 := by
    rw [Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ x),
      Finset.card_univ, Fintype.card_fin]
  calc
    2 ≤ 3 := by decide
    _ = ((Finset.univ.erase x : Finset (Fin 4)) : Set (Fin 4)).ncard := herase.symm
    _ ≤ ((inNeighbors completeFourDigraph x : Set (Fin 4)) \
          (({x} : Finset (Fin 4)) : Set (Fin 4))).ncard :=
      Set.ncard_le_ncard hsub (Set.toFinite _)

/-- `completeFourDigraph` is $(2, 2)$-robust, demonstrating non-vacuity of $(F + 1, F + 1)$-robust
topologies for $F = 1$ on $4$ vertices. -/
theorem completeFourDigraph_isRSRobust : IsRSRobust completeFourDigraph 2 2 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro S₁ S₂ h₁ h₂ hdisj
  by_cases hS₁ : S₁.card ≤ 1
  · left
    obtain ⟨x, hx⟩ := h₁
    have hS₁_eq : S₁ = {x} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hx, fun z hz ↦ Finset.card_le_one.mp hS₁ z hz x hx⟩
    rw [hS₁_eq]
    exact singleton_boundary_completeFour x
  · by_cases hS₂ : S₂.card ≤ 1
    · right; left
      obtain ⟨y, hy⟩ := h₂
      have hS₂_eq : S₂ = {y} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hy, fun z hz ↦ Finset.card_le_one.mp hS₂ z hz y hy⟩
      rw [hS₂_eq]
      exact singleton_boundary_completeFour y
    · right; right
      have hsum : S₁.card + S₂.card ≤ 4 := by
        have hunion := Finset.card_union_of_disjoint hdisj
        have hle : (S₁ ∪ S₂).card ≤ Fintype.card (Fin 4) := Finset.card_le_univ _
        rw [Fintype.card_fin] at hle
        omega
      have hS₁_eq : S₁.card = 2 := by omega
      have hS₂_eq : S₂.card = 2 := by omega
      have hb₁ : boundarySet completeFourDigraph S₁ 2 = S₁ := by
        ext x
        rw [mem_boundarySet_iff]
        refine ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, ?_⟩⟩
        have hsub : (S₂ : Set (Fin 4)) ⊆
            (inNeighbors completeFourDigraph x : Set (Fin 4)) \ (S₁ : Set (Fin 4)) := by
          intro y hy
          rw [Set.mem_sdiff, Finset.mem_coe, Finset.mem_coe, mem_inNeighbors_iff,
            completeFourDigraph_adj]
          have hxy : y ≠ x := fun h ↦ Finset.disjoint_left.mp hdisj (h ▸ hx) hy
          exact ⟨hxy, fun hyS₁ ↦ Finset.disjoint_left.mp hdisj hyS₁ hy⟩
        have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
        rw [Set.ncard_coe_finset] at hle
        omega
      rw [hb₁, hS₁_eq]
      omega

end ConcreteWitness

end Papers.arxiv_2202_13833

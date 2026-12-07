module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Mugnier, Emmanuel Anaya Gonzalez,
   Ranjit Jhala, Nadia Polikarpova, Yuanyuan Zhou, "Laurel: Unblocking Automated Verification
   with Large Language Models", arXiv:2405.16792, https://arxiv.org/abs/2405.16792. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.Defs
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Set.Basic

import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases

/-!
# Assertion Placeholder Localization on Acyclic CFGs (`§3`)

Formalization of the acyclic control-flow graph placeholder localization model from
Section 3 (`main.tex:782-889`) of Mugnier–Anaya Gonzalez–Jhala–Polikarpova–Zhou,
*Laurel: Unblocking Automated Verification with Large Language Models* (`arXiv:2405.16792`).

Built on canonical upstream `Digraph` (`Mathlib.Combinatorics.Digraph.Basic`) and
`Relation.Acyclic` (`Cslib.Foundations.Relation.Defs`), this module formalizes:
* Acyclic intermediate-representation CFGs (`BoogieCFG`) with an entry node and a predicate
  marking basic blocks introducing additional assumptions or local variables.
* Violations with optional faulty-branch annotations (`Violation`).
* Candidate placeholder locations (`candidateLocations`, `main.tex:862-875`), together with
  partial-order properties of the ancestor relation, nonemptiness, upstream containment,
  and faulty-branch narrowing.
* Concrete verification of the 7-node `LemmaUnionSize` CFG running example
  (`Fig. 3–4`, `main.tex:791-825, 876-888`).
-/

public section

namespace Papers.arxiv_2405_16792

section AbstractCFG

/-- An acyclic control-flow graph representing a desugared Dafny/Boogie lemma
(`main.tex:836-845`), extending Mathlib's `Digraph` with an entry node, acyclicity via
Cslib's `Relation.Acyclic`, and the set of nodes introducing additional `assume` statements
or local variables (`main.tex:869-871`). -/
@[ext]
structure BoogieCFG (V : Type*) extends Digraph V where
  /-- The unique entry basic block of the lemma. -/
  entry : V
  /-- The CFG has no nonempty directed cycles (`main.tex:839`). -/
  acyclic : Relation.Acyclic Adj
  /-- The set of nodes that introduce additional assumptions or local variables relative to
  their predecessors (`main.tex:869-871`). -/
  assumptionOrLocalNodes : Set V

variable {V : Type*}

/-- Reflexive–transitive reachability in `G`: `u` is an ancestor of `v` in the CFG. -/
def BoogieCFG.IsAncestor (G : BoogieCFG V) (u v : V) : Prop :=
  Relation.ReflTransGen G.Adj u v

/-- Strict reachability in `G`: there is a nonempty directed path from `u` to `v`. -/
def BoogieCFG.IsStrictAncestor (G : BoogieCFG V) (u v : V) : Prop :=
  Relation.TransGen G.Adj u v

/-- Every node is an ancestor of itself. -/
theorem BoogieCFG.isAncestor_refl (G : BoogieCFG V) (v : V) :
    G.IsAncestor v v :=
  Relation.ReflTransGen.refl

/-- Transitivity of the CFG ancestor relation. -/
theorem BoogieCFG.isAncestor_trans (G : BoogieCFG V) {u v w : V}
    (huv : G.IsAncestor u v) (hvw : G.IsAncestor v w) :
    G.IsAncestor u w :=
  Relation.ReflTransGen.trans huv hvw

/-- Acyclicity prevents any node from being a strict ancestor of itself. -/
theorem BoogieCFG.not_isStrictAncestor_self (G : BoogieCFG V) (v : V) :
    ¬ G.IsStrictAncestor v v :=
  G.acyclic.irrefl v

/-- In an acyclic CFG, `IsAncestor` is antisymmetric (hence a partial order on nodes). -/
theorem BoogieCFG.isAncestor_antisymm (G : BoogieCFG V) {u v : V}
    (huv : G.IsAncestor u v) (hvu : G.IsAncestor v u) :
    u = v := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.1 huv with rfl | h1
  · rfl
  · rcases Relation.reflTransGen_iff_eq_or_transGen.1 hvu with rfl | h2
    · rfl
    · exact False.elim (G.acyclic.irrefl u (Relation.TransGen.trans h1 h2))

/-- A verification violation in `G` (`main.tex:849-860`), recording the CFG basic block
containing the unproved `assert` statement and an optional faulty-branch node lying on a
path from `G.entry` to `node`. -/
@[ext]
structure Violation (G : BoogieCFG V) where
  /-- Enclosing CFG node of the failing `assert` statement. -/
  node : V
  /-- Optional faulty branch node reported by the verifier error message. -/
  faultyBranch : Option V
  /-- When present, the faulty branch lies on a path from `G.entry` to `node`
  (`main.tex:859-860`). -/
  faultyBranch_on_path : ∀ b, faultyBranch = some b →
    G.IsAncestor G.entry b ∧ G.IsAncestor b node

/-- Candidate assertion placeholder locations for a violation (`main.tex:864-874`):
1. Without faulty-branch info, include the violation node itself together with every
   ancestor carrying additional assumptions or local variables.
2. With a faulty branch `b`, restrict strictly to `{b}`. -/
def candidateLocations (G : BoogieCFG V) (viol : Violation G) : Set V :=
  match viol.faultyBranch with
  | some b => {b}
  | none => {u | u = viol.node ∨ (G.IsAncestor u viol.node ∧ u ∈ G.assumptionOrLocalNodes)}

/-- Every candidate placeholder location is an ancestor of the violation node. -/
theorem candidateLocations_subset_ancestors (G : BoogieCFG V) (viol : Violation G) :
    ∀ u ∈ candidateLocations G viol, G.IsAncestor u viol.node := by
  intro u hu
  cases hf : viol.faultyBranch with
  | some b =>
    simp only [candidateLocations, hf, Set.mem_singleton_iff] at hu
    rcases hu with rfl
    exact (viol.faultyBranch_on_path u hf).2
  | none =>
    simp only [candidateLocations, hf, Set.mem_ofPred_eq] at hu
    rcases hu with rfl | ⟨hanc, _⟩
    · exact G.isAncestor_refl _
    · exact hanc

/-- The candidate placeholder set is always nonempty. -/
theorem candidateLocations_nonempty (G : BoogieCFG V) (viol : Violation G) :
    (candidateLocations G viol).Nonempty := by
  cases hf : viol.faultyBranch with
  | some b =>
    exact ⟨b, by simp [candidateLocations, hf]⟩
  | none =>
    exact ⟨viol.node, by simp [candidateLocations, hf]⟩

/-- When a faulty branch `b` is reported, `candidateLocations` narrows to `{b}`
(`main.tex:872-873`). -/
theorem candidateLocations_eq_singleton_of_faultyBranch (G : BoogieCFG V)
    (viol : Violation G) {b : V} (hb : viol.faultyBranch = some b) :
    candidateLocations G viol = {b} := by
  simp [candidateLocations, hb]

/-- Supplying a faulty branch `b` that either equals `viol.node` or carries assumptions/locals
strictly refines (is a subset of) the unrestricted candidate set for the same violation. -/
theorem candidateLocations_faultyBranch_subset (G : BoogieCFG V) (viol : Violation G)
    {b : V} (hb : viol.faultyBranch = some b)
    (hvalid : b = viol.node ∨ b ∈ G.assumptionOrLocalNodes) :
    candidateLocations G viol ⊆
      candidateLocations G
        { node := viol.node
          faultyBranch := none
          faultyBranch_on_path := fun _ h ↦ nomatch h } := by
  intro u hu
  rw [candidateLocations_eq_singleton_of_faultyBranch G viol hb, Set.mem_singleton_iff] at hu
  rcases hu with rfl
  simp only [candidateLocations, Set.mem_ofPred_eq]
  rcases hvalid with rfl | hloc
  · exact Or.inl rfl
  · exact Or.inr ⟨(viol.faultyBranch_on_path u hb).2, hloc⟩

end AbstractCFG

section UnionSizeExample

/-- Directed edges of the 7-node CFG for `LemmaUnionSize` (`Fig. 3–4`, `main.tex:791-825,
842-888`), indexed by `Fin 7` (representing 1-based CFG nodes 1..7, where `0` is entry,
`1` is the `ys == {}` branch, `2` is the `ys != {}` branch, `3` is the `y ∈ xs` branch
with local variables `xr, yr`, `4` is the `y ∉ xs` branch, `5` is the inner join, and
`6` holds the postcondition `assert` statements). -/
def unionSizeAdj (u v : Fin 7) : Prop :=
  (u = 0 ∧ (v = 1 ∨ v = 2)) ∨
    (u = 1 ∧ v = 6) ∨
    (u = 2 ∧ (v = 3 ∨ v = 4)) ∨
    (u = 3 ∧ v = 5) ∨
    (u = 4 ∧ v = 5) ∨
    (u = 5 ∧ v = 6)

private theorem unionSizeAdj_lt {u v : Fin 7} (h : unionSizeAdj u v) : u.val < v.val := by
  rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

private theorem unionSizeTransGen_lt {u v : Fin 7}
    (h : Relation.TransGen unionSizeAdj u v) : u.val < v.val := by
  induction h with
  | single h' => exact unionSizeAdj_lt h'
  | tail _ h' ih => exact lt_trans ih (unionSizeAdj_lt h')

/-- The concrete acyclic CFG for `LemmaUnionSize` (`Fig. 4`, `main.tex:842-888`).
Nodes `1`, `3`, `4` (1-based nodes 2, 4, 5) are the ancestors carrying additional
assumptions or local variables (`main.tex:879`). -/
def unionSizeCFG : BoogieCFG (Fin 7) where
  Adj := unionSizeAdj
  entry := 0
  acyclic := ⟨fun v h ↦ Nat.lt_irrefl v.val (unionSizeTransGen_lt h)⟩
  assumptionOrLocalNodes := {1, 3, 4}

private theorem unionSize_anc_0_3 : unionSizeCFG.IsAncestor 0 3 :=
  Relation.ReflTransGen.tail
    (Relation.ReflTransGen.single (Or.inl ⟨rfl, Or.inr rfl⟩))
    (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)))

private theorem unionSize_anc_3_6 : unionSizeCFG.IsAncestor 3 6 :=
  Relation.ReflTransGen.tail
    (Relation.ReflTransGen.single (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))

private theorem unionSize_anc_1_6 : unionSizeCFG.IsAncestor 1 6 :=
  Relation.ReflTransGen.single (Or.inr (Or.inl ⟨rfl, rfl⟩))

private theorem unionSize_anc_4_6 : unionSizeCFG.IsAncestor 4 6 :=
  Relation.ReflTransGen.tail
    (Relation.ReflTransGen.single (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))

/-- The first postcondition violation in `LemmaUnionSize` at node 7 (`6 : Fin 7`) without
faulty-branch information (`main.tex:876-881`). -/
def unionSizeViolationNoFaulty : Violation unionSizeCFG where
  node := 6
  faultyBranch := none
  faultyBranch_on_path := fun _ h ↦ nomatch h

/-- The first postcondition violation in `LemmaUnionSize` at node 7 (`6 : Fin 7`) with
faulty branch node 4 (`3 : Fin 7`, `main.tex:883-885`). -/
def unionSizeViolationFaulty : Violation unionSizeCFG where
  node := 6
  faultyBranch := some 3
  faultyBranch_on_path := by
    intro b hb
    cases hb
    exact ⟨unionSize_anc_0_3, unionSize_anc_3_6⟩

/-- Without faulty-branch info, the candidate placeholder locations are node 7 (`6`) and
its three assumption/local-bearing ancestors: nodes 2, 4, 5 (`1, 3, 4`; `main.tex:879`). -/
theorem unionSize_candidates_without_faultyBranch :
    candidateLocations unionSizeCFG unionSizeViolationNoFaulty = {1, 3, 4, 6} := by
  ext u
  simp only [candidateLocations, unionSizeViolationNoFaulty, unionSizeCFG,
    Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (rfl | ⟨_, rfl | rfl | rfl⟩) <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact Or.inr ⟨unionSize_anc_1_6, Or.inl rfl⟩
    · exact Or.inr ⟨unionSize_anc_3_6, Or.inr (Or.inl rfl)⟩
    · exact Or.inr ⟨unionSize_anc_4_6, Or.inr (Or.inr rfl)⟩
    · exact Or.inl rfl

/-- With faulty branch node 4 (`3 : Fin 7`), the only candidate placeholder location is
node 4 (`main.tex:883-885`). -/
theorem unionSize_candidates_with_faultyBranch :
    candidateLocations unionSizeCFG unionSizeViolationFaulty = {3} :=
  candidateLocations_eq_singleton_of_faultyBranch unionSizeCFG unionSizeViolationFaulty rfl

/-- Joint non-vacuity witness on the 7-node `LemmaUnionSize` CFG: faulty-branch localization
strictly refines the unrestricted candidate set `{1, 3, 4, 6}` to `{3}`. -/
theorem localization_nonvacuity :
    candidateLocations unionSizeCFG unionSizeViolationFaulty ⊆
      candidateLocations unionSizeCFG unionSizeViolationNoFaulty ∧
      (candidateLocations unionSizeCFG unionSizeViolationFaulty).Nonempty ∧
      (1 : Fin 7) ∉ candidateLocations unionSizeCFG unionSizeViolationFaulty := by
  refine ⟨?_, candidateLocations_nonempty _ _, ?_⟩
  · exact candidateLocations_faultyBranch_subset unionSizeCFG unionSizeViolationFaulty rfl
      (Or.inr (Or.inr (Or.inl rfl)))
  · rw [unionSize_candidates_with_faultyBranch]
    decide

end UnionSizeExample

end Papers.arxiv_2405_16792

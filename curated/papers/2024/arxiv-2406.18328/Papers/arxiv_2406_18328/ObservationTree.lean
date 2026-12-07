module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Baumgartner, Sicco Verwer, "PDFA
   Distillation via String Probability Queries", arXiv:2406.18328,
   https://arxiv.org/abs/2406.18328. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_18328.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Observation-Tree Algorithms and Convergence Theorems

This module formalizes Algorithms 2–5 (Section 3.1, `main.tex:174-259`) and Appendix A.4
(`main.tex:429-484`: Lemmas 1–3, Equations (2)–(3), and Theorem 1) of
Robert Baumgartner and Sicco Verwer, *PDFA Distillation via String Probability Queries*
(`arXiv:2406.18328`).

## Formalization note on Algorithm 2 and Algorithm 3

In the literal pseudocode of Algorithm 2 (`main.tex:185`) and Algorithm 3 (`main.tex:201-208`),
`InitializeNode(q)` initializes `m(q, a) ← P(x_q^A a)` and later
`UpdatePath(q', x_q^A a, P(x_q^A a))` adds `P(x_q^A a)` to `m(q, a)` a second time, causing double
counting (`m(q, a) = repairedWeight + P(x_q^A a)`). We formalize:

* the repaired initialization `initNode` (`m(q, a) ← 0` before `updatePath`), whose resulting weight
  accumulator is `repairedWeight P T x a = ∑ y ∈ T.nodes with x ++ [a] <+: y, P y`;
* the equivalent lookahead repair `initNodeLookahead` (`m(q, a) ← P(x_q^A a)` with
  `updatePathStrictAncestors` updating strict non-parent ancestors), which agrees with
  `repairedWeight` on every edge present in `T`;
* the literal pseudocode `initNodeLiteral`, whose closed-form weight is `literalWeight P T x a =
  repairedWeight P T x a + P (x ++ [a])` (used in `Examples.lean` to prove counterexamples to
  Lemmas 1–3 and Theorem 1 under literal Algorithms 2–3).

## Main definitions

* `NodeAttrs`: the four attributes `(π(q, ·), π(q), P_A(q), m(q, ·))` of an observation-tree node
  (`main.tex:133-138`).
* `updatePath`, `updatePathStrictAncestors`: Algorithm 3 (`main.tex:195-211`) and its
  strict-ancestor variant.
* `initNode`, `initNodeLiteral`, `initNodeLookahead`: Algorithm 2 (`main.tex:174-193`) in repaired,
  literal, and lookahead forms.
* `repairedWeight`, `lookaheadWeight`, `literalWeight`: closed-form node weights `m(q, a)`.
* `normalizeNode`: Algorithm 5 (`main.tex:241-257`).
* `dfsPathProbWith`, `dfsStopEstWith`, `dfsTransEstWith`, `dfsStringProbWith`, `dfsStackRun`:
  Algorithm 4 (`main.tex:213-239`) in functional and explicit stack-machine form, together with the
  repaired specializations `dfsPathProb`, `dfsStopEst`, `dfsTransEst`, `dfsStringProb`.

## Main results

* `initNodes_repaired_weight`, `initNodes_literal_weight`, `initNodes_lookahead_weight`: exact
  closed-form weights after initializing any finite prefix tree in any top-down order.
* `dfsStackStep_preserves_invariant`: stack invariant linking Algorithm 4's explicit stack machine
  to `dfsPathProbWith`, `dfsStopEstWith`, and `dfsTransEstWith`.
* `dfsPathProb_ge_self_add_sum_weight`: inductive mass invariant proving `0 ≤ dfsStopEst ≤ 1`
  (no exploding probability estimates under exact `P` with repaired initialization).
* `lemma1_dfs_stringProb_eq`: Lemma 1 (`main.tex:431-434`) — after DFS update, `π(x) = P(x)` for
  every node `x ∈ T.nodes`.
* `lemma2_root_stopEst_eq`, `lemma2_root_transEst_tendsto`, `lemma2_root_weight_sum_tendsto`:
  Lemma 2 (`main.tex:442-449`) — root stopping probability is exact at all times, root transition
  estimates converge to `P(a Σ*)`, and `∑ a, m(q₀, a) + π(q₀) → 1`.
* `lemma3_weight_tendsto`: Lemma 3 (`main.tex:453-456`) — `m(q, a) → P(x_q^A a Σ*)`.
* `theorem1_pathProb_tendsto`, `theorem1_stopEst_tendsto`, `theorem1_transEst_tendsto`,
  `theorem1_pdfa`, `theorem1_lookahead_pdfa`: Theorem 1 (`main.tex:464-484`) and Equations (2)–(3).
-/

public section

namespace Papers.arxiv_2406_18328

open Filter Finset
open scoped Topology

private theorem tendsto_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact tendsto_const_nhds
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### Node Attributes and Algorithms 2 & 3 (`main.tex:133-138, 174-211`) -/

/-- The four attributes stored at each observation-tree node (`main.tex:133-138`). -/
@[ext]
structure NodeAttrs (α : Type*) where
  /-- Modeled transition probabilities `π(q, a)`. -/
  transEst : α → ℝ
  /-- Modeled stopping probability `π(q)`. -/
  stopEst : ℝ
  /-- Saved string probability `P_A(q) = P(x_q^A)`. -/
  accessProb : ℝ
  /-- Weight accumulator `m(q, a)` estimating `P(x_q^A a Σ*)`. -/
  weight : α → ℝ

namespace NodeAttrs

/-- All-zero initial node attributes. -/
def zero (α : Type*) : NodeAttrs α where
  transEst := fun _ ↦ 0
  stopEst := 0
  accessProb := 0
  weight := fun _ ↦ 0

@[simp]
theorem zero_transEst (α : Type*) (a : α) : (zero α).transEst a = 0 := by rfl

@[simp]
theorem zero_stopEst (α : Type*) : (zero α).stopEst = 0 := by rfl

@[simp]
theorem zero_accessProb (α : Type*) : (zero α).accessProb = 0 := by rfl

@[simp]
theorem zero_weight (α : Type*) (a : α) : (zero α).weight a = 0 := by rfl

end NodeAttrs

/-- Top-down ordering of a finite prefix tree `T`: a duplicate-free listing of `T.nodes` in which
no string appears before any of its prefixes. -/
def IsTopDownOrder {α : Type*} (T : PrefixTree α) (xs : List (List α)) : Prop :=
  xs.Nodup ∧ (∀ x, x ∈ xs ↔ x ∈ T.nodes) ∧ xs.Pairwise (fun u v ↦ ¬ (v <+: u))

/-- Every finite prefix tree admits a top-down ordering (sorting nodes by length). -/
theorem exists_topDownOrder {α : Type*} (T : PrefixTree α) :
    ∃ xs : List (List α), IsTopDownOrder T xs := by
  classical
  let xs : List (List α) := T.nodes.toList.mergeSort (fun u v ↦ decide (u.length ≤ v.length))
  have hperm : xs.Perm T.nodes.toList := List.mergeSort_perm _ _
  have hnodup : xs.Nodup := (List.Perm.nodup_iff hperm).2 T.nodes.nodup_toList
  have hsorted : xs.Pairwise (fun u v ↦ decide (u.length ≤ v.length) = true) :=
    List.pairwise_mergeSort
      (le := fun u v : List α ↦ decide (u.length ≤ v.length))
      (fun a b c hab hbc ↦ by simp only [decide_eq_true_eq] at hab hbc ⊢; omega)
      (fun a b ↦ by
        rw [Bool.or_eq_true]
        rcases le_total a.length b.length with h | h
        · exact Or.inl (decide_eq_true h)
        · exact Or.inr (decide_eq_true h)) _
  refine ⟨xs, hnodup, fun x ↦ by rw [List.Perm.mem_iff hperm, Finset.mem_toList], ?_⟩
  have hpair : xs.Pairwise (fun u v ↦ u.length ≤ v.length ∧ u ≠ v) :=
    (hsorted.and hnodup).imp fun ⟨hle, hne⟩ ↦ ⟨of_decide_eq_true hle, hne⟩
  refine hpair.imp fun {u v} ⟨hle, hne⟩ hpre ↦ ?_
  have hlen_eq : v.length = u.length := le_antisymm hpre.length_le hle
  rcases hpre with ⟨w, hw⟩
  have hw_nil : w = [] := by
    have := congrArg List.length hw
    simp only [List.length_append] at this
    exact List.eq_nil_of_length_eq_zero (by omega)
  subst hw_nil
  exact hne (by simpa using hw.symm)

private theorem prefix_dropLast_iff {α : Type*} {x y : List α} {b : α} :
    y ++ [b] <+: x.dropLast ↔ y ++ [b] <+: x ∧ x ≠ y ++ [b] := by
  constructor
  · rintro ⟨w, hw⟩
    have hxne : x ≠ [] := by
      intro h0
      subst h0
      simp only [List.dropLast_nil] at hw
      exact List.append_ne_nil_of_right_ne_nil y (List.cons_ne_nil b [])
        (by
          have := List.append_eq_nil_iff.1 hw
          exact this.1)
    have hdrop : x.dropLast ++ [x.getLast hxne] = x := List.dropLast_append_getLast hxne
    refine ⟨⟨w ++ [x.getLast hxne], by rw [← List.append_assoc, hw, hdrop]⟩, ?_⟩
    intro heq
    have hlen := congrArg List.length hw
    simp only [List.length_append, List.length_dropLast, heq, List.length_singleton] at hlen
    omega
  · rintro ⟨⟨w, hw⟩, hne⟩
    have hwne : w ≠ [] := by
      intro h0
      subst h0
      exact hne (by simpa using hw.symm)
    refine ⟨w.dropLast, ?_⟩
    rw [← hw, List.dropLast_append_of_ne_nil hwne]

section Algorithms23

variable {α : Type*} [DecidableEq α]

/-- Auxiliary loop for Algorithm 3 (`Update path`, `main.tex:200-208`): starting at prefix `pref`,
walk remaining symbols `rem` and add `p` to `weight (pref ++ ...) a` at each step. -/
def updatePathAux (p : ℝ) :
    List α → List α → (List α → NodeAttrs α) → (List α → NodeAttrs α)
  | _, [], attrs => attrs
  | pref, a :: rest, attrs =>
    let attrs' : List α → NodeAttrs α := fun y ↦
      if y = pref then
        { attrs y with weight := fun b ↦ (attrs y).weight b + if b = a then p else 0 }
      else attrs y
    updatePathAux p (pref ++ [a]) rest attrs'

/-- Algorithm 3 (`Update path`, `main.tex:195-211`): add `p = P(x)` to `m(q', a_i)` along the
access string `x = a_0 a_1 … a_{k-1}` starting from root `λ`. -/
def updatePath (attrs : List α → NodeAttrs α) (x : List α) (p : ℝ) :
    List α → NodeAttrs α :=
  updatePathAux p [] x attrs

/-- Strict-ancestor variant of Algorithm 3 (`0 ≤ i < |x| - 1`, excluding the immediate parent
of `x`), corresponding to Repair 2 when `m(q, a)` is initialized to `P(x_q^A a)`. -/
def updatePathStrictAncestors (attrs : List α → NodeAttrs α) (x : List α) (p : ℝ) :
    List α → NodeAttrs α :=
  updatePathAux p [] x.dropLast attrs

theorem updatePathAux_accessProb (p : ℝ) (pref rem : List α) (attrs : List α → NodeAttrs α)
    (y : List α) : (updatePathAux p pref rem attrs y).accessProb = (attrs y).accessProb := by
  induction rem generalizing pref attrs with
  | nil => rfl
  | cons a rest ih =>
    simp only [updatePathAux]
    rw [ih]
    split_ifs <;> rfl

theorem updatePathAux_stopEst (p : ℝ) (pref rem : List α) (attrs : List α → NodeAttrs α)
    (y : List α) : (updatePathAux p pref rem attrs y).stopEst = (attrs y).stopEst := by
  induction rem generalizing pref attrs with
  | nil => rfl
  | cons a rest ih =>
    simp only [updatePathAux]
    rw [ih]
    split_ifs <;> rfl

theorem updatePathAux_weight (p : ℝ) (pref rem : List α) (attrs : List α → NodeAttrs α)
    (y : List α) (b : α) :
    (updatePathAux p pref rem attrs y).weight b =
      (attrs y).weight b +
        if pref.length ≤ y.length ∧ y ++ [b] <+: pref ++ rem then p else 0 := by
  induction rem generalizing pref attrs with
  | nil =>
    simp only [updatePathAux, List.append_nil]
    have hnot : ¬ (pref.length ≤ y.length ∧ y ++ [b] <+: pref) := by
      rintro ⟨hlen, hpre⟩
      have hle := hpre.length_le
      simp only [List.length_append, List.length_singleton] at hle
      omega
    simp only [hnot, ↓reduceIte, add_zero]
  | cons a rest ih =>
    simp only [updatePathAux]
    rw [ih]
    by_cases hy : y = pref
    · subst hy
      have hnot_after :
          ¬ ((y ++ [a]).length ≤ y.length ∧ y ++ [b] <+: (y ++ [a]) ++ rest) := by
        rintro ⟨hlen, _⟩
        simp only [List.length_append, List.length_singleton] at hlen
        omega
      simp only [↓reduceIte, hnot_after, add_zero]
      have hiff : (y.length ≤ y.length ∧ y ++ [b] <+: y ++ a :: rest) ↔ b = a := by
        constructor
        · rintro ⟨-, ⟨w, hw⟩⟩
          have hw' : y ++ b :: w = y ++ a :: rest := by
            simpa only [List.append_assoc, List.singleton_append] using hw
          exact (List.cons.inj (List.append_cancel_left hw')).1
        · rintro rfl
          exact ⟨le_rfl, ⟨rest, by simp⟩⟩
      by_cases hba : b = a
      · subst hba
        have hc : y ++ [b] <+: y ++ b :: rest := ⟨rest, by simp⟩
        simp only [↓reduceIte, le_refl, hc, and_self]
      · have hc : ¬ (y.length ≤ y.length ∧ y ++ [b] <+: y ++ a :: rest) :=
          fun h ↦ hba (hiff.1 h)
        simp only [hba, hc, ↓reduceIte]
    · simp only [hy, ↓reduceIte]
      have hiff :
          ((pref ++ [a]).length ≤ y.length ∧ y ++ [b] <+: (pref ++ [a]) ++ rest) ↔
            (pref.length ≤ y.length ∧ y ++ [b] <+: pref ++ a :: rest) := by
        constructor
        · rintro ⟨hlen, hpre⟩
          simp only [List.length_append, List.length_singleton] at hlen
          refine ⟨by omega, ?_⟩
          simpa only [List.append_assoc, List.singleton_append] using hpre
        · rintro ⟨hlen, ⟨w, hw⟩⟩
          have hne : pref.length ≠ y.length := by
            intro heq
            have hw' : y ++ (b :: w) = pref ++ (a :: rest) := by
              simpa only [List.append_assoc, List.singleton_append] using hw
            have htake := congrArg (List.take pref.length) hw'
            rw [List.take_left' heq.symm, List.take_left] at htake
            exact hy htake
          refine ⟨by simp only [List.length_append, List.length_singleton]; omega, ⟨w, ?_⟩⟩
          simpa only [List.append_assoc, List.singleton_append] using hw
      by_cases hcond : pref.length ≤ y.length ∧ y ++ [b] <+: pref ++ a :: rest
      · have hc' := hiff.2 hcond
        simp only [hcond, hc']
      · have hc' : ¬ ((pref ++ [a]).length ≤ y.length ∧ y ++ [b] <+: (pref ++ [a]) ++ rest) :=
          fun h ↦ hcond (hiff.1 h)
        simp only [hcond, hc', ↓reduceIte]

/-- Exact closed-form weight update of Algorithm 3 (`Update path`): adds `p` to `m(y, b)` iff
`y ++ [b]` is a prefix of `x`. -/
theorem updatePath_weight (attrs : List α → NodeAttrs α) (x : List α) (p : ℝ)
    (y : List α) (b : α) :
    (updatePath attrs x p y).weight b =
      (attrs y).weight b + if y ++ [b] <+: x then p else 0 := by
  simpa [updatePath] using updatePathAux_weight p [] x attrs y b

/-- Exact closed-form weight update of `updatePathStrictAncestors`: adds `p` to `m(y, b)` iff
`y ++ [b]` is a prefix of `x.dropLast` (strictly proper prefix of `x`). -/
theorem updatePathStrictAncestors_weight (attrs : List α → NodeAttrs α) (x : List α) (p : ℝ)
    (y : List α) (b : α) :
    (updatePathStrictAncestors attrs x p y).weight b =
      (attrs y).weight b + if y ++ [b] <+: x.dropLast then p else 0 := by
  simpa [updatePathStrictAncestors] using updatePathAux_weight p [] x.dropLast attrs y b

/-- Repaired Algorithm 2 (`Initialize node`, `main.tex:174-193`): initialize `m(q, a) ← 0` before
calling `updatePath`, eliminating the double counting of `P(x_q^A a)`. -/
def initNode (P : List α → ℝ) (attrs : List α → NodeAttrs α) (x : List α) :
    List α → NodeAttrs α :=
  let attrs' : List α → NodeAttrs α := fun y ↦
    if y = x then
      { transEst := fun _ ↦ 0, stopEst := P x, accessProb := P x, weight := fun _ ↦ 0 }
    else attrs y
  updatePath attrs' x (P x)

/-- Literal pseudocode of Algorithm 2 (`Initialize node`, `main.tex:181-190`): initializes
`m(q, a) ← P(x_q^A a)` and also calls `updatePath q x_q^A (P x_q^A)` over all ancestors. -/
def initNodeLiteral (P : List α → ℝ) (attrs : List α → NodeAttrs α) (x : List α) :
    List α → NodeAttrs α :=
  let attrs' : List α → NodeAttrs α := fun y ↦
    if y = x then
      { transEst := fun a ↦ P (x ++ [a])
        stopEst := P x
        accessProb := P x
        weight := fun a ↦ P (x ++ [a]) }
    else attrs y
  updatePath attrs' x (P x)

/-- Lookahead repair (Repair 2) of Algorithm 2 + Algorithm 3: initializes `m(q, a) ← P(x_q^A a)`
and calls `updatePathStrictAncestors` so `P(x_q^A a)` is not added a second time by child `x_q^A a`.
-/
def initNodeLookahead (P : List α → ℝ) (attrs : List α → NodeAttrs α) (x : List α) :
    List α → NodeAttrs α :=
  let attrs' : List α → NodeAttrs α := fun y ↦
    if y = x then
      { transEst := fun a ↦ P (x ++ [a])
        stopEst := P x
        accessProb := P x
        weight := fun a ↦ P (x ++ [a]) }
    else attrs y
  updatePathStrictAncestors attrs' x (P x)

/-- Fold a node-initialization step across a list of access strings starting from `NodeAttrs.zero`.
-/
def initNodes (step : (List α → NodeAttrs α) → List α → List α → NodeAttrs α)
    (xs : List (List α)) : List α → NodeAttrs α :=
  xs.foldl step (fun _ ↦ NodeAttrs.zero α)

/-- Repaired weight accumulator `m(q, a) = ∑_{y ∈ T, x_q^A a <+: y} P(y)` (`main.tex:455`). -/
def repairedWeight (P : List α → ℝ) (T : PrefixTree α) (x : List α) (a : α) : ℝ :=
  ∑ y ∈ T.nodes.filter (fun y ↦ x ++ [a] <+: y), P y

theorem repairedWeight_eq_sum (P : List α → ℝ) (T : PrefixTree α) (x : List α) (a : α) :
    repairedWeight P T x a = ∑ y ∈ T.nodes.filter (fun y ↦ x ++ [a] <+: y), P y := by
  rfl

/-- Lookahead weight accumulator (Repair 2): `P(x a) + ∑_{y ∈ T, x a <+: y.dropLast} P(y)`. -/
def lookaheadWeight (P : List α → ℝ) (T : PrefixTree α) (x : List α) (a : α) : ℝ :=
  P (x ++ [a]) + ∑ y ∈ T.nodes.filter (fun y ↦ x ++ [a] <+: y.dropLast), P y

/-- Literal weight accumulator produced by literal Algorithm 2 + Algorithm 3:
`repairedWeight P T x a + P (x ++ [a])`. -/
def literalWeight (P : List α → ℝ) (T : PrefixTree α) (x : List α) (a : α) : ℝ :=
  repairedWeight P T x a + P (x ++ [a])

theorem literalWeight_eq_add (P : List α → ℝ) (T : PrefixTree α) (x : List α) (a : α) :
    literalWeight P T x a = repairedWeight P T x a + P (x ++ [a]) := by
  rfl

private theorem foldl_init_weight_gen (P : List α → ℝ) (initW : List α → α → ℝ)
    (cond : List α → List α → α → Prop) [∀ x y b, Decidable (cond x y b)]
    (step : (List α → NodeAttrs α) → List α → List α → NodeAttrs α)
    (hweight : ∀ (attrs : List α → NodeAttrs α) (x y : List α) (b : α),
      (step attrs x y).weight b =
        (if y = x then initW x b else (attrs y).weight b) +
          if cond x y b then P x else 0)
    (hcond_strict : ∀ x y b, cond x y b → y <+: x ∧ y ≠ x)
    (xs : List (List α)) (hnodup : xs.Nodup)
    (horder : xs.Pairwise (fun u v ↦ ¬ (v <+: u)))
    (attrs₀ : List α → NodeAttrs α) (y : List α) (b : α) :
    (xs.foldl step attrs₀ y).weight b =
      (if y ∈ xs then initW y b else (attrs₀ y).weight b) +
        (xs.map fun x ↦ if cond x y b then P x else 0).sum := by
  induction xs generalizing attrs₀ with
  | nil => simp
  | cons z zs ih =>
    rw [List.nodup_cons] at hnodup
    rw [List.pairwise_cons] at horder
    simp only [List.foldl_cons, List.mem_cons, List.map_cons, List.sum_cons]
    rw [ih hnodup.2 horder.2]
    rw [hweight attrs₀ z y b]
    by_cases hyz : y = z
    · subst hyz
      have hnot_mem : y ∉ zs := hnodup.1
      have hnot_cond : ¬ cond y y b := fun hc ↦ (hcond_strict y y b hc).2 rfl
      simp only [hnot_mem, ↓reduceIte, hnot_cond, add_zero, zero_add, true_or]
    · by_cases hyzs : y ∈ zs
      · have hnot_cond_z : ¬ cond z y b := fun hc ↦ horder.1 y hyzs (hcond_strict z y b hc).1
        simp only [hyz, hyzs, ↓reduceIte, hnot_cond_z, zero_add, or_true]
      · simp only [hyz, hyzs, ↓reduceIte, or_self]
        ring

/-- Initializing all nodes of a prefix tree `T` in any top-down order via repaired Algorithm 2
produces exact weights `repairedWeight P T x a`. -/
theorem initNodes_repaired_weight (P : List α → ℝ) (T : PrefixTree α)
    {xs : List (List α)} (hxs : IsTopDownOrder T xs) {x : List α} (hx : x ∈ T.nodes) (a : α) :
    (initNodes (initNode P) xs x).weight a = repairedWeight P T x a := by
  have h := foldl_init_weight_gen P (fun _ _ ↦ 0) (fun z y b ↦ y ++ [b] <+: z) (initNode P)
    (fun attrs z y b ↦ by
      simp only [initNode, updatePath_weight]
      split_ifs <;> simp)
    (fun z y b ⟨w, hw⟩ ↦ ⟨⟨b :: w, by simpa [List.append_assoc] using hw⟩, by
      intro heq
      have hlen := congrArg List.length hw
      simp only [heq, List.length_append, List.length_singleton] at hlen
      omega⟩)
    xs hxs.1 hxs.2.2 (fun _ ↦ NodeAttrs.zero α) x a
  change (xs.foldl (initNode P) (fun _ ↦ NodeAttrs.zero α) x).weight a = repairedWeight P T x a
  have hxmem : x ∈ xs := (hxs.2.1 x).2 hx
  rw [h]
  simp only [hxmem, ↓reduceIte, zero_add]
  have hsum : (xs.map fun z ↦ if x ++ [a] <+: z then P z else 0).sum =
      ∑ z ∈ T.nodes, if x ++ [a] <+: z then P z else 0 := by
    have htoFinset : xs.toFinset = T.nodes := by
      ext z
      simp [hxs.2.1 z]
    rw [← htoFinset, List.sum_toFinset _ hxs.1]
  rw [hsum, ← Finset.sum_filter]
  rfl

/-- Initializing all nodes of a prefix tree `T` in any top-down order via literal Algorithm 2 + 3
produces double-counted weights `literalWeight P T x a = repairedWeight P T x a + P (x ++ [a])`. -/
theorem initNodes_literal_weight (P : List α → ℝ) (T : PrefixTree α)
    {xs : List (List α)} (hxs : IsTopDownOrder T xs) {x : List α} (hx : x ∈ T.nodes) (a : α) :
    (initNodes (initNodeLiteral P) xs x).weight a = literalWeight P T x a := by
  have h := foldl_init_weight_gen P (fun y b ↦ P (y ++ [b])) (fun z y b ↦ y ++ [b] <+: z)
    (initNodeLiteral P)
    (fun attrs z y b ↦ by
      simp only [initNodeLiteral, updatePath_weight]
      split_ifs <;> simp)
    (fun z y b ⟨w, hw⟩ ↦ ⟨⟨b :: w, by simpa [List.append_assoc] using hw⟩, by
      intro heq
      have hlen := congrArg List.length hw
      simp only [heq, List.length_append, List.length_singleton] at hlen
      omega⟩)
    xs hxs.1 hxs.2.2 (fun _ ↦ NodeAttrs.zero α) x a
  change (xs.foldl (initNodeLiteral P) (fun _ ↦ NodeAttrs.zero α) x).weight a =
    literalWeight P T x a
  have hxmem : x ∈ xs := (hxs.2.1 x).2 hx
  rw [h]
  simp only [hxmem, ↓reduceIte]
  have hsum : (xs.map fun z ↦ if x ++ [a] <+: z then P z else 0).sum =
      ∑ z ∈ T.nodes, if x ++ [a] <+: z then P z else 0 := by
    have htoFinset : xs.toFinset = T.nodes := by
      ext z
      simp [hxs.2.1 z]
    rw [← htoFinset, List.sum_toFinset _ hxs.1]
  rw [hsum, ← Finset.sum_filter, add_comm]
  rfl

/-- Initializing all nodes of a prefix tree `T` in any top-down order via lookahead Repair 2
produces `lookaheadWeight P T x a`. -/
theorem initNodes_lookahead_weight (P : List α → ℝ) (T : PrefixTree α)
    {xs : List (List α)} (hxs : IsTopDownOrder T xs) {x : List α} (hx : x ∈ T.nodes) (a : α) :
    (initNodes (initNodeLookahead P) xs x).weight a = lookaheadWeight P T x a := by
  have h := foldl_init_weight_gen P (fun y b ↦ P (y ++ [b]))
    (fun z y b ↦ y ++ [b] <+: z.dropLast) (initNodeLookahead P)
    (fun attrs z y b ↦ by
      simp only [initNodeLookahead, updatePathStrictAncestors_weight]
      split_ifs <;> simp)
    (fun z y b hc ↦ by
      rcases (prefix_dropLast_iff.1 hc).1 with ⟨w, hw⟩
      refine ⟨⟨b :: w, by simpa [List.append_assoc] using hw⟩, ?_⟩
      intro heq
      have hlen := congrArg List.length hw
      simp only [heq, List.length_append, List.length_singleton] at hlen
      omega)
    xs hxs.1 hxs.2.2 (fun _ ↦ NodeAttrs.zero α) x a
  change (xs.foldl (initNodeLookahead P) (fun _ ↦ NodeAttrs.zero α) x).weight a =
    lookaheadWeight P T x a
  have hxmem : x ∈ xs := (hxs.2.1 x).2 hx
  rw [h]
  simp only [hxmem, ↓reduceIte]
  have hsum : (xs.map fun z ↦ if x ++ [a] <+: z.dropLast then P z else 0).sum =
      ∑ z ∈ T.nodes, if x ++ [a] <+: z.dropLast then P z else 0 := by
    have htoFinset : xs.toFinset = T.nodes := by
      ext z
      simp [hxs.2.1 z]
    rw [← htoFinset, List.sum_toFinset _ hxs.1]
  rw [hsum, ← Finset.sum_filter]
  rfl

/-- On any edge `(x, a)` whose child `x ++ [a]` is already in `T`, Repair 2 (`lookaheadWeight`)
agrees identically with Repair 1 (`repairedWeight`). -/
theorem lookaheadWeight_eq_repairedWeight {P : List α → ℝ} {T : PrefixTree α}
    {x : List α} {a : α} (hchild : x ++ [a] ∈ T.nodes) :
    lookaheadWeight P T x a = repairedWeight P T x a := by
  unfold lookaheadWeight repairedWeight
  have hset : T.nodes.filter (fun y ↦ x ++ [a] <+: y) =
      insert (x ++ [a]) (T.nodes.filter (fun y ↦ x ++ [a] <+: y.dropLast)) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_insert, prefix_dropLast_iff]
    constructor
    · rintro ⟨hy, hpre⟩
      by_cases heq : y = x ++ [a]
      · exact Or.inl heq
      · exact Or.inr ⟨hy, hpre, heq⟩
    · rintro (rfl | ⟨hy, hpre, -⟩)
      · exact ⟨hchild, List.prefix_refl _⟩
      · exact ⟨hy, hpre⟩
  have hnotmem : x ++ [a] ∉ T.nodes.filter (fun y ↦ x ++ [a] <+: y.dropLast) := by
    simp [prefix_dropLast_iff]
  rw [hset, Finset.sum_insert hnotmem]

theorem repairedWeight_nonneg {P : List α → ℝ} (hP : ∀ y, 0 ≤ P y)
    (T : PrefixTree α) (x : List α) (a : α) : 0 ≤ repairedWeight P T x a :=
  Finset.sum_nonneg fun y _ ↦ hP y

/-- Exact child-sum recursion for `repairedWeight`: whenever `x ++ [a] ∈ T.nodes`,
`m(x, a) = P(x a) + ∑ b, m(x a, b)`. -/
theorem repairedWeight_eq_add_sum [Fintype α] (P : List α → ℝ) (T : PrefixTree α)
    {x : List α} {a : α} (hchild : x ++ [a] ∈ T.nodes) :
    repairedWeight P T x a = P (x ++ [a]) + ∑ b : α, repairedWeight P T (x ++ [a]) b := by
  unfold repairedWeight
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset α) : Set α)
      (fun b : α ↦ T.nodes.filter (fun y ↦ (x ++ [a]) ++ [b] <+: y)) := by
    intro b₁ _ b₂ _ hb
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    rw [Finset.mem_filter] at hy₁ hy₂
    rcases hy₁.2 with ⟨w₁, hw₁⟩
    rcases hy₂.2 with ⟨w₂, hw₂⟩
    have hcons : b₁ :: w₁ = b₂ :: w₂ := by
      have h1 : (x ++ [a]) ++ b₁ :: w₁ = (x ++ [a]) ++ b₂ :: w₂ := by
        rw [← List.singleton_append (x := b₁), ← List.append_assoc, hw₁, ← hw₂,
          List.append_assoc, List.singleton_append]
      exact List.append_cancel_left h1
    exact hb (List.cons.inj hcons).1
  have hunion : T.nodes.filter (fun y ↦ x ++ [a] <+: y) =
      insert (x ++ [a])
        (Finset.univ.biUnion fun b : α ↦ T.nodes.filter (fun y ↦ (x ++ [a]) ++ [b] <+: y)) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hy, ⟨w, rfl⟩⟩
      cases w with
      | nil => exact Or.inl (by simp)
      | cons b w' =>
        exact Or.inr ⟨b, hy, ⟨w', by simp [List.append_assoc]⟩⟩
    · rintro (rfl | ⟨b, hy, ⟨w', hw'⟩⟩)
      · exact ⟨hchild, List.prefix_refl _⟩
      · exact ⟨hy, ⟨b :: w', by simpa [List.append_assoc] using hw'⟩⟩
  have hnotmem : x ++ [a] ∉
      Finset.univ.biUnion (fun b : α ↦ T.nodes.filter (fun y ↦ (x ++ [a]) ++ [b] <+: y)) := by
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, not_exists]
    intro b ⟨_, hpre⟩
    have hlen := hpre.length_le
    simp only [List.length_append, List.length_singleton] at hlen
    omega
  rw [hunion, Finset.sum_insert hnotmem, Finset.sum_biUnion hdisj]

/-- Root mass identity: `P(λ) + ∑ a ∈ Σ, m(λ, a) = ∑ y ∈ T.nodes, P(y)`. -/
theorem sum_repairedWeight_root_add_nil [Fintype α] (P : List α → ℝ) (T : PrefixTree α) :
    P [] + ∑ a : α, repairedWeight P T [] a = ∑ y ∈ T.nodes, P y := by
  unfold repairedWeight
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset α) : Set α)
      (fun a : α ↦ T.nodes.filter (fun y ↦ ([] ++ [a]) <+: y)) := by
    intro a₁ _ a₂ _ ha
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    rw [Finset.mem_filter] at hy₁ hy₂
    rcases hy₁.2 with ⟨w₁, hw₁⟩
    rcases hy₂.2 with ⟨w₂, hw₂⟩
    simp only [List.nil_append, List.singleton_append] at hw₁ hw₂
    exact ha (List.cons.inj (hw₁.trans hw₂.symm)).1
  have hunion : T.nodes =
      insert [] (Finset.univ.biUnion fun a : α ↦ T.nodes.filter (fun y ↦ ([] ++ [a]) <+: y)) := by
    ext y
    simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter,
      List.nil_append, true_and]
    constructor
    · intro hy
      cases y with
      | nil => exact Or.inl rfl
      | cons a w => exact Or.inr ⟨a, hy, ⟨w, rfl⟩⟩
    · rintro (rfl | ⟨a, hy, -⟩)
      · exact T.nil_mem
      · exact hy
  have hnotmem : [] ∉
      Finset.univ.biUnion (fun a : α ↦ T.nodes.filter (fun y ↦ ([] ++ [a]) <+: y)) := by
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, List.nil_append, true_and,
      not_exists]
    intro a ⟨_, ⟨w, hw⟩⟩
    exact List.cons_ne_nil a w hw
  conv_rhs => rw [hunion]
  rw [Finset.sum_insert hnotmem, Finset.sum_biUnion hdisj]

/-- **Lemma 3** (`main.tex:453-456`): assuming the teacher returns a nonnegative summable
distribution `P` and the observation trees `T d` exhaust `Σ*`, the weight attribute `m(q, a)`
converges to `P(x_q^A a Σ*) = ∑' w, P (x_q^A ++ [a] ++ w)`. -/
theorem lemma3_weight_tendsto {P : List α → ℝ} (hnonneg : ∀ y, 0 ≤ P y) (hsum : Summable P)
    {T : ℕ → PrefixTree α} (hT : PrefixTree.IsExhausting T) (x : List α) (a : α) :
    Tendsto (fun d ↦ repairedWeight P (T d) x a) atTop (𝓝 (prefixProb P (x ++ [a]))) := by
  let S : ℕ → Finset (List α) := fun d ↦
    ((T d).nodes.filter (fun y ↦ x ++ [a] <+: y)).image (List.drop (x.length + 1))
  have heq : ∀ d, repairedWeight P (T d) x a = ∑ w ∈ S d, P ((x ++ [a]) ++ w) := by
    intro d
    unfold repairedWeight
    have hinj : Set.InjOn (List.drop (x.length + 1))
        ((T d).nodes.filter (fun y ↦ x ++ [a] <+: y) : Set (List α)) := by
      intro y₁ hy₁ y₂ hy₂ hdrop
      rw [Finset.mem_coe, Finset.mem_filter] at hy₁ hy₂
      rcases hy₁.2 with ⟨w₁, rfl⟩
      rcases hy₂.2 with ⟨w₂, rfl⟩
      have hlen : (x ++ [a]).length = x.length + 1 := by simp
      have h1 : (x ++ [a] ++ w₁).drop (x.length + 1) = w₁ := by
        rw [← hlen, List.drop_left]
      have h2 : (x ++ [a] ++ w₂).drop (x.length + 1) = w₂ := by
        rw [← hlen, List.drop_left]
      rw [h1, h2] at hdrop
      rw [hdrop]
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [Finset.mem_filter] at hy
    rcases hy.2 with ⟨w, rfl⟩
    have hlen : (x ++ [a]).length = x.length + 1 := by simp
    rw [← hlen, List.drop_left]
  simp_rw [heq]
  rw [prefixProb_eq_tsum]
  refine tendsto_sum_of_exhausting (fun w ↦ hnonneg ((x ++ [a]) ++ w))
    (summable_append_left hsum (x ++ [a])) ?_
  intro w
  refine (hT.eventually_mem ((x ++ [a]) ++ w)).mono fun d hd ↦ ?_
  rw [Finset.mem_image]
  refine ⟨(x ++ [a]) ++ w, Finset.mem_filter.2 ⟨hd, ⟨w, rfl⟩⟩, ?_⟩
  have hlen : (x ++ [a]).length = x.length + 1 := by simp
  rw [← hlen, List.drop_left]

end Algorithms23

/-! ### Equations (2) and (3) (`main.tex:474, 480`) -/

/-- **Corrected Equation (2)** (`main.tex:474`): cylinder chain rule
`P(x a Σ*) = (P(x a Σ*) / P(x Σ*)) * P(x Σ*)` whenever `P(x Σ*) > 0`. -/
theorem eq2_cylinder_chain_rule {α : Type*} {P : List α → ℝ} {x : List α}
    (hx : 0 < prefixProb P x) (a : α) :
    prefixProb P (x ++ [a]) = (prefixProb P (x ++ [a]) / prefixProb P x) * prefixProb P x :=
  (div_mul_cancel₀ _ hx.ne').symm

/-- **Equation (3)** (`main.tex:480`): for any proper string distribution `P` and prefix `x` with
`P(x Σ*) > 0`, `(∑ a, P(x a Σ*)) / P(x Σ*) = 1 - P(x) / P(x Σ*)`. -/
theorem eq3_sum_prefixProb_div {α : Type*} [Fintype α] {P : List α → ℝ} (hP : IsStringDist P)
    {x : List α} (hx : 0 < prefixProb P x) :
    (∑ a : α, prefixProb P (x ++ [a])) / prefixProb P x = 1 - P x / prefixProb P x := by
  have h := prefixProb_eq_add_sum hP.summable x
  field_simp [hx.ne']
  linarith

/-! ### Algorithms 4 & 5: Normalize Node and DFS Update (`main.tex:213-257`) -/

section Algorithms45

variable {α : Type*} [Fintype α]

/-- Algorithm 5 (`Normalize node`, `main.tex:241-257`): given weights `m : α → ℝ` and stopping
estimate `stopEst`, compute `f = (1 - stopEst) / ∑ b, m b` and `π(q, a) = f * m a`. -/
noncomputable def normalizeNode (m : α → ℝ) (stopEst : ℝ) (a : α) : ℝ :=
  ((1 - stopEst) / ∑ b : α, m b) * m a

theorem sum_normalizeNode {m : α → ℝ} {stopEst : ℝ} (hs : ∑ b : α, m b ≠ 0) :
    ∑ a : α, normalizeNode m stopEst a = 1 - stopEst := by
  unfold normalizeNode
  rw [← Finset.mul_sum, div_mul_cancel₀ _ hs]

theorem normalizeNode_of_sum_eq_zero {m : α → ℝ} {stopEst : ℝ} (hs : ∑ b : α, m b = 0) (a : α) :
    normalizeNode m stopEst a = 0 := by
  simp [normalizeNode, hs]

/-- Top-down path probability accumulator for Algorithm 4 (`DFS update`, `main.tex:213-239`),
parameterized by access probabilities `P` and node weights `w`. -/
noncomputable def dfsPathProbAux (P : List α → ℝ) (w : List α → α → ℝ) :
    List α → ℝ → List α → ℝ
  | _, p, [] => p
  | pref, p, a :: rest =>
    let stopEst := P pref / p
    let transEst := normalizeNode (w pref) stopEst a
    dfsPathProbAux P w (pref ++ [a]) (p * transEst) rest

/-- Path probability `p` popped at node `x` during Algorithm 4 (`DFS update`). -/
noncomputable def dfsPathProbWith (P : List α → ℝ) (w : List α → α → ℝ) (x : List α) : ℝ :=
  dfsPathProbAux P w [] 1 x

/-- Stopping probability estimate `π(q) = P_A(q) / p` assigned at node `x` by Algorithm 4. -/
noncomputable def dfsStopEstWith (P : List α → ℝ) (w : List α → α → ℝ) (x : List α) : ℝ :=
  P x / dfsPathProbWith P w x

/-- Transition probability estimate `π(q, a)` assigned at node `x` by Algorithm 4 + Algorithm 5. -/
noncomputable def dfsTransEstWith (P : List α → ℝ) (w : List α → α → ℝ) (x : List α) (a : α) : ℝ :=
  normalizeNode (w x) (dfsStopEstWith P w x) a

/-- Modeled string probability `π(x) = p(x) * π(q_x)` on the observation tree after Algorithm 4. -/
noncomputable def dfsStringProbWith (P : List α → ℝ) (w : List α → α → ℝ) (x : List α) : ℝ :=
  dfsPathProbWith P w x * dfsStopEstWith P w x

theorem dfsPathProbAux_append (P : List α → ℝ) (w : List α → α → ℝ)
    (pref : List α) (p : ℝ) (x y : List α) :
    dfsPathProbAux P w pref p (x ++ y) =
      dfsPathProbAux P w (pref ++ x) (dfsPathProbAux P w pref p x) y := by
  induction x generalizing pref p with
  | nil => simp [dfsPathProbAux]
  | cons a x ih =>
    simp only [List.cons_append, dfsPathProbAux]
    rw [ih, List.append_assoc]
    rfl

@[simp]
theorem dfsPathProbWith_nil (P : List α → ℝ) (w : List α → α → ℝ) :
    dfsPathProbWith P w [] = 1 := by
  rfl

theorem dfsPathProbWith_append_singleton (P : List α → ℝ) (w : List α → α → ℝ)
    (x : List α) (a : α) :
    dfsPathProbWith P w (x ++ [a]) = dfsPathProbWith P w x * dfsTransEstWith P w x a := by
  unfold dfsPathProbWith
  rw [dfsPathProbAux_append]
  simp only [List.nil_append, dfsPathProbAux]
  rfl

theorem dfsStopEstWith_nil (P : List α → ℝ) (w : List α → α → ℝ) :
    dfsStopEstWith P w [] = P [] := by
  simp [dfsStopEstWith]

/-- Explicit stack-machine transition step matching Algorithm 4 (`S_Q`, `S_P`, `main.tex:223-236`),
iterating over a fixed enumeration `enumAlpha` of `Σ`. -/
noncomputable def dfsStackStep [DecidableEq α] (T : PrefixTree α) (enumAlpha : List α)
    (stack : List (List α × ℝ)) (attrs : List α → NodeAttrs α) :
    List (List α × ℝ) × (List α → NodeAttrs α) :=
  match stack with
  | [] => ([], attrs)
  | (q, p) :: rest =>
    let stopEst := (attrs q).accessProb / p
    let transEst := normalizeNode (attrs q).weight stopEst
    let attrs' : List α → NodeAttrs α := fun y ↦
      if y = q then { attrs y with stopEst := stopEst, transEst := transEst } else attrs y
    let children := enumAlpha.filterMap fun a ↦
      if q ++ [a] ∈ T.nodes then some (q ++ [a], p * transEst a) else none
    (children ++ rest, attrs')

/-- Run `fuel` iterations of the explicit Algorithm 4 stack loop. -/
noncomputable def dfsStackRun [DecidableEq α] (T : PrefixTree α) (enumAlpha : List α) :
    ℕ → List (List α × ℝ) → (List α → NodeAttrs α) →
      List (List α × ℝ) × (List α → NodeAttrs α)
  | 0, stack, attrs => (stack, attrs)
  | n + 1, stack, attrs =>
    let (stack', attrs') := dfsStackStep T enumAlpha stack attrs
    dfsStackRun T enumAlpha n stack' attrs'

/-- Stack invariant for Algorithm 4: every entry `(q, p)` on the stack carries the exact path
probability `p = dfsPathProbWith P w q`, and every already-updated node has its exact
`dfsStopEstWith` and `dfsTransEstWith` values. -/
theorem dfsStackStep_preserves_invariant [DecidableEq α] (T : PrefixTree α) (enumAlpha : List α)
    (P : List α → ℝ) (w : List α → α → ℝ)
    {stack : List (List α × ℝ)} {attrs : List α → NodeAttrs α}
    (hacc : ∀ y ∈ T.nodes, (attrs y).accessProb = P y)
    (hw : ∀ y ∈ T.nodes, (attrs y).weight = w y)
    (hstack : ∀ qp ∈ stack, qp.1 ∈ T.nodes ∧ qp.2 = dfsPathProbWith P w qp.1) :
    let res := dfsStackStep T enumAlpha stack attrs
    (∀ y ∈ T.nodes, (res.2 y).accessProb = P y) ∧
    (∀ y ∈ T.nodes, (res.2 y).weight = w y) ∧
    (∀ qp ∈ res.1, qp.1 ∈ T.nodes ∧ qp.2 = dfsPathProbWith P w qp.1) ∧
    (∀ q p rest, stack = (q, p) :: rest →
      (res.2 q).stopEst = dfsStopEstWith P w q ∧
      (res.2 q).transEst = dfsTransEstWith P w q) := by
  cases stack with
  | nil =>
    refine ⟨hacc, hw, fun qp hqp ↦ by simp [dfsStackStep] at hqp, fun _ _ _ h ↦ by cases h⟩
  | cons hd rest =>
    rcases hd with ⟨q, p⟩
    have hq_mem : q ∈ T.nodes := (hstack (q, p) (by simp)).1
    have hp_eq : p = dfsPathProbWith P w q := (hstack (q, p) (by simp)).2
    have hq_acc : (attrs q).accessProb = P q := hacc q hq_mem
    have hq_w : (attrs q).weight = w q := hw q hq_mem
    simp only [dfsStackStep]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro y hy
      split_ifs <;> exact hacc y hy
    · intro y hy
      split_ifs <;> exact hw y hy
    · intro qp hqp
      rw [List.mem_append] at hqp
      rcases hqp with hchild | hrest
      · rw [List.mem_filterMap] at hchild
        rcases hchild with ⟨a, -, ha⟩
        split_ifs at ha with hmem
        have hqp_eq := Option.some.inj ha
        subst hqp_eq
        refine ⟨hmem, ?_⟩
        simp only [hp_eq, hq_acc, hq_w, dfsPathProbWith_append_singleton]
        rfl
      · exact hstack qp (List.mem_cons_of_mem _ hrest)
    · intro q' p' rest' heq
      have hqq : q = q' := (Prod.mk.inj (List.cons.inj heq).1).1
      subst hqq
      simp only [↓reduceIte, hp_eq, hq_acc, hq_w]
      exact ⟨rfl, rfl⟩

/-! ### Repaired and Literal DFS Specializations -/

variable [DecidableEq α]

/-- Repaired DFS path probability `p(x)` on observation tree `T`. -/
noncomputable def dfsPathProb (P : List α → ℝ) (T : PrefixTree α) (x : List α) : ℝ :=
  dfsPathProbWith P (repairedWeight P T) x

/-- Repaired DFS stopping probability estimate `π(q_x)` on observation tree `T`. -/
noncomputable def dfsStopEst (P : List α → ℝ) (T : PrefixTree α) (x : List α) : ℝ :=
  dfsStopEstWith P (repairedWeight P T) x

/-- Repaired DFS transition probability estimate `π(q_x, a)` on observation tree `T`. -/
noncomputable def dfsTransEst (P : List α → ℝ) (T : PrefixTree α) (x : List α) (a : α) : ℝ :=
  dfsTransEstWith P (repairedWeight P T) x a

/-- Repaired DFS string probability `π(x) = p(x) * π(q_x)` on observation tree `T`. -/
noncomputable def dfsStringProb (P : List α → ℝ) (T : PrefixTree α) (x : List α) : ℝ :=
  dfsStringProbWith P (repairedWeight P T) x

/-- Literal (unrepaired Algorithm 2 + 3) DFS path probability. -/
noncomputable def dfsPathProbLiteral (P : List α → ℝ) (T : PrefixTree α) (x : List α) : ℝ :=
  dfsPathProbWith P (literalWeight P T) x

/-- Literal (unrepaired Algorithm 2 + 3) DFS stopping probability estimate. -/
noncomputable def dfsStopEstLiteral (P : List α → ℝ) (T : PrefixTree α) (x : List α) : ℝ :=
  dfsStopEstWith P (literalWeight P T) x

/-- Literal (unrepaired Algorithm 2 + 3) DFS transition probability estimate. -/
noncomputable def dfsTransEstLiteral (P : List α → ℝ) (T : PrefixTree α) (x : List α) (a : α) : ℝ :=
  dfsTransEstWith P (literalWeight P T) x a

/-- Literal (unrepaired Algorithm 2 + 3) DFS string probability. -/
noncomputable def dfsStringProbLiteral (P : List α → ℝ) (T : PrefixTree α) (x : List α) : ℝ :=
  dfsStringProbWith P (literalWeight P T) x

/-- Lookahead (Repair 2) DFS stopping probability estimate. -/
noncomputable def dfsStopEstLookahead (P : List α → ℝ) (T : PrefixTree α) (x : List α) : ℝ :=
  dfsStopEstWith P (lookaheadWeight P T) x

/-- Lookahead (Repair 2) DFS transition probability estimate. -/
noncomputable def dfsTransEstLookahead (P : List α → ℝ) (T : PrefixTree α) (x : List α) (a : α) :
    ℝ :=
  dfsTransEstWith P (lookaheadWeight P T) x a

@[simp]
theorem dfsPathProb_nil (P : List α → ℝ) (T : PrefixTree α) :
    dfsPathProb P T [] = 1 := by
  rfl

theorem dfsPathProb_append_singleton (P : List α → ℝ) (T : PrefixTree α) (x : List α) (a : α) :
    dfsPathProb P T (x ++ [a]) = dfsPathProb P T x * dfsTransEst P T x a :=
  dfsPathProbWith_append_singleton P (repairedWeight P T) x a

theorem dfsStringProb_eq_pathProb_mul_stopEst (P : List α → ℝ) (T : PrefixTree α) (x : List α) :
    dfsStringProb P T x = dfsPathProb P T x * dfsStopEst P T x := by
  rfl

theorem dfsStopEst_eq_div (P : List α → ℝ) (T : PrefixTree α) (x : List α) :
    dfsStopEst P T x = P x / dfsPathProb P T x := by
  rfl

theorem dfsTransEst_eq_normalize (P : List α → ℝ) (T : PrefixTree α) (x : List α) (a : α) :
    dfsTransEst P T x a =
      ((1 - dfsStopEst P T x) / ∑ b : α, repairedWeight P T x b) * repairedWeight P T x a := by
  rfl

@[simp]
theorem dfsPathProbLiteral_nil (P : List α → ℝ) (T : PrefixTree α) :
    dfsPathProbLiteral P T [] = 1 := by
  rfl

theorem dfsPathProbLiteral_append_singleton (P : List α → ℝ) (T : PrefixTree α) (x : List α)
    (a : α) :
    dfsPathProbLiteral P T (x ++ [a]) = dfsPathProbLiteral P T x * dfsTransEstLiteral P T x a :=
  dfsPathProbWith_append_singleton P (literalWeight P T) x a

theorem dfsStopEstLiteral_eq_div (P : List α → ℝ) (T : PrefixTree α) (x : List α) :
    dfsStopEstLiteral P T x = P x / dfsPathProbLiteral P T x := by
  rfl

theorem dfsTransEstLiteral_eq_normalize (P : List α → ℝ) (T : PrefixTree α) (x : List α) (a : α) :
    dfsTransEstLiteral P T x a =
      ((1 - dfsStopEstLiteral P T x) / ∑ b : α, literalWeight P T x b) *
        literalWeight P T x a := by
  rfl

theorem dfsStringProbLiteral_eq_mul (P : List α → ℝ) (T : PrefixTree α) (x : List α) :
    dfsStringProbLiteral P T x = dfsPathProbLiteral P T x * dfsStopEstLiteral P T x := by
  rfl

/-! ### Key Tree-Mass Invariants and Appendix A.4 Proofs (`main.tex:429-484`) -/

/-- Inductive mass invariant: under any nonnegative sub-probability `P` with `∑ y ∈ T, P y ≤ 1`,
every node `x ∈ T.nodes` satisfies `P x + ∑ a, m(x, a) ≤ dfsPathProb P T x`. -/
theorem dfsPathProb_ge_self_add_sum_weight {P : List α → ℝ} (hnonneg : ∀ y, 0 ≤ P y)
    {T : PrefixTree α} (hsum : ∑ y ∈ T.nodes, P y ≤ 1) {x : List α} (hx : x ∈ T.nodes) :
    P x + ∑ a : α, repairedWeight P T x a ≤ dfsPathProb P T x := by
  induction x using List.reverseRecOn with
  | nil =>
    rw [dfsPathProb_nil, sum_repairedWeight_root_add_nil]
    exact hsum
  | append_singleton x a ih =>
    have hx_mem : x ∈ T.nodes := T.prefix_closed hx
    have hpx : P x + ∑ b : α, repairedWeight P T x b ≤ dfsPathProb P T x := ih hx_mem
    rw [dfsPathProb_append_singleton]
    have hsum_nonneg : 0 ≤ ∑ b : α, repairedWeight P T x b :=
      Finset.sum_nonneg fun b _ ↦ repairedWeight_nonneg hnonneg T x b
    by_cases hs : ∑ b : α, repairedWeight P T x b = 0
    · have hma : repairedWeight P T x a = 0 := by
        have hle := Finset.single_le_sum (fun b _ ↦ repairedWeight_nonneg hnonneg T x b)
          (Finset.mem_univ a)
        linarith [repairedWeight_nonneg hnonneg T x a]
      rw [repairedWeight_eq_add_sum P T hx] at hma
      have htrans0 : dfsTransEst P T x a = 0 := normalizeNode_of_sum_eq_zero hs a
      rw [htrans0, mul_zero, hma]
    · have hs_pos : 0 < ∑ b : α, repairedWeight P T x b := lt_of_le_of_ne hsum_nonneg (Ne.symm hs)
      have hp_pos : 0 < dfsPathProb P T x := by linarith [hnonneg x]
      have hstep :
          dfsPathProb P T x * dfsTransEst P T x a =
            ((dfsPathProb P T x - P x) / ∑ b : α, repairedWeight P T x b) *
              repairedWeight P T x a := by
        unfold dfsTransEst dfsTransEstWith normalizeNode dfsStopEstWith
        change dfsPathProb P T x *
            (((1 - P x / dfsPathProb P T x) / ∑ b : α, repairedWeight P T x b) *
              repairedWeight P T x a) = _
        field_simp [hp_pos.ne', hs_pos.ne']
      rw [hstep, ← repairedWeight_eq_add_sum P T hx]
      have hratio : 1 ≤ (dfsPathProb P T x - P x) / ∑ b : α, repairedWeight P T x b := by
        rw [one_le_div hs_pos]
        linarith
      calc repairedWeight P T x a
          = 1 * repairedWeight P T x a := (one_mul _).symm
        _ ≤ ((dfsPathProb P T x - P x) / ∑ b : α, repairedWeight P T x b) *
              repairedWeight P T x a :=
            mul_le_mul_of_nonneg_right hratio (repairedWeight_nonneg hnonneg T x a)

theorem dfsPathProb_nonneg {P : List α → ℝ} (hnonneg : ∀ y, 0 ≤ P y)
    {T : PrefixTree α} (hsum : ∑ y ∈ T.nodes, P y ≤ 1) {x : List α} (hx : x ∈ T.nodes) :
    0 ≤ dfsPathProb P T x := by
  have h1 := dfsPathProb_ge_self_add_sum_weight hnonneg hsum hx
  have h2 : 0 ≤ ∑ a : α, repairedWeight P T x a :=
    Finset.sum_nonneg fun a _ ↦ repairedWeight_nonneg hnonneg T x a
  linarith [hnonneg x]

/-- Under exact sub-probability `P` and repaired initialization, stopping estimates never explode:
`0 ≤ dfsStopEst P T x ≤ 1` for every `x ∈ T.nodes`. -/
theorem dfsStopEst_nonneg {P : List α → ℝ} (hnonneg : ∀ y, 0 ≤ P y)
    {T : PrefixTree α} (hsum : ∑ y ∈ T.nodes, P y ≤ 1) {x : List α} (hx : x ∈ T.nodes) :
    0 ≤ dfsStopEst P T x :=
  div_nonneg (hnonneg x) (dfsPathProb_nonneg hnonneg hsum hx)

theorem dfsStopEst_le_one {P : List α → ℝ} (hnonneg : ∀ y, 0 ≤ P y)
    {T : PrefixTree α} (hsum : ∑ y ∈ T.nodes, P y ≤ 1) {x : List α} (hx : x ∈ T.nodes) :
    dfsStopEst P T x ≤ 1 := by
  unfold dfsStopEst dfsStopEstWith
  have hbound := dfsPathProb_ge_self_add_sum_weight hnonneg hsum hx
  have hsum_nn : 0 ≤ ∑ a : α, repairedWeight P T x a :=
    Finset.sum_nonneg fun a _ ↦ repairedWeight_nonneg hnonneg T x a
  by_cases hp : dfsPathProb P T x = 0
  · change P x / dfsPathProb P T x ≤ 1
    rw [hp, div_zero]
    exact zero_le_one
  · have hp_pos : 0 < dfsPathProb P T x :=
      lt_of_le_of_ne (dfsPathProb_nonneg hnonneg hsum hx) (Ne.symm hp)
    change P x / dfsPathProb P T x ≤ 1
    rw [div_le_one hp_pos]
    linarith

theorem dfsTransEst_nonneg {P : List α → ℝ} (hnonneg : ∀ y, 0 ≤ P y)
    {T : PrefixTree α} (hsum : ∑ y ∈ T.nodes, P y ≤ 1) {x : List α} (hx : x ∈ T.nodes) (a : α) :
    0 ≤ dfsTransEst P T x a := by
  have hstop : dfsStopEstWith P (repairedWeight P T) x ≤ 1 := dfsStopEst_le_one hnonneg hsum hx
  have hsum_nn : 0 ≤ ∑ b : α, repairedWeight P T x b :=
    Finset.sum_nonneg fun b _ ↦ repairedWeight_nonneg hnonneg T x b
  unfold dfsTransEst dfsTransEstWith normalizeNode
  exact mul_nonneg (div_nonneg (by linarith) hsum_nn) (repairedWeight_nonneg hnonneg T x a)

theorem dfsTransEst_le_one {P : List α → ℝ} (hnonneg : ∀ y, 0 ≤ P y)
    {T : PrefixTree α} (hsum : ∑ y ∈ T.nodes, P y ≤ 1) {x : List α} (hx : x ∈ T.nodes) (a : α) :
    dfsTransEst P T x a ≤ 1 := by
  have hstop_nn : 0 ≤ dfsStopEstWith P (repairedWeight P T) x := dfsStopEst_nonneg hnonneg hsum hx
  have hstop_le : dfsStopEstWith P (repairedWeight P T) x ≤ 1 := dfsStopEst_le_one hnonneg hsum hx
  have hsum_nn : 0 ≤ ∑ b : α, repairedWeight P T x b :=
    Finset.sum_nonneg fun b _ ↦ repairedWeight_nonneg hnonneg T x b
  unfold dfsTransEst dfsTransEstWith normalizeNode
  by_cases hs : ∑ b : α, repairedWeight P T x b = 0
  · simp [hs]
  · have hs_pos : 0 < ∑ b : α, repairedWeight P T x b := lt_of_le_of_ne hsum_nn (Ne.symm hs)
    have hma_le : repairedWeight P T x a ≤ ∑ b : α, repairedWeight P T x b :=
      Finset.single_le_sum (fun b _ ↦ repairedWeight_nonneg hnonneg T x b) (Finset.mem_univ a)
    calc ((1 - dfsStopEstWith P (repairedWeight P T) x) / ∑ b : α, repairedWeight P T x b) *
            repairedWeight P T x a
        ≤ ((1 - dfsStopEstWith P (repairedWeight P T) x) / ∑ b : α, repairedWeight P T x b) *
            ∑ b : α, repairedWeight P T x b :=
          mul_le_mul_of_nonneg_left hma_le (div_nonneg (by linarith) hs_pos.le)
      _ = 1 - dfsStopEstWith P (repairedWeight P T) x := div_mul_cancel₀ _ hs_pos.ne'
      _ ≤ 1 := by linarith

/-- **Lemma 1** (`main.tex:431-434`): after DFS update on the observation tree (with repaired
initialization), `π(x) = P(x)` holds for every sequence `x` defined on the observation tree. -/
theorem lemma1_dfs_stringProb_eq {P : List α → ℝ} (hnonneg : ∀ y, 0 ≤ P y)
    {T : PrefixTree α} (hsum : ∑ y ∈ T.nodes, P y ≤ 1) {x : List α} (hx : x ∈ T.nodes) :
    dfsStringProb P T x = P x := by
  unfold dfsStringProb dfsStringProbWith dfsStopEstWith
  change dfsPathProb P T x * (P x / dfsPathProb P T x) = P x
  by_cases hp : dfsPathProb P T x = 0
  · have hbound := dfsPathProb_ge_self_add_sum_weight hnonneg hsum hx
    have hsum_nn : 0 ≤ ∑ a : α, repairedWeight P T x a :=
      Finset.sum_nonneg fun a _ ↦ repairedWeight_nonneg hnonneg T x a
    have hPx0 : P x = 0 := by linarith [hnonneg x]
    rw [hp, hPx0, zero_mul]
  · exact mul_div_cancel₀ (P x) hp

/-- Lemma 1 specialized to any proper string distribution `IsStringDist P`. -/
theorem lemma1_dfs_stringProb_eq_of_isStringDist {P : List α → ℝ} (hP : IsStringDist P)
    (T : PrefixTree α) {x : List α} (hx : x ∈ T.nodes) :
    dfsStringProb P T x = P x :=
  lemma1_dfs_stringProb_eq hP.nonneg (hP.sum_le_one T.nodes) hx

/-- Lemma 1 specialized to any PDFA (proper or improper). -/
theorem lemma1_dfs_stringProb_eq_of_pdfa {Q : Type*} (A : PDFA Q α)
    (T : PrefixTree α) {x : List α} (hx : x ∈ T.nodes) :
    dfsStringProb A.stringProb T x = A.stringProb x :=
  lemma1_dfs_stringProb_eq A.stringProb_nonneg (A.sum_stringProb_finset_le_one T.nodes) hx

/-- **Lemma 2, part 2** (`main.tex:444`): after initialization of the root node, `π(q₀) = P(λ)`
remains exact at all times. -/
theorem lemma2_root_stopEst_eq (P : List α → ℝ) (T : PrefixTree α) :
    dfsStopEst P T [] = P [] :=
  dfsStopEstWith_nil P (repairedWeight P T)

/-- **Lemma 2, side consequence** (`main.tex:449`): `∑ a ∈ Σ, m(q₀, a) + π(q₀) → 1` in the limit.
-/
theorem lemma2_root_weight_sum_tendsto {P : List α → ℝ} (hP : IsStringDist P)
    {T : ℕ → PrefixTree α} (hT : PrefixTree.IsExhausting T) :
    Tendsto (fun d ↦ ∑ a : α, repairedWeight P (T d) [] a + dfsStopEst P (T d) [])
      atTop (𝓝 1) := by
  have hsum_tend :
      Tendsto (fun d ↦ ∑ a : α, repairedWeight P (T d) [] a)
        atTop (𝓝 (∑ a : α, prefixProb P [a])) :=
    tendsto_sum_finset Finset.univ fun a _ ↦ by
      simpa only [List.nil_append] using lemma3_weight_tendsto hP.nonneg hP.summable hT [] a
  have htotal : ∑ a : α, prefixProb P [a] + P [] = 1 := by
    have hdecomp := prefixProb_eq_add_sum hP.summable []
    rw [prefixProb_nil hP] at hdecomp
    simp only [List.nil_append] at hdecomp
    linarith
  simp_rw [lemma2_root_stopEst_eq]
  rw [← htotal]
  exact hsum_tend.add (tendsto_const_nhds (x := P []))

/-- **Lemma 2, part 1** (`main.tex:444`): assuming the teacher returns a proper string distribution
`P` and the observation trees exhaust `Σ*`, `π(q₀, a) → P(a Σ*)` for every `a ∈ Σ`. -/
theorem lemma2_root_transEst_tendsto {P : List α → ℝ} (hP : IsStringDist P)
    {T : ℕ → PrefixTree α} (hT : PrefixTree.IsExhausting T) (a : α) :
    Tendsto (fun d ↦ dfsTransEst P (T d) [] a) atTop (𝓝 (prefixProb P [a])) := by
  have hdecomp : ∑ b : α, prefixProb P [b] = 1 - P [] := by
    have h := prefixProb_eq_add_sum hP.summable []
    rw [prefixProb_nil hP] at h
    simp only [List.nil_append] at h
    linarith
  have hma_tend : Tendsto (fun d ↦ repairedWeight P (T d) [] a) atTop (𝓝 (prefixProb P [a])) := by
    simpa only [List.nil_append] using lemma3_weight_tendsto hP.nonneg hP.summable hT [] a
  have hs_tend : Tendsto (fun d ↦ ∑ b : α, repairedWeight P (T d) [] b)
      atTop (𝓝 (1 - P [])) := by
    rw [← hdecomp]
    exact tendsto_sum_finset Finset.univ fun b _ ↦ by
      simpa only [List.nil_append] using lemma3_weight_tendsto hP.nonneg hP.summable hT [] b
  by_cases h1 : 1 - P [] = 0
  · have hzero : ∀ b : α, prefixProb P [b] = 0 := by
      intro b
      have hle : prefixProb P [b] ≤ ∑ c : α, prefixProb P [c] :=
        Finset.single_le_sum (fun c _ ↦ prefixProb_nonneg hP.nonneg [c]) (Finset.mem_univ b)
      linarith [prefixProb_nonneg hP.nonneg [b]]
    have hconst : ∀ d, dfsTransEst P (T d) [] a = 0 := by
      intro d
      unfold dfsTransEst dfsTransEstWith normalizeNode
      rw [dfsStopEstWith_nil, h1, zero_div, zero_mul]
    simp_rw [hconst, hzero a]
    exact tendsto_const_nhds
  · have hratio :
        Tendsto (fun d ↦ (1 - P []) / ∑ b : α, repairedWeight P (T d) [] b)
          atTop (𝓝 ((1 - P []) / (1 - P []))) :=
      tendsto_const_nhds.div hs_tend h1
    rw [div_self h1] at hratio
    have hmul := hratio.mul hma_tend
    rw [one_mul] at hmul
    refine hmul.congr fun d ↦ ?_
    unfold dfsTransEst dfsTransEstWith normalizeNode
    rw [dfsStopEstWith_nil]

/-- **Theorem 1, part 1 (path probabilities)** (`main.tex:464-484`): for every string `x ∈ Σ*`,
the DFS path probability `p_d(x)` converges to `P(x Σ*)` along any exhausting tree sequence. -/
theorem theorem1_pathProb_tendsto {P : List α → ℝ} (hP : IsStringDist P)
    {T : ℕ → PrefixTree α} (hT : PrefixTree.IsExhausting T) (x : List α) :
    Tendsto (fun d ↦ dfsPathProb P (T d) x) atTop (𝓝 (prefixProb P x)) := by
  induction x using List.reverseRecOn with
  | nil =>
    simp_rw [dfsPathProb_nil, prefixProb_nil hP]
    exact tendsto_const_nhds
  | append_singleton x a ih =>
    simp_rw [dfsPathProb_append_singleton]
    by_cases hpx : prefixProb P x = 0
    · have hpxa : prefixProb P (x ++ [a]) = 0 := by
        have hle := prefixProb_append_singleton_le hP.nonneg hP.summable x a
        linarith [prefixProb_nonneg hP.nonneg (x ++ [a])]
      rw [hpxa]
      rw [hpx] at ih
      refine squeeze_zero' ?_ ?_ ih
      · refine (hT.eventually_mem x).mono fun d hd ↦ mul_nonneg
          (dfsPathProb_nonneg hP.nonneg (hP.sum_le_one _) hd)
          (dfsTransEst_nonneg hP.nonneg (hP.sum_le_one _) hd a)
      · refine (hT.eventually_mem x).mono fun d hd ↦ ?_
        have hle := mul_le_mul_of_nonneg_left
          (dfsTransEst_le_one hP.nonneg (hP.sum_le_one _) hd a)
          (dfsPathProb_nonneg hP.nonneg (hP.sum_le_one _) hd)
        simpa only [mul_one] using hle
    · have hpx_pos : 0 < prefixProb P x :=
        lt_of_le_of_ne (prefixProb_nonneg hP.nonneg x) (Ne.symm hpx)
      have hstop_tend :
          Tendsto (fun d ↦ dfsStopEst P (T d) x) atTop (𝓝 (P x / prefixProb P x)) :=
        tendsto_const_nhds.div ih hpx_pos.ne'
      have hma_tend :
          Tendsto (fun d ↦ repairedWeight P (T d) x a) atTop (𝓝 (prefixProb P (x ++ [a]))) :=
        lemma3_weight_tendsto hP.nonneg hP.summable hT x a
      have hs_lim : ∑ b : α, prefixProb P (x ++ [b]) = prefixProb P x - P x := by
        linarith [prefixProb_eq_add_sum hP.summable x]
      have hs_tend : Tendsto (fun d ↦ ∑ b : α, repairedWeight P (T d) x b)
          atTop (𝓝 (prefixProb P x - P x)) := by
        rw [← hs_lim]
        exact tendsto_sum_finset Finset.univ fun b _ ↦
          lemma3_weight_tendsto hP.nonneg hP.summable hT x b
      have htrans_tend :
          Tendsto (fun d ↦ dfsTransEst P (T d) x a)
            atTop (𝓝 (prefixProb P (x ++ [a]) / prefixProb P x)) := by
        by_cases hrem : prefixProb P x - P x = 0
        · have hzero : ∀ b : α, prefixProb P (x ++ [b]) = 0 := by
            intro b
            have hle : prefixProb P (x ++ [b]) ≤ ∑ c : α, prefixProb P (x ++ [c]) :=
              Finset.single_le_sum (fun c _ ↦ prefixProb_nonneg hP.nonneg (x ++ [c]))
                (Finset.mem_univ b)
            linarith [prefixProb_nonneg hP.nonneg (x ++ [b])]
          have hma0 : ∀ d, repairedWeight P (T d) x a = 0 := by
            intro d
            unfold repairedWeight
            refine Finset.sum_eq_zero fun y hy ↦ ?_
            rw [Finset.mem_filter] at hy
            rcases hy.2 with ⟨w, rfl⟩
            have hle := le_prefixProb_of_append hP.nonneg hP.summable (x ++ [a]) w
            linarith [hP.nonneg ((x ++ [a]) ++ w), hzero a]
          have hconst : ∀ d, dfsTransEst P (T d) x a = 0 := by
            intro d
            unfold dfsTransEst dfsTransEstWith normalizeNode
            rw [hma0 d, mul_zero]
          simp_rw [hconst, hzero a, zero_div]
          exact tendsto_const_nhds
        · have h1stop :
              Tendsto (fun d ↦ 1 - dfsStopEst P (T d) x)
                atTop (𝓝 ((prefixProb P x - P x) / prefixProb P x)) := by
            have h := tendsto_const_nhds (x := (1 : ℝ)).sub hstop_tend
            have heq : 1 - P x / prefixProb P x = (prefixProb P x - P x) / prefixProb P x := by
              field_simp [hpx_pos.ne']
            rwa [heq] at h
          have hfac :
              Tendsto (fun d ↦ (1 - dfsStopEst P (T d) x) / ∑ b : α, repairedWeight P (T d) x b)
                atTop (𝓝 (((prefixProb P x - P x) / prefixProb P x) / (prefixProb P x - P x))) :=
            h1stop.div hs_tend hrem
          have hfac_eq :
              ((prefixProb P x - P x) / prefixProb P x) / (prefixProb P x - P x) =
                (prefixProb P x)⁻¹ := by
            field_simp [hpx_pos.ne', hrem]
          rw [hfac_eq] at hfac
          have hmul := hfac.mul hma_tend
          have hlim_eq : (prefixProb P x)⁻¹ * prefixProb P (x ++ [a]) =
              prefixProb P (x ++ [a]) / prefixProb P x := by
            rw [div_eq_inv_mul]
          rw [hlim_eq] at hmul
          exact hmul
      have hprod := ih.mul htrans_tend
      rwa [mul_div_cancel₀ _ hpx_pos.ne'] at hprod

/-- **Theorem 1, stopping probability convergence** (`main.tex:466`): for every node `x` with
positive prefix probability `P(x Σ*) > 0`, `π_d(q_x) → P(x) / P(x Σ*)`. -/
theorem theorem1_stopEst_tendsto {P : List α → ℝ} (hP : IsStringDist P)
    {T : ℕ → PrefixTree α} (hT : PrefixTree.IsExhausting T) {x : List α}
    (hx : 0 < prefixProb P x) :
    Tendsto (fun d ↦ dfsStopEst P (T d) x) atTop (𝓝 (P x / prefixProb P x)) :=
  tendsto_const_nhds.div (theorem1_pathProb_tendsto hP hT x) hx.ne'

/-- **Theorem 1, transition probability convergence** (`main.tex:466`): for every node `x` with
positive prefix probability `P(x Σ*) > 0` and every `a ∈ Σ`,
`π_d(q_x, a) → P(x a Σ*) / P(x Σ*)`. -/
theorem theorem1_transEst_tendsto {P : List α → ℝ} (hP : IsStringDist P)
    {T : ℕ → PrefixTree α} (hT : PrefixTree.IsExhausting T) {x : List α}
    (hx : 0 < prefixProb P x) (a : α) :
    Tendsto (fun d ↦ dfsTransEst P (T d) x a)
      atTop (𝓝 (prefixProb P (x ++ [a]) / prefixProb P x)) := by
  have hxa := theorem1_pathProb_tendsto hP hT (x ++ [a])
  have hx' := theorem1_pathProb_tendsto hP hT x
  have hdiv := hxa.div hx' hx.ne'
  refine hdiv.congr' ?_
  have hpos : ∀ᶠ d in atTop, 0 < dfsPathProb P (T d) x :=
    hx'.eventually (Ioi_mem_nhds hx)
  refine hpos.mono fun d hd ↦ ?_
  dsimp only [Pi.div_apply]
  rw [dfsPathProb_append_singleton, mul_div_cancel_left₀ _ hd.ne']

/-- **Theorem 1 for PDFAs** (`main.tex:464-467`): given an everywhere-proper target PDFA `A` and
any exhausting observation-tree sequence `T` (in particular `fullTree = fun d ↦ extendFringe^[d]
root`), at every node `x` with positive reach probability `A.pathProb x > 0`, both the estimated
stopping probability `π_d(q_x)` and every transition probability `π_d(q_x, a)` converge to the
true PDFA parameters `A.stopProb (A.mtr A.start x)` and `A.transProb (A.mtr A.start x) a`. -/
theorem theorem1_pdfa {Q : Type*} {A : PDFA Q α} (hA : A.IsEverywhereProper)
    {T : ℕ → PrefixTree α} (hT : PrefixTree.IsExhausting T) {x : List α}
    (hx : 0 < A.pathProb x) (a : α) :
    Tendsto (fun d ↦ dfsStopEst A.stringProb (T d) x)
        atTop (𝓝 (A.stopProb (A.mtr A.start x))) ∧
      Tendsto (fun d ↦ dfsTransEst A.stringProb (T d) x a)
        atTop (𝓝 (A.transProb (A.mtr A.start x) a)) := by
  have hx_pref : 0 < prefixProb A.stringProb x := by
    rwa [hA.prefixProb_eq_pathProb x]
  rw [hA.stopProb_eq_div_prefixProb hx_pref, hA.transProb_eq_div_prefixProb hx_pref a]
  exact ⟨theorem1_stopEst_tendsto hA.isProper.isStringDist hT hx_pref,
    theorem1_transEst_tendsto hA.isProper.isStringDist hT hx_pref a⟩

/-- Lookahead Repair 2 eventually matches Repair 1 identically on every fixed node `x` and all its
ancestors, so Theorem 1 also holds for `initNodeLookahead`. -/
theorem dfsPathProbWith_lookahead_eventually_eq {P : List α → ℝ}
    {T : ℕ → PrefixTree α} (hT : PrefixTree.IsExhausting T) (x : List α) :
    ∀ᶠ d in atTop,
      dfsPathProbWith P (lookaheadWeight P (T d)) x = dfsPathProb P (T d) x := by
  induction x using List.reverseRecOn with
  | nil =>
    exact Eventually.of_forall fun _ ↦ rfl
  | append_singleton x a ih =>
    have hchildren : ∀ᶠ d in atTop, ∀ b : α, x ++ [b] ∈ (T d).nodes :=
      ((Filter.eventually_all_finset Finset.univ).2 fun b _ ↦ hT.eventually_mem (x ++ [b])).mono
        fun _ hd b ↦ hd b (Finset.mem_univ b)
    refine (ih.and hchildren).mono fun d ⟨hpx, hch⟩ ↦ ?_
    rw [dfsPathProbWith_append_singleton, dfsPathProb_append_singleton, hpx]
    congr 1
    unfold dfsTransEst dfsTransEstWith dfsStopEstWith normalizeNode
    have hw : ∀ b : α, lookaheadWeight P (T d) x b = repairedWeight P (T d) x b :=
      fun b ↦ lookaheadWeight_eq_repairedWeight (hch b)
    simp_rw [hw, hpx]
    rfl

theorem theorem1_lookahead_pdfa {Q : Type*} {A : PDFA Q α} (hA : A.IsEverywhereProper)
    {T : ℕ → PrefixTree α} (hT : PrefixTree.IsExhausting T) {x : List α}
    (hx : 0 < A.pathProb x) (a : α) :
    Tendsto (fun d ↦ dfsStopEstLookahead A.stringProb (T d) x)
        atTop (𝓝 (A.stopProb (A.mtr A.start x))) ∧
      Tendsto (fun d ↦ dfsTransEstLookahead A.stringProb (T d) x a)
        atTop (𝓝 (A.transProb (A.mtr A.start x) a)) := by
  have hmain := theorem1_pdfa hA hT hx a
  have hpx := dfsPathProbWith_lookahead_eventually_eq (P := A.stringProb) hT x
  have hchildren : ∀ᶠ d in atTop, ∀ b : α, x ++ [b] ∈ (T d).nodes :=
    ((Filter.eventually_all_finset Finset.univ).2 fun b _ ↦ hT.eventually_mem (x ++ [b])).mono
      fun _ hd b ↦ hd b (Finset.mem_univ b)
  refine ⟨hmain.1.congr' (hpx.mono fun d hd ↦ ?_),
    hmain.2.congr' ((hpx.and hchildren).mono fun d ⟨hd, hch⟩ ↦ ?_)⟩
  · dsimp only
    unfold dfsStopEst dfsStopEstLookahead dfsStopEstWith
    rw [hd]
    rfl
  · dsimp only
    unfold dfsTransEst dfsTransEstLookahead dfsTransEstWith dfsStopEstWith normalizeNode
    have hw : ∀ b : α, lookaheadWeight A.stringProb (T d) x b =
        repairedWeight A.stringProb (T d) x b := fun b ↦ lookaheadWeight_eq_repairedWeight (hch b)
    simp_rw [hw, hd]
    rfl

end Algorithms45

end Papers.arxiv_2406_18328

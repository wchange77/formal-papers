module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Akkerman, Julien Ferry, Théo Guyard,
   Thibaut Vidal, "PACE: Prune-And-Compress Ensemble Models", arXiv:2605.06278 (v1),
   https://arxiv.org/abs/2605.06278v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Sum
public import Papers.arxiv_2605_06278.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Axis-Aligned Decision Trees and Constraint-Programming Leaf Flow Model

Inductive axis-aligned real-feature decision trees, structural leaf indexing `𝒱_h`, path split
threshold sets `(Γ⁺_{hv}, Γ⁻_{hv})`, unique-leaf partition theorems, and the exact binary-flow
prediction characterization from
Section 4 of Fabian Akkerman, Julien Ferry, Théo Guyard, and Thibaut Vidal,
*PACE: Prune-And-Compress Ensemble Models* (`arXiv:2605.06278v1`).

## Main declarations

- `Papers.arxiv_2605_06278.AxisTree`: binary axis-aligned threshold tree over feature space
  `ι → ℝ` with leaf payloads in `O`.
- `Papers.arxiv_2605_06278.AxisTree.Leaf`, `Papers.arxiv_2605_06278.AxisTree.lowerSplits`,
  `Papers.arxiv_2605_06278.AxisTree.upperSplits`,
  `Papers.arxiv_2605_06278.AxisTree.ReachesLeaf`: leaf index set `𝒱_h`, strict-lower (`x_i > a`)
  and weak-upper (`x_i ≤ a`) split lists `(Γ⁺_{hv}, Γ⁻_{hv})`, and leaf-reachability predicate.
- `Papers.arxiv_2605_06278.AxisTree.existsUnique_reachesLeaf`,
  `Papers.arxiv_2605_06278.AxisTree.IsLeafFlow`,
  `Papers.arxiv_2605_06278.AxisTree.isLeafFlow_iff_eq_indicator`,
  `Papers.arxiv_2605_06278.AxisTree.sum_mul_eq_of_isLeafFlow`: unique leaf activation and exact
  equivalence of the CP binary leaf-flow system with recursive tree
  evaluation.
- `Papers.arxiv_2605_06278.TreeLearner`, `Papers.arxiv_2605_06278.TreeLearner.toLearner`:
  nonnegative-scored decision tree learner embedding into `Learner (ι → ℝ) Y`.

## Source correspondence

- `sections/innerloop.tex`:
  `AxisTree`, `AxisTree.Leaf`, `AxisTree.lowerSplits`, `AxisTree.upperSplits`,
  `AxisTree.ReachesLeaf`, `AxisTree.IsLeafFlow`, `AxisTree.isLeafFlow_iff_eq_indicator`,
  `AxisTree.sum_mul_eq_of_isLeafFlow`, `TreeLearner`, `TreeLearner.flow_predict_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_06278

/-- Binary axis-aligned threshold tree over real feature vectors `ι → ℝ`, testing `x i ≤ a` (left
child `leChild`) versus `a < x i` (right child `gtChild`) and returning a payload in `O` at each
leaf. -/
inductive AxisTree (ι O : Type*) where
  /-- Terminal leaf returning payload `val : O`. -/
  | leaf (val : O) : AxisTree ι O
  /-- Internal split on feature `feat` at threshold `threshold`: `x feat ≤ threshold` routes to
  `leChild` and `threshold < x feat` routes to `gtChild`. -/
  | branch (feat : ι) (threshold : ℝ) (leChild gtChild : AxisTree ι O) : AxisTree ι O

namespace AxisTree

section Core

variable {ι O : Type*}

/-- Recursive evaluation of an axis-aligned decision tree at sample `x : ι → ℝ`. -/
noncomputable def eval : AxisTree ι O → (ι → ℝ) → O
  | leaf val, _ => val
  | branch i a L R, x => if x i ≤ a then L.eval x else R.eval x

@[simp]
lemma eval_leaf (val : O) (x : ι → ℝ) : (leaf val : AxisTree ι O).eval x = val := by rfl

@[simp]
lemma eval_branch (i : ι) (a : ℝ) (L R : AxisTree ι O) (x : ι → ℝ) :
    (branch i a L R).eval x = if x i ≤ a then L.eval x else R.eval x := by rfl

/-- Depth (number of splits traversed) of the leaf reached by sample `x : ι → ℝ`. -/
noncomputable def evalDepth : AxisTree ι O → (ι → ℝ) → ℕ
  | leaf _, _ => 0
  | branch i a L R, x => if x i ≤ a then L.evalDepth x + 1 else R.evalDepth x + 1

@[simp]
lemma evalDepth_leaf (val : O) (x : ι → ℝ) : (leaf val : AxisTree ι O).evalDepth x = 0 := by rfl

@[simp]
lemma evalDepth_branch (i : ι) (a : ℝ) (L R : AxisTree ι O) (x : ι → ℝ) :
    (branch i a L R).evalDepth x =
      if x i ≤ a then L.evalDepth x + 1 else R.evalDepth x + 1 := by rfl

/-- Finite type `𝒱_t` indexing the structural leaves of `t : AxisTree ι O`. -/
@[expose, reducible]
def Leaf : AxisTree ι O → Type
  | leaf _ => Unit
  | branch _ _ L R => L.Leaf ⊕ R.Leaf

/-- Finite enumeration of the leaves `𝒱_t` of an `AxisTree`. -/
instance instFintypeLeaf : (t : AxisTree ι O) → Fintype t.Leaf
  | leaf _ => inferInstanceAs (Fintype Unit)
  | branch _ _ L R =>
      let _ := instFintypeLeaf L
      let _ := instFintypeLeaf R
      inferInstanceAs (Fintype (L.Leaf ⊕ R.Leaf))

/-- Decidable equality on structural leaf indices `𝒱_t`. -/
instance instDecidableEqLeaf : (t : AxisTree ι O) → DecidableEq t.Leaf
  | leaf _ => inferInstanceAs (DecidableEq Unit)
  | branch _ _ L R =>
      let _ := instDecidableEqLeaf L
      let _ := instDecidableEqLeaf R
      inferInstanceAs (DecidableEq (L.Leaf ⊕ R.Leaf))

/-- Every `AxisTree` has at least one leaf. -/
instance instNonemptyLeaf : (t : AxisTree ι O) → Nonempty t.Leaf
  | leaf _ => ⟨()⟩
  | branch _ _ L _ =>
      let ⟨u⟩ := instNonemptyLeaf L
      ⟨Sum.inl u⟩

/-- Payload stored at leaf `v ∈ 𝒱_t`. -/
def leafVal : (t : AxisTree ι O) → t.Leaf → O
  | leaf val, _ => val
  | branch _ _ L _, Sum.inl u => L.leafVal u
  | branch _ _ _ R, Sum.inr u => R.leafVal u

/-- Root-to-leaf path depth `d_t(v) ∈ ℕ` of leaf `v ∈ 𝒱_t`. -/
def leafDepth : (t : AxisTree ι O) → t.Leaf → ℕ
  | leaf _, _ => 0
  | branch _ _ L _, Sum.inl u => L.leafDepth u + 1
  | branch _ _ _ R, Sum.inr u => R.leafDepth u + 1

/-- Strict-lower split conditions `Γ⁺_{tv}` (`a < x_i`) along the root-to-leaf path to `v`. -/
def lowerSplits : (t : AxisTree ι O) → t.Leaf → List (ι × ℝ)
  | leaf _, _ => []
  | branch _ _ L _, Sum.inl u => L.lowerSplits u
  | branch i a _ R, Sum.inr u => (i, a) :: R.lowerSplits u

/-- Weak-upper split conditions `Γ⁻_{tv}` (`x_i ≤ a`) along the root-to-leaf path to `v`. -/
def upperSplits : (t : AxisTree ι O) → t.Leaf → List (ι × ℝ)
  | leaf _, _ => []
  | branch i a L _, Sum.inl u => (i, a) :: L.upperSplits u
  | branch _ _ _ R, Sum.inr u => R.upperSplits u

/-- Branching consistency predicate `\bigwedge_{(i,a) ∈ Γ⁺_{tv}} (a < x_i) ∧
\bigwedge_{(i,a) ∈ Γ⁻_{tv}} (x_i ≤ a)` characterizing when sample `x` reaches leaf `v`. -/
def ReachesLeaf (t : AxisTree ι O) (x : ι → ℝ) (v : t.Leaf) : Prop :=
  (∀ p ∈ t.lowerSplits v, p.2 < x p.1) ∧ (∀ p ∈ t.upperSplits v, x p.1 ≤ p.2)

lemma reachesLeaf_def (t : AxisTree ι O) (x : ι → ℝ) (v : t.Leaf) :
    t.ReachesLeaf x v =
      ((∀ p ∈ t.lowerSplits v, p.2 < x p.1) ∧ (∀ p ∈ t.upperSplits v, x p.1 ≤ p.2)) := by rfl

@[simp]
lemma reachesLeaf_leaf (val : O) (x : ι → ℝ) (v : (leaf val : AxisTree ι O).Leaf) :
    (leaf val).ReachesLeaf x v := by
  simp [ReachesLeaf, lowerSplits, upperSplits]

@[simp]
lemma reachesLeaf_branch_inl (i : ι) (a : ℝ) (L R : AxisTree ι O) (x : ι → ℝ) (u : L.Leaf) :
    (branch i a L R).ReachesLeaf x (Sum.inl u) ↔ x i ≤ a ∧ L.ReachesLeaf x u := by
  simp only [ReachesLeaf, lowerSplits, upperSplits, List.mem_cons, forall_eq_or_imp]
  tauto

@[simp]
lemma reachesLeaf_branch_inr (i : ι) (a : ℝ) (L R : AxisTree ι O) (x : ι → ℝ) (u : R.Leaf) :
    (branch i a L R).ReachesLeaf x (Sum.inr u) ↔ a < x i ∧ R.ReachesLeaf x u := by
  simp only [ReachesLeaf, lowerSplits, upperSplits, List.mem_cons, forall_eq_or_imp]
  tauto

/-- Active leaf `v ∈ 𝒱_t` reached by recursive routing of sample `x`. -/
noncomputable def activeLeaf : (t : AxisTree ι O) → (ι → ℝ) → t.Leaf
  | leaf _, _ => ()
  | branch i a L R, x => if x i ≤ a then Sum.inl (L.activeLeaf x) else Sum.inr (R.activeLeaf x)

lemma activeLeaf_branch_of_le (i : ι) (a : ℝ) (L R : AxisTree ι O) {x : ι → ℝ} (h : x i ≤ a) :
    (branch i a L R).activeLeaf x = Sum.inl (L.activeLeaf x) := by
  simp [activeLeaf, h]

lemma activeLeaf_branch_of_not_le (i : ι) (a : ℝ) (L R : AxisTree ι O) {x : ι → ℝ}
    (h : ¬ x i ≤ a) :
    (branch i a L R).activeLeaf x = Sum.inr (R.activeLeaf x) := by
  simp [activeLeaf, h]

/-- Sample `x` satisfies the branching conjunction `ReachesLeaf` at `t.activeLeaf x`. -/
theorem reachesLeaf_activeLeaf (t : AxisTree ι O) (x : ι → ℝ) :
    t.ReachesLeaf x (t.activeLeaf x) := by
  induction t with
  | leaf val => simp
  | branch i a L R ihL ihR =>
    by_cases hle : x i ≤ a
    · rw [activeLeaf_branch_of_le i a L R hle]
      exact (reachesLeaf_branch_inl i a L R x _).mpr ⟨hle, ihL⟩
    · rw [activeLeaf_branch_of_not_le i a L R hle]
      exact (reachesLeaf_branch_inr i a L R x _).mpr ⟨lt_of_not_ge hle, ihR⟩

/-- Uniqueness of leaf routing: if `t.ReachesLeaf x v`, then `v = t.activeLeaf x`. -/
theorem eq_activeLeaf_of_reachesLeaf {t : AxisTree ι O} {x : ι → ℝ} {v : t.Leaf}
    (hv : t.ReachesLeaf x v) : v = t.activeLeaf x := by
  induction t with
  | leaf val => cases v; rfl
  | branch i a L R ihL ihR =>
    cases v with
    | inl u =>
      obtain ⟨hle, hu⟩ := (reachesLeaf_branch_inl i a L R x u).mp hv
      rw [activeLeaf_branch_of_le i a L R hle, ihL hu]
    | inr u =>
      obtain ⟨hlt, hu⟩ := (reachesLeaf_branch_inr i a L R x u).mp hv
      have hnotle : ¬ x i ≤ a := not_le_of_gt hlt
      rw [activeLeaf_branch_of_not_le i a L R hnotle, ihR hu]

/-- Every sample `x : ι → ℝ` reaches a unique leaf `v ∈ 𝒱_t`. -/
theorem existsUnique_reachesLeaf (t : AxisTree ι O) (x : ι → ℝ) :
    ∃! v : t.Leaf, t.ReachesLeaf x v :=
  ⟨t.activeLeaf x, t.reachesLeaf_activeLeaf x, fun _ hv ↦ eq_activeLeaf_of_reachesLeaf hv⟩

/-- Payload at `t.activeLeaf x` coincides with recursive evaluation `t.eval x`. -/
@[simp]
theorem leafVal_activeLeaf (t : AxisTree ι O) (x : ι → ℝ) :
    t.leafVal (t.activeLeaf x) = t.eval x := by
  induction t with
  | leaf val => rfl
  | branch i a L R ihL ihR =>
    by_cases hle : x i ≤ a
    · simp [activeLeaf_branch_of_le i a L R hle, leafVal, hle, ihL]
    · simp [activeLeaf_branch_of_not_le i a L R hle, leafVal, hle, ihR]

/-- Path depth at `t.activeLeaf x` coincides with `t.evalDepth x`. -/
@[simp]
theorem leafDepth_activeLeaf (t : AxisTree ι O) (x : ι → ℝ) :
    t.leafDepth (t.activeLeaf x) = t.evalDepth x := by
  induction t with
  | leaf val => rfl
  | branch i a L R ihL ihR =>
    by_cases hle : x i ≤ a
    · simp [activeLeaf_branch_of_le i a L R hle, leafDepth, hle, ihL]
    · simp [activeLeaf_branch_of_not_le i a L R hle, leafDepth, hle, ihR]

/-- Binary indicator `z_{tv} ∈ {0, 1}` selecting the unique active leaf of `t` at `x`. -/
noncomputable def activeLeafIndicator (t : AxisTree ι O) (x : ι → ℝ) (v : t.Leaf) : ℝ :=
  if v = t.activeLeaf x then 1 else 0

/-- CP binary leaf-flow constraints (`\label{oracleconstr:flow_uniqueness}` and
`\label{oracleconstr:flow_vars_consistency}`): `z_v ∈ {0, 1}`, `∑_v z_v = 1`, and
`z_v = 1 → t.ReachesLeaf x v`. -/
def IsLeafFlow (t : AxisTree ι O) (x : ι → ℝ) (z : t.Leaf → ℝ) : Prop :=
  (∀ v : t.Leaf, z v = 0 ∨ z v = 1) ∧
    (∑ v : t.Leaf, z v) = 1 ∧
    ∀ v : t.Leaf, z v = 1 → t.ReachesLeaf x v

lemma isLeafFlow_def (t : AxisTree ι O) (x : ι → ℝ) (z : t.Leaf → ℝ) :
    t.IsLeafFlow x z =
      ((∀ v : t.Leaf, z v = 0 ∨ z v = 1) ∧
        (∑ v : t.Leaf, z v) = 1 ∧
        ∀ v : t.Leaf, z v = 1 → t.ReachesLeaf x v) := by rfl

@[simp]
lemma isLeafFlow_iff {t : AxisTree ι O} {x : ι → ℝ} {z : t.Leaf → ℝ} :
    t.IsLeafFlow x z ↔
      (∀ v : t.Leaf, z v = 0 ∨ z v = 1) ∧
        (∑ v : t.Leaf, z v) = 1 ∧
        ∀ v : t.Leaf, z v = 1 → t.ReachesLeaf x v := by rfl

/-- Exact characterization of the CP leaf-flow constraints: `z` satisfies `t.IsLeafFlow x z` if
and only if `z` is the one-hot indicator of `t.activeLeaf x`. -/
theorem isLeafFlow_iff_eq_indicator (t : AxisTree ι O) (x : ι → ℝ) (z : t.Leaf → ℝ) :
    t.IsLeafFlow x z ↔ z = t.activeLeafIndicator x := by
  constructor
  · rintro ⟨hbin, hsum, hreach⟩
    have hex1 : ∃ v : t.Leaf, z v = 1 := by
      by_contra hall
      push Not at hall
      have hzero : ∀ v : t.Leaf, z v = 0 := fun v ↦
        (hbin v).resolve_right (hall v)
      have : (∑ v : t.Leaf, z v) = 0 := Finset.sum_eq_zero fun v _ ↦ hzero v
      linarith
    obtain ⟨v₀, hv₀⟩ := hex1
    have hv₀_eq : v₀ = t.activeLeaf x := eq_activeLeaf_of_reachesLeaf (hreach v₀ hv₀)
    ext v
    by_cases hv : v = t.activeLeaf x
    · simp [activeLeafIndicator, hv, ← hv₀_eq, hv₀]
    · simp only [activeLeafIndicator, hv, ite_false]
      exact (hbin v).resolve_right fun hz1 ↦ hv (eq_activeLeaf_of_reachesLeaf (hreach v hz1))
  · rintro rfl
    refine ⟨fun v ↦ ?_, ?_, fun v hv ↦ ?_⟩
    · simp only [activeLeafIndicator]
      split_ifs <;> simp
    · simp [activeLeafIndicator]
    · simp only [activeLeafIndicator, ite_eq_left_iff, zero_ne_one, imp_false, Decidable.not_not]
        at hv
      rw [hv]
      exact t.reachesLeaf_activeLeaf x

/-- Any leaf-flow assignment `z` evaluates linear leaf combinations `∑_v f(v) z_v` to the value at
`t.activeLeaf x`. -/
theorem sum_mul_eq_of_isLeafFlow {t : AxisTree ι O} {x : ι → ℝ} {z : t.Leaf → ℝ}
    (hz : t.IsLeafFlow x z) (f : t.Leaf → ℝ) :
    (∑ v : t.Leaf, f v * z v) = f (t.activeLeaf x) := by
  rw [(t.isLeafFlow_iff_eq_indicator x z).mp hz]
  simp [activeLeafIndicator]

end Core

end AxisTree

/-! ### Decision-tree base learners and CP prediction equation -/

/-- A decision-tree classifier `h ∈ ℋ` over feature space `ι → ℝ` and label set `Y`, consisting of
an `AxisTree ι (Y → ℝ)` whose leaf prediction scores are nonnegative (`v_y ∈ ℝ₊`). -/
structure TreeLearner (ι Y : Type*) where
  /-- Underlying axis-aligned split tree with per-label leaf score vectors. -/
  tree : AxisTree ι (Y → ℝ)
  /-- Every leaf assigns a nonnegative prediction score `v_y ≥ 0` to each label `y : Y`. -/
  leafScore_nonneg : ∀ (v : tree.Leaf) (y : Y), 0 ≤ tree.leafVal v y

namespace TreeLearner

variable {ι Y : Type*}

/-- Canonical embedding of a `TreeLearner ι Y` into the general `Learner (ι → ℝ) Y` carrier. -/
noncomputable def toLearner (h : TreeLearner ι Y) : Learner (ι → ℝ) Y where
  score x y := h.tree.eval x y
  score_nonneg x y := by
    rw [← h.tree.leafVal_activeLeaf x]
    exact h.leafScore_nonneg (h.tree.activeLeaf x) y

@[simp]
lemma toLearner_score (h : TreeLearner ι Y) (x : ι → ℝ) (y : Y) :
    h.toLearner.score x y = h.tree.eval x y := by rfl

/-- **Exact CP tree prediction characterization** (`\label{oracle:base}`,
`sections/innerloop.tex`, lines 10–26): for any `h : TreeLearner ι Y`, sample `x : ι → ℝ`, and
label scores `r : Y → ℝ`, there exists a binary leaf assignment `z : h.tree.Leaf → ℝ` satisfying
constraints `(3a)`–`(3c)` if and only if `r y = h_y(x)` for every `y : Y`. -/
theorem flow_predict_iff (h : TreeLearner ι Y) (x : ι → ℝ) (r : Y → ℝ) :
    (∃ z : h.tree.Leaf → ℝ, h.tree.IsLeafFlow x z ∧
      ∀ y : Y, (∑ v : h.tree.Leaf, h.tree.leafVal v y * z v) = r y) ↔
      ∀ y : Y, r y = h.toLearner.score x y := by
  constructor
  · rintro ⟨z, hz, hr⟩ y
    rw [← hr y, h.tree.sum_mul_eq_of_isLeafFlow hz (fun v ↦ h.tree.leafVal v y),
      h.tree.leafVal_activeLeaf x, toLearner_score]
  · intro hr
    refine ⟨h.tree.activeLeafIndicator x,
      (h.tree.isLeafFlow_iff_eq_indicator x _).mpr rfl, fun y ↦ ?_⟩
    rw [hr y, toLearner_score, ← h.tree.leafVal_activeLeaf x]
    simp [AxisTree.activeLeafIndicator]

end TreeLearner

end Papers.arxiv_2605_06278

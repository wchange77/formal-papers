module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youssouf Emine, Alexandre Forel, Idriss
   Malek, Thibaut Vidal, "Free Lunch in the Forest: Functionally-Identical Pruning of Boosted
   Tree Ensembles", arXiv:2408.16167 (v1), https://arxiv.org/abs/2408.16167. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_16167.Defs
public import PaperLib.Computability.Complexity.ThreeSAT
public import PaperLib.Computability.Complexity.KarpReduction.Basic

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Complexity of Functionally-Identical Ensemble Pruning (Proposition 1)

Formalizes Proposition 1 (proof in `proofs/fipe-np-hard.tex`) of Emine,
Forel, Malek, and Vidal (`arXiv:2408.16167v1`): minimum-size functionally-identical pruning of
additive tree ensembles is NP-hard, via a polynomial-time Karp reduction from canonical 3-SAT
(`Computability.threeSATLanguage`) to non-single-tree additive tree ensembles.

## Main declarations

- `Papers.arxiv_2408_16167.ClauseTreeSpec`, `Papers.arxiv_2408_16167.DiscreteTreeEnsembleSpec`:
  exact discrete additive tree ensemble representation for 3-SAT clause trees and reductions.
- `Papers.arxiv_2408_16167.threeSATToTreeEnsemble`,
  `Papers.arxiv_2408_16167.threeSATToTreeEnsemble_prunable_to_one_iff`: faithful polynomial-time
  reduction from `ThreeSATInstance` to `DiscreteTreeEnsembleSpec` proving that the constructed
  ensemble admits a size-`≤ 1` functionally-identical pruner iff `Φ ∉ threeSATLanguage`.
- `Papers.arxiv_2408_16167.encodeDiscreteEnsemble`,
  `Papers.arxiv_2408_16167.nonConstantEnsembleLanguage`: canonical unary encoding and
  non-single-tree ensemble decision language.
- `Papers.arxiv_2408_16167.computableInPolyTime_threeSATToEnsemble`,
  `Papers.arxiv_2408_16167.polyTimeManyOneReducible_threeSAT_nonConstantEnsemble`,
  `Papers.arxiv_2408_16167.nonConstantEnsembleLanguage_isNPHard`: unconditional
  $\mathrm{NP}$-hardness establishing Proposition 1.

## Source correspondence

Corresponds to `sections/2-problem.tex` (Proposition 1)
and `proofs/fipe-np-hard.tex` (`arXiv:2408.16167v1`).
-/

public section

namespace Papers.arxiv_2408_16167

open BinaryDecisionTree Computability

/-! ### Section 1: Depth-3 Clause Trees and Constant Bias Tree -/

section ClauseTrees

/-- Specification of a discrete depth-3 axis-aligned tree over `p` binary-thresholded features:
either a constant class-0 bias tree (class scores `(1, 0)`, weight `biasNum / 2`) or a 3-literal
clause tree inspecting `vars 0, vars 1, vars 2 : Fin p` with `pols : Fin 3 → Bool` (class scores
`(0, 1)` when satisfied and `(0, 0)` otherwise, weight `1`). -/
inductive ClauseTreeSpec (p : ℕ) : Type
  | bias (biasNum : ℕ) : ClauseTreeSpec p
  | clause (vars : Fin 3 → Fin p) (pols : Fin 3 → Bool) : ClauseTreeSpec p
  deriving DecidableEq

/-- Realizes a `ClauseTreeSpec p` as a canonical `TreeClassifier p 2` (complete binary tree of
depth `3` when clause tree, depth `0` when constant bias tree). -/
noncomputable def ClauseTreeSpec.toTree {p : ℕ} : ClauseTreeSpec p → TreeClassifier p 2
  | .bias _ =>
    (⟨0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩, fun _ c ↦ if c = 0 then 1 else 0)
  | .clause vars pols =>
    (⟨3,
      fun v ↦
        if v = 0 then univariateWeight (vars 0)
        else if v = 1 ∨ v = 2 then univariateWeight (vars 1)
        else univariateWeight (vars 2),
      fun _ ↦ univariateIntercept (1 / 2 : ℝ),
      fun _ ↦ 0⟩,
     fun ℓ c ↦
       let b0 : Bool := decide (ℓ = 11 ∨ ℓ = 12 ∨ ℓ = 13 ∨ ℓ = 14)
       let b1 : Bool := decide (ℓ = 9 ∨ ℓ = 10 ∨ ℓ = 13 ∨ ℓ = 14)
       let b2 : Bool := decide (ℓ = 8 ∨ ℓ = 10 ∨ ℓ = 12 ∨ ℓ = 14)
       let sat : Bool := decide (b0 = pols 0 ∨ b1 = pols 1 ∨ b2 = pols 2)
       if sat then (if c = 1 then 1 else 0) else 0)

/-- Tree weight associated with a `ClauseTreeSpec p`: `(biasNum : ℝ) / 2` for `bias` and `1` for
`clause`. -/
noncomputable def ClauseTreeSpec.weight {p : ℕ} : ClauseTreeSpec p → ℝ
  | .bias b => (b : ℝ) / 2
  | .clause _ _ => 1

/-- Boolean indicator of feature `j` relative to threshold `1 / 2`: `true` iff `1 / 2 < x j`. -/
noncomputable def featBool {p : ℕ} (x : Fin p → ℝ) (j : Fin p) : Bool :=
  decide (1 / 2 < x j)

/-- Embedded real feature vector `Fin p → ℝ` associated with Boolean assignment `τ : Fin p → Bool`,
placing `true ↦ 1` and `false ↦ 0`. -/
def boolToRealVec {p : ℕ} (τ : Fin p → Bool) (j : Fin p) : ℝ :=
  if τ j then 1 else 0

@[simp]
lemma featBool_boolToRealVec {p : ℕ} (τ : Fin p → Bool) (j : Fin p) :
    featBool (boolToRealVec τ) j = τ j := by
  by_cases hb : τ j
  · simp [featBool, boolToRealVec, hb]
    norm_num
  · simp [featBool, boolToRealVec, hb]

private lemma routeStep_threshold {p : ℕ} (j : Fin p) (v : ℕ) (x : Fin p → ℝ) :
    routeStep (univariateWeight j) (univariateIntercept (1 / 2 : ℝ)) v x =
      if featBool x j then rightChild v else leftChild v := by
  rw [univIntercept_eq, routeStep_univ_neg, featBool]
  split_ifs with h1 h2 h2
  · exfalso; linarith [of_decide_eq_true h2]
  · rfl
  · rfl
  · exfalso; exact h2 (decide_eq_true (lt_of_not_ge h1))

private lemma clause_routedLeaf_cases {p : ℕ} (vars : Fin 3 → Fin p) (pols : Fin 3 → Bool)
    (x : Fin p → ℝ) :
    let T := (ClauseTreeSpec.clause vars pols).toTree.1
    T.routedLeaf x =
      if featBool x (vars 0) then
        (if featBool x (vars 1) then (if featBool x (vars 2) then 14 else 13)
         else (if featBool x (vars 2) then 12 else 11))
      else
        (if featBool x (vars 1) then (if featBool x (vars 2) then 10 else 9)
         else (if featBool x (vars 2) then 8 else 7)) := by
  intro T
  have hD : T.depth = 3 := rfl
  rw [ObliqueDecisionTree.routedLeaf_apply, hD]
  have hw0 : T.weight 0 = univariateWeight (vars 0) := rfl
  have hw1 : T.weight 1 = univariateWeight (vars 1) := rfl
  have hw2 : T.weight 2 = univariateWeight (vars 1) := rfl
  have hw3 : T.weight 3 = univariateWeight (vars 2) := rfl
  have hw4 : T.weight 4 = univariateWeight (vars 2) := rfl
  have hw5 : T.weight 5 = univariateWeight (vars 2) := rfl
  have hw6 : T.weight 6 = univariateWeight (vars 2) := rfl
  have hb : ∀ v, T.intercept v = univariateIntercept (1 / 2 : ℝ) := fun _ ↦ rfl
  simp only [ObliqueDecisionTree.routeFrom_succ, ObliqueDecisionTree.routeFrom_zero, hb]
  rw [hw0, routeStep_threshold]
  cases hb0 : featBool x (vars 0)
  · simp only [Bool.false_eq_true, ↓reduceIte, leftChild_apply, Nat.mul_zero, Nat.zero_add]
    rw [hw1, routeStep_threshold]
    cases hb1 : featBool x (vars 1)
    · simp only [Bool.false_eq_true, ↓reduceIte, leftChild_apply]
      rw [hw3, routeStep_threshold]
      cases hb2 : featBool x (vars 2) <;> simp [leftChild_apply, rightChild_apply]
    · simp only [↓reduceIte, rightChild_apply]
      rw [hw4, routeStep_threshold]
      cases hb2 : featBool x (vars 2) <;> simp [leftChild_apply, rightChild_apply]
  · simp only [↓reduceIte, rightChild_apply, Nat.mul_zero, Nat.zero_add]
    rw [hw2, routeStep_threshold]
    cases hb1 : featBool x (vars 1)
    · simp only [Bool.false_eq_true, ↓reduceIte, leftChild_apply]
      rw [hw5, routeStep_threshold]
      cases hb2 : featBool x (vars 2) <;> simp [leftChild_apply, rightChild_apply]
    · simp only [↓reduceIte, rightChild_apply]
      rw [hw6, routeStep_threshold]
      cases hb2 : featBool x (vars 2) <;> simp [leftChild_apply, rightChild_apply]

private lemma clause_leaf_table (x0 x1 x2 p0 p1 p2 : Bool) :
    (let ℓ : ℕ :=
        if x0 then (if x1 then (if x2 then 14 else 13) else (if x2 then 12 else 11))
        else (if x1 then (if x2 then 10 else 9) else (if x2 then 8 else 7))
     let b0 : Bool := decide (ℓ = 11 ∨ ℓ = 12 ∨ ℓ = 13 ∨ ℓ = 14)
     let b1 : Bool := decide (ℓ = 9 ∨ ℓ = 10 ∨ ℓ = 13 ∨ ℓ = 14)
     let b2 : Bool := decide (ℓ = 8 ∨ ℓ = 10 ∨ ℓ = 12 ∨ ℓ = 14)
     decide (b0 = p0 ∨ b1 = p1 ∨ b2 = p2)) =
      decide (x0 = p0 ∨ x1 = p1 ∨ x2 = p2) := by
  revert x0 x1 x2 p0 p1 p2
  decide

/-- Exact evaluation of `treeScore` on a `ClauseTreeSpec.clause` tree: scores `(0, 1)` when the
Booleanized feature vector `featBool x` satisfies the clause, and `(0, 0)` otherwise. -/
lemma treeScore_clause {p : ℕ} (vars : Fin 3 → Fin p) (pols : Fin 3 → Bool)
    (x : Fin p → ℝ) (c : Fin 2) :
    treeScore (ClauseTreeSpec.clause vars pols).toTree x c =
      if (featBool x (vars 0) = pols 0 ∨ featBool x (vars 1) = pols 1 ∨
          featBool x (vars 2) = pols 2) then
        (if c = 1 then 1 else 0)
      else 0 := by
  have hleaf := clause_routedLeaf_cases vars pols x
  rw [treeScore_apply]
  dsimp only [ClauseTreeSpec.toTree] at hleaf ⊢
  rw [hleaf, clause_leaf_table]
  by_cases hsat : featBool x (vars 0) = pols 0 ∨ featBool x (vars 1) = pols 1 ∨
      featBool x (vars 2) = pols 2
  · simp [hsat]
  · simp [hsat]

/-- Exact evaluation of `treeScore` on a `ClauseTreeSpec.bias` tree: constant scores `(1, 0)`. -/
lemma treeScore_bias {p : ℕ} (b : ℕ) (x : Fin p → ℝ) (c : Fin 2) :
    treeScore (ClauseTreeSpec.bias (p := p) b).toTree x c = if c = 0 then 1 else 0 := by
  rw [treeScore_apply, ObliqueDecisionTree.routedLeaf_apply]
  change (ClauseTreeSpec.bias (p := p) b).toTree.2
    ((ClauseTreeSpec.bias (p := p) b).toTree.1.routeFrom 0 0 x) c = _
  rw [ObliqueDecisionTree.routeFrom_zero]
  rfl

/-- Converting a `ThreeSATClause n` into a `ClauseTreeSpec (n + 4)` (leaving four fresh padding
coordinates at indices `n, n + 1, n + 2, n + 3`). -/
def clauseToTreeSpec {n : ℕ} (c : ThreeSATClause n) : ClauseTreeSpec (n + 4) :=
  .clause
    (fun i ↦ match i with
      | 0 => ⟨c.1.1.1, by omega⟩
      | 1 => ⟨c.2.1.1.1, by omega⟩
      | 2 => ⟨c.2.2.1.1, by omega⟩)
    (fun i ↦ match i with
      | 0 => c.1.2
      | 1 => c.2.1.2
      | 2 => c.2.2.2)

/-- Positive unit padding clause tree `(u_k ∨ u_k ∨ u_k)` on fresh feature index `n + k`
for `k : Fin 4`. -/
def padClauseTreeSpec (n : ℕ) (k : Fin 4) : ClauseTreeSpec (n + 4) :=
  .clause (fun _ ↦ ⟨n + k.1, by omega⟩) (fun _ ↦ true)

end ClauseTrees

/-! ### Section 2: Discrete Additive Tree Ensemble Carrier and 3-SAT Reduction -/

section DiscreteEnsemble

/-- Discrete additive tree ensemble specification with `numFeatures` real features and a list of
`ClauseTreeSpec numFeatures` components. -/
structure DiscreteTreeEnsembleSpec where
  /-- Number of real features `p`. -/
  numFeatures : ℕ
  /-- Ordered list of decision trees in the ensemble. -/
  trees : List (ClauseTreeSpec numFeatures)
  deriving DecidableEq

/-- Extensionality for `DiscreteTreeEnsembleSpec`. -/
@[ext]
theorem DiscreteTreeEnsembleSpec.ext {E₁ E₂ : DiscreteTreeEnsembleSpec}
    (hp : E₁.numFeatures = E₂.numFeatures) (ht : HEq E₁.trees E₂.trees) : E₁ = E₂ := by
  cases E₁; cases E₂; simp only at hp ht; subst hp; cases ht; rfl

/-- Sequence of realized `TreeClassifier` trees indexed by `Fin E.trees.length`. -/
noncomputable def DiscreteTreeEnsembleSpec.classifiers (E : DiscreteTreeEnsembleSpec) :
    Fin E.trees.length → TreeClassifier E.numFeatures 2 :=
  fun m ↦ (E.trees[m.1]'m.2).toTree

/-- Original nonnegative ensemble weight vector `α : Fin E.trees.length → ℝ`. -/
noncomputable def DiscreteTreeEnsembleSpec.origWeights (E : DiscreteTreeEnsembleSpec) :
    Fin E.trees.length → ℝ :=
  fun m ↦ (E.trees[m.1]'m.2).weight

lemma DiscreteTreeEnsembleSpec.origWeights_nonneg (E : DiscreteTreeEnsembleSpec)
    (m : Fin E.trees.length) : 0 ≤ E.origWeights m := by
  dsimp [DiscreteTreeEnsembleSpec.origWeights]
  cases E.trees[m.1]'m.2 with
  | bias b => dsimp [ClauseTreeSpec.weight]; positivity
  | clause _ _ => norm_num [ClauseTreeSpec.weight]

/-- A discrete ensemble `E` is **prunable to a single tree** (`≤ 1` active learner) if there
exists a feasible functionally-identical weight vector `w` with `supportCard w ≤ 1`. -/
def DiscreteTreeEnsembleSpec.PrunableToOne (E : DiscreteTreeEnsembleSpec) : Prop :=
  ∃ w : Fin E.trees.length → ℝ,
    IsFIPEFeasible (fun m ↦ treeScore (E.classifiers m)) E.origWeights w ∧ supportCard w ≤ 1

/-- Definitional equality for `DiscreteTreeEnsembleSpec.PrunableToOne`. -/
lemma DiscreteTreeEnsembleSpec.prunableToOne_def (E : DiscreteTreeEnsembleSpec) :
    E.PrunableToOne = (∃ w : Fin E.trees.length → ℝ,
      IsFIPEFeasible (fun m ↦ treeScore (E.classifiers m)) E.origWeights w ∧
      supportCard w ≤ 1) := by
  unfold DiscreteTreeEnsembleSpec.PrunableToOne; rfl

/-- Unfolding equivalence for `DiscreteTreeEnsembleSpec.PrunableToOne`. -/
@[simp, grind =]
lemma DiscreteTreeEnsembleSpec.prunableToOne_iff (E : DiscreteTreeEnsembleSpec) :
    E.PrunableToOne ↔ ∃ w : Fin E.trees.length → ℝ,
      IsFIPEFeasible (fun m ↦ treeScore (E.classifiers m)) E.origWeights w ∧
      supportCard w ≤ 1 := by
  unfold DiscreteTreeEnsembleSpec.PrunableToOne; rfl

/-- Explicit 3-SAT to additive tree ensemble reduction (`proofs/fipe-np-hard.tex`): given `Φ` with
`n` variables and `m` clauses, builds an ensemble of `1 + 4 + m` trees over `n + 4` features:
- index `0`: constant class-0 bias tree (weight `(7 + 2m) / 2 = 4 + m - 1 / 2`),
- indices `1..4`: four unit positive padding clause trees on fresh features `n..n+3`,
- indices `5..4+m`: one clause tree per clause of `Φ`. -/
def threeSATToTreeEnsemble (Φ : ThreeSATInstance) : DiscreteTreeEnsembleSpec where
  numFeatures := Φ.numVars + 4
  trees :=
    ClauseTreeSpec.bias (7 + 2 * Φ.clauses.length) ::
      ((List.finRange 4).map (padClauseTreeSpec Φ.numVars) ++
        Φ.clauses.map clauseToTreeSpec)

@[simp]
lemma threeSATToTreeEnsemble_numFeatures (Φ : ThreeSATInstance) :
    (threeSATToTreeEnsemble Φ).numFeatures = Φ.numVars + 4 := by
  unfold threeSATToTreeEnsemble; rfl

lemma threeSATToTreeEnsemble_trees_length (Φ : ThreeSATInstance) :
    (threeSATToTreeEnsemble Φ).trees.length = 5 + Φ.clauses.length := by
  unfold threeSATToTreeEnsemble
  simp [List.length_append]
  omega

private lemma list_sum_fin_get {α : Type*} [AddCommMonoid α] (L : List α) :
    ∑ m : Fin L.length, L[m.1]'m.2 = L.sum := by
  induction L with
  | nil => simp
  | cons a as ih =>
    have hlen : (a :: as).length = as.length + 1 := rfl
    have hfin : (∑ m : Fin (a :: as).length, (a :: as)[m.1]'m.2) =
        a + ∑ m : Fin as.length, as[m.1]'m.2 := by
      calc
        ∑ m : Fin (a :: as).length, (a :: as)[m.1]'m.2
          = ∑ m : Fin (as.length + 1), (a :: as)[m.1]'m.2 :=
              Fintype.sum_equiv (finCongr hlen) _ _ fun _ ↦ rfl
        _ = a + ∑ m : Fin as.length, as[m.1]'m.2 := Fin.sum_univ_succ _
    rw [hfin, List.sum_cons, ih]

private lemma sum_indicator_one (L : List Bool) :
    (L.map fun b ↦ if b then (1 : ℝ) else 0).sum = ((L.filter fun b ↦ b).length : ℝ) := by
  induction L with
  | nil => simp
  | cons b bs ih =>
    rw [List.map_cons, List.sum_cons, List.filter_cons]
    cases b
    · simp [ih]
    · simp only [↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one]
      rw [ih]; ring

private lemma all_true_of_filter_length_eq {L : List Bool}
    (hlen : (L.filter fun b ↦ b).length = L.length) :
    ∀ b ∈ L, b = true := by
  induction L with
  | nil => intro _ h; cases h
  | cons a as ih =>
    intro b hb
    have hle : (as.filter fun b' ↦ b').length ≤ as.length := List.length_filter_le _ _
    cases ha : a
    · simp only [ha, List.filter_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons] at hlen
      omega
    · simp only [ha, List.filter_cons, ↓reduceIte, List.length_cons] at hlen
      rcases List.mem_cons.mp hb with rfl | hmem
      · exact ha
      · exact ih (by omega) b hmem

private lemma orig_scores_threeSATToTreeEnsemble (Φ : ThreeSATInstance)
    (x : Fin (Φ.numVars + 4) → ℝ) :
    let τ : Fin Φ.numVars → Bool := fun v ↦ featBool x ⟨v.1, by omega⟩
    let padOk : Bool := decide (∀ k : Fin 4, featBool x ⟨Φ.numVars + k.1, by omega⟩ = true)
    let satAll : Prop := padOk = true ∧ ∀ c ∈ Φ.clauses, c.Satisfies τ
    let xE : Fin (threeSATToTreeEnsemble Φ).numFeatures → ℝ := x
    (satAll →
      ensembleClassScore (fun m ↦ treeScore ((threeSATToTreeEnsemble Φ).classifiers m))
        (threeSATToTreeEnsemble Φ).origWeights xE 0 =
        ((7 + 2 * Φ.clauses.length : ℕ) : ℝ) / 2 ∧
      ensembleClassScore (fun m ↦ treeScore ((threeSATToTreeEnsemble Φ).classifiers m))
        (threeSATToTreeEnsemble Φ).origWeights xE 1 =
        (4 + Φ.clauses.length : ℝ)) ∧
    (¬ satAll →
      ensembleClassScore (fun m ↦ treeScore ((threeSATToTreeEnsemble Φ).classifiers m))
        (threeSATToTreeEnsemble Φ).origWeights xE 1 <
      ensembleClassScore (fun m ↦ treeScore ((threeSATToTreeEnsemble Φ).classifiers m))
        (threeSATToTreeEnsemble Φ).origWeights xE 0) := by
  classical
  intro τ padOk satAll xE
  have hscore_sum : ∀ c : Fin 2,
      ensembleClassScore (fun m ↦ treeScore ((threeSATToTreeEnsemble Φ).classifiers m))
        (threeSATToTreeEnsemble Φ).origWeights xE c =
        ((threeSATToTreeEnsemble Φ).trees.map
          fun spec ↦ spec.weight * treeScore spec.toTree xE c).sum := by
    intro c
    rw [ensembleClassScore_apply]
    let vals := (threeSATToTreeEnsemble Φ).trees.map
      fun spec ↦ spec.weight * treeScore spec.toTree xE c
    have hlen : (threeSATToTreeEnsemble Φ).trees.length = vals.length := by simp [vals]
    have hget : ∀ m : Fin (threeSATToTreeEnsemble Φ).trees.length,
        (threeSATToTreeEnsemble Φ).origWeights m *
          treeScore ((threeSATToTreeEnsemble Φ).classifiers m) xE c =
          vals[m.1]'(hlen ▸ m.2) := by
      intro m
      simp [vals, DiscreteTreeEnsembleSpec.origWeights, DiscreteTreeEnsembleSpec.classifiers]
    calc
      ∑ m : Fin (threeSATToTreeEnsemble Φ).trees.length,
          (threeSATToTreeEnsemble Φ).origWeights m *
            treeScore ((threeSATToTreeEnsemble Φ).classifiers m) xE c
          = ∑ m : Fin vals.length, vals[m.1]'m.2 := by
              refine Finset.sum_equiv (finCongr hlen) (fun _ ↦ by simp) (fun m _ ↦ ?_)
              simpa [finCongr] using hget m
      _ = vals.sum := list_sum_fin_get vals
  let term : ClauseTreeSpec (Φ.numVars + 4) → Fin 2 → ℝ := fun spec c ↦
    spec.weight * treeScore spec.toTree x c
  let bW : ℕ := 7 + 2 * Φ.clauses.length
  have hterm_eq : ∀ c : Fin 2,
      ((threeSATToTreeEnsemble Φ).trees.map
        fun spec ↦ spec.weight * treeScore spec.toTree xE c).sum =
        term (.bias bW) c +
        ((List.finRange 4).map fun k ↦ term (padClauseTreeSpec Φ.numVars k) c).sum +
        (Φ.clauses.map fun cl ↦ term (clauseToTreeSpec cl) c).sum := by
    intro c
    change ((ClauseTreeSpec.bias bW ::
          ((List.finRange 4).map (padClauseTreeSpec Φ.numVars) ++
            Φ.clauses.map clauseToTreeSpec)).map
        fun spec ↦ spec.weight * treeScore spec.toTree x c).sum = _
    rw [List.map_cons, List.sum_cons, List.map_append, List.sum_append, List.map_map,
      List.map_map]
    simp only [Function.comp_def, term]
    ring
  have hterm_bias : ∀ c, term (.bias bW) c = if c = 0 then (bW : ℝ) / 2 else 0 := by
    intro c
    dsimp [term, ClauseTreeSpec.weight]
    rw [treeScore_bias]
    split_ifs <;> ring
  have hterm_pad : ∀ k : Fin 4, ∀ c,
      term (padClauseTreeSpec Φ.numVars k) c =
        if featBool x ⟨Φ.numVars + k.1, by omega⟩ = true then
          (if c = 1 then 1 else 0)
        else 0 := by
    intro k c
    dsimp [term, padClauseTreeSpec, ClauseTreeSpec.weight]
    rw [one_mul, treeScore_clause]
    simp
  have hterm_clause : ∀ cl : ThreeSATClause Φ.numVars, ∀ c,
      term (clauseToTreeSpec cl) c =
        if cl.Satisfies τ then
          (if c = 1 then 1 else 0)
        else 0 := by
    intro cl c
    dsimp [term, clauseToTreeSpec, ClauseTreeSpec.weight]
    rw [one_mul, treeScore_clause]
    have heq_sat : (featBool x ⟨cl.1.1.1, by omega⟩ = cl.1.2 ∨
        featBool x ⟨cl.2.1.1.1, by omega⟩ = cl.2.1.2 ∨
        featBool x ⟨cl.2.2.1.1, by omega⟩ = cl.2.2.2) ↔ cl.Satisfies τ := by
      rw [ThreeSATClause.satisfies_iff]
    simp only [heq_sat]
  have hs0_all : ensembleClassScore (fun m ↦ treeScore ((threeSATToTreeEnsemble Φ).classifiers m))
      (threeSATToTreeEnsemble Φ).origWeights xE 0 = (bW : ℝ) / 2 := by
    rw [hscore_sum 0, hterm_eq 0, hterm_bias 0]
    have hp0 : ((List.finRange 4).map fun k ↦ term (padClauseTreeSpec Φ.numVars k) 0).sum = 0 := by
      apply List.sum_eq_zero
      intro r hr
      rcases List.mem_map.mp hr with ⟨k, _, rfl⟩
      simp [hterm_pad k 0]
    have hc0 : (Φ.clauses.map fun cl ↦ term (clauseToTreeSpec cl) 0).sum = 0 := by
      apply List.sum_eq_zero
      intro r hr
      rcases List.mem_map.mp hr with ⟨cl, _, rfl⟩
      simp [hterm_clause cl 0]
    rw [hp0, hc0]
    simp
  constructor
  · intro hsat
    have hpad_all : ∀ k : Fin 4, featBool x ⟨Φ.numVars + k.1, by omega⟩ = true :=
      of_decide_eq_true hsat.1
    have hcl_all : ∀ cl ∈ Φ.clauses, cl.Satisfies τ := hsat.2
    refine ⟨hs0_all, ?_⟩
    rw [hscore_sum 1, hterm_eq 1, hterm_bias 1]
    have hp1 : ((List.finRange 4).map fun k ↦ term (padClauseTreeSpec Φ.numVars k) 1).sum = 4 := by
      have hmap1 : ((List.finRange 4).map fun k ↦ term (padClauseTreeSpec Φ.numVars k) 1) =
          List.replicate 4 (1 : ℝ) := by
        refine List.ext_getElem (by simp) fun i hi1 _ ↦ ?_
        simp only [List.length_map, List.length_finRange] at hi1
        have hk := hpad_all ⟨i, hi1⟩
        simp only [List.getElem_map, List.getElem_finRange, List.getElem_replicate]
        rw [hterm_pad _ 1]
        simp [hk]
      rw [hmap1, List.sum_replicate, nsmul_eq_mul, mul_one]
      norm_num
    have hc1 : (Φ.clauses.map fun cl ↦ term (clauseToTreeSpec cl) 1).sum =
        (Φ.clauses.length : ℝ) := by
      have hmap2 : (Φ.clauses.map fun cl ↦ term (clauseToTreeSpec cl) 1) =
          List.replicate Φ.clauses.length (1 : ℝ) := by
        refine List.ext_getElem (by simp) fun i hi1 _ ↦ ?_
        simp only [List.length_map] at hi1
        have hcl := hcl_all (Φ.clauses[i]'hi1) (List.getElem_mem hi1)
        simp only [List.getElem_map, List.getElem_replicate]
        rw [hterm_clause (Φ.clauses[i]'hi1) 1, ite_eq_left hcl]
        rfl
      rw [hmap2, List.sum_replicate, nsmul_eq_mul, mul_one]
    rw [hp1, hc1]
    simp only [one_ne_zero, ↓reduceIte, zero_add]
  · intro hnsat
    let padBools : List Bool := (List.finRange 4).map fun k ↦ featBool x ⟨Φ.numVars + k.1, by omega⟩
    let clBools : List Bool := Φ.clauses.map fun cl ↦ decide (cl.Satisfies τ)
    let nPadSat : ℕ := (padBools.filter fun b ↦ b).length
    let nClauseSat : ℕ := (clBools.filter fun b ↦ b).length
    have hnPad_le : nPadSat ≤ 4 := by
      have h := List.length_filter_le (fun b ↦ b) padBools
      dsimp [nPadSat]
      simpa [padBools] using h
    have hnClause_le : nClauseSat ≤ Φ.clauses.length := by
      have h := List.length_filter_le (fun b ↦ b) clBools
      dsimp [nClauseSat]
      simpa [clBools] using h
    have hfail_strict : nPadSat + nClauseSat < 4 + Φ.clauses.length := by
      by_contra hge
      have heq1 : nPadSat = 4 := by omega
      have heq2 : nClauseSat = Φ.clauses.length := by omega
      have hp_all : ∀ k : Fin 4, featBool x ⟨Φ.numVars + k.1, by omega⟩ = true := fun k ↦
        all_true_of_filter_length_eq (by simpa [nPadSat, padBools] using heq1)
          _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)
      have hc_all : ∀ cl ∈ Φ.clauses, cl.Satisfies τ := fun cl hcl ↦
        of_decide_eq_true (all_true_of_filter_length_eq (by simpa [nClauseSat, clBools] using heq2)
          _ (List.mem_map.mpr ⟨cl, hcl, rfl⟩))
      exact hnsat ⟨decide_eq_true hp_all, hc_all⟩
    have hs1 : ensembleClassScore (fun m ↦ treeScore ((threeSATToTreeEnsemble Φ).classifiers m))
        (threeSATToTreeEnsemble Φ).origWeights xE 1 =
        (nPadSat : ℝ) + (nClauseSat : ℝ) := by
      rw [hscore_sum 1, hterm_eq 1, hterm_bias 1]
      have hm1 : ((List.finRange 4).map fun k ↦ term (padClauseTreeSpec Φ.numVars k) 1) =
          padBools.map fun b ↦ if b then (1 : ℝ) else 0 := by
        simp only [padBools, List.map_map, Function.comp_def]
        refine List.map_congr_left fun k _ ↦ by simp [hterm_pad k 1]
      have hm2 : (Φ.clauses.map fun cl ↦ term (clauseToTreeSpec cl) 1) =
          clBools.map fun b ↦ if b then (1 : ℝ) else 0 := by
        simp only [clBools, List.map_map, Function.comp_def]
        refine List.map_congr_left fun cl _ ↦ by
          simp only [hterm_clause cl 1]
          split_ifs with h1 h2 h2 <;> simp_all
      rw [hm1, hm2, sum_indicator_one padBools, sum_indicator_one clBools]
      simp [nPadSat, nClauseSat]
    rw [hs0_all, hs1]
    have hdiff_nat : nPadSat + nClauseSat + 1 ≤ 4 + Φ.clauses.length := hfail_strict
    have hdiff_real : (nPadSat : ℝ) + (nClauseSat : ℝ) + 1 ≤ 4 + (Φ.clauses.length : ℝ) := by
      exact_mod_cast hdiff_nat
    have hbW_real : ((bW : ℕ) : ℝ) = 7 + 2 * (Φ.clauses.length : ℝ) := by
      dsimp [bW]; push_cast; ring
    rw [hbW_real]
    linarith

/-- If `Φ` is unsatisfiable, `threeSATToTreeEnsemble Φ` predicts class `0` everywhere and can be
pruned to the single constant-0 bias tree `0` (`supportCard = 1`). -/
theorem threeSATToTreeEnsemble_prunable_of_not_sat (Φ : ThreeSATInstance)
    (hunsat : Φ ∉ threeSATLanguage) :
    (threeSATToTreeEnsemble Φ).PrunableToOne := by
  let E := threeSATToTreeEnsemble Φ
  rw [DiscreteTreeEnsembleSpec.prunableToOne_iff]
  have hpred0 : ∀ x : Fin E.numFeatures → ℝ,
      ensemblePredict (fun m ↦ treeScore (E.classifiers m)) E.origWeights x = 0 := by
    intro x
    apply ensemblePredict_eq_of_strict
    intro c hc
    have hc1 : c = 1 := by omega
    subst hc1
    let x0 : Fin (Φ.numVars + 4) → ℝ := x
    have hnsat : ¬ (decide (∀ k : Fin 4, featBool x0 ⟨Φ.numVars + k.1, by omega⟩ = true) = true ∧
        ∀ cl ∈ Φ.clauses, cl.Satisfies fun v ↦ featBool x0 ⟨v.1, by omega⟩) := by
      intro hsat
      apply hunsat
      rw [mem_threeSATLanguage_iff, ThreeSATInstance.isSatisfiable_iff]
      exact ⟨fun v ↦ featBool x0 ⟨v.1, by omega⟩, hsat.2⟩
    exact (orig_scores_threeSATToTreeEnsemble Φ x0).2 hnsat
  have hlen_pos : 0 < E.trees.length := by
    rw [threeSATToTreeEnsemble_trees_length]; omega
  let w : Fin E.trees.length → ℝ := fun m ↦ if m.1 = 0 then 1 else 0
  have hnonneg : ∀ m : Fin E.trees.length, 0 ≤ w m := by
    intro m; dsimp [w]; split_ifs <;> norm_num
  have hfaith : IsFunctionallyIdentical (fun m ↦ treeScore (E.classifiers m)) E.origWeights w := by
    rw [isFunctionallyIdentical_iff]
    intro x
    rw [hpred0 x]
    apply ensemblePredict_eq_of_strict
    intro c hc
    have hc1 : c = 1 := by omega
    subst hc1
    have hscore : ∀ c' : Fin 2,
        ensembleClassScore (fun m ↦ treeScore (E.classifiers m)) w x c' =
          if c' = 0 then 1 else 0 := by
      intro c'
      rw [ensembleClassScore_apply, Finset.sum_eq_single ⟨0, hlen_pos⟩]
      · have h0 : E.trees[0] = .bias (7 + 2 * Φ.clauses.length) := by
          unfold E threeSATToTreeEnsemble; rfl
        have hw0 : w ⟨0, hlen_pos⟩ = 1 := rfl
        dsimp [DiscreteTreeEnsembleSpec.classifiers]
        rw [hw0, one_mul, h0, treeScore_bias]
      · intro m _ hne
        have hm0 : m.1 ≠ 0 := fun heq ↦ hne (Fin.ext heq)
        simp [w, hm0]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    rw [hscore 0, hscore 1]
    norm_num
  have hcard : supportCard w ≤ 1 := by
    classical
    rw [supportCard_def]
    have hsub : (Finset.univ.filter fun m : Fin E.trees.length ↦ w m ≠ 0) ⊆ {⟨0, hlen_pos⟩} := by
      intro m hm
      rw [Finset.mem_filter] at hm
      rw [Finset.mem_singleton]
      by_contra hne
      have hm0 : m.1 ≠ 0 := fun heq ↦ hne (Fin.ext heq)
      exact hm.2 (by simp [w, hm0])
    exact (Finset.card_le_card hsub).trans (by simp)
  exact ⟨w, (isFIPEFeasible_iff _ _ _).mpr ⟨hnonneg, hfaith⟩, hcard⟩

/-- Auxiliary lemma: on any `ClauseTreeSpec p`, if `x` and `y` agree in `featBool` on the
variables inspected by a clause tree, they receive identical `treeScore`. -/
private lemma treeScore_spec_invariant_toggle {p : ℕ} (spec : ClauseTreeSpec p)
    (x y : Fin p → ℝ)
    (hagree : ∀ vars : Fin 3 → Fin p, ∀ pols, spec = .clause vars pols →
      ∀ i : Fin 3, featBool x (vars i) = featBool y (vars i))
    (c : Fin 2) :
    treeScore spec.toTree x c = treeScore spec.toTree y c := by
  cases spec with
  | bias b => rw [treeScore_bias, treeScore_bias]
  | clause vars pols =>
    have h := hagree vars pols rfl
    simp only [treeScore_clause, h 0, h 1, h 2]

/-- If `Φ` is satisfiable, NO weight vector `w` with `supportCard w ≤ 1` can be functionally
identical to `threeSATToTreeEnsemble Φ`: four fresh padding coordinates are all essential to the
ensemble prediction when `Φ` is satisfiable, whereas any single depth-3 tree inspects at most `3`
coordinates. -/
theorem threeSATToTreeEnsemble_not_prunable_of_sat (Φ : ThreeSATInstance)
    (hsat : Φ ∈ threeSATLanguage) :
    ¬ (threeSATToTreeEnsemble Φ).PrunableToOne := by
  classical
  rintro ⟨w, hfeas, hcard⟩
  rw [isFIPEFeasible_iff, isFunctionallyIdentical_iff] at hfeas
  have hfaith := hfeas.2
  rw [mem_threeSATLanguage_iff, ThreeSATInstance.isSatisfiable_iff] at hsat
  obtain ⟨τ, hτ⟩ := hsat
  have hnumF : (threeSATToTreeEnsemble Φ).numFeatures = Φ.numVars + 4 :=
    threeSATToTreeEnsemble_numFeatures Φ
  let τFull : Fin (Φ.numVars + 4) → Bool := fun j ↦
    if hj : j.1 < Φ.numVars then τ ⟨j.1, hj⟩ else true
  let xStar : Fin (threeSATToTreeEnsemble Φ).numFeatures → ℝ :=
    fun j ↦ boolToRealVec τFull (Fin.cast hnumF j)
  have hxStar_pred :
      ensemblePredict (fun m ↦ treeScore ((threeSATToTreeEnsemble Φ).classifiers m))
        (threeSATToTreeEnsemble Φ).origWeights xStar = 1 := by
    apply ensemblePredict_eq_of_strict
    intro c hc
    have hc0 : c = 0 := by omega
    subst hc0
    have hsat_cond :
        decide (∀ k : Fin 4,
          featBool (boolToRealVec τFull) ⟨Φ.numVars + k.1, by omega⟩ = true) = true ∧
        ∀ cl ∈ Φ.clauses,
          cl.Satisfies (fun v ↦ featBool (boolToRealVec τFull) ⟨v.1, by omega⟩) := by
      refine ⟨decide_eq_true fun k ↦ ?_, fun cl hcl ↦ ?_⟩
      · have hnot : ¬ (Φ.numVars + k.1 < Φ.numVars) := by omega
        simp [τFull, hnot]
      · have hτ' :
            (fun v : Fin Φ.numVars ↦ featBool (boolToRealVec τFull) ⟨v.1, by omega⟩) = τ := by
          ext v
          simp [τFull, v.isLt]
        rw [hτ']
        exact hτ cl hcl
    obtain ⟨h0, h1⟩ := (orig_scores_threeSATToTreeEnsemble Φ (boolToRealVec τFull)).1 hsat_cond
    have hxStar_cast : (fun j : Fin (Φ.numVars + 4) ↦ xStar (Fin.cast hnumF.symm j)) =
        boolToRealVec τFull := by
      ext j; simp [xStar]
    have h0' : ensembleClassScore (fun m ↦ treeScore ((threeSATToTreeEnsemble Φ).classifiers m))
        (threeSATToTreeEnsemble Φ).origWeights xStar 0 =
        ((7 + 2 * Φ.clauses.length : ℕ) : ℝ) / 2 := by
      rw [← hxStar_cast] at h0
      exact h0
    have h1' : ensembleClassScore (fun m ↦ treeScore ((threeSATToTreeEnsemble Φ).classifiers m))
        (threeSATToTreeEnsemble Φ).origWeights xStar 1 = 4 + Φ.clauses.length := by
      rw [← hxStar_cast] at h1
      exact h1
    rw [h0', h1']
    push_cast
    linarith
  let idxK : Fin 4 → Fin (threeSATToTreeEnsemble Φ).numFeatures := fun k ↦
    ⟨Φ.numVars + k.1, by omega⟩
  let xFlip : Fin 4 → Fin (threeSATToTreeEnsemble Φ).numFeatures → ℝ := fun k j ↦
    boolToRealVec (Function.update τFull ⟨Φ.numVars + k.1, by omega⟩ false) (Fin.cast hnumF j)
  have hxFlip_pred : ∀ k : Fin 4,
      ensemblePredict (fun m ↦ treeScore ((threeSATToTreeEnsemble Φ).classifiers m))
        (threeSATToTreeEnsemble Φ).origWeights (xFlip k) = 0 := by
    intro k
    apply ensemblePredict_eq_of_strict
    intro c hc
    have hc1 : c = 1 := by omega
    subst hc1
    let xFlip0 : Fin (Φ.numVars + 4) → ℝ :=
      boolToRealVec (Function.update τFull ⟨Φ.numVars + k.1, by omega⟩ false)
    have hnsat :
        ¬ (decide (∀ k' : Fin 4,
              featBool xFlip0 ⟨Φ.numVars + k'.1, by omega⟩ = true) = true ∧
          ∀ cl ∈ Φ.clauses, cl.Satisfies fun v ↦ featBool xFlip0 ⟨v.1, by omega⟩) := by
      intro hsat'
      have hk_true : featBool xFlip0 ⟨Φ.numVars + k.1, by omega⟩ = true :=
        (of_decide_eq_true hsat'.1) k
      dsimp only [xFlip0] at hk_true
      rw [featBool_boolToRealVec, Function.update_self] at hk_true
      exact Bool.noConfusion hk_true
    have hxFlip_cast :
        (fun j : Fin (Φ.numVars + 4) ↦ xFlip k (Fin.cast hnumF.symm j)) = xFlip0 := by
      ext j; simp [xFlip, xFlip0]
    have hflip_res := (orig_scores_threeSATToTreeEnsemble Φ xFlip0).2 hnsat
    rw [← hxFlip_cast] at hflip_res
    exact hflip_res
  have hw_xStar : ensemblePredict (fun m ↦ treeScore ((threeSATToTreeEnsemble Φ).classifiers m))
      w xStar = 1 := by
    rw [hfaith xStar, hxStar_pred]
  have hw_xFlip : ∀ k : Fin 4,
      ensemblePredict (fun m ↦ treeScore ((threeSATToTreeEnsemble Φ).classifiers m))
        w (xFlip k) = 0 := by
    intro k
    rw [hfaith (xFlip k), hxFlip_pred k]
  rcases Nat.eq_zero_or_pos (supportCard w) with h0 | hpos
  · have hw0 : ∀ m, w m = 0 := (supportCard_eq_zero_iff w).mp h0
    have hconst : ensemblePredict (fun m ↦ treeScore ((threeSATToTreeEnsemble Φ).classifiers m))
        w xStar =
        ensemblePredict (fun m ↦ treeScore ((threeSATToTreeEnsemble Φ).classifiers m))
        w (xFlip 0) := by
      rw [ensemblePredict_apply, ensemblePredict_apply]
      refine argmaxClass_congr fun c ↦ ?_
      simp [ensembleClassScore_apply, hw0]
    rw [hw_xStar, hw_xFlip 0] at hconst
    exact absurd (congrArg Fin.val hconst) (by decide)
  · have hcard1 : supportCard w = 1 := le_antisymm hcard hpos
    rw [supportCard_def, Finset.card_eq_one] at hcard1
    obtain ⟨m0, hm0⟩ := hcard1
    have hw_zero_of_ne : ∀ m, m ≠ m0 → w m = 0 := by
      intro m hne
      by_contra hwne
      have hmem : m ∈ Finset.univ.filter fun j ↦ w j ≠ 0 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ m, hwne⟩
      rw [hm0, Finset.mem_singleton] at hmem
      exact hne hmem
    have hex_k : ∃ k : Fin 4,
        ∀ vars pols, ((threeSATToTreeEnsemble Φ).trees[m0.1]'m0.2) = .clause vars pols →
          ∀ i : Fin 3, (vars i).1 ≠ Φ.numVars + k.1 := by
      cases hspec : (threeSATToTreeEnsemble Φ).trees[m0.1]'m0.2 with
      | bias b =>
        exact ⟨0, fun _ _ h ↦ by cases h⟩
      | clause vars pols =>
        let used : Finset (Fin 4) :=
          Finset.univ.filter fun k : Fin 4 ↦
            ∃ i : Fin 3, (vars i).1 = Φ.numVars + k.1
        have hused_le : used.card ≤ 3 := by
          let g : Fin 3 → Fin 4 := fun i ↦
            if h : Φ.numVars ≤ (vars i).1 ∧ (vars i).1 - Φ.numVars < 4 then
              ⟨(vars i).1 - Φ.numVars, h.2⟩
            else 0
          have hsub : used ⊆ Finset.univ.image g := by
            intro k hk
            rw [Finset.mem_filter] at hk
            obtain ⟨i, hi⟩ := hk.2
            rw [Finset.mem_image]
            refine ⟨i, Finset.mem_univ i, ?_⟩
            have h1 : Φ.numVars ≤ (vars i).1 := by rw [hi]; exact Nat.le_add_right _ _
            have h2 : (vars i).1 - Φ.numVars < 4 := by rw [hi]; have := k.isLt; omega
            have hval : (vars i).1 - Φ.numVars = k.1 := by rw [hi]; omega
            dsimp [g]
            rw [dite_eq_left ⟨h1, h2⟩]
            exact Fin.ext hval
          calc
            used.card ≤ (Finset.univ.image g).card := Finset.card_le_card hsub
            _ ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_image_le
            _ = 3 := by simp
        have hex_unused : ∃ k : Fin 4, k ∉ used := by
          by_contra hnone
          push Not at hnone
          have heq : used = Finset.univ := Finset.eq_univ_iff_forall.mpr hnone
          rw [heq, Finset.card_univ, Fintype.card_fin] at hused_le
          omega
        obtain ⟨k, hk_not⟩ := hex_unused
        refine ⟨k, fun vars' pols' heq i ↦ ?_⟩
        intro hvi
        apply hk_not
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ k, ⟨i, ?_⟩⟩
        have hvars : vars = vars' := by cases heq; rfl
        rw [hvars]
        exact hvi
    obtain ⟨k, hk⟩ := hex_k
    have hscore_eq : ∀ c : Fin 2,
        ensembleClassScore (fun m ↦ treeScore ((threeSATToTreeEnsemble Φ).classifiers m))
          w xStar c =
        ensembleClassScore (fun m ↦ treeScore ((threeSATToTreeEnsemble Φ).classifiers m))
          w (xFlip k) c := by
      intro c
      simp only [ensembleClassScore_apply]
      rw [Finset.sum_eq_single m0, Finset.sum_eq_single m0]
      · refine congrArg (w m0 * ·) ?_
        apply treeScore_spec_invariant_toggle ((threeSATToTreeEnsemble Φ).trees[m0.1]'m0.2)
          xStar (xFlip k)
        intro vars pols hspec i
        have hne_i := hk vars pols hspec i
        have hne_idx : vars i ≠ idxK k := by
          intro heq
          apply hne_i
          exact congrArg Fin.val heq
        have heq_coord : xStar (vars i) = xFlip k (vars i) := by
          dsimp [xStar, xFlip, boolToRealVec]
          have hne_cast : Fin.cast hnumF (vars i) ≠ ⟨Φ.numVars + k.1, by omega⟩ := by
            intro heq
            exact hne_i (congrArg Fin.val heq)
          rw [Function.update_of_ne hne_cast]
        simp only [featBool, heq_coord]
      · intro m _ hne; simp [hw_zero_of_ne m hne]
      · intro hnot; exact absurd (Finset.mem_univ m0) hnot
      · intro m _ hne; simp [hw_zero_of_ne m hne]
      · intro hnot; exact absurd (Finset.mem_univ m0) hnot
    have hpred_eq : ensemblePredict (fun m ↦ treeScore ((threeSATToTreeEnsemble Φ).classifiers m))
        w xStar =
        ensemblePredict (fun m ↦ treeScore ((threeSATToTreeEnsemble Φ).classifiers m))
        w (xFlip k) := by
      rw [ensemblePredict_apply, ensemblePredict_apply]
      exact argmaxClass_congr hscore_eq
    rw [hw_xStar, hw_xFlip k] at hpred_eq
    exact absurd (congrArg Fin.val hpred_eq) (by decide)

/-- Exact reduction equivalence (`proofs/fipe-np-hard.tex`): `threeSATToTreeEnsemble Φ` is
prunable to `≤ 1` active tree if and only if `Φ` is unsatisfiable (`Φ ∉ threeSATLanguage`). -/
theorem threeSATToTreeEnsemble_prunable_to_one_iff (Φ : ThreeSATInstance) :
    (threeSATToTreeEnsemble Φ).PrunableToOne ↔ Φ ∉ threeSATLanguage :=
  ⟨fun h hsat ↦ threeSATToTreeEnsemble_not_prunable_of_sat Φ hsat h,
   threeSATToTreeEnsemble_prunable_of_not_sat Φ⟩

end DiscreteEnsemble

/-! ### Section 3: Canonical Encoding, Poly-Time Reduction, and $\mathrm{NP}$-Hardness -/

section ComplexityReduction

/-- Canonical prefix-free unary bit-string encoding of a `DiscreteTreeEnsembleSpec`:
`numFeatures`, followed by `trees.length`, followed by 7 unary tokens per tree
(`0` or `1` tag, then `biasNum` or three variable indices and three `0`/`1` polarity bits). -/
def encodeDiscreteEnsemble (E : DiscreteTreeEnsembleSpec) : List Bool :=
  encodeUnaryNat E.numFeatures ++
    encodeUnaryNat E.trees.length ++
    E.trees.flatMap fun spec ↦ match spec with
      | .bias b =>
        encodeUnaryNat 0 ++ encodeUnaryNat b ++ encodeUnaryNat 0 ++ encodeUnaryNat 0 ++
          encodeUnaryNat 0 ++ encodeUnaryNat 0 ++ encodeUnaryNat 0
      | .clause vars pols =>
        encodeUnaryNat 1 ++
          encodeUnaryNat (vars 0).1 ++ encodeUnaryNat (vars 1).1 ++ encodeUnaryNat (vars 2).1 ++
          encodeUnaryNat (cond (pols 0) 1 0) ++
          encodeUnaryNat (cond (pols 1) 1 0) ++
          encodeUnaryNat (cond (pols 2) 1 0)

/-- Definitional equality for `encodeDiscreteEnsemble`. -/
lemma encodeDiscreteEnsemble_def (E : DiscreteTreeEnsembleSpec) :
    encodeDiscreteEnsemble E =
      encodeUnaryNat E.numFeatures ++
        encodeUnaryNat E.trees.length ++
        E.trees.flatMap fun spec ↦ match spec with
          | .bias b =>
            encodeUnaryNat 0 ++ encodeUnaryNat b ++ encodeUnaryNat 0 ++ encodeUnaryNat 0 ++
              encodeUnaryNat 0 ++ encodeUnaryNat 0 ++ encodeUnaryNat 0
          | .clause vars pols =>
            encodeUnaryNat 1 ++
              encodeUnaryNat (vars 0).1 ++ encodeUnaryNat (vars 1).1 ++
              encodeUnaryNat (vars 2).1 ++
              encodeUnaryNat (cond (pols 0) 1 0) ++
              encodeUnaryNat (cond (pols 1) 1 0) ++
              encodeUnaryNat (cond (pols 2) 1 0) := by
  unfold encodeDiscreteEnsemble; rfl

/-- The decision language of additive tree ensembles whose minimum functionally-identical pruning
size exceeds $1$ (`¬ E.PrunableToOne`). -/
def nonConstantEnsembleLanguage : Set DiscreteTreeEnsembleSpec :=
  {E : DiscreteTreeEnsembleSpec | ¬ E.PrunableToOne}

/-- Definitional equality for `nonConstantEnsembleLanguage`. -/
lemma nonConstantEnsembleLanguage_def :
    nonConstantEnsembleLanguage = {E : DiscreteTreeEnsembleSpec | ¬ E.PrunableToOne} := by
  unfold nonConstantEnsembleLanguage; rfl

/-- Membership characterization of `nonConstantEnsembleLanguage`. -/
@[simp, grind =]
lemma mem_nonConstantEnsembleLanguage_iff {E : DiscreteTreeEnsembleSpec} :
    E ∈ nonConstantEnsembleLanguage ↔ ¬ E.PrunableToOne := by
  unfold nonConstantEnsembleLanguage; rfl

section PolyHelpers

variable {α αΓ : Type} {ea : α → List αΓ}

private lemma pfst' [Finite αΓ] :
    ComputableInPolyTime (encodeProdList ea unaryUnit) ea Prod.fst :=
  computableInPolyTime_fst ea unaryUnit

private lemma psnd' [Finite αΓ] :
    ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit Prod.snd :=
  computableInPolyTime_snd ea unaryUnit

private lemma padd' {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul' {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma papp' {f g : α → List Bool}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hg : ComputableInPolyTime ea (id : List Bool → List Bool) g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

private lemma punary' {f : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ encodeUnaryNat (f x)) :=
  hf.comp computableInPolyTime_encodeUnaryNat

private lemma pboolToNat' [Finite αΓ] {f : α → Bool}
    (hf : ComputableInPolyTime ea encodeBool f) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ cond (f x) 1 0) :=
  (hf.ite (computableInPolyTime_const ea unaryUnit 1)
    (computableInPolyTime_const ea unaryUnit 0)).of_eq fun x ↦ by
    cases f x <;> rfl

end PolyHelpers

private def encodeBiasBlock (m : ℕ) : List Bool :=
  encodeUnaryNat 0 ++ encodeUnaryNat (7 + 2 * m) ++ encodeUnaryNat 0 ++ encodeUnaryNat 0 ++
    encodeUnaryNat 0 ++ encodeUnaryNat 0 ++ encodeUnaryNat 0

private def encodePadBlock (n k : ℕ) : List Bool :=
  encodeUnaryNat 1 ++
    encodeUnaryNat (n + k) ++ encodeUnaryNat (n + k) ++ encodeUnaryNat (n + k) ++
    encodeUnaryNat 1 ++ encodeUnaryNat 1 ++ encodeUnaryNat 1

private def encodeClauseBlock (Φ : ThreeSATInstance) (j : ℕ) : List Bool :=
  encodeUnaryNat 1 ++
    encodeUnaryNat (clauseLit1Var Φ j) ++
    encodeUnaryNat (clauseLit2Var Φ j) ++
    encodeUnaryNat (clauseLit3Var Φ j) ++
    encodeUnaryNat (cond (clauseLit1Pol Φ j) 1 0) ++
    encodeUnaryNat (cond (clauseLit2Pol Φ j) 1 0) ++
    encodeUnaryNat (cond (clauseLit3Pol Φ j) 1 0)

private lemma list_flatMap_eq_of_getElem {α β γ : Type*} (L₁ : List α) (L₂ : List β)
    (f₁ : α → List γ) (f₂ : β → List γ)
    (hlen : L₁.length = L₂.length)
    (hget : ∀ j (hj₁ : j < L₁.length) (hj₂ : j < L₂.length), f₁ L₁[j] = f₂ L₂[j]) :
    L₁.flatMap f₁ = L₂.flatMap f₂ := by
  have hmap : L₁.map f₁ = L₂.map f₂ :=
    List.ext_getElem (by simpa using hlen) fun j hj₁ hj₂ ↦ by
      simp only [List.getElem_map]
      exact hget j (by simpa using hj₁) (by simpa using hj₂)
  induction L₁ generalizing L₂ with
  | nil =>
    cases L₂ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases L₂ with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.map_cons, List.cons.injEq] at hmap
      simp only [List.flatMap_cons, hmap.1]
      exact congrArg _ (ih bs (by simpa using hlen) (fun j hj₁ hj₂ ↦ hget (j + 1)
        (Nat.succ_lt_succ hj₁) (Nat.succ_lt_succ hj₂)) hmap.2)

private lemma encodeDiscreteEnsemble_threeSATToTreeEnsemble (Φ : ThreeSATInstance) :
    encodeDiscreteEnsemble (threeSATToTreeEnsemble Φ) =
      encodeUnaryNat (Φ.numVars + 4) ++
        encodeUnaryNat (5 + Φ.clauses.length) ++
        encodeBiasBlock Φ.clauses.length ++
        (List.range 4).flatMap (fun k ↦ encodePadBlock Φ.numVars k) ++
        (List.range Φ.clauses.length).flatMap (fun j ↦ encodeClauseBlock Φ j) := by
  have hlen : (threeSATToTreeEnsemble Φ).trees.length = 5 + Φ.clauses.length :=
    threeSATToTreeEnsemble_trees_length Φ
  rw [encodeDiscreteEnsemble_def, hlen]
  unfold threeSATToTreeEnsemble
  dsimp only
  rw [List.flatMap_cons, List.flatMap_append]
  dsimp only
  have hbias : encodeUnaryNat 0 ++ encodeUnaryNat (7 + 2 * Φ.clauses.length) ++
      encodeUnaryNat 0 ++ encodeUnaryNat 0 ++ encodeUnaryNat 0 ++ encodeUnaryNat 0 ++
      encodeUnaryNat 0 = encodeBiasBlock Φ.clauses.length := rfl
  have hpad : ((List.finRange 4).map (padClauseTreeSpec Φ.numVars)).flatMap
      (fun spec ↦ match spec with
        | .bias b =>
          encodeUnaryNat 0 ++ encodeUnaryNat b ++ encodeUnaryNat 0 ++ encodeUnaryNat 0 ++
            encodeUnaryNat 0 ++ encodeUnaryNat 0 ++ encodeUnaryNat 0
        | .clause vars pols =>
          encodeUnaryNat 1 ++
            encodeUnaryNat (vars 0).1 ++ encodeUnaryNat (vars 1).1 ++
            encodeUnaryNat (vars 2).1 ++
            encodeUnaryNat (cond (pols 0) 1 0) ++
            encodeUnaryNat (cond (pols 1) 1 0) ++
            encodeUnaryNat (cond (pols 2) 1 0)) =
      (List.range 4).flatMap (fun k ↦ encodePadBlock Φ.numVars k) := by
    refine list_flatMap_eq_of_getElem _ _ _ _ (by simp) fun j hj₁ hj₂ ↦ ?_
    simp [padClauseTreeSpec, encodePadBlock]
  have hclauses : (Φ.clauses.map clauseToTreeSpec).flatMap
      (fun spec ↦ match spec with
        | .bias b =>
          encodeUnaryNat 0 ++ encodeUnaryNat b ++ encodeUnaryNat 0 ++ encodeUnaryNat 0 ++
            encodeUnaryNat 0 ++ encodeUnaryNat 0 ++ encodeUnaryNat 0
        | .clause vars pols =>
          encodeUnaryNat 1 ++
            encodeUnaryNat (vars 0).1 ++ encodeUnaryNat (vars 1).1 ++
            encodeUnaryNat (vars 2).1 ++
            encodeUnaryNat (cond (pols 0) 1 0) ++
            encodeUnaryNat (cond (pols 1) 1 0) ++
            encodeUnaryNat (cond (pols 2) 1 0)) =
      (List.range Φ.clauses.length).flatMap (fun j ↦ encodeClauseBlock Φ j) := by
    refine list_flatMap_eq_of_getElem _ _ _ _ (by simp) fun j hj₁ hj₂ ↦ ?_
    have hj_lt : j < Φ.clauses.length := by simpa using hj₂
    simp only [List.getElem_map, List.getElem_range, clauseToTreeSpec, encodeClauseBlock]
    rw [clauseLit1Var_of_lt hj_lt, clauseLit2Var_of_lt hj_lt, clauseLit3Var_of_lt hj_lt,
      clauseLit1Pol_of_lt hj_lt, clauseLit2Pol_of_lt hj_lt, clauseLit3Pol_of_lt hj_lt]
  have h1 := congrArg
    (fun tail ↦ encodeUnaryNat (Φ.numVars + 4) ++ encodeUnaryNat (5 + Φ.clauses.length) ++ tail)
    (congrArg₂ (· ++ ·) hbias (congrArg₂ (· ++ ·) hpad hclauses))
  convert h1.trans ((List.append_assoc _ _ _).trans (List.append_assoc _ _ _)).symm
  · rename_i spec; cases spec <;> rfl
  · rename_i spec; cases spec <;> rfl

private lemma computableInPolyTime_encodePadBlock :
    ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) (id : List Bool → List Bool)
      (fun p ↦ encodePadBlock p.1.numVars p.2) := by
  have hn : ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) unaryUnit
      (fun p ↦ p.1.numVars) :=
    pfst'.comp computableInPolyTime_numVars_threeSAT
  have hnk : ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) unaryUnit
      (fun p ↦ p.1.numVars + p.2) :=
    padd' hn psnd'
  have hnk_enc := punary' hnk
  have h1 := computableInPolyTime_const (encodeProdList encodeThreeSAT unaryUnit)
    (id : List Bool → List Bool) (encodeUnaryNat 1)
  have htail := papp' h1 (papp' h1 h1)
  exact papp' h1 (papp' hnk_enc (papp' hnk_enc (papp' hnk_enc htail))) |>.of_eq fun p ↦ by
    simp only [encodePadBlock, List.append_assoc]

private lemma computableInPolyTime_encodeClauseBlock :
    ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) (id : List Bool → List Bool)
      (fun p ↦ encodeClauseBlock p.1 p.2) := by
  have hv1 := punary' computableInPolyTime_clauseLit1Var
  have hv2 := punary' computableInPolyTime_clauseLit2Var
  have hv3 := punary' computableInPolyTime_clauseLit3Var
  have hp1 := punary' (pboolToNat' computableInPolyTime_clauseLit1Pol)
  have hp2 := punary' (pboolToNat' computableInPolyTime_clauseLit2Pol)
  have hp3 := punary' (pboolToNat' computableInPolyTime_clauseLit3Pol)
  have h1 := computableInPolyTime_const (encodeProdList encodeThreeSAT unaryUnit)
    (id : List Bool → List Bool) (encodeUnaryNat 1)
  exact papp' h1 (papp' hv1 (papp' hv2 (papp' hv3 (papp' hp1 (papp' hp2 hp3))))) |>.of_eq
    fun p ↦ by
      simp only [encodeClauseBlock, List.append_assoc]

/-- The 3-SAT to `DiscreteTreeEnsembleSpec` reduction `threeSATToTreeEnsemble` is computable
in deterministic polynomial time under `encodeThreeSAT` and `encodeDiscreteEnsemble`. -/
theorem computableInPolyTime_threeSATToEnsemble :
    ComputableInPolyTime encodeThreeSAT encodeDiscreteEnsemble threeSATToTreeEnsemble := by
  have hnumF : ComputableInPolyTime encodeThreeSAT (id : List Bool → List Bool)
      (fun Φ ↦ encodeUnaryNat (Φ.numVars + 4)) :=
    punary' (padd' computableInPolyTime_numVars_threeSAT
      (computableInPolyTime_const encodeThreeSAT unaryUnit 4))
  have hnumT : ComputableInPolyTime encodeThreeSAT (id : List Bool → List Bool)
      (fun Φ ↦ encodeUnaryNat (5 + Φ.clauses.length)) :=
    punary' (padd' (computableInPolyTime_const encodeThreeSAT unaryUnit 5)
      computableInPolyTime_numClauses_threeSAT)
  have h0 := computableInPolyTime_const encodeThreeSAT
    (id : List Bool → List Bool) (encodeUnaryNat 0)
  have hbW := punary' (padd' (computableInPolyTime_const encodeThreeSAT unaryUnit 7)
    (pmul' (computableInPolyTime_const encodeThreeSAT unaryUnit 2)
      computableInPolyTime_numClauses_threeSAT))
  have hbias : ComputableInPolyTime encodeThreeSAT (id : List Bool → List Bool)
      (fun Φ ↦ encodeBiasBlock Φ.clauses.length) :=
    papp' h0 (papp' hbW (papp' h0 (papp' h0 (papp' h0 (papp' h0 h0))))) |>.of_eq fun Φ ↦ by
      simp only [encodeBiasBlock, List.append_assoc]
  have hpad : ComputableInPolyTime encodeThreeSAT (id : List Bool → List Bool)
      (fun Φ ↦ (List.range 4).flatMap (fun k ↦ encodePadBlock Φ.numVars k)) :=
    (computableInPolyTime_const encodeThreeSAT unaryUnit 4).build_flatMap_bool
      computableInPolyTime_encodePadBlock
  have hcl : ComputableInPolyTime encodeThreeSAT (id : List Bool → List Bool)
      (fun Φ ↦ (List.range Φ.clauses.length).flatMap (fun j ↦ encodeClauseBlock Φ j)) :=
    computableInPolyTime_numClauses_threeSAT.build_flatMap_bool
      computableInPolyTime_encodeClauseBlock
  have hfull := papp' hnumF (papp' hnumT (papp' hbias (papp' hpad hcl)))
  rw [computableInPolyTime_iff] at hfull ⊢
  obtain ⟨m⟩ := hfull
  exact ⟨{ m with
    outputsFun := fun Φ ↦ by
      have h1 := m.outputsFun Φ
      have heq := encodeDiscreteEnsemble_threeSATToTreeEnsemble Φ
      simpa [heq, List.append_assoc] using h1 }⟩

/-- Polynomial-time many-one reduction from `threeSATLanguage` to
`nonConstantEnsembleLanguage` (`proofs/fipe-np-hard.tex`). -/
theorem polyTimeManyOneReducible_threeSAT_nonConstantEnsemble :
    PolyTimeManyOneReducible encodeThreeSAT encodeDiscreteEnsemble
      threeSATLanguage nonConstantEnsembleLanguage := by
  rw [polyTimeManyOneReducible_iff]
  refine ⟨threeSATToTreeEnsemble, computableInPolyTime_threeSATToEnsemble, fun Φ ↦ ?_⟩
  rw [mem_nonConstantEnsembleLanguage_iff]
  exact ⟨fun hsat hpr ↦ threeSATToTreeEnsemble_not_prunable_of_sat Φ hsat hpr,
    fun hnot ↦ by_contra fun hnsat ↦ hnot (threeSATToTreeEnsemble_prunable_of_not_sat Φ hnsat)⟩

/-- **Proposition 1**: deciding whether an additive tree ensemble has
minimum functionally-identical pruning size strictly greater than $1$
(`nonConstantEnsembleLanguage`) is unconditionally $\mathrm{NP}$-hard under
`encodeDiscreteEnsemble`. -/
theorem nonConstantEnsembleLanguage_isNPHard :
    IsNPHard encodeDiscreteEnsemble nonConstantEnsembleLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_nonConstantEnsemble

/-- Concrete yes- and no-instances for `nonConstantEnsembleLanguage` showing that the language
is non-vacuous (`satWitnessThreeSAT` maps into it and `unsatWitnessThreeSAT` maps outside it). -/
theorem nonConstantEnsembleLanguage_witness_separation :
    threeSATToTreeEnsemble satWitnessThreeSAT ∈ nonConstantEnsembleLanguage ∧
    threeSATToTreeEnsemble unsatWitnessThreeSAT ∉ nonConstantEnsembleLanguage := by
  constructor
  · rw [mem_nonConstantEnsembleLanguage_iff]
    exact threeSATToTreeEnsemble_not_prunable_of_sat satWitnessThreeSAT satWitnessThreeSAT_mem
  · rw [mem_nonConstantEnsembleLanguage_iff, not_not]
    exact threeSATToTreeEnsemble_prunable_of_not_sat unsatWitnessThreeSAT
      unsatWitnessThreeSAT_not_mem

end ComplexityReduction

end Papers.arxiv_2408_16167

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

public import Papers.arxiv_2408_16167.FIPETermination

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Illustrative Examples, Non-Vacuity Witnesses, and Counterexamples

Formalizes the three-tree pruning example from Figure 1 (`\label{fig:prune-example}`,
`images/prune-example1.PNG`) of Emine, Forel, Malek, and Vidal (`arXiv:2408.16167v1`), provides
concrete non-degenerate witnesses verifying joint satisfiability of the paper's pruning,
path-flow, and feature-consistency formulations, and records a tie-breaking counterexample for the
non-positive separation objective remark (`sections/4-oracle.tex:18`):

- Three depth-2 axis-aligned decision trees over $(x_1, x_2) \in \mathbb{R}^2$ with nested Red
  rectangles $(1, \infty) \times (-\infty, 3]$, $(2, \infty) \times (-\infty, 2]$, and
  $(3, \infty) \times (-\infty, 1]$ (`fig1Tree1`, `fig1Tree2`, `fig1Tree3`).
- Proof that the equal-weight ensemble $\alpha = (1, 1, 1)$ (`fig1OrigWeights`, support size $3$)
  is globally functionally identical on all of $\mathbb{R}^2$ to the single-tree pruned ensemble
  $w = (0, 1, 0)$ (`fig1PrunedWeights`, support size $1$), and that $w = (0, 1, 0)$ attains the
  strict global minimum of Problem (`fig1PrunedWeights_isFIPEOptimal`).
- Joint non-vacuity witness on a non-degenerate 3-class, 3-tree ensemble over $\mathbb{R}^2$
  simultaneously inhabiting `IsFIPEOptimal`, `SatisfiesLinearFiniteMargins`,
  `SatisfiesTreeFlowConstraints`, `SatisfiesContinuousConsistency`, `SatisfiesBinaryConsistency`,
  and `SatisfiesCategoricalConsistency`.
- Counterexample `nonpos_separation_tie_counterexample` showing that non-positive pairwise
  separation objective (`pairSeparationObjective ≤ 0`) across all inputs does not certify
  functional identity when ties occur under deterministic tie-breaking.

## Main declarations

- `Papers.arxiv_2408_16167.fig1Tree1`, `Papers.arxiv_2408_16167.fig1Tree2`,
  `Papers.arxiv_2408_16167.fig1Tree3`, `Papers.arxiv_2408_16167.fig1Ensemble`,
  `Papers.arxiv_2408_16167.fig1OrigWeights`, `Papers.arxiv_2408_16167.fig1PrunedWeights`:
  the three-tree ensemble and pruned weights from Figure 1.
- `Papers.arxiv_2408_16167.fig1PrunedWeights_isFunctionallyIdentical`,
  `Papers.arxiv_2408_16167.fig1PrunedWeights_isFIPEOptimal`,
  `Papers.arxiv_2408_16167.fig1_witnesses_strict_compression`: global functional identity,
  $\ell_0$ optimality, and strict size reduction ($3 \to 1$) on Figure 1.
- `Papers.arxiv_2408_16167.threeClass_joint_nonvacuity_witness`: non-degenerate 3-class
  ensemble witness jointly inhabiting the pruning, tree-flow, and feature-consistency predicates.
- `Papers.arxiv_2408_16167.nonpos_separation_tie_counterexample`: counterexample to the
  non-strict separation remark (`sections/4-oracle.tex:18`).

## Source correspondence

Corresponds to `sections/1-introduction.tex`
(`\label{fig:prune-example}`, `images/prune-example1.PNG`), joint satisfiability verification
for Sections 2–4 and Appendix A.2, and `sections/4-oracle.tex:18`
(`arXiv:2408.16167v1`).

## Formalization Notes

- `nonpos_separation_tie_counterexample` witnesses that in `sections/4-oracle.tex:18`, a
  non-positive ($\le 0$) separation objective for all $c \ne H(x; \alpha)$ allows ties
  ($= 0$) where deterministic tie-breaking selects $c < H(x; \alpha)$, so strict negativity
  (`isFunctionallyIdentical_of_nonpos_separation`) is required.
-/

public section

namespace Papers.arxiv_2408_16167

open BinaryDecisionTree

/-! ### Section 1: Three-Tree Pruning Example -/

section Figure1Example

private lemma sum_fin3 (f : Fin 3 → ℝ) : ∑ i : Fin 3, f i = f 0 + f 1 + f 2 := by
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by
    ext m
    fin_cases m <;> simp
  rw [huniv]
  simp [add_assoc]

/-- Helper constructing a depth-2 axis-aligned decision tree over `Fin 2 → ℝ` that first tests
`x 1 ≤ t₂` at the root, sends `x 1 > t₂` to Blue (`class 0`), and for `x 1 ≤ t₂` tests `x 0 ≤ t₁`,
sending `x 0 ≤ t₁` to Blue (`class 0`) and `x 0 > t₁` to Red (`class 1`). -/
noncomputable def nestedRectTree (t₁ t₂ : ℝ) : TreeClassifier 2 2 :=
  (⟨2,
    fun v ↦ if v = 0 then univariateWeight 1 else univariateWeight 0,
    fun v ↦ if v = 0 then univariateIntercept t₂ else univariateIntercept t₁,
    fun _ ↦ 0⟩,
   fun ℓ c ↦ if ℓ = 4 then (if c = 1 then 1 else 0) else (if c = 0 then 1 else 0))

/-- First tree of Figure 1: Red on `1 < x₁ ∧ x₂ ≤ 3`. -/
noncomputable def fig1Tree1 : TreeClassifier 2 2 := nestedRectTree 1 3

/-- Second tree of Figure 1: Red on `2 < x₁ ∧ x₂ ≤ 2`. -/
noncomputable def fig1Tree2 : TreeClassifier 2 2 := nestedRectTree 2 2

/-- Third tree of Figure 1: Red on `3 < x₁ ∧ x₂ ≤ 1`. -/
noncomputable def fig1Tree3 : TreeClassifier 2 2 := nestedRectTree 3 1

/-- Three-tree ensemble from Figure 1. -/
noncomputable def fig1Ensemble : Fin 3 → TreeClassifier 2 2
  | 0 => fig1Tree1
  | 1 => fig1Tree2
  | 2 => fig1Tree3

/-- Equal original weights $\alpha = (1, 1, 1)$ in Figure 1. -/
def fig1OrigWeights : Fin 3 → ℝ := fun _ ↦ 1

/-- Pruned weights $w = (0, 1, 0)$ removing the first and third trees in Figure 1. -/
def fig1PrunedWeights : Fin 3 → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => 0

private lemma nestedRectTree_routedLeaf_eq_four_iff (t₁ t₂ : ℝ) (x : Fin 2 → ℝ) :
    (nestedRectTree t₁ t₂).1.routedLeaf x = 4 ↔ ¬ (x 0 ≤ t₁) ∧ x 1 ≤ t₂ := by
  rw [ObliqueDecisionTree.routedLeaf_apply]
  change ObliqueDecisionTree.routeFrom (nestedRectTree t₁ t₂).1 2 0 x = 4 ↔ _
  rw [ObliqueDecisionTree.routeFrom_succ, ObliqueDecisionTree.routeFrom_succ,
    ObliqueDecisionTree.routeFrom_zero]
  have hw0 : (nestedRectTree t₁ t₂).1.weight 0 = univariateWeight 1 := rfl
  have hb0 : (nestedRectTree t₁ t₂).1.intercept 0 = univariateIntercept t₂ := rfl
  have hw1 : (nestedRectTree t₁ t₂).1.weight 1 = univariateWeight 0 := rfl
  have hb1 : (nestedRectTree t₁ t₂).1.intercept 1 = univariateIntercept t₁ := rfl
  rw [hw0, hb0]
  have hstep0 : routeStep (univariateWeight 1) (univariateIntercept t₂) 0 x =
      if x 1 ≤ t₂ then 1 else 2 := by
    rw [routeStep_apply, eval_univariate]
    split_ifs with h2 h2' h2'
    · exact leftChild_apply 0
    · exfalso; linarith
    · exfalso; linarith
    · exact rightChild_apply 0
  rw [hstep0]
  split_ifs with h2
  · rw [hw1, hb1, routeStep_apply, eval_univariate]
    split_ifs with h1
    · have hl1 : leftChild 1 = 3 := leftChild_apply 1
      rw [hl1]
      refine ⟨fun h34 ↦ by omega, fun ⟨hn1, _⟩ ↦ absurd (by linarith) hn1⟩
    · have hr1 : rightChild 1 = 4 := rightChild_apply 1
      rw [hr1]
      refine ⟨fun _ ↦ ⟨fun hle ↦ h1 (by linarith), h2⟩, fun _ ↦ rfl⟩
  · rcases routeStep_cases ((nestedRectTree t₁ t₂).1.weight 2)
        ((nestedRectTree t₁ t₂).1.intercept 2) 2 x with hl2 | hr2
    · rw [hl2, leftChild_apply]
      exact ⟨fun h54 ↦ by omega, fun ⟨_, hx2⟩ ↦ absurd hx2 h2⟩
    · rw [hr2, rightChild_apply]
      exact ⟨fun h64 ↦ by omega, fun ⟨_, hx2⟩ ↦ absurd hx2 h2⟩

/-- Exact class score formula for `nestedRectTree t₁ t₂`. -/
lemma nestedRectTree_score (t₁ t₂ : ℝ) (x : Fin 2 → ℝ) (c : Fin 2) :
    treeScore (nestedRectTree t₁ t₂) x c =
      if ¬ (x 0 ≤ t₁) ∧ x 1 ≤ t₂ then (if c = 1 then 1 else 0)
      else (if c = 0 then 1 else 0) := by
  rw [treeScore_apply]
  by_cases hr : ¬ (x 0 ≤ t₁) ∧ x 1 ≤ t₂
  · have h4 : (nestedRectTree t₁ t₂).1.routedLeaf x = 4 :=
      (nestedRectTree_routedLeaf_eq_four_iff t₁ t₂ x).mpr hr
    rw [h4, ite_eq_left hr]
    rfl
  · have hne4 : (nestedRectTree t₁ t₂).1.routedLeaf x ≠ 4 := fun h4 ↦
      hr ((nestedRectTree_routedLeaf_eq_four_iff t₁ t₂ x).mp h4)
    rw [ite_eq_right hr]
    change (if (nestedRectTree t₁ t₂).1.routedLeaf x = 4 then (if c = 1 then 1 else 0)
      else (if c = 0 then 1 else 0)) = _
    rw [ite_eq_right hne4]

private lemma fig1Tree1_score (x : Fin 2 → ℝ) (c : Fin 2) :
    treeScore fig1Tree1 x c =
      if ¬ (x 0 ≤ 1) ∧ x 1 ≤ 3 then (if c = 1 then 1 else 0)
      else (if c = 0 then 1 else 0) :=
  nestedRectTree_score 1 3 x c

private lemma fig1Tree2_score (x : Fin 2 → ℝ) (c : Fin 2) :
    treeScore fig1Tree2 x c =
      if ¬ (x 0 ≤ 2) ∧ x 1 ≤ 2 then (if c = 1 then 1 else 0)
      else (if c = 0 then 1 else 0) :=
  nestedRectTree_score 2 2 x c

private lemma fig1Tree3_score (x : Fin 2 → ℝ) (c : Fin 2) :
    treeScore fig1Tree3 x c =
      if ¬ (x 0 ≤ 3) ∧ x 1 ≤ 1 then (if c = 1 then 1 else 0)
      else (if c = 0 then 1 else 0) :=
  nestedRectTree_score 3 1 x c

/-- Exact prediction of the original equal-weight Figure 1 ensemble at any $x \in \mathbb{R}^2$:
it predicts Red (`class 1`) if and only if $2 < x_1 \land x_2 \le 2$. -/
theorem fig1Ensemble_origPredict_eq_one_iff (x : Fin 2 → ℝ) :
    treeEnsemblePredict fig1Ensemble fig1OrigWeights x = 1 ↔
      ¬ (x 0 ≤ 2) ∧ x 1 ≤ 2 := by
  have hs0 : ensembleClassScore (fun m ↦ treeScore (fig1Ensemble m)) fig1OrigWeights x 0 =
      treeScore fig1Tree1 x 0 + treeScore fig1Tree2 x 0 + treeScore fig1Tree3 x 0 := by
    rw [ensembleClassScore_apply, sum_fin3]
    simp [fig1Ensemble, fig1OrigWeights]
  have hs1 : ensembleClassScore (fun m ↦ treeScore (fig1Ensemble m)) fig1OrigWeights x 1 =
      treeScore fig1Tree1 x 1 + treeScore fig1Tree2 x 1 + treeScore fig1Tree3 x 1 := by
    rw [ensembleClassScore_apply, sum_fin3]
    simp [fig1Ensemble, fig1OrigWeights]
  by_cases hr2 : ¬ (x 0 ≤ 2) ∧ x 1 ≤ 2
  · have hr1 : ¬ (x 0 ≤ 1) ∧ x 1 ≤ 3 := ⟨by linarith [hr2.1], by linarith [hr2.2]⟩
    have h1_0 : treeScore fig1Tree1 x 0 = 0 := by rw [fig1Tree1_score, ite_eq_left hr1]; norm_num
    have h1_1 : treeScore fig1Tree1 x 1 = 1 := by rw [fig1Tree1_score, ite_eq_left hr1]; norm_num
    have h2_0 : treeScore fig1Tree2 x 0 = 0 := by rw [fig1Tree2_score, ite_eq_left hr2]; norm_num
    have h2_1 : treeScore fig1Tree2 x 1 = 1 := by rw [fig1Tree2_score, ite_eq_left hr2]; norm_num
    have h3_bounds : treeScore fig1Tree3 x 0 + treeScore fig1Tree3 x 1 = 1 ∧
        0 ≤ treeScore fig1Tree3 x 0 ∧ 0 ≤ treeScore fig1Tree3 x 1 := by
      rw [fig1Tree3_score, fig1Tree3_score]
      by_cases hr3 : ¬ (x 0 ≤ 3) ∧ x 1 ≤ 1
      · rw [ite_eq_left hr3, ite_eq_left hr3]; norm_num
      · rw [ite_eq_right hr3, ite_eq_right hr3]; norm_num
    have hpred : treeEnsemblePredict fig1Ensemble fig1OrigWeights x = 1 := by
      rw [treeEnsemblePredict_apply]
      apply ensemblePredict_eq_of_strict
      intro c hc
      have hc0 : c = 0 := by omega
      subst hc0
      rw [hs0, hs1, h1_0, h2_0, h1_1, h2_1]
      linarith [h3_bounds.1, h3_bounds.2.1, h3_bounds.2.2]
    exact ⟨fun _ ↦ hr2, fun _ ↦ hpred⟩
  · have hnot3 : ¬ (¬ (x 0 ≤ 3) ∧ x 1 ≤ 1) := by
      rintro ⟨hx0, hx1⟩
      exact hr2 ⟨by linarith, by linarith⟩
    have h2_0 : treeScore fig1Tree2 x 0 = 1 := by rw [fig1Tree2_score, ite_eq_right hr2]; norm_num
    have h2_1 : treeScore fig1Tree2 x 1 = 0 := by rw [fig1Tree2_score, ite_eq_right hr2]; norm_num
    have h3_0 : treeScore fig1Tree3 x 0 = 1 := by
      rw [fig1Tree3_score, ite_eq_right hnot3]; norm_num
    have h3_1 : treeScore fig1Tree3 x 1 = 0 := by
      rw [fig1Tree3_score, ite_eq_right hnot3]; norm_num
    have h1_bounds : treeScore fig1Tree1 x 0 + treeScore fig1Tree1 x 1 = 1 ∧
        0 ≤ treeScore fig1Tree1 x 0 ∧ 0 ≤ treeScore fig1Tree1 x 1 := by
      rw [fig1Tree1_score, fig1Tree1_score]
      by_cases hr1 : ¬ (x 0 ≤ 1) ∧ x 1 ≤ 3
      · rw [ite_eq_left hr1, ite_eq_left hr1]; norm_num
      · rw [ite_eq_right hr1, ite_eq_right hr1]; norm_num
    have hpred : treeEnsemblePredict fig1Ensemble fig1OrigWeights x = 0 := by
      rw [treeEnsemblePredict_apply]
      apply ensemblePredict_eq_of_strict
      intro c hc
      have hc1 : c = 1 := by omega
      subst hc1
      rw [hs0, hs1, h2_0, h3_0, h2_1, h3_1]
      linarith [h1_bounds.1, h1_bounds.2.1, h1_bounds.2.2]
    refine ⟨fun h1 ↦ ?_, fun h ↦ absurd h hr2⟩
    rw [hpred] at h1
    exact absurd (congrArg Fin.val h1) (by decide)

/-- Exact prediction of the pruned Figure 1 ensemble $w = (0, 1, 0)$ at any $x \in \mathbb{R}^2$. -/
theorem fig1Ensemble_prunedPredict_eq_one_iff (x : Fin 2 → ℝ) :
    treeEnsemblePredict fig1Ensemble fig1PrunedWeights x = 1 ↔
      ¬ (x 0 ≤ 2) ∧ x 1 ≤ 2 := by
  have hs0 : ensembleClassScore (fun m ↦ treeScore (fig1Ensemble m)) fig1PrunedWeights x 0 =
      treeScore fig1Tree2 x 0 := by
    rw [ensembleClassScore_apply, sum_fin3]
    simp [fig1Ensemble, fig1PrunedWeights]
  have hs1 : ensembleClassScore (fun m ↦ treeScore (fig1Ensemble m)) fig1PrunedWeights x 1 =
      treeScore fig1Tree2 x 1 := by
    rw [ensembleClassScore_apply, sum_fin3]
    simp [fig1Ensemble, fig1PrunedWeights]
  by_cases hr2 : ¬ (x 0 ≤ 2) ∧ x 1 ≤ 2
  · have hpred : treeEnsemblePredict fig1Ensemble fig1PrunedWeights x = 1 := by
      rw [treeEnsemblePredict_apply]
      apply ensemblePredict_eq_of_strict
      intro c hc
      have hc0 : c = 0 := by omega
      subst hc0
      rw [hs0, hs1, fig1Tree2_score, fig1Tree2_score, ite_eq_left hr2, ite_eq_left hr2]
      norm_num
    exact ⟨fun _ ↦ hr2, fun _ ↦ hpred⟩
  · have hpred : treeEnsemblePredict fig1Ensemble fig1PrunedWeights x = 0 := by
      rw [treeEnsemblePredict_apply]
      apply ensemblePredict_eq_of_strict
      intro c hc
      have hc1 : c = 1 := by omega
      subst hc1
      rw [hs0, hs1, fig1Tree2_score, fig1Tree2_score, ite_eq_right hr2, ite_eq_right hr2]
      norm_num
    refine ⟨fun h1 ↦ ?_, fun h ↦ absurd h hr2⟩
    rw [hpred] at h1
    exact absurd (congrArg Fin.val h1) (by decide)

/-- Global functional identity for Figure 1: removing the first and
third trees yields an ensemble functionally identical to the original three-tree ensemble on all
of $\mathbb{R}^2$. -/
theorem fig1PrunedWeights_isFunctionallyIdentical :
    IsFunctionallyIdentical (fun m ↦ treeScore (fig1Ensemble m))
      fig1OrigWeights fig1PrunedWeights := by
  rw [isFunctionallyIdentical_iff]
  intro x
  by_cases hr2 : ¬ (x 0 ≤ 2) ∧ x 1 ≤ 2
  · have h1 := (fig1Ensemble_prunedPredict_eq_one_iff x).mpr hr2
    have h2 := (fig1Ensemble_origPredict_eq_one_iff x).mpr hr2
    simp only [treeEnsemblePredict_apply] at h1 h2
    exact h1.trans h2.symm
  · have hne1 : treeEnsemblePredict fig1Ensemble fig1PrunedWeights x ≠ 1 := by
      rw [ne_eq, fig1Ensemble_prunedPredict_eq_one_iff]; exact hr2
    have hne2 : treeEnsemblePredict fig1Ensemble fig1OrigWeights x ≠ 1 := by
      rw [ne_eq, fig1Ensemble_origPredict_eq_one_iff]; exact hr2
    have h01 : treeEnsemblePredict fig1Ensemble fig1PrunedWeights x = 0 := by omega
    have h02 : treeEnsemblePredict fig1Ensemble fig1OrigWeights x = 0 := by omega
    simp only [treeEnsemblePredict_apply] at h01 h02
    exact h01.trans h02.symm

/-- Global $\ell_0$ optimality of $w = (0, 1, 0)$ on Figure 1: it achieves
support size $1$, and no zero-tree ensemble is functionally identical. -/
theorem fig1PrunedWeights_isFIPEOptimal :
    IsFIPEOptimal (fun m ↦ treeScore (fig1Ensemble m))
      fig1OrigWeights fig1PrunedWeights := by
  rw [isFIPEOptimal_iff]
  refine ⟨?_, ?_⟩
  · rw [isFIPEFeasible_iff]
    refine ⟨fun m ↦ ?_, fig1PrunedWeights_isFunctionallyIdentical⟩
    fin_cases m <;> norm_num [fig1PrunedWeights]
  · intro w' hw'
    rw [isFIPEFeasible_iff, isFunctionallyIdentical_iff] at hw'
    have hcard_pruned : supportCard fig1PrunedWeights = 1 := by
      classical
      rw [supportCard_def]
      have hset :
          (Finset.univ.filter fun m : Fin 3 ↦ fig1PrunedWeights m ≠ 0) = {1} := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        fin_cases m <;> dsimp [fig1PrunedWeights] <;> norm_num
      rw [hset, Finset.card_singleton]
    rw [hcard_pruned]
    rcases Nat.eq_zero_or_pos (supportCard w') with h0 | hpos
    · exfalso
      have hw0 : ∀ m : Fin 3, w' m = 0 := (supportCard_eq_zero_iff w').mp h0
      let xTest : Fin 2 → ℝ := fun i ↦ if i = 0 then 3 else 1
      have horig1 : treeEnsemblePredict fig1Ensemble fig1OrigWeights xTest = 1 := by
        rw [fig1Ensemble_origPredict_eq_one_iff]
        dsimp [xTest]
        norm_num
      have hzero0 : ensemblePredict (fun m ↦ treeScore (fig1Ensemble m)) w' xTest = 0 := by
        rw [ensemblePredict_apply]
        have hs0 : ∀ c : Fin 2,
            ensembleClassScore (fun m ↦ treeScore (fig1Ensemble m)) w' xTest c = 0 := by
          intro c; simp [ensembleClassScore_apply, hw0]
        have hcongr :
            argmaxClass (ensembleClassScore (fun m ↦ treeScore (fig1Ensemble m)) w' xTest) =
              argmaxClass (fun _ : Fin 2 ↦ (0 : ℝ)) :=
          argmaxClass_congr hs0
        rw [hcongr]
        apply Fin.ext
        have hle := argmaxClass_val_le_of_eq (s := fun _ : Fin 2 ↦ (0 : ℝ)) (c := 0) rfl
        exact Nat.eq_zero_of_le_zero hle
      have heq := hw'.2 xTest
      simp only [treeEnsemblePredict_apply] at horig1
      rw [hzero0, horig1] at heq
      exact absurd (congrArg Fin.val heq) (by decide)
    · exact hpos

/-- Figure 1 demonstrates strict lossless compression from $3$ active trees to $1$ active tree. -/
theorem fig1_witnesses_strict_compression :
    supportCard fig1PrunedWeights < supportCard fig1OrigWeights := by
  classical
  have h1 : supportCard fig1PrunedWeights = 1 := by
    rw [supportCard_def]
    have hset : (Finset.univ.filter fun m : Fin 3 ↦ fig1PrunedWeights m ≠ 0) = {1} := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      fin_cases m <;> dsimp [fig1PrunedWeights] <;> norm_num
    rw [hset, Finset.card_singleton]
  have h3 : supportCard fig1OrigWeights = 3 := by
    rw [supportCard_def]
    have hset :
        (Finset.univ.filter fun m : Fin 3 ↦ fig1OrigWeights m ≠ 0) = Finset.univ := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      norm_num [fig1OrigWeights]
    rw [hset, Finset.card_univ, Fintype.card_fin]
  omega

end Figure1Example

/-! ### Section 2: Joint Multi-Class Non-Vacuity Witness -/

section NonVacuityWitness

/-- Joint non-vacuity witness verifying that on a non-degenerate $3$-class ($C = 3$), $3$-tree
($M = 3$) decision-tree ensemble over $\mathbb{R}^2$, the minimum-size pruning problem
(`IsFIPEOptimal`), finite-set linearized margins (`SatisfiesLinearFiniteMargins`), path-flow
constraints (`SatisfiesTreeFlowConstraints`), continuous threshold consistency
(`SatisfiesContinuousConsistency`), binary feature consistency (`SatisfiesBinaryConsistency`),
and categorical one-hot consistency (`SatisfiesCategoricalConsistency`) are all jointly
inhabited. -/
theorem threeClass_joint_nonvacuity_witness :
    let trees : Fin 3 → TreeClassifier 2 3 := fun m ↦
      (⟨1, fun _ ↦ univariateWeight 0, fun _ ↦ univariateIntercept (m.1 : ℝ), fun _ ↦ 0⟩,
       fun ℓ c ↦ if ℓ = 1 then (if c = ⟨m.1, m.2⟩ then 1 else 0) else (if c = 0 then 1 else 0))
    let α : Fin 3 → ℝ := fun _ ↦ 1
    let D : Finset (Fin 2 → ℝ) := {fun i ↦ if i = 0 then 3 else 0}
    let x0 : Fin 2 → ℝ := fun _ ↦ 0
    (∃ wStar : Fin 3 → ℝ, IsFIPEOptimal (fun m ↦ treeScore (trees m)) α wStar) ∧
      SatisfiesLinearFiniteMargins (fun m ↦ treeScore (trees m)) α D
        (fun i ↦ if i = 0 then 2 else 0) ∧
      SatisfiesTreeFlowConstraints (trees 0).1.depth (treePointFlow (trees 0).1 x0)
        (treePointLam (trees 0).1 x0) ∧
      SatisfiesContinuousConsistency 2
        (continuousThresholdIndicator (fun i ↦ if i = 0 then 0 else 1) (x0 0))
        (fun r ↦ if r = 0 then {0} else ∅) (treePointFlow (trees 0).1 x0) ∧
      SatisfiesBinaryConsistency (x0 1) ∅ (treePointFlow (trees 0).1 x0) ∧
      SatisfiesCategoricalConsistency 3 (categoricalOneHot (0 : Fin 3)) (fun _ ↦ ∅)
        (treePointFlow (trees 0).1 x0) := by
  intro trees α D x0
  have hα : ∀ m : Fin 3, 0 ≤ α m := fun _ ↦ zero_le_one
  refine ⟨exists_isFIPEOptimal (fun m ↦ treeScore (trees m)) hα, ?_, ?_, ?_, ?_, ?_⟩
  · rw [satisfiesLinearFiniteMargins_iff]
    refine ⟨fun m ↦ by fin_cases m <;> norm_num, ?_⟩
    have hscore : ∀ (m : Fin 3) (x : Fin 2 → ℝ) (c : Fin 3),
        treeScore (trees m) x c =
          if x 0 ≤ (m.1 : ℝ) then (if c = ⟨m.1, m.2⟩ then 1 else 0)
          else (if c = 0 then 1 else 0) := by
      intro m x c
      rw [treeScore_apply, ObliqueDecisionTree.routedLeaf_apply]
      change (trees m).2 (ObliqueDecisionTree.routeFrom (trees m).1 1 0 x) c = _
      rw [ObliqueDecisionTree.routeFrom_succ, ObliqueDecisionTree.routeFrom_zero]
      have hw : (trees m).1.weight 0 = univariateWeight 0 := rfl
      have hb : (trees m).1.intercept 0 = univariateIntercept (m.1 : ℝ) := rfl
      rw [hw, hb, routeStep_apply, eval_univariate]
      dsimp only [trees]
      split_ifs <;> simp_all
    have hpred_pt3 : ensemblePredict (fun m ↦ treeScore (trees m)) α
        (fun i : Fin 2 ↦ if i = 0 then 3 else 0) = 0 := by
      apply ensemblePredict_eq_of_strict
      intro c hc
      fin_cases c
      · exact absurd rfl hc
      · simp only [ensembleClassScore_apply, sum_fin3, α]
        rw [hscore, hscore, hscore, hscore, hscore, hscore]
        norm_num
      · simp only [ensembleClassScore_apply, sum_fin3, α]
        rw [hscore, hscore, hscore, hscore, hscore, hscore]
        norm_num
    intro x hx c hc
    rw [Finset.mem_singleton] at hx
    subst hx
    rw [hpred_pt3] at hc ⊢
    fin_cases c
    · exact absurd rfl hc
    · simp only [sum_fin3]
      rw [hscore, hscore, hscore, hscore, hscore, hscore]
      norm_num
    · simp only [sum_fin3]
      rw [hscore, hscore, hscore, hscore, hscore, hscore]
      norm_num
  · exact treePointFlow_satisfiesTreeFlowConstraints (trees 0).1 x0
  · refine continuousConsistency_sound (trees 0).1 0 (fun i ↦ if i = 0 then 0 else 1) ?_ _ ?_ x0
    · intro a b hab
      fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | norm_num
    · intro r v hv
      fin_cases r
      · change v ∈ ({0} : Finset ℕ) at hv
        rw [Finset.mem_singleton] at hv
        subst hv
        exact ⟨rfl, by simp [trees]⟩
      · change v ∈ (∅ : Finset ℕ) at hv
        exact absurd hv (Finset.notMem_empty _)
  · exact binaryConsistency_sound (trees 0).1 1 ∅ (fun _ h ↦ absurd h (Finset.notMem_empty _))
      x0 (Or.inl rfl)
  · refine categoricalConsistency_sound (0 : Fin 3) (fun _ ↦ ∅) (treePointFlow (trees 0).1 x0)
      (fun v ↦ ?_) (fun _ _ h ↦ absurd h (Finset.notMem_empty _))
    simp only [treePointFlow_apply]
    split_ifs <;> norm_num

end NonVacuityWitness

/-! ### Section 3: Non-Strict Separation Counterexample (`sections/4-oracle.tex:18`) -/

section SeparationCounterexample

/-- Concrete counterexample on genuine 2-class decision-tree scores showing that a non-positive
($\le 0$) separation objective for all $c \ne H(x; \alpha)$ across all $x \in \mathbb{R}$ does not
certify functional identity when an exact tie ($= 0$) occurs (`sections/4-oracle.tex:18`):
for a single tree predicting class `1` with original weight $\alpha = (1)$ and pruned weights
$w = (0)$, `pairSeparationObjective h w c (ensemblePredict h α x) x ≤ 0` holds everywhere, yet
$H(x; w) = 0 \ne 1 = H(x; \alpha)$. -/
theorem nonpos_separation_tie_counterexample :
    let h : Fin 1 → (Fin 1 → ℝ) → Fin 2 → ℝ := fun _ _ c ↦ if c = 1 then 1 else 0
    let α : Fin 1 → ℝ := fun _ ↦ 1
    let w : Fin 1 → ℝ := fun _ ↦ 0
    (∀ m x c, h m x c ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ m, 0 ≤ α m) ∧
      (∀ m, 0 ≤ w m) ∧
      (∀ x : Fin 1 → ℝ, ∀ c : Fin 2, c ≠ ensemblePredict h α x →
        pairSeparationObjective h w c (ensemblePredict h α x) x ≤ 0) ∧
      ¬ IsFunctionallyIdentical h α w := by
  intro h α w
  refine ⟨?_, fun _ ↦ zero_le_one, fun _ ↦ le_rfl, ?_, ?_⟩
  · intro _ _ c
    dsimp [h]
    split_ifs <;> simp
  · intro x c _
    simp [pairSeparationObjective_apply, w]
  · rw [isFunctionallyIdentical_iff]
    push Not
    let x0 : Fin 1 → ℝ := fun _ ↦ 0
    refine ⟨x0, ?_⟩
    have hα_pred : ensemblePredict h α x0 = 1 := by
      apply ensemblePredict_eq_of_strict
      intro c hc
      fin_cases c
      · simp [ensembleClassScore_apply, α, h]
      · exact absurd rfl hc
    have hw_pred : ensemblePredict h w x0 = 0 := by
      rw [ensemblePredict_apply]
      have hs0 : ∀ c : Fin 2, ensembleClassScore h w x0 c = 0 := fun c ↦ by
        simp [ensembleClassScore_apply, w]
      rw [argmaxClass_congr hs0]
      apply Fin.ext
      exact Nat.eq_zero_of_le_zero
        (argmaxClass_val_le_of_eq (s := fun _ : Fin 2 ↦ (0 : ℝ)) (c := 0) rfl)
    rw [hα_pred, hw_pred]
    decide

end SeparationCounterexample

end Papers.arxiv_2408_16167

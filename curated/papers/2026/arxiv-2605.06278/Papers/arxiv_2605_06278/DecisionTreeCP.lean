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

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Finset.Max
public import Papers.arxiv_2605_06278.Framework
public import Papers.arxiv_2605_06278.Trees

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constraint-Programming Separation, Feature Discretization, and Coefficient Scaling

Constraint-based separating-sample formulations, exact decision-tree constraint-programming (CP)
model equivalence, finite split-threshold feature discretization, and decimal coefficient scaling
invariance from Section 4 and Appendix C.2–C.4 of Fabian Akkerman, Julien Ferry, Théo Guyard, and
Thibaut Vidal, *PACE: Prune-And-Compress Ensemble Models* (`arXiv:2605.06278v1`).

## Main declarations

- `Papers.arxiv_2605_06278.SatisfiesStrictPairSeparation`,
  `Papers.arxiv_2605_06278.SatisfiesWeakPairSeparation`,
  `Papers.arxiv_2605_06278.strictPairSeparation_sound`,
  `Papers.arxiv_2605_06278.forall_not_strictPairSeparation_iff_optimistic`,
  `Papers.arxiv_2605_06278.forall_not_weakPairSeparation_iff_strict`,
  `Papers.arxiv_2605_06278.separatingSamples_eq_empty_of_forall_not_weakPairSeparation`.
- `Papers.arxiv_2605_06278.treeEnsembleWeights`,
  `Papers.arxiv_2605_06278.IsFullCPSeparationWitness`,
  `Papers.arxiv_2605_06278.exists_isFullCPSeparationWitness_iff`.
- `Papers.arxiv_2605_06278.AxisTree.coordThresholds`,
  `Papers.arxiv_2605_06278.AxisTree.activeLeaf_eq_of_same_cuts`,
  `Papers.arxiv_2605_06278.same_cuts_of_mem_Ioc`,
  `Papers.arxiv_2605_06278.splitRepresentatives`,
  `Papers.arxiv_2605_06278.exists_tree_separation_iff_exists_in_grid`.
- `Papers.arxiv_2605_06278.scaleRound`, `Papers.arxiv_2605_06278.scaleRound_exact_of_decimal`,
  `Papers.arxiv_2605_06278.satisfiesStrictPairSeparation_smul_iff`.

## Source correspondence

- `sections/innerloop.tex`:
  `SatisfiesStrictPairSeparation`, `SatisfiesWeakPairSeparation`, `strictPairSeparation_sound`,
  `forall_not_strictPairSeparation_iff_optimistic`, `forall_not_weakPairSeparation_iff_strict`,
  `separatingSamples_eq_empty_of_forall_not_weakPairSeparation`.
- `sections/supp-oracle.tex`:
  `treeEnsembleWeights`, `IsFullCPSeparationWitness`, `exists_isFullCPSeparationWitness_iff`,
  `AxisTree.coordThresholds`, `AxisTree.activeLeaf_eq_of_same_cuts`, `same_cuts_of_mem_Ioc`,
  `splitRepresentatives`, `exists_tree_separation_iff_exists_in_grid`, `scaleRound`,
  `scaleRound_exact_of_decimal`, `confidenceRegion_smul_eq`, `plausibilityRegion_mul_eq`,
  `satisfiesStrictPairSeparation_smul_iff`, `satisfiesWeakPairSeparation_smul_iff`.

## Formalization Notes

- Under arbitrary tie-breaking selectors `V`, infeasibility of
  `0 < ensembleMargin w x y y₀` certifies
  `IsMajorityVote w x (V₀ x)`, whereas infeasibility of `0 ≤ ensembleMargin w x y y₀` certifies
  `IsStrictMajorityVote w x (V₀ x)` and `𝒮_h(w) = ∅` for every valid selector `V`.
- Under `x_i ≤ a` versus `a < x_i` splits, constant
  routing cells between consecutive split levels `a < a'` are `(a, a']` (`Set.Ioc a a'`) rather
  than `[a, a')`; when new trees enter `curTrees`, `S i` also includes `curTrees` thresholds; for
  real leaf scores `v_y ∈ ℝ₊`, CP score variables lie in `ℝ₊` rather than `ℕ`; and rescaling
  without loss of generality (`sections/supp-oracle.tex`, line 54) holds for exact `10^d` scaling
  (or `scaleRound` on exact `d`-decimal rationals `k / 10^d`).
-/

public section

namespace Papers.arxiv_2605_06278

/-! ### Constraint-based pairwise separation and infeasibility characterizations -/

section PairSeparation
variable {X Y : Type*}

/-- Strict pairwise separation system (`\label{oracleconstr:initial_class}`, and
`sections/supp-oracle.tex`, lines 58–70). -/
def SatisfiesStrictPairSeparation (Xset : Set X) (w₀ w : Learner X Y →₀ ℝ) {T : Type*}
    (forest : Finset T) (b : T → X → ℝ) (η δ : ℝ) (y₀ y : Y) (x : X) : Prop :=
  x ∈ Xset ∧ y ≠ y₀ ∧ (∀ y' : Y, y' ≠ y₀ → η < ensembleMargin w₀ x y₀ y') ∧
    0 < ensembleMargin w x y y₀ ∧ δ ≤ ∑ t ∈ forest, b t x

lemma satisfiesStrictPairSeparation_def (Xset : Set X) (w₀ w : Learner X Y →₀ ℝ) {T : Type*}
    (forest : Finset T) (b : T → X → ℝ) (η δ : ℝ) (y₀ y : Y) (x : X) :
    SatisfiesStrictPairSeparation Xset w₀ w forest b η δ y₀ y x = (x ∈ Xset ∧ y ≠ y₀ ∧
      (∀ y' : Y, y' ≠ y₀ → η < ensembleMargin w₀ x y₀ y') ∧ 0 < ensembleMargin w x y y₀ ∧
        δ ≤ ∑ t ∈ forest, b t x) := by rfl

@[simp] lemma satisfiesStrictPairSeparation_iff {Xset : Set X} {w₀ w : Learner X Y →₀ ℝ}
    {T : Type*} {forest : Finset T} {b : T → X → ℝ} {η δ : ℝ} {y₀ y : Y} {x : X} :
    SatisfiesStrictPairSeparation Xset w₀ w forest b η δ y₀ y x ↔ x ∈ Xset ∧ y ≠ y₀ ∧
      (∀ y' : Y, y' ≠ y₀ → η < ensembleMargin w₀ x y₀ y') ∧ 0 < ensembleMargin w x y y₀ ∧
        δ ≤ ∑ t ∈ forest, b t x := by rfl

/-- Tie-rejecting pairwise separation system replacing `0 < ensembleMargin w x y y₀` by
`0 ≤ ensembleMargin w x y y₀` so that ties between `y` and `y₀` under `w` are also detected. -/
def SatisfiesWeakPairSeparation (Xset : Set X) (w₀ w : Learner X Y →₀ ℝ) {T : Type*}
    (forest : Finset T) (b : T → X → ℝ) (η δ : ℝ) (y₀ y : Y) (x : X) : Prop :=
  x ∈ Xset ∧ y ≠ y₀ ∧ (∀ y' : Y, y' ≠ y₀ → η < ensembleMargin w₀ x y₀ y') ∧
    0 ≤ ensembleMargin w x y y₀ ∧ δ ≤ ∑ t ∈ forest, b t x

lemma satisfiesWeakPairSeparation_def (Xset : Set X) (w₀ w : Learner X Y →₀ ℝ) {T : Type*}
    (forest : Finset T) (b : T → X → ℝ) (η δ : ℝ) (y₀ y : Y) (x : X) :
    SatisfiesWeakPairSeparation Xset w₀ w forest b η δ y₀ y x = (x ∈ Xset ∧ y ≠ y₀ ∧
      (∀ y' : Y, y' ≠ y₀ → η < ensembleMargin w₀ x y₀ y') ∧ 0 ≤ ensembleMargin w x y y₀ ∧
        δ ≤ ∑ t ∈ forest, b t x) := by rfl

@[simp] lemma satisfiesWeakPairSeparation_iff {Xset : Set X} {w₀ w : Learner X Y →₀ ℝ} {T : Type*}
    {forest : Finset T} {b : T → X → ℝ} {η δ : ℝ} {y₀ y : Y} {x : X} :
    SatisfiesWeakPairSeparation Xset w₀ w forest b η δ y₀ y x ↔ x ∈ Xset ∧ y ≠ y₀ ∧
      (∀ y' : Y, y' ≠ y₀ → η < ensembleMargin w₀ x y₀ y') ∧ 0 ≤ ensembleMargin w x y y₀ ∧
        δ ≤ ∑ t ∈ forest, b t x := by rfl

/-- Every strict pairwise separating sample also satisfies weak pairwise separation. -/
theorem SatisfiesStrictPairSeparation.to_weak {Xset : Set X} {w₀ w : Learner X Y →₀ ℝ} {T : Type*}
    {forest : Finset T} {b : T → X → ℝ} {η δ : ℝ} {y₀ y : Y} {x : X}
    (h : SatisfiesStrictPairSeparation Xset w₀ w forest b η δ y₀ y x) :
    SatisfiesWeakPairSeparation Xset w₀ w forest b η δ y₀ y x :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.le, h.2.2.2.2⟩

private lemma selector_eq_of_conf {w₀ : Learner X Y →₀ ℝ} {V₀ : X → Y} {η : ℝ} {x : X} {y₀ : Y}
    (hη : 0 ≤ η) (hV₀ : IsValidSelector w₀ V₀)
    (hconf : ∀ y' : Y, y' ≠ y₀ → η < ensembleMargin w₀ x y₀ y') : V₀ x = y₀ :=
  (isStrictMajorityVote_iff.mpr fun y' hy' ↦ lt_of_le_of_lt hη (hconf y' hy')).selector_eq hV₀

/-- **Soundness of constraint-based separation** (`sections/innerloop.tex`, lines 39–41): for
`η ≥ 0` and valid majority-vote selectors `V₀` and `V`, any solution `x` to the strict separation
system for `(y₀, y)` forces `V₀ x = y₀` and belongs to `separatingSamples`. -/
theorem strictPairSeparation_sound {Xset : Set X} {w₀ w : Learner X Y →₀ ℝ} {V₀ V : X → Y}
    {T : Type*} {forest : Finset T} {b : T → X → ℝ} {η δ : ℝ} {y₀ y : Y} {x : X}
    (hη : 0 ≤ η) (hV₀ : IsValidSelector w₀ V₀) (hV : IsValidSelector w V)
    (hsep : SatisfiesStrictPairSeparation Xset w₀ w forest b η δ y₀ y x) :
    V₀ x = y₀ ∧ x ∈ separatingSamples Xset w₀ V₀ V forest b η δ := by
  rcases hsep with ⟨hx, _, hconf, hmarg, hplaus⟩
  have hV₀_eq : V₀ x = y₀ := selector_eq_of_conf hη hV₀ hconf
  refine ⟨hV₀_eq, mem_separatingSamples_iff.mpr ⟨⟨mem_confidenceRegion_iff.mpr ⟨hx, y₀, hconf⟩,
    mem_plausibilityRegion_iff.mpr ⟨hx, hplaus⟩⟩, fun hV_eq ↦ ?_⟩⟩
  have hle := isMajorityVote_iff.mp (hV_eq.trans hV₀_eq ▸ isValidSelector_iff.mp hV x) y
  rw [ensembleMargin_def] at hmarg; linarith

/-- **Optimistic infeasibility characterization**: for `η ≥ 0` and any valid selector `V₀` of `w₀`,
strict pairwise separation is infeasible for all `y ≠ y₀` iff `V₀ x` is a (weak) majority vote of
`w` across `𝒳_η ∩ 𝒳_δ`. -/
theorem forall_not_strictPairSeparation_iff_optimistic {Xset : Set X} {w₀ w : Learner X Y →₀ ℝ}
    {V₀ : X → Y} {T : Type*} {forest : Finset T} {b : T → X → ℝ} {η δ : ℝ}
    (hη : 0 ≤ η) (hV₀ : IsValidSelector w₀ V₀) :
    (∀ y₀ y : Y, y ≠ y₀ → ¬ ∃ x : X, SatisfiesStrictPairSeparation Xset w₀ w forest b η δ y₀ y x) ↔
      ∀ x ∈ confidenceRegion Xset w₀ η ∩ plausibilityRegion Xset forest b δ,
        IsMajorityVote w x (V₀ x) := by
  constructor
  · intro hno x ⟨hxc, hxp⟩
    obtain ⟨hx, y₀, hconf⟩ := mem_confidenceRegion_iff.mp hxc
    rw [selector_eq_of_conf hη hV₀ hconf, isMajorityVote_iff_forall_margin_nonneg]
    intro y; by_cases hy : y = y₀
    · subst hy; simp
    · by_contra hneg
      exact hno y₀ y hy ⟨x, hx, hy, hconf, by rw [ensembleMargin_skew]; linarith,
        (mem_plausibilityRegion_iff.mp hxp).2⟩
  · intro hmaj y₀ y hy ⟨x, hx, _, hconf, hpos, hplaus⟩
    have hm := selector_eq_of_conf hη hV₀ hconf ▸ hmaj x ⟨mem_confidenceRegion_iff.mpr
      ⟨hx, y₀, hconf⟩, mem_plausibilityRegion_iff.mpr ⟨hx, hplaus⟩⟩
    have hnonneg := isMajorityVote_iff_forall_margin_nonneg.mp hm y
    rw [ensembleMargin_skew] at hpos; linarith

/-- **Strict-margin infeasibility characterization**: for `η ≥ 0` and any valid selector `V₀` of
`w₀`, weak pairwise separation is infeasible for all `y ≠ y₀` iff `V₀ x` is a strict majority vote
of `w` across `𝒳_η ∩ 𝒳_δ`. -/
theorem forall_not_weakPairSeparation_iff_strict {Xset : Set X} {w₀ w : Learner X Y →₀ ℝ}
    {V₀ : X → Y} {T : Type*} {forest : Finset T} {b : T → X → ℝ} {η δ : ℝ}
    (hη : 0 ≤ η) (hV₀ : IsValidSelector w₀ V₀) :
    (∀ y₀ y : Y, y ≠ y₀ → ¬ ∃ x : X, SatisfiesWeakPairSeparation Xset w₀ w forest b η δ y₀ y x) ↔
      ∀ x ∈ confidenceRegion Xset w₀ η ∩ plausibilityRegion Xset forest b δ,
        IsStrictMajorityVote w x (V₀ x) := by
  constructor
  · intro hno x ⟨hxc, hxp⟩
    obtain ⟨hx, y₀, hconf⟩ := mem_confidenceRegion_iff.mp hxc
    rw [selector_eq_of_conf hη hV₀ hconf, isStrictMajorityVote_iff]
    intro y hy; by_contra hle
    exact hno y₀ y hy ⟨x, hx, hy, hconf, by rw [ensembleMargin_skew]; linarith,
      (mem_plausibilityRegion_iff.mp hxp).2⟩
  · intro hstrict y₀ y hy ⟨x, hx, _, hconf, hge, hplaus⟩
    have hs := selector_eq_of_conf hη hV₀ hconf ▸ hstrict x ⟨mem_confidenceRegion_iff.mpr
      ⟨hx, y₀, hconf⟩, mem_plausibilityRegion_iff.mpr ⟨hx, hplaus⟩⟩
    have hpos := isStrictMajorityVote_iff.mp hs y hy
    rw [ensembleMargin_skew] at hge; linarith

/-- **Selector-independent faithfulness certificate**: when weak pairwise separation is infeasible
for all `y ≠ y₀`, `separatingSamples` is empty for every valid selector `V` of `w`. -/
theorem separatingSamples_eq_empty_of_forall_not_weakPairSeparation {Xset : Set X}
    {w₀ w : Learner X Y →₀ ℝ} {V₀ V : X → Y} {T : Type*} {forest : Finset T} {b : T → X → ℝ}
    {η δ : ℝ} (hη : 0 ≤ η) (hV₀ : IsValidSelector w₀ V₀) (hV : IsValidSelector w V)
    (hno : ∀ y₀ y : Y, y ≠ y₀ →
      ¬ ∃ x : X, SatisfiesWeakPairSeparation Xset w₀ w forest b η δ y₀ y x) :
    separatingSamples Xset w₀ V₀ V forest b η δ = ∅ :=
  (faithfulness_guarantee Xset w₀ V₀ V forest b η δ).mpr fun x hx ↦
    (((forall_not_weakPairSeparation_iff_strict hη hV₀).mp hno) x hx).selector_eq hV

end PairSeparation

/-! ### Full decision-tree constraint-programming separation model -/

section FullCPModel
variable {ι Y T : Type*}

/-- Finitely-supported learner weight vector assembled from `trees` and per-tree weights `wt`. -/
noncomputable def treeEnsembleWeights (trees : Finset (TreeLearner ι Y))
    (wt : TreeLearner ι Y → ℝ) : Learner (ι → ℝ) Y →₀ ℝ :=
  ∑ h ∈ trees, Finsupp.single h.toLearner (wt h)

lemma treeEnsembleWeights_def (trees : Finset (TreeLearner ι Y)) (wt : TreeLearner ι Y → ℝ) :
    treeEnsembleWeights trees wt = ∑ h ∈ trees, Finsupp.single h.toLearner (wt h) := by rfl

/-- Weighted class score of `treeEnsembleWeights trees wt` equals the explicit sum over `trees`. -/
theorem ensembleScore_treeEnsembleWeights (trees : Finset (TreeLearner ι Y))
    (wt : TreeLearner ι Y → ℝ) (x : ι → ℝ) (y : Y) :
    ensembleScore (treeEnsembleWeights trees wt) x y =
      ∑ h ∈ trees, wt h * h.toLearner.score x y := by
  classical
  induction trees using Finset.induction_on with
  | empty => simp [treeEnsembleWeights_def]
  | insert h₀ s hh₀ ih =>
    rw [treeEnsembleWeights_def, Finset.sum_insert hh₀, ensembleScore_add, ensembleScore_single,
      ← treeEnsembleWeights_def, ih, Finset.sum_insert hh₀]

/-- Pairwise margin of `treeEnsembleWeights` equals the explicit margin sum over `trees`. -/
theorem ensembleMargin_treeEnsembleWeights (trees : Finset (TreeLearner ι Y))
    (wt : TreeLearner ι Y → ℝ) (x : ι → ℝ) (y₁ y₂ : Y) :
    ensembleMargin (treeEnsembleWeights trees wt) x y₁ y₂ =
      ∑ h ∈ trees, wt h * (h.toLearner.score x y₁ - h.toLearner.score x y₂) := by
  rw [ensembleMargin_def, ensembleScore_treeEnsembleWeights, ensembleScore_treeEnsembleWeights,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Complete CP separation witness (`\label{prob:full-cp-model}`, `sections/supp-oracle.tex`,
lines 72–98) coupling leaf flows and class-score variables for `(y₀, y)` at `x`. -/
def IsFullCPSeparationWitness (Xset : Set (ι → ℝ))
    (initTrees curTrees : Finset (TreeLearner ι Y)) (w₀_tree w_tree : TreeLearner ι Y → ℝ)
    (forest : Finset T) (treeOf : T → AxisTree ι ℝ) (η δ : ℝ) (y₀ y : Y) (x : ι → ℝ)
    (zInit zCur : (h : TreeLearner ι Y) → h.tree.Leaf → ℝ)
    (zPlaus : (t : T) → (treeOf t).Leaf → ℝ) (rInit rCur : TreeLearner ι Y → Y → ℝ) : Prop :=
  x ∈ Xset ∧ y ≠ y₀ ∧
    (∀ y' : Y, y' ≠ y₀ → η < ∑ h ∈ initTrees, w₀_tree h * (rInit h y₀ - rInit h y')) ∧
    0 < (∑ h ∈ curTrees, w_tree h * (rCur h y - rCur h y₀)) ∧
    δ ≤ (∑ t ∈ forest, ∑ v : (treeOf t).Leaf, (treeOf t).leafVal v * zPlaus t v) ∧
    (∀ h ∈ initTrees, h.tree.IsLeafFlow x (zInit h) ∧
      ∀ y' : Y, (∑ v : h.tree.Leaf, h.tree.leafVal v y' * zInit h v) = rInit h y') ∧
    (∀ h ∈ curTrees, h.tree.IsLeafFlow x (zCur h) ∧
      ∀ y' : Y, (∑ v : h.tree.Leaf, h.tree.leafVal v y' * zCur h v) = rCur h y') ∧
    (∀ t ∈ forest, (treeOf t).IsLeafFlow x (zPlaus t))

@[simp]
lemma isFullCPSeparationWitness_iff {Xset : Set (ι → ℝ)}
    {initTrees curTrees : Finset (TreeLearner ι Y)} {w₀_tree w_tree : TreeLearner ι Y → ℝ}
    {forest : Finset T} {treeOf : T → AxisTree ι ℝ} {η δ : ℝ} {y₀ y : Y} {x : ι → ℝ}
    {zInit zCur : (h : TreeLearner ι Y) → h.tree.Leaf → ℝ}
    {zPlaus : (t : T) → (treeOf t).Leaf → ℝ} {rInit rCur : TreeLearner ι Y → Y → ℝ} :
    IsFullCPSeparationWitness Xset initTrees curTrees w₀_tree w_tree forest treeOf η δ y₀ y x
      zInit zCur zPlaus rInit rCur ↔
      x ∈ Xset ∧ y ≠ y₀ ∧
        (∀ y' : Y, y' ≠ y₀ → η < ∑ h ∈ initTrees, w₀_tree h * (rInit h y₀ - rInit h y')) ∧
        0 < (∑ h ∈ curTrees, w_tree h * (rCur h y - rCur h y₀)) ∧
        δ ≤ (∑ t ∈ forest, ∑ v : (treeOf t).Leaf, (treeOf t).leafVal v * zPlaus t v) ∧
        (∀ h ∈ initTrees, h.tree.IsLeafFlow x (zInit h) ∧
          ∀ y' : Y, (∑ v : h.tree.Leaf, h.tree.leafVal v y' * zInit h v) = rInit h y') ∧
        (∀ h ∈ curTrees, h.tree.IsLeafFlow x (zCur h) ∧
          ∀ y' : Y, (∑ v : h.tree.Leaf, h.tree.leafVal v y' * zCur h v) = rCur h y') ∧
        (∀ t ∈ forest, (treeOf t).IsLeafFlow x (zPlaus t)) := by rfl

/-- **Exact CP separation model equivalence** (`\label{prob:full-cp-model}`,
`sections/supp-oracle.tex`, lines 72–98): a CP leaf-flow and class-score witness exists at `x` iff
`x` satisfies the tree-ensemble strict separation system. -/
theorem exists_isFullCPSeparationWitness_iff (Xset : Set (ι → ℝ))
    (initTrees curTrees : Finset (TreeLearner ι Y)) (w₀_tree w_tree : TreeLearner ι Y → ℝ)
    (forest : Finset T) (treeOf : T → AxisTree ι ℝ) (η δ : ℝ) (y₀ y : Y) (x : ι → ℝ) :
    (∃ (zInit zCur : (h : TreeLearner ι Y) → h.tree.Leaf → ℝ)
        (zPlaus : (t : T) → (treeOf t).Leaf → ℝ) (rInit rCur : TreeLearner ι Y → Y → ℝ),
      IsFullCPSeparationWitness Xset initTrees curTrees w₀_tree w_tree forest treeOf η δ y₀ y x
        zInit zCur zPlaus rInit rCur) ↔
      SatisfiesStrictPairSeparation Xset (treeEnsembleWeights initTrees w₀_tree)
        (treeEnsembleWeights curTrees w_tree) forest (fun t x' ↦ (treeOf t).eval x')
        η δ y₀ y x := by
  constructor
  · rintro ⟨zInit, zCur, zPlaus, rInit, rCur, hx, hne, hconf, hcur, hplaus, hfI, hfC, hfP⟩
    have hrI := fun h hh ↦ (TreeLearner.flow_predict_iff h x (rInit h)).mp ⟨zInit h, hfI h hh⟩
    have hrC := fun h hh ↦ (TreeLearner.flow_predict_iff h x (rCur h)).mp ⟨zCur h, hfC h hh⟩
    refine ⟨hx, hne, fun y' hy' ↦ ?_, ?_, hplaus.trans_eq (Finset.sum_congr rfl fun t ht ↦ by
      rw [(treeOf t).sum_mul_eq_of_isLeafFlow (hfP t ht) (treeOf t).leafVal,
        (treeOf t).leafVal_activeLeaf x])⟩
    · rw [ensembleMargin_treeEnsembleWeights]
      exact lt_of_lt_of_eq (hconf y' hy') (Finset.sum_congr rfl fun h hh ↦ by
        rw [hrI h hh y₀, hrI h hh y'])
    · rw [ensembleMargin_treeEnsembleWeights]
      exact lt_of_lt_of_eq hcur (Finset.sum_congr rfl fun h hh ↦ by rw [hrC h hh y, hrC h hh y₀])
  · rintro ⟨hx, hne, hconf, hcur, hplaus⟩
    have hspec : ∀ h : TreeLearner ι Y, ∃ z, h.tree.IsLeafFlow x z ∧
        ∀ y' : Y, (∑ v : h.tree.Leaf, h.tree.leafVal v y' * z v) = h.toLearner.score x y' :=
      fun h ↦ (h.flow_predict_iff x (fun y' ↦ h.toLearner.score x y')).mpr fun _ ↦ rfl
    choose zTree hzTree using hspec
    refine ⟨zTree, zTree, fun t ↦ (treeOf t).activeLeafIndicator x,
      fun h y' ↦ h.toLearner.score x y', fun h y' ↦ h.toLearner.score x y',
      hx, hne, fun y' hy' ↦ by simpa [ensembleMargin_treeEnsembleWeights] using hconf y' hy',
      by simpa [ensembleMargin_treeEnsembleWeights] using hcur, ?_,
      fun h _ ↦ hzTree h, fun h _ ↦ hzTree h,
      fun t _ ↦ ((treeOf t).isLeafFlow_iff_eq_indicator x _).mpr rfl⟩
    refine hplaus.trans_eq (Finset.sum_congr rfl fun t _ ↦ ?_)
    have hz := ((treeOf t).isLeafFlow_iff_eq_indicator x _).mpr rfl
    rw [(treeOf t).sum_mul_eq_of_isLeafFlow hz (treeOf t).leafVal, (treeOf t).leafVal_activeLeaf x]

end FullCPModel

/-! ### Continuous feature discretization -/

namespace AxisTree
section Discretization
variable {ι O : Type*} [DecidableEq ι]

/-- Finite set of split thresholds occurring at coordinate `i` across internal nodes of `t`. -/
noncomputable def coordThresholds : AxisTree ι O → ι → Finset ℝ
  | leaf _, _ => ∅
  | branch j a L R, i =>
      let _ : DecidableEq ℝ := Classical.decEq ℝ
      if j = i then insert a (L.coordThresholds i ∪ R.coordThresholds i)
      else L.coordThresholds i ∪ R.coordThresholds i

@[simp] lemma coordThresholds_leaf (val : O) (i : ι) :
    (leaf val : AxisTree ι O).coordThresholds i = ∅ := by rfl

@[simp] lemma mem_coordThresholds_branch {j i : ι} {a r : ℝ} {L R : AxisTree ι O} :
    r ∈ (branch j a L R).coordThresholds i ↔
      (j = i ∧ r = a) ∨ r ∈ L.coordThresholds i ∨ r ∈ R.coordThresholds i := by
  classical
  by_cases hji : j = i <;> simp [coordThresholds, hji]

/-- Samples agreeing on all coordinate threshold comparisons `x i ≤ a` reach the same leaf. -/
theorem activeLeaf_eq_of_same_cuts {t : AxisTree ι O} {x x' : ι → ℝ}
    (hcuts : ∀ i : ι, ∀ a ∈ t.coordThresholds i, (x i ≤ a ↔ x' i ≤ a)) :
    t.activeLeaf x = t.activeLeaf x' := by
  induction t with
  | leaf _ => rfl
  | branch j a L R ihL ihR =>
    have ha := hcuts j a (mem_coordThresholds_branch.mpr (Or.inl ⟨rfl, rfl⟩))
    have hL : ∀ i : ι, ∀ b ∈ L.coordThresholds i, (x i ≤ b ↔ x' i ≤ b) := fun i b hb ↦
      hcuts i b (mem_coordThresholds_branch.mpr (Or.inr (Or.inl hb)))
    have hR : ∀ i : ι, ∀ b ∈ R.coordThresholds i, (x i ≤ b ↔ x' i ≤ b) := fun i b hb ↦
      hcuts i b (mem_coordThresholds_branch.mpr (Or.inr (Or.inr hb)))
    by_cases hle : x j ≤ a
    · rw [activeLeaf_branch_of_le j a L R hle, activeLeaf_branch_of_le j a L R (ha.mp hle), ihL hL]
    · have hle' : ¬ x' j ≤ a := fun h ↦ hle (ha.mpr h)
      rw [activeLeaf_branch_of_not_le j a L R hle, activeLeaf_branch_of_not_le j a L R hle', ihR hR]

/-- Two samples with identical threshold comparisons on `t` evaluate to the same payload. -/
theorem eval_eq_of_same_cuts {t : AxisTree ι O} {x x' : ι → ℝ}
    (hcuts : ∀ i : ι, ∀ a ∈ t.coordThresholds i, (x i ≤ a ↔ x' i ≤ a)) : t.eval x = t.eval x' := by
  rw [← t.leafVal_activeLeaf x, ← t.leafVal_activeLeaf x', t.activeLeaf_eq_of_same_cuts hcuts]

/-- Two samples with identical threshold comparisons on `t` traverse the same leaf depth. -/
theorem evalDepth_eq_of_same_cuts {t : AxisTree ι O} {x x' : ι → ℝ}
    (hcuts : ∀ i : ι, ∀ a ∈ t.coordThresholds i, (x i ≤ a ↔ x' i ≤ a)) :
    t.evalDepth x = t.evalDepth x' := by
  rw [← t.leafDepth_activeLeaf x, ← t.leafDepth_activeLeaf x', t.activeLeaf_eq_of_same_cuts hcuts]

end Discretization
end AxisTree

section FeatureDiscretization

/-- Consecutive split-interval constancy: any two
coordinates in `(a, a']` with no `s ∈ S` strictly between `a` and `a'` share all `S`-cuts. -/
theorem same_cuts_of_mem_Ioc {S : Finset ℝ} {a a' r₁ r₂ : ℝ}
    (hr₁ : r₁ ∈ Set.Ioc a a') (hr₂ : r₂ ∈ Set.Ioc a a') (hno : ∀ s ∈ S, ¬ (a < s ∧ s < a')) :
    ∀ s ∈ S, (r₁ ≤ s ↔ r₂ ≤ s) := by
  intro s hs
  by_cases hsa : s ≤ a
  · exact ⟨fun h ↦ False.elim ((not_lt_of_ge (h.trans hsa)) hr₁.1),
      fun h ↦ False.elim ((not_lt_of_ge (h.trans hsa)) hr₂.1)⟩
  · have ha's : a' ≤ s := le_of_not_gt fun hsa' ↦ hno s hs ⟨lt_of_not_ge hsa, hsa'⟩
    exact ⟨fun _ ↦ hr₂.2.trans ha's, fun _ ↦ hr₁.2.trans ha's⟩

/-- Finite set of canonical interval representatives for split-threshold set `S`: adjoins
`S.max' h + 1` when `S` is nonempty, and `{0}` when `S = ∅`. -/
noncomputable def splitRepresentatives (S : Finset ℝ) : Finset ℝ :=
  let _ : DecidableEq ℝ := Classical.decEq ℝ
  if h : S.Nonempty then insert (S.max' h + 1) S else {0}

/-- `splitRepresentatives S` is nonempty for every finite threshold set `S`. -/
theorem splitRepresentatives_nonempty (S : Finset ℝ) : (splitRepresentatives S).Nonempty := by
  classical
  by_cases h : S.Nonempty <;> simp [splitRepresentatives, h]

/-- `splitRepresentatives S` contains at most `|S| + 1` discrete candidate values. -/
theorem card_splitRepresentatives_le (S : Finset ℝ) :
    (splitRepresentatives S).card ≤ S.card + 1 := by
  classical
  by_cases h : S.Nonempty
  · simp only [splitRepresentatives, h, ↓reduceDIte]; exact Finset.card_insert_le _ _
  · have hemp : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    subst hemp; simp [splitRepresentatives]

/-- Every real coordinate `r : ℝ` admits a representative `u ∈ splitRepresentatives S` realizing
the exact same threshold comparisons `u ≤ a ↔ r ≤ a` for all `a ∈ S`. -/
theorem exists_mem_splitRepresentatives_same_cuts (S : Finset ℝ) (r : ℝ) :
    ∃ u ∈ splitRepresentatives S, ∀ a ∈ S, (u ≤ a ↔ r ≤ a) := by
  classical
  by_cases hS : S.Nonempty
  · let T : Finset ℝ := S.filter fun a ↦ r ≤ a
    by_cases hT : T.Nonempty
    · have hmem := Finset.mem_filter.mp (Finset.min'_mem T hT)
      exact ⟨T.min' hT, by simp [splitRepresentatives, hS, hmem.1], fun a ha ↦
        ⟨fun hle ↦ hmem.2.trans hle,
          fun hra ↦ Finset.min'_le T a (Finset.mem_filter.mpr ⟨ha, hra⟩)⟩⟩
    · refine ⟨S.max' hS + 1, by simp [splitRepresentatives, hS], fun a ha ↦ ?_⟩
      have hgt : a < S.max' hS + 1 := by linarith [Finset.le_max' S a ha]
      exact ⟨fun hle ↦ False.elim ((not_lt_of_ge hle) hgt),
        fun hra ↦ False.elim (hT ⟨a, Finset.mem_filter.mpr ⟨ha, hra⟩⟩)⟩
  · have hemp : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    subst hemp
    exact ⟨0, by simp [splitRepresentatives], fun _ ha ↦ False.elim (Finset.notMem_empty _ ha)⟩

private lemma ensembleMargin_treeEnsembleWeights_eq_of_same_cuts {ι Y : Type*} [DecidableEq ι]
    {trees : Finset (TreeLearner ι Y)} {wt : TreeLearner ι Y → ℝ} {S : ι → Finset ℝ}
    (hsub : ∀ h ∈ trees, ∀ i : ι, h.tree.coordThresholds i ⊆ S i) {x x' : ι → ℝ}
    (hcuts : ∀ i : ι, ∀ a ∈ S i, (x i ≤ a ↔ x' i ≤ a)) (y₁ y₂ : Y) :
    ensembleMargin (treeEnsembleWeights trees wt) x y₁ y₂ =
      ensembleMargin (treeEnsembleWeights trees wt) x' y₁ y₂ := by
  rw [ensembleMargin_treeEnsembleWeights, ensembleMargin_treeEnsembleWeights]
  refine Finset.sum_congr rfl fun h hh ↦ ?_
  have heval := h.tree.eval_eq_of_same_cuts fun i a ha ↦ hcuts i a (hsub h hh i ha)
  simp [TreeLearner.toLearner_score, heval]

/-- **Exact finite-grid strict separation equivalence**
(`\label{appendix:oracle:encoding-features}`, `sections/supp-oracle.tex`, lines 42–46 and 95):
when `S i` contains all coordinate-`i` split thresholds of `initTrees`, `curTrees`, and `forest`,
continuous strict separation over `ι → ℝ` holds iff it holds on `∏_i splitRepresentatives (S i)`. -/
theorem exists_tree_separation_iff_exists_in_grid {ι Y T : Type*} [DecidableEq ι]
    {initTrees curTrees : Finset (TreeLearner ι Y)} {w₀_tree w_tree : TreeLearner ι Y → ℝ}
    {forest : Finset T} {treeOf : T → AxisTree ι ℝ} {S : ι → Finset ℝ}
    (hInit : ∀ h ∈ initTrees, ∀ i : ι, h.tree.coordThresholds i ⊆ S i)
    (hCur : ∀ h ∈ curTrees, ∀ i : ι, h.tree.coordThresholds i ⊆ S i)
    (hPlaus : ∀ t ∈ forest, ∀ i : ι, (treeOf t).coordThresholds i ⊆ S i) (η δ : ℝ) (y₀ y : Y) :
    (∃ x : ι → ℝ, SatisfiesStrictPairSeparation Set.univ (treeEnsembleWeights initTrees w₀_tree)
        (treeEnsembleWeights curTrees w_tree) forest (fun t x' ↦ (treeOf t).eval x') η δ y₀ y x) ↔
      ∃ x : ι → ℝ, (∀ i : ι, x i ∈ splitRepresentatives (S i)) ∧
        SatisfiesStrictPairSeparation Set.univ (treeEnsembleWeights initTrees w₀_tree)
          (treeEnsembleWeights curTrees w_tree) forest (fun t x' ↦ (treeOf t).eval x')
          η δ y₀ y x := by
  refine ⟨fun ⟨x, _, hne, hconf, hcur, hplaus⟩ ↦ ?_, fun ⟨x, _, hsep⟩ ↦ ⟨x, hsep⟩⟩
  choose x' hx'_mem hx'_cuts using fun i : ι ↦ exists_mem_splitRepresentatives_same_cuts (S i) (x i)
  have hsymm : ∀ i : ι, ∀ a ∈ S i, (x i ≤ a ↔ x' i ≤ a) := fun i a ha ↦ (hx'_cuts i a ha).symm
  exact ⟨x', hx'_mem, Set.mem_univ x', hne, fun y' hy' ↦
      (ensembleMargin_treeEnsembleWeights_eq_of_same_cuts hInit hsymm y₀ y') ▸ hconf y' hy',
    (ensembleMargin_treeEnsembleWeights_eq_of_same_cuts hCur hsymm y y₀) ▸ hcur,
    hplaus.trans_eq (Finset.sum_congr rfl fun t ht ↦
      (treeOf t).eval_eq_of_same_cuts fun i a ha ↦ hsymm i a (hPlaus t ht i ha))⟩

/-- **Exact finite-grid weak separation equivalence**: continuous tie-rejecting separation over
`ι → ℝ` likewise reduces without loss of accuracy to `∏_i splitRepresentatives (S i)`. -/
theorem exists_weak_tree_separation_iff_exists_in_grid {ι Y T : Type*} [DecidableEq ι]
    {initTrees curTrees : Finset (TreeLearner ι Y)} {w₀_tree w_tree : TreeLearner ι Y → ℝ}
    {forest : Finset T} {treeOf : T → AxisTree ι ℝ} {S : ι → Finset ℝ}
    (hInit : ∀ h ∈ initTrees, ∀ i : ι, h.tree.coordThresholds i ⊆ S i)
    (hCur : ∀ h ∈ curTrees, ∀ i : ι, h.tree.coordThresholds i ⊆ S i)
    (hPlaus : ∀ t ∈ forest, ∀ i : ι, (treeOf t).coordThresholds i ⊆ S i) (η δ : ℝ) (y₀ y : Y) :
    (∃ x : ι → ℝ, SatisfiesWeakPairSeparation Set.univ (treeEnsembleWeights initTrees w₀_tree)
        (treeEnsembleWeights curTrees w_tree) forest (fun t x' ↦ (treeOf t).eval x') η δ y₀ y x) ↔
      ∃ x : ι → ℝ, (∀ i : ι, x i ∈ splitRepresentatives (S i)) ∧
        SatisfiesWeakPairSeparation Set.univ (treeEnsembleWeights initTrees w₀_tree)
          (treeEnsembleWeights curTrees w_tree) forest (fun t x' ↦ (treeOf t).eval x')
          η δ y₀ y x := by
  refine ⟨fun ⟨x, _, hne, hconf, hcur, hplaus⟩ ↦ ?_, fun ⟨x, _, hsep⟩ ↦ ⟨x, hsep⟩⟩
  choose x' hx'_mem hx'_cuts using fun i : ι ↦ exists_mem_splitRepresentatives_same_cuts (S i) (x i)
  have hsymm : ∀ i : ι, ∀ a ∈ S i, (x i ≤ a ↔ x' i ≤ a) := fun i a ha ↦ (hx'_cuts i a ha).symm
  exact ⟨x', hx'_mem, Set.mem_univ x', hne, fun y' hy' ↦
      (ensembleMargin_treeEnsembleWeights_eq_of_same_cuts hInit hsymm y₀ y') ▸ hconf y' hy',
    (ensembleMargin_treeEnsembleWeights_eq_of_same_cuts hCur hsymm y y₀) ▸ hcur,
    hplaus.trans_eq (Finset.sum_congr rfl fun t ht ↦
      (treeOf t).eval_eq_of_same_cuts fun i a ha ↦ hsymm i a (hPlaus t ht i ha))⟩

end FeatureDiscretization

/-! ### Continuous coefficient scaling and positive rescaling invariance -/

section CoefficientScaling
variable {X Y : Type*}

/-- Nearest-integer decimal scaling `⌊α · 10^d + 1/2⌋`
(`\label{appendix:oracle:encoding-coefficients}`, `sections/supp-oracle.tex`, line 52). -/
noncomputable def scaleRound (d : ℕ) (α : ℝ) : ℤ := ⌊α * (10 : ℝ) ^ d + 1 / 2⌋

lemma scaleRound_def (d : ℕ) (α : ℝ) : scaleRound d α = ⌊α * (10 : ℝ) ^ d + 1 / 2⌋ := by rfl

/-- Exact recovery of `d`-decimal rationals `k / 10^d` under `scaleRound d`. -/
theorem scaleRound_exact_of_decimal (d : ℕ) (k : ℤ) :
    scaleRound d ((k : ℝ) / (10 : ℝ) ^ d) = k := by
  have hpow : ((10 : ℝ) ^ d) ≠ 0 := by positivity
  rw [scaleRound_def, div_mul_cancel₀ _ hpow, Int.floor_eq_iff]; constructor <;> linarith

/-- Positive rescaling invariance of `confidenceRegion` (`sections/supp-oracle.tex`, line 54). -/
theorem confidenceRegion_smul_eq {Xset : Set X} (w₀ : Learner X Y →₀ ℝ) (η : ℝ) {c : ℝ}
    (hc : 0 < c) : confidenceRegion Xset (c • w₀) (c * η) = confidenceRegion Xset w₀ η := by
  ext x; simp only [mem_confidenceRegion_iff, ensembleMargin_smul, mul_lt_mul_iff_right₀ hc]

/-- Positive rescaling invariance of `plausibilityRegion` (`sections/supp-oracle.tex`, line 54). -/
theorem plausibilityRegion_mul_eq (Xset : Set X) {T : Type*} (forest : Finset T) (b : T → X → ℝ)
    (δ : ℝ) {c : ℝ} (hc : 0 < c) :
    plausibilityRegion Xset forest (fun t x ↦ c * b t x) (c * δ) =
      plausibilityRegion Xset forest b δ := by
  ext x; simp only [mem_plausibilityRegion_iff, ← Finset.mul_sum, mul_le_mul_iff_right₀ hc]

/-- Positive rescaling invariance of `SatisfiesStrictPairSeparation`. -/
theorem satisfiesStrictPairSeparation_smul_iff {Xset : Set X} {w₀ w : Learner X Y →₀ ℝ}
    {T : Type*} {forest : Finset T} {b : T → X → ℝ} {η δ : ℝ} {y₀ y : Y} {x : X} {c : ℝ}
    (hc : 0 < c) :
    SatisfiesStrictPairSeparation Xset (c • w₀) (c • w) forest (fun t x' ↦ c * b t x')
      (c * η) (c * δ) y₀ y x ↔ SatisfiesStrictPairSeparation Xset w₀ w forest b η δ y₀ y x := by
  simp only [satisfiesStrictPairSeparation_iff, ensembleMargin_smul, ← Finset.mul_sum,
    mul_lt_mul_iff_right₀ hc, mul_pos_iff_of_pos_left hc, mul_le_mul_iff_right₀ hc]

/-- Positive rescaling invariance of `SatisfiesWeakPairSeparation`. -/
theorem satisfiesWeakPairSeparation_smul_iff {Xset : Set X} {w₀ w : Learner X Y →₀ ℝ}
    {T : Type*} {forest : Finset T} {b : T → X → ℝ} {η δ : ℝ} {y₀ y : Y} {x : X} {c : ℝ}
    (hc : 0 < c) :
    SatisfiesWeakPairSeparation Xset (c • w₀) (c • w) forest (fun t x' ↦ c * b t x')
      (c * η) (c * δ) y₀ y x ↔ SatisfiesWeakPairSeparation Xset w₀ w forest b η δ y₀ y x := by
  simp only [satisfiesWeakPairSeparation_iff, ensembleMargin_smul, ← Finset.mul_sum,
    mul_lt_mul_iff_right₀ hc, mul_nonneg_iff_of_pos_left hc, mul_le_mul_iff_right₀ hc]

/-- Decimal `10^d` rescaling invariance of `confidenceRegion`. -/
theorem confidenceRegion_decimalScale_eq (d : ℕ) (Xset : Set X) (w₀ : Learner X Y →₀ ℝ) (η : ℝ) :
    confidenceRegion Xset (((10 : ℝ) ^ d) • w₀) ((10 : ℝ) ^ d * η) = confidenceRegion Xset w₀ η :=
  confidenceRegion_smul_eq w₀ η (by positivity)

/-- Decimal `10^d` rescaling invariance of `plausibilityRegion`. -/
theorem plausibilityRegion_decimalScale_eq (d : ℕ) (Xset : Set X) {T : Type*} (forest : Finset T)
    (b : T → X → ℝ) (δ : ℝ) :
    plausibilityRegion Xset forest (fun t x ↦ (10 : ℝ) ^ d * b t x) ((10 : ℝ) ^ d * δ) =
      plausibilityRegion Xset forest b δ :=
  plausibilityRegion_mul_eq Xset forest b δ (by positivity)

/-- Decimal `10^d` rescaling invariance of `SatisfiesStrictPairSeparation`. -/
theorem satisfiesStrictPairSeparation_decimalScale_iff (d : ℕ) {Xset : Set X}
    {w₀ w : Learner X Y →₀ ℝ} {T : Type*} {forest : Finset T} {b : T → X → ℝ} {η δ : ℝ}
    {y₀ y : Y} {x : X} :
    SatisfiesStrictPairSeparation Xset (((10 : ℝ) ^ d) • w₀) (((10 : ℝ) ^ d) • w) forest
      (fun t x' ↦ (10 : ℝ) ^ d * b t x') ((10 : ℝ) ^ d * η) ((10 : ℝ) ^ d * δ) y₀ y x ↔
      SatisfiesStrictPairSeparation Xset w₀ w forest b η δ y₀ y x :=
  satisfiesStrictPairSeparation_smul_iff (by positivity)

/-- Decimal `10^d` rescaling invariance of `SatisfiesWeakPairSeparation`. -/
theorem satisfiesWeakPairSeparation_decimalScale_iff (d : ℕ) {Xset : Set X}
    {w₀ w : Learner X Y →₀ ℝ} {T : Type*} {forest : Finset T} {b : T → X → ℝ} {η δ : ℝ}
    {y₀ y : Y} {x : X} :
    SatisfiesWeakPairSeparation Xset (((10 : ℝ) ^ d) • w₀) (((10 : ℝ) ^ d) • w) forest
      (fun t x' ↦ (10 : ℝ) ^ d * b t x') ((10 : ℝ) ^ d * η) ((10 : ℝ) ^ d * δ) y₀ y x ↔
      SatisfiesWeakPairSeparation Xset w₀ w forest b η δ y₀ y x :=
  satisfiesWeakPairSeparation_smul_iff (by positivity)

end CoefficientScaling
end Papers.arxiv_2605_06278

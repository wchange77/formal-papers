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

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2605_06278.ColumnGeneration
public import Papers.arxiv_2605_06278.DecisionTreeCP
public import Papers.arxiv_2605_06278.IsolationForest

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# End-to-End Two-Phase PACE Pipeline Guarantees and 2D Decision-Tree Witness

End-to-end synthesis of the two-phase Prune-And-Compress Ensemble (`PACE`) pipeline from Sections
2–5 (`\label{sec:framework}`, Result 2) of Fabian
Akkerman, Julien Ferry, Théo Guyard, and Thibaut Vidal, *PACE: Prune-And-Compress Ensemble Models*
(`arXiv:2605.06278v1`).

## Main declarations

- `IsL0PruningOptimal.coe_l0Norm_eq`, `insert_separatingSample_subset_confidenceRegion`,
  `initial_ensemble_isL0PruningFeasible`, `initial_ensemble_l0_and_l1_feasible`,
  `initial_ensemble_exists_primal_dual_optimal` (in `Papers.arxiv_2605_06278`).
- `pace_two_phase_guarantees`, `pace_global_faithfulness_at_zero`, `pace2DTarget`, `pace2DTree₁`,
  `pace2DTree₂`, `pace2DTree₃`, `pace2DTreeStar`, `pace2DIsoTree`, `pace_2d_decision_tree_witness`.

## Source correspondence & errata

- `sections/framework.tex` & `figures/backbone.tex` (`\label{prob:l0}`,
  lines 18–82), and `sections/experiments.tex` (Result 2, lines 29–31).
- See `README.md#formalization-notes` for pricing and tie-rejecting CP
  separation (`SatisfiesWeakPairSeparation`) notes from `ColumnGeneration` and `DecisionTreeCP`.
-/

public section
open scoped ENNReal Matrix
namespace Papers.arxiv_2605_06278
open LinearProgramming

/-! ### Initial-ensemble feasibility, inner-loop sample invariant, and optimal attainment -/

section InitialEnsembleFeasibility
variable {X Y : Type*}

/-- Every optimal solution `w` of Problem `(P)` achieves extended support size
`(l0Norm w : ℕ∞) = l0OptimalValue Xo y₀ ens`. -/
theorem IsL0PruningOptimal.coe_l0Norm_eq {Xo : Set X} {y₀ : X → Y} {ens : Set (Learner X Y)}
    {w : Learner X Y →₀ ℝ} (hw : IsL0PruningOptimal Xo y₀ ens w) :
    (l0Norm w : ℕ∞) = l0OptimalValue Xo y₀ ens := by
  obtain ⟨hwf, hwmin⟩ := isL0PruningOptimal_iff.mp hw
  rw [l0OptimalValue_def]
  exact le_antisymm (le_sInf fun _ ⟨w', hw', hEq⟩ ↦ hEq ▸ Nat.cast_le.mpr (hwmin w' hw'))
    (sInf_le ⟨w, hwf, rfl⟩)

/-- Inner-loop sample-augmentation invariant (`figures/backbone.tex`, lines 18–25): adding any
separating sample `x ∈ 𝒮_h(w)` to `Xo ⊆ 𝒳_η` preserves inclusion in `𝒳_η`. -/
theorem insert_separatingSample_subset_confidenceRegion {Xset Xo : Set X}
    {w₀ : Learner X Y →₀ ℝ} {V₀ V : X → Y} {T : Type*} {forest : Finset T} {b : T → X → ℝ}
    {η δ : ℝ} {x : X} (hXo : Xo ⊆ confidenceRegion Xset w₀ η)
    (hx : x ∈ separatingSamples Xset w₀ V₀ V forest b η δ) :
    insert x Xo ⊆ confidenceRegion Xset w₀ η :=
  Set.insert_subset (mem_separatingSamples_iff.mp hx).1.1 hXo

/-- Whenever `Xo ⊆ 𝒳_η` with `η ≥ 0` and `ens₀ ⊆ ens`, the initial ensemble weight vector `w₀` is
automatically feasible for Problem `(P)` on `ens`. -/
theorem initial_ensemble_isL0PruningFeasible {Xset Xo : Set X} {w₀ : Learner X Y →₀ ℝ}
    {V₀ : X → Y} {ens₀ ens : Set (Learner X Y)} {η : ℝ} (hens : ens₀ ⊆ ens)
    (hw₀ : IsSupportedNonneg ens₀ w₀) (hV₀ : IsValidSelector w₀ V₀) (hη : 0 ≤ η)
    (hXo : Xo ⊆ confidenceRegion Xset w₀ η) : IsL0PruningFeasible Xo V₀ ens w₀ := by
  refine isL0PruningFeasible_iff.mpr ⟨hw₀.mono hens, isStrictFaithfulOn_iff.mpr fun x hx ↦
    isStrictMajorityVote_iff.mpr fun y hy ↦ ?_⟩
  have hmem : x ∈ {x' ∈ Xset | ∀ y' : Y, y' ≠ V₀ x' → η < ensembleMargin w₀ x' (V₀ x') y'} := by
    rw [← confidenceRegion_eq_with_selector hη hV₀]; exact hXo hx
  exact lt_of_le_of_lt hη (hmem.2 y hy)

/-- **Automatic `ℓ₀` and `ℓ₁` feasibility and `ℓ₀` attainment along PACE**
(`sections/framework.tex`, `figures/backbone.tex`): on any finite sample set `Xo ⊆ 𝒳_η` (`η ≥ 0`)
and `ens ⊇ ens₀` over finite label space `Y`, `w₀` is `(P)`-feasible, `(R)` is feasible
(`l1OptimalValue < ⊤`), and `(P)` attains its optimal `ℓ₀` value. -/
theorem initial_ensemble_l0_and_l1_feasible [Finite Y] {Xset : Set X} {Xo : Finset X}
    {w₀ : Learner X Y →₀ ℝ} {V₀ : X → Y} {ens₀ ens : Set (Learner X Y)} {η : ℝ}
    (hens : ens₀ ⊆ ens) (hw₀ : IsSupportedNonneg ens₀ w₀) (hV₀ : IsValidSelector w₀ V₀)
    (hη : 0 ≤ η) (hXo : (Xo : Set X) ⊆ confidenceRegion Xset w₀ η) :
    IsL0PruningFeasible (Xo : Set X) V₀ ens w₀ ∧ (∃ w, IsL1RelaxationFeasible (↑Xo) V₀ ens w) ∧
      l1OptimalValue (↑Xo) V₀ ens < ⊤ ∧
      ∃ wOpt, IsL0PruningOptimal (↑Xo) V₀ ens wOpt ∧
        (l0Norm wOpt : ℕ∞) = l0OptimalValue (↑Xo) V₀ ens := by
  have hl0 := initial_ensemble_isL0PruningFeasible hens hw₀ hV₀ hη hXo
  obtain ⟨w₁, hw₁, _⟩ := exists_isL1RelaxationFeasible_same_l0Norm hl0
  exact ⟨hl0, ⟨w₁, hw₁⟩, l1OptimalValue_lt_top_iff.mpr ⟨w₁, hw₁⟩,
    exists_isL0PruningOptimal_of_feasible ⟨w₀, hl0⟩⟩

/-- **Primal and dual LP attainment for finite PACE master ensembles**: whenever `Xo ⊆ 𝒳_η`
(`η ≥ 0`) and `ens₀ ⊆ ↑ens`, the master LP on `ens` admits both an optimal
primal weight vector `wStar` and an optimal dual vector `vStar` with zero duality gap. -/
theorem initial_ensemble_exists_primal_dual_optimal [Fintype Y] [DecidableEq Y] {Xset : Set X}
    {Xo : Finset X} {w₀ : Learner X Y →₀ ℝ} {V₀ : X → Y} {ens₀ : Set (Learner X Y)}
    {ens : Finset (Learner X Y)} {η : ℝ} (hens : ens₀ ⊆ (ens : Set (Learner X Y)))
    (hw₀ : IsSupportedNonneg ens₀ w₀) (hV₀ : IsValidSelector w₀ V₀) (hη : 0 ≤ η)
    (hXo : (Xo : Set X) ⊆ confidenceRegion Xset w₀ η) :
    ∃ (wStar : Learner X Y →₀ ℝ) (vStar : ActiveConstraint Xo Y V₀ → ℝ),
      IsL1RelaxationOptimal (↑Xo) V₀ (↑ens) wStar ∧
        IsIneqDualOptimal (ensembleLPMatrix Xo V₀ ens) 1 1 vStar ∧ 1 ⬝ᵥ vStar = l1Norm wStar ∧
        ENNReal.ofReal (1 ⬝ᵥ vStar) = l1OptimalValue (↑Xo) V₀ (↑ens) :=
  exists_l1RelaxationOptimal_and_dualOptimal_of_feasible
    (initial_ensemble_l0_and_l1_feasible hens hw₀ hV₀ hη hXo).2.1

end InitialEnsembleFeasibility

/-! ### End-to-end two-phase PACE pipeline guarantees -/

section TwoPhasePipeline
variable {ι Y : Type*}

/-- **End-to-End Two-Phase PACE Guarantees** (`sections/framework.tex`, lines 18–76,
`figures/backbone.tex`): starting from an initial ensemble `(ens₀, w₀)` with valid selector `V₀`
and active sample set `Xo₁ ⊆ Xo₂ ⊆ 𝒳_η`, once Phase-1 column generation on `Xo₁` stops at
`ens ⊇ ens₀` with dual optimum `vStar` (`learnerReducedCost ≥ 0` on `family ⊇ ens`) and Phase-2
`ℓ₀` pruning on `Xo₂` yields optimal `wFinal` on `ens` with tie-free CP separation infeasible for
all `y ≠ y₀`, we obtain `ℓ(ens) = ℓ(family)` and `ℒ(ens) = ∅` on `Xo₁`,
`‖wFinal‖₀ ≤ l0OptimalValue Xo₂ V₀ ens₀ ≤ ‖w₀‖₀`, and `𝒮_h(wFinal) = ∅` with `V = V₀` across
`𝒳_η ∩ 𝒳_δ`. -/
theorem pace_two_phase_guarantees [Fintype Y] [DecidableEq Y] {Xset : Set (ι → ℝ)}
    {ens₀ ens : Finset (Learner (ι → ℝ) Y)} {family : Set (Learner (ι → ℝ) Y)}
    {w₀ : Learner (ι → ℝ) Y →₀ ℝ} {V₀ : (ι → ℝ) → Y} {forest : Finset (IsolationTree ι)}
    {η δ : ℝ} {Xo₁ : Finset (ι → ℝ)} {vStar : ActiveConstraint Xo₁ Y V₀ → ℝ}
    {Xo₂ : Finset (ι → ℝ)} {wFinal : Learner (ι → ℝ) Y →₀ ℝ} {V : (ι → ℝ) → Y}
    (hens₀ : ens₀ ⊆ ens) (hens : (ens : Set (Learner (ι → ℝ) Y)) ⊆ family)
    (hw₀ : IsSupportedNonneg (↑ens₀) w₀) (hV₀ : IsValidSelector w₀ V₀) (hη : 0 ≤ η)
    (hXo₁₂ : Xo₁ ⊆ Xo₂) (hXo₂ : (Xo₂ : Set (ι → ℝ)) ⊆ confidenceRegion Xset w₀ η)
    (hvStar : IsIneqDualOptimal (ensembleLPMatrix Xo₁ V₀ ens) 1 1 vStar)
    (hrc : ∀ h ∈ family, 0 ≤ learnerReducedCost Xo₁ V₀ vStar h)
    (hwFinal : IsL0PruningOptimal (↑Xo₂) V₀ (↑ens) wFinal) (hV : IsValidSelector wFinal V)
    (hsep : ∀ y₀ y : Y, y ≠ y₀ → ¬ ∃ x : ι → ℝ,
      SatisfiesWeakPairSeparation Xset w₀ wFinal forest
        IsolationTree.plausibilityScore η δ y₀ y x) :
    (l1OptimalValue (↑Xo₁) V₀ (↑ens) < ⊤ ∧
      l1OptimalValue (↑Xo₁) V₀ (↑ens) = l1OptimalValue (↑Xo₁) V₀ family) ∧
      improvingLearnerSet (↑Xo₁) V₀ family (↑ens) = ∅ ∧
      ((l0Norm wFinal : ℕ∞) ≤ l0OptimalValue (↑Xo₂) V₀ (↑ens₀) ∧
        l0OptimalValue (↑Xo₂) V₀ (↑ens₀) ≤ (l0Norm w₀ : ℕ∞)) ∧
      (separatingSamples Xset w₀ V₀ V forest IsolationTree.plausibilityScore η δ = ∅ ∧
        ∀ x ∈ confidenceRegion Xset w₀ η ∩
            plausibilityRegion Xset forest IsolationTree.plausibilityScore δ, V x = V₀ x) := by
  have hXo₁ : (Xo₁ : Set (ι → ℝ)) ⊆ confidenceRegion Xset w₀ η :=
    (Finset.coe_subset.mpr hXo₁₂).trans hXo₂
  have hl1_lt : l1OptimalValue (↑Xo₁) V₀ (↑ens) < ⊤ :=
    (initial_ensemble_l0_and_l1_feasible (Finset.coe_subset.mpr hens₀) hw₀ hV₀ hη hXo₁).2.2.1
  have hw₀_feas₂ : IsL0PruningFeasible (↑Xo₂) V₀ (↑ens₀) w₀ :=
    initial_ensemble_isL0PruningFeasible Set.Subset.rfl hw₀ hV₀ hη hXo₂
  have hl0_le : l0OptimalValue (↑Xo₂) V₀ (↑ens₀) ≤ (l0Norm w₀ : ℕ∞) := by
    rw [l0OptimalValue_def]; exact sInf_le ⟨w₀, hw₀_feas₂, rfl⟩
  obtain ⟨hl1, himp⟩ := pricing_stopping_of_reducedCost_nonneg hens hvStar hrc
  have hemp := separatingSamples_eq_empty_of_forall_not_weakPairSeparation hη hV₀ hV hsep
  exact ⟨⟨hl1_lt, hl1⟩, himp,
    ⟨hwFinal.coe_l0Norm_eq.trans_le (l0OptimalValue_anti (Finset.coe_subset.mpr hens₀)), hl0_le⟩,
    hemp, (faithfulness_guarantee Xset w₀ V₀ V forest IsolationTree.plausibilityScore η δ).mp hemp⟩

/-- Full-space faithfulness at `η = 0, δ = 0` (`sections/framework.tex`, line 75): when `w₀` is
tie-free on `Xset`, `𝒳_0 ∩ 𝒳_{δ=0} = Xset` and `𝒮_h(w) = ∅ ↔ ∀ x ∈ Xset, V x = V₀ x`. -/
theorem pace_global_faithfulness_at_zero {Xset : Set (ι → ℝ)} {w₀ : Learner (ι → ℝ) Y →₀ ℝ}
    {V₀ V : (ι → ℝ) → Y} {forest : Finset (IsolationTree ι)}
    (hstrict : ∀ x ∈ Xset, ∃ y₀ : Y, IsStrictMajorityVote w₀ x y₀) :
    confidenceRegion Xset w₀ 0 ∩
        plausibilityRegion Xset forest IsolationTree.plausibilityScore 0 = Xset ∧
      (separatingSamples Xset w₀ V₀ V forest IsolationTree.plausibilityScore 0 0 = ∅ ↔
        ∀ x ∈ Xset, V x = V₀ x) := by
  have hreg : confidenceRegion Xset w₀ 0 ∩
      plausibilityRegion Xset forest IsolationTree.plausibilityScore 0 = Xset := by
    rw [confidenceRegion_zero_eq.mpr hstrict, plausibilityRegion_isolation_zero_eq, Set.inter_self]
  exact ⟨hreg, (faithfulness_guarantee Xset w₀ V₀ V forest _ 0 0).trans (by rw [hreg])⟩

end TwoPhasePipeline

/-! ### Non-degenerate 2D decision-tree witness (`Fin 2 → ℝ`, `Bool`) -/

section TwoDimensionalWitness

private def boolOneHot (b y : Bool) : ℝ := if y = b then 1 else 0
private lemma boolOneHot_nonneg (b y : Bool) : 0 ≤ boolOneHot b y := by
  by_cases h : y = b <;> simp [boolOneHot, h]
private lemma leafVal_nonneg_of_eval_nonneg {ι Y : Type*} {t : AxisTree ι (Y → ℝ)}
    (hreach : ∀ v : t.Leaf, ∃ x : ι → ℝ, t.ReachesLeaf x v)
    (heval : ∀ (x : ι → ℝ) (y : Y), 0 ≤ t.eval x y) (v : t.Leaf) (y : Y) : 0 ≤ t.leafVal v y := by
  obtain ⟨x, hx⟩ := hreach v
  rw [AxisTree.eq_activeLeaf_of_reachesLeaf hx, AxisTree.leafVal_activeLeaf]; exact heval x y
private noncomputable def quadAxisTree (bLL bRL bLU bRU : Bool) : AxisTree (Fin 2) (Bool → ℝ) :=
  AxisTree.branch 0 0
    (AxisTree.branch 1 (1 / 2) (AxisTree.leaf (boolOneHot bLL)) (AxisTree.leaf (boolOneHot bLU)))
    (AxisTree.branch 1 (1 / 2) (AxisTree.leaf (boolOneHot bRL)) (AxisTree.leaf (boolOneHot bRU)))
private noncomputable def quadTreeLearner (bLL bRL bLU bRU : Bool) : TreeLearner (Fin 2) Bool where
  tree := quadAxisTree bLL bRL bLU bRU
  leafScore_nonneg := leafVal_nonneg_of_eval_nonneg
    (fun v ↦ by
      rcases v with ((u | u) | (u | u))
      · exact ⟨![0, 0], (AxisTree.reachesLeaf_branch_inl ..).mpr ⟨by norm_num,
          (AxisTree.reachesLeaf_branch_inl ..).mpr ⟨by norm_num, AxisTree.reachesLeaf_leaf _ _ u⟩⟩⟩
      · exact ⟨![0, 1], (AxisTree.reachesLeaf_branch_inl ..).mpr ⟨by norm_num,
          (AxisTree.reachesLeaf_branch_inr ..).mpr ⟨by norm_num, AxisTree.reachesLeaf_leaf _ _ u⟩⟩⟩
      · exact ⟨![1, 0], (AxisTree.reachesLeaf_branch_inr ..).mpr ⟨by norm_num,
          (AxisTree.reachesLeaf_branch_inl ..).mpr ⟨by norm_num, AxisTree.reachesLeaf_leaf _ _ u⟩⟩⟩
      · exact ⟨![1, 1], (AxisTree.reachesLeaf_branch_inr ..).mpr ⟨by norm_num,
          (AxisTree.reachesLeaf_branch_inr ..).mpr ⟨by norm_num, AxisTree.reachesLeaf_leaf _ _ u⟩⟩⟩)
    (fun _ y ↦ by
      simp only [quadAxisTree, AxisTree.eval_branch, AxisTree.eval_leaf]
      split_ifs <;> exact boolOneHot_nonneg _ y)

/-- Non-constant 2D binary target classification `V₀(x) = decide (x₁ ≤ 1/2)` on `Fin 2 → ℝ`. -/
noncomputable def pace2DTarget (x : Fin 2 → ℝ) : Bool := decide (x 1 ≤ 1 / 2)
lemma pace2DTarget_def (x : Fin 2 → ℝ) : pace2DTarget x = decide (x 1 ≤ 1 / 2) := by rfl
/-- First depth-2 initial `TreeLearner` predicting `(true, true, true, false)` on quadrants. -/
noncomputable def pace2DTree₁ : TreeLearner (Fin 2) Bool := quadTreeLearner true true true false
/-- Second depth-2 initial `TreeLearner` predicting `(true, false, false, false)` on quadrants. -/
noncomputable def pace2DTree₂ : TreeLearner (Fin 2) Bool := quadTreeLearner true false false false
/-- Third depth-2 initial `TreeLearner` predicting `(false, true, false, true)` on quadrants. -/
noncomputable def pace2DTree₃ : TreeLearner (Fin 2) Bool := quadTreeLearner false true false true
/-- Candidate improving depth-1 `TreeLearner` splitting on feature `1` at `1 / 2`. -/
noncomputable def pace2DTreeStar : TreeLearner (Fin 2) Bool where
  tree := AxisTree.branch 1 (1 / 2) (AxisTree.leaf (boolOneHot true))
    (AxisTree.leaf (boolOneHot false))
  leafScore_nonneg := leafVal_nonneg_of_eval_nonneg
    (by rintro (u | u)
        · exact ⟨![0, 0], (AxisTree.reachesLeaf_branch_inl ..).mpr
            ⟨by norm_num, AxisTree.reachesLeaf_leaf _ _ u⟩⟩
        · exact ⟨![0, 1], (AxisTree.reachesLeaf_branch_inr ..).mpr
            ⟨by norm_num, AxisTree.reachesLeaf_leaf _ _ u⟩⟩)
    (fun _ y ↦ by
      simp only [AxisTree.eval_branch, AxisTree.eval_leaf]
      split_ifs <;> exact boolOneHot_nonneg _ y)
/-- Depth-1 `IsolationTree` on `Fin 2 → ℝ` splitting at `x₀ ≤ 0` with leaf training counts `4`. -/
noncomputable def pace2DIsoTree : IsolationTree (Fin 2) where
  tree := AxisTree.branch 0 0 (AxisTree.leaf 4) (AxisTree.leaf 4)
/-- Uniform unit-weight initial ensemble `w₀ = e_{t₁} + e_{t₂} + e_{t₃}`. -/
noncomputable def pace2DInitWeights : Learner (Fin 2 → ℝ) Bool →₀ ℝ :=
  Finsupp.single pace2DTree₁.toLearner 1 + Finsupp.single pace2DTree₂.toLearner 1 +
    Finsupp.single pace2DTree₃.toLearner 1
/-- Sparse Phase-2 final ensemble weight vector `wFinal = e_{tStar}` of `ℓ₀` support size `1`. -/
noncomputable def pace2DFinalWeights : Learner (Fin 2 → ℝ) Bool →₀ ℝ :=
  Finsupp.single pace2DTreeStar.toLearner 1
/-- Initial 3-tree ensemble `ens₀ = {t₁, t₂, t₃}` on `Fin 2 → ℝ`. -/
noncomputable def pace2DInitEns : Finset (Learner (Fin 2 → ℝ) Bool) := by
  classical exact {pace2DTree₁.toLearner, pace2DTree₂.toLearner, pace2DTree₃.toLearner}
/-- Enriched 4-tree candidate family `family = insert tStar ens₀` on `Fin 2 → ℝ`. -/
noncomputable def pace2DFamily : Finset (Learner (Fin 2 → ℝ) Bool) := by
  classical exact insert pace2DTreeStar.toLearner pace2DInitEns
/-- Three-sample active set `Xo = {![0, 0], ![1, 0], ![0, 1]}` spanning `Q_LL`, `Q_RL`, `Q_LU`. -/
noncomputable def pace2DSamples : Finset (Fin 2 → ℝ) := by
  classical exact {![0, 0], ![1, 0], ![0, 1]}
/-- `pace2DFamily` is nonempty (`tStar ∈ pace2DFamily`). -/
theorem pace2DFamily_nonempty : pace2DFamily.Nonempty := by classical simp [pace2DFamily]

private abbrev L2D := Learner (Fin 2 → ℝ) Bool
private abbrev AC2D := ActiveConstraint pace2DSamples Bool pace2DTarget
private abbrev xLL : Fin 2 → ℝ := ![0, 0]
private abbrev xRL : Fin 2 → ℝ := ![1, 0]
private abbrev xLU : Fin 2 → ℝ := ![0, 1]
private lemma quadTreeLearner_score (bLL bRL bLU bRU : Bool) (x : Fin 2 → ℝ) (y : Bool) :
    (quadTreeLearner bLL bRL bLU bRU).toLearner.score x y =
      if x 0 ≤ 0 then (if x 1 ≤ 1 / 2 then boolOneHot bLL y else boolOneHot bLU y)
      else (if x 1 ≤ 1 / 2 then boolOneHot bRL y else boolOneHot bRU y) := by
  rw [TreeLearner.toLearner_score]
  simp only [quadTreeLearner, quadAxisTree, AxisTree.eval_branch, AxisTree.eval_leaf]
  split_ifs <;> rfl
private lemma treeStar_score (x : Fin 2 → ℝ) (y : Bool) :
    pace2DTreeStar.toLearner.score x y =
      if x 1 ≤ 1 / 2 then boolOneHot true y else boolOneHot false y := by
  rw [TreeLearner.toLearner_score]
  simp only [pace2DTreeStar, AxisTree.eval_branch, AxisTree.eval_leaf]; split_ifs <;> rfl
private lemma target_xLL : pace2DTarget xLL = true := by simp [pace2DTarget, xLL]
private lemma target_xRL : pace2DTarget xRL = true := by simp [pace2DTarget, xRL]
private lemma target_xLU : pace2DTarget xLU = false := by simp [pace2DTarget, xLU]; norm_num
private lemma tree_distinct : pace2DTree₁.toLearner ≠ pace2DTree₂.toLearner ∧
    pace2DTree₁.toLearner ≠ pace2DTree₃.toLearner ∧
    pace2DTree₂.toLearner ≠ pace2DTree₃.toLearner := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hs := congrFun (congrFun (congrArg Learner.score h) xRL) true
    norm_num [pace2DTree₁, pace2DTree₂, quadTreeLearner, quadAxisTree, xRL, boolOneHot] at hs
  · have hs := congrFun (congrFun (congrArg Learner.score h) xLL) true
    norm_num [pace2DTree₁, pace2DTree₃, quadTreeLearner, quadAxisTree, xLL, boolOneHot] at hs
  · have hs := congrFun (congrFun (congrArg Learner.score h) xLL) true
    norm_num [pace2DTree₂, pace2DTree₃, quadTreeLearner, quadAxisTree, xLL, boolOneHot] at hs
private lemma initWeights_margin_eq_one (x : Fin 2 → ℝ) {y : Bool} (hy : y ≠ pace2DTarget x) :
    ensembleMargin pace2DInitWeights x (pace2DTarget x) y = 1 := by
  rw [pace2DInitWeights, ensembleMargin_add, ensembleMargin_add, ensembleMargin_single,
    ensembleMargin_single, ensembleMargin_single]
  simp only [pace2DTree₁, pace2DTree₂, pace2DTree₃, quadTreeLearner_score]
  by_cases hx0 : x 0 ≤ 0 <;> by_cases hx1 : x 1 ≤ 1 / 2 <;>
    simp only [pace2DTarget, hx1, decide_true, decide_false] at hy ⊢ <;>
    cases y <;> first | exact False.elim (hy rfl) | norm_num [boolOneHot, hx0, hx1]
private lemma finalWeights_margin_eq_one (x : Fin 2 → ℝ) {y : Bool} (hy : y ≠ pace2DTarget x) :
    ensembleMargin pace2DFinalWeights x (pace2DTarget x) y = 1 := by
  rw [pace2DFinalWeights, ensembleMargin_single]; simp only [treeStar_score, pace2DTarget] at hy ⊢
  by_cases hx1 : x 1 ≤ 1 / 2 <;> cases y <;> simp_all [boolOneHot]
private lemma isSupportedNonneg_initWeights :
    IsSupportedNonneg (↑pace2DInitEns) pace2DInitWeights := by
  classical
  refine isSupportedNonneg_iff.mpr ⟨fun h hh ↦ ?_, fun h ↦ ?_⟩
  · by_contra hnot; simp_all [pace2DInitEns, pace2DInitWeights]
  · simp only [pace2DInitWeights, Finsupp.add_apply, Finsupp.single_apply]; split_ifs <;> norm_num
private lemma isSupportedNonneg_finalWeights :
    IsSupportedNonneg (↑pace2DFamily) pace2DFinalWeights := by
  classical
  refine isSupportedNonneg_iff.mpr ⟨fun h hh ↦ ?_, fun h ↦ ?_⟩
  · by_contra hnot; simp_all [pace2DFamily, pace2DFinalWeights]
  · simp only [pace2DFinalWeights, Finsupp.single_apply]; split_ifs <;> norm_num
private noncomputable def pLL : AC2D :=
  ⟨(⟨xLL, by classical simp [pace2DSamples, xLL]⟩, false), by rw [target_xLL]; decide⟩
private noncomputable def pRL : AC2D :=
  ⟨(⟨xRL, by classical simp [pace2DSamples, xRL]⟩, false), by rw [target_xRL]; decide⟩
private noncomputable def pLU : AC2D :=
  ⟨(⟨xLU, by classical simp [pace2DSamples, xLU]⟩, true), by rw [target_xLU]; decide⟩
private lemma activeConstraint_eq_three (p : AC2D) : p = pLL ∨ p = pRL ∨ p = pLU := by
  rcases p with ⟨⟨⟨x, hx⟩, y⟩, hy⟩
  rcases (by classical simpa [pace2DSamples] using hx : x = xLL ∨ x = xRL ∨ x = xLU) with
    rfl | rfl | rfl
  · rw [target_xLL] at hy; cases y <;> [exact Or.inl rfl; exact False.elim (hy rfl)]
  · rw [target_xRL] at hy; cases y <;> [exact Or.inr (Or.inl rfl); exact False.elim (hy rfl)]
  · rw [target_xLU] at hy; cases y <;> [exact False.elim (hy rfl); exact Or.inr (Or.inr rfl)]
private lemma sum_activeConstraint_pace2D (f : AC2D → ℝ) :
    (∑ p : AC2D, f p) = f pLL + f pRL + f pLU := by
  have hne (p q : AC2D) (i : Fin 2) (hi : p.1.1.1 i ≠ q.1.1.1 i) : p ≠ q := fun h ↦
    hi (congrFun (congrArg (·.1.1.1) h) i)
  have huniv : (Finset.univ : Finset AC2D) = {pLL, pRL, pLU} := by
    ext p; simp [activeConstraint_eq_three p]
  rw [huniv, Finset.sum_insert (by simp [hne pLL pRL 0 (by norm_num [pLL, pRL, xLL, xRL]),
      hne pLL pLU 1 (by norm_num [pLL, pLU, xLL, xLU])]),
    Finset.sum_insert (by simp [hne pRL pLU 0 (by norm_num [pRL, pLU, xRL, xLU])]),
    Finset.sum_singleton, add_assoc]
private lemma reducedCost_eval (v : AC2D → ℝ) :
    learnerReducedCost pace2DSamples pace2DTarget v pace2DTree₁.toLearner =
        1 - (v pLL + v pRL - v pLU) ∧
      learnerReducedCost pace2DSamples pace2DTarget v pace2DTree₂.toLearner =
        1 - (v pLL - v pRL + v pLU) ∧
      learnerReducedCost pace2DSamples pace2DTarget v pace2DTree₃.toLearner =
        1 - (-v pLL + v pRL + v pLU) ∧
      learnerReducedCost pace2DSamples pace2DTarget v pace2DTreeStar.toLearner =
        1 - (v pLL + v pRL + v pLU) := by
  have hrc (h : L2D) : learnerReducedCost pace2DSamples pace2DTarget v h =
      1 - (v pLL * (h.score xLL true - h.score xLL false) +
        v pRL * (h.score xRL true - h.score xRL false) +
        v pLU * (h.score xLU false - h.score xLU true)) := by
    rw [learnerReducedCost_def, sum_activeConstraint_pace2D]
    simp [pLL, pRL, pLU, target_xLL, target_xRL, target_xLU]
  simp only [hrc, pace2DTree₁, pace2DTree₂, pace2DTree₃, quadTreeLearner_score, treeStar_score,
    xLL, xRL, xLU]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [boolOneHot] <;> ring
private lemma sum_pace2DInitEns (f : L2D → ℝ) : ∑ h ∈ pace2DInitEns, f h =
    f pace2DTree₁.toLearner + f pace2DTree₂.toLearner + f pace2DTree₃.toLearner := by
  classical
  obtain ⟨h12, h13, h23⟩ := tree_distinct
  rw [pace2DInitEns, Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
    Finset.sum_singleton, add_assoc]
private lemma initEns_margins_of_supp {w : L2D →₀ ℝ}
    (hsupp : (w.support : Set L2D) ⊆ ↑pace2DInitEns) :
    ensembleMargin w xLL true false =
        w pace2DTree₁.toLearner + w pace2DTree₂.toLearner - w pace2DTree₃.toLearner ∧
      ensembleMargin w xRL true false =
        w pace2DTree₁.toLearner - w pace2DTree₂.toLearner + w pace2DTree₃.toLearner ∧
      ensembleMargin w xLU false true =
        -w pace2DTree₁.toLearner + w pace2DTree₂.toLearner + w pace2DTree₃.toLearner := by
  simp only [ensembleMargin_eq_sum_finset hsupp, sum_pace2DInitEns, pace2DTree₁, pace2DTree₂,
    pace2DTree₃, quadTreeLearner_score, xLL, xRL, xLU]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [boolOneHot] <;> ring
private lemma mem_pace2DInitEns {h : L2D} (hh : h ∈ pace2DInitEns) :
    h = pace2DTree₁.toLearner ∨ h = pace2DTree₂.toLearner ∨ h = pace2DTree₃.toLearner := by
  classical simpa [pace2DInitEns] using hh
private lemma mem_pace2DFamily {h : L2D} (hh : h ∈ pace2DFamily) :
    h = pace2DTreeStar.toLearner ∨ h = pace2DTree₁.toLearner ∨ h = pace2DTree₂.toLearner ∨
      h = pace2DTree₃.toLearner := by
  classical simpa [pace2DFamily, pace2DInitEns] using hh
private lemma dual_le_l1Norm {ens : Finset L2D} {w : L2D →₀ ℝ} {v : AC2D → ℝ}
    (hw : IsL1RelaxationFeasible (↑pace2DSamples) pace2DTarget (↑ens) w)
    (hv : IsIneqDualFeasible (ensembleLPMatrix pace2DSamples pace2DTarget ens) 1 v) :
    v pLL + v pRL + v pLU ≤ l1Norm w := by
  have hwd := ineq_weak_duality
    (((isL1RelaxationFeasible_iff_lpVecOfWeights _ _ ens w).mp hw).2) hv
  rw [one_dotProduct_lpVecOfWeights (isL1RelaxationFeasible_iff.mp hw).1] at hwd
  simpa [dotProduct, sum_activeConstraint_pace2D] using hwd
private lemma l1Opt_and_dualOpt_of_eq {ens : Finset L2D} {w : L2D →₀ ℝ} {v : AC2D → ℝ}
    (hw : IsL1RelaxationFeasible (↑pace2DSamples) pace2DTarget (↑ens) w)
    (hv : IsIneqDualFeasible (ensembleLPMatrix pace2DSamples pace2DTarget ens) 1 v)
    (heq : v pLL + v pRL + v pLU = l1Norm w) :
    IsIneqDualOptimal (ensembleLPMatrix pace2DSamples pace2DTarget ens) 1 1 v ∧
      l1OptimalValue (↑pace2DSamples) pace2DTarget (↑ens) = ENNReal.ofReal (l1Norm w) :=
  ⟨⟨hv, fun v' hv' ↦ by
      simp only [dotProduct, Pi.one_apply, one_mul, sum_activeConstraint_pace2D]
      linarith [dual_le_l1Norm hw hv']⟩,
    (isL1RelaxationOptimal_iff.mpr
      ⟨hw, fun _ hw' ↦ heq ▸ dual_le_l1Norm hw' hv⟩).ofReal_l1Norm_eq.symm⟩

/-- **Joint 2D Intended-Domain Witness for the Two-Phase PACE Pipeline** (Section 2 and Section 5
Result 2): on `Fin 2 → ℝ` and `Bool` with target `pace2DTarget`, depth-2 trees
`{pace2DTree₁, pace2DTree₂, pace2DTree₃}`, depth-1 `pace2DTreeStar`, `pace2DIsoTree`, `η = 1 / 2`,
and `δ = 1`, all `pace_two_phase_guarantees` hypotheses hold jointly on `pace2DFamily`; `fun _ ↦ 1`
is the unique dual optimum on `pace2DInitEns` (`minReducedCost = -2`, `pace2DTreeStar ∈ ℒ(ens₀)`);
and `pace2DFinalWeights` lowers both `ℓ₁` (`1 < 3`) and `ℓ₀` (`1 < 3`) with `𝒳_{1/2} = 𝒳_1 = ℝ²`. -/
theorem pace_2d_decision_tree_witness :
    (∃ vStar₁ : ActiveConstraint pace2DSamples Bool pace2DTarget → ℝ,
      IsSupportedNonneg (↑pace2DInitEns) pace2DInitWeights ∧ pace2DInitEns ⊆ pace2DFamily ∧
        (pace2DFamily : Set (Learner (Fin 2 → ℝ) Bool)) ⊆ ↑pace2DFamily ∧
        IsValidSelector pace2DInitWeights pace2DTarget ∧ (0 : ℝ) ≤ 1 / 2 ∧
        (pace2DSamples : Set (Fin 2 → ℝ)) ⊆ confidenceRegion Set.univ pace2DInitWeights (1 / 2) ∧
        IsIneqDualOptimal (ensembleLPMatrix pace2DSamples pace2DTarget pace2DFamily) 1 1 vStar₁ ∧
        (∀ h ∈ (pace2DFamily : Set (Learner (Fin 2 → ℝ) Bool)),
          0 ≤ learnerReducedCost pace2DSamples pace2DTarget vStar₁ h) ∧
        IsL0PruningOptimal (↑pace2DSamples) pace2DTarget (↑pace2DFamily) pace2DFinalWeights ∧
        IsValidSelector pace2DFinalWeights pace2DTarget ∧
        ∀ y₀ y : Bool, y ≠ y₀ → ¬ ∃ x : Fin 2 → ℝ,
          SatisfiesWeakPairSeparation Set.univ pace2DInitWeights pace2DFinalWeights {pace2DIsoTree}
            IsolationTree.plausibilityScore (1 / 2) 1 y₀ y x) ∧
      (IsIneqDualOptimal (ensembleLPMatrix pace2DSamples pace2DTarget pace2DInitEns) 1 1
          (fun _ ↦ 1) ∧
        (∀ v', IsIneqDualOptimal (ensembleLPMatrix pace2DSamples pace2DTarget pace2DInitEns) 1 1
            v' → v' = fun _ ↦ 1) ∧
        minReducedCost pace2DSamples pace2DTarget pace2DFamily pace2DFamily_nonempty
          (fun _ ↦ 1) = -2 ∧
        pace2DTreeStar.toLearner ∈ improvingLearnerSet (↑pace2DSamples) pace2DTarget
          (↑pace2DFamily) (↑pace2DInitEns)) ∧
      (l1OptimalValue (↑pace2DSamples) pace2DTarget (↑pace2DFamily) = 1 ∧
        l1OptimalValue (↑pace2DSamples) pace2DTarget (↑pace2DInitEns) = 3 ∧
        l0OptimalValue (↑pace2DSamples) pace2DTarget (↑pace2DFamily) = 1 ∧
        l0OptimalValue (↑pace2DSamples) pace2DTarget (↑pace2DInitEns) = 3 ∧
        l0Norm pace2DFinalWeights = 1) ∧
      (confidenceRegion Set.univ pace2DInitWeights (1 / 2) = Set.univ ∧
        plausibilityRegion Set.univ {pace2DIsoTree} IsolationTree.plausibilityScore 1 = Set.univ ∧
        improvingLearnerSet (↑pace2DSamples) pace2DTarget (↑pace2DFamily) (↑pace2DFamily) = ∅ ∧
        separatingSamples Set.univ pace2DInitWeights pace2DTarget pace2DTarget {pace2DIsoTree}
          IsolationTree.plausibilityScore (1 / 2) 1 = ∅) := by
  classical
  have hsel {w} (hm : ∀ x y, y ≠ pace2DTarget x → ensembleMargin w x (pace2DTarget x) y = 1) :
      IsValidSelector w pace2DTarget := isValidSelector_iff.mpr fun x ↦
    (isStrictMajorityVote_iff.mpr fun y hy ↦ by rw [hm x y hy]; norm_num).isMajorityVote
  have hV₀ := hsel fun x _ ↦ initWeights_margin_eq_one x
  have hVf := hsel fun x _ ↦ finalWeights_margin_eq_one x
  have hconf : confidenceRegion Set.univ pace2DInitWeights (1 / 2) = Set.univ := by
    ext x; simp only [mem_confidenceRegion_iff, Set.mem_univ, true_and, iff_true]
    exact ⟨pace2DTarget x, fun y hy ↦ by rw [initWeights_margin_eq_one x hy]; norm_num⟩
  have hplaus : plausibilityRegion Set.univ {pace2DIsoTree} IsolationTree.plausibilityScore 1 =
      Set.univ := by
    ext x; simp only [mem_plausibilityRegion_iff, Set.mem_univ, true_and, Finset.sum_singleton,
      iff_true, IsolationTree.plausibilityScore_def]
    have hd : pace2DIsoTree.tree.evalDepth x = 1 := by
      by_cases hx0 : x 0 ≤ 0 <;> simp [pace2DIsoTree, hx0]
    simpa [hd] using natCast_le_correctedPathLength 1 (pace2DIsoTree.tree.eval x)
  have hrc₁ : ∀ h ∈ (pace2DFamily : Set L2D),
      0 ≤ learnerReducedCost pace2DSamples pace2DTarget (fun _ ↦ (1 : ℝ) / 3) h := fun h hh ↦ by
    obtain ⟨e1, e2, e3, es⟩ := reducedCost_eval (fun _ ↦ (1 : ℝ) / 3)
    rcases mem_pace2DFamily hh with rfl | rfl | rfl | rfl <;> linarith
  have hv₁_feas : IsIneqDualFeasible (ensembleLPMatrix pace2DSamples pace2DTarget pace2DFamily) 1
      (fun _ ↦ (1 : ℝ) / 3) := ⟨isDualFeasible_iff_dualSlack_nonneg.mpr fun ⟨h, hh⟩ ↦
    (dualSlack_ensembleLPMatrix_eq pace2DSamples pace2DTarget pace2DFamily _ ⟨h, hh⟩).symm ▸
      hrc₁ h (Finset.mem_coe.mpr hh), fun _ ↦ by norm_num⟩
  have hwf_l1 : IsL1RelaxationFeasible (↑pace2DSamples) pace2DTarget (↑pace2DFamily)
      pace2DFinalWeights := isL1RelaxationFeasible_iff.mpr ⟨isSupportedNonneg_finalWeights,
    fun x _ y hy ↦ (finalWeights_margin_eq_one x hy).symm.le⟩
  obtain ⟨hv₁_opt, hl1_fam⟩ := l1Opt_and_dualOpt_of_eq hwf_l1 hv₁_feas
    (by rw [pace2DFinalWeights, l1Norm_single]; norm_num)
  rw [pace2DFinalWeights, l1Norm_single, abs_one, ENNReal.ofReal_one] at hl1_fam
  have hv₀_feas : IsIneqDualFeasible (ensembleLPMatrix pace2DSamples pace2DTarget pace2DInitEns) 1
      (fun _ ↦ 1) := ⟨isDualFeasible_iff_dualSlack_nonneg.mpr fun ⟨h, hh⟩ ↦ by
      rw [dualSlack_ensembleLPMatrix_eq]; obtain ⟨e1, e2, e3, _⟩ := reducedCost_eval (fun _ ↦ 1)
      rcases mem_pace2DInitEns hh with rfl | rfl | rfl <;> linarith, fun _ ↦ zero_le_one⟩
  obtain ⟨h12, h13, h23⟩ := tree_distinct
  have hw₀_l1 : IsL1RelaxationFeasible (↑pace2DSamples) pace2DTarget (↑pace2DInitEns)
      pace2DInitWeights := isL1RelaxationFeasible_iff.mpr ⟨isSupportedNonneg_initWeights,
    fun x _ y hy ↦ (initWeights_margin_eq_one x hy).symm.le⟩
  have hnorm3 : l1Norm pace2DInitWeights = 3 := by
    rw [l1Norm_eq_sum_finset_of_nonneg isSupportedNonneg_initWeights, sum_pace2DInitEns]
    simp [pace2DInitWeights, h12, h13, h23, h12.symm, h13.symm, h23.symm]; norm_num
  obtain ⟨hv₀_opt, hl1_init⟩ := l1Opt_and_dualOpt_of_eq hw₀_l1 hv₀_feas (by linarith)
  rw [hnorm3, show ENNReal.ofReal 3 = 3 by norm_num] at hl1_init
  have hv₀_uniq : ∀ v',
      IsIneqDualOptimal (ensembleLPMatrix pace2DSamples pace2DTarget pace2DInitEns) 1 1 v' →
      v' = fun _ ↦ 1 := fun v' hv' ↦ by
    obtain ⟨e1, e2, e3, _⟩ := reducedCost_eval v'
    have hsl (h : L2D) (hh : h ∈ pace2DInitEns) :=
      (dualSlack_ensembleLPMatrix_eq _ _ _ _ ⟨h, hh⟩) ▸
        hv'.isIneqDualFeasible.to_isDualFeasible.dualSlack_nonneg ⟨h, hh⟩
    have hc1 := hsl pace2DTree₁.toLearner (by simp [pace2DInitEns])
    have hc2 := hsl pace2DTree₂.toLearner (by simp [pace2DInitEns])
    have hc3 := hsl pace2DTree₃.toLearner (by simp [pace2DInitEns])
    have hge := hv'.dotProduct_le hv₀_feas
    simp only [dotProduct, Pi.one_apply, one_mul, sum_activeConstraint_pace2D] at hge
    funext p; rcases activeConstraint_eq_three p with rfl | rfl | rfl <;> linarith
  obtain ⟨e1, e2, e3, es⟩ := reducedCost_eval (fun _ ↦ 1)
  have hrc_star : learnerReducedCost pace2DSamples pace2DTarget (fun _ ↦ 1)
      pace2DTreeStar.toLearner = -2 := by linarith
  have hmin : minReducedCost pace2DSamples pace2DTarget pace2DFamily pace2DFamily_nonempty
      (fun _ ↦ 1) = -2 := le_antisymm
    ((minReducedCost_le pace2DFamily_nonempty (by simp [pace2DFamily])).trans_eq hrc_star)
    (by rw [minReducedCost_def, Finset.le_inf'_iff]; intro h hh
        rcases mem_pace2DFamily hh with rfl | rfl | rfl | rfl <;> linarith)
  have hcard : pace2DInitEns.card = 3 := by
    rw [pace2DInitEns, Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  have hl0_final_norm : l0Norm pace2DFinalWeights = 1 := l0Norm_single_of_ne_zero _ one_ne_zero
  have hwf_l0_opt : IsL0PruningOptimal (↑pace2DSamples) pace2DTarget (↑pace2DFamily)
      pace2DFinalWeights := isL0PruningOptimal_iff.mpr
    ⟨hwf_l1.to_isL0PruningFeasible, fun w' hw' ↦ by
      rw [hl0_final_norm]; by_contra hlt
      rcases l0Norm_eq_zero_iff.mp (Nat.lt_one_iff.mp (not_le.mp hlt)) with rfl
      simpa using isStrictMajorityVote_iff.mp ((isStrictFaithfulOn_iff.mp
        (isL0PruningFeasible_iff.mp hw').2) xLL (by simp [pace2DSamples, xLL]))
        false (by rw [target_xLL]; decide)⟩
  have hl0_init : l0OptimalValue (↑pace2DSamples) pace2DTarget (↑pace2DInitEns) = 3 := by
    have hw₀_l0 := hw₀_l1.to_isL0PruningFeasible
    have hge3 (w' : L2D →₀ ℝ)
        (hw' : IsL0PruningFeasible (↑pace2DSamples) pace2DTarget (↑pace2DInitEns) w') :
        3 ≤ l0Norm w' := by
      obtain ⟨hsn, hfaith⟩ := isL0PruningFeasible_iff.mp hw'
      obtain ⟨hm1, hm2, hm3⟩ := initEns_margins_of_supp hsn.support_subset
      have hs {x : Fin 2 → ℝ} (hx : x ∈ pace2DSamples) (y : Bool) (hy : y ≠ pace2DTarget x) :=
        isStrictMajorityVote_iff.mp (isStrictFaithfulOn_iff.mp hfaith x hx) y hy
      have hs1 := target_xLL ▸ hs (by simp [pace2DSamples, xLL]) false (by rw [target_xLL]; decide)
      have hs2 := target_xRL ▸ hs (by simp [pace2DSamples, xRL]) false (by rw [target_xRL]; decide)
      have hs3 := target_xLU ▸ hs (by simp [pace2DSamples, xLU]) true (by rw [target_xLU]; decide)
      rw [l0Norm_def, ← hcard]; refine Finset.card_le_card fun h hh ↦ Finsupp.mem_support_iff.mpr ?_
      rcases mem_pace2DInitEns hh with rfl | rfl | rfl <;> linarith
    have hsub := Finset.coe_subset.mp isSupportedNonneg_initWeights.support_subset
    have hle3 := (l0Norm_def _).trans_le (hcard ▸ Finset.card_le_card hsub)
    have hw₀_opt := isL0PruningOptimal_iff.mpr ⟨hw₀_l0, fun w' hw' ↦ hle3.trans (hge3 w' hw')⟩
    exact hw₀_opt.coe_l0Norm_eq.symm.trans
      (by exact_mod_cast le_antisymm hle3 (hge3 pace2DInitWeights hw₀_l0))
  have hens₀ : pace2DInitEns ⊆ pace2DFamily := fun _ hh ↦ by simp [pace2DFamily, hh]
  have hXo_conf :
      (pace2DSamples : Set (Fin 2 → ℝ)) ⊆ confidenceRegion Set.univ pace2DInitWeights (1 / 2) := by
    rw [hconf]; exact Set.subset_univ _
  have hsep : ∀ y₀ y : Bool, y ≠ y₀ → ¬ ∃ x : Fin 2 → ℝ,
      SatisfiesWeakPairSeparation Set.univ pace2DInitWeights pace2DFinalWeights {pace2DIsoTree}
        IsolationTree.plausibilityScore (1 / 2) 1 y₀ y x :=
    (forall_not_weakPairSeparation_iff_strict (by norm_num) hV₀).mpr fun x _ ↦
      isStrictMajorityVote_iff.mpr fun y hy ↦ by rw [finalWeights_margin_eq_one x hy]; norm_num
  have hguar := pace_two_phase_guarantees hens₀ Set.Subset.rfl isSupportedNonneg_initWeights hV₀
    (by norm_num) Finset.Subset.rfl hXo_conf hv₁_opt hrc₁ hwf_l0_opt hVf hsep
  exact ⟨⟨fun _ ↦ (1 : ℝ) / 3, isSupportedNonneg_initWeights, hens₀, Set.Subset.rfl, hV₀,
      by norm_num, hXo_conf, hv₁_opt, hrc₁, hwf_l0_opt, hVf, hsep⟩,
    ⟨hv₀_opt, hv₀_uniq, hmin, pricing_minimizer_mem_improvingLearnerSet_of_unique_dualOpt
      pace2DFamily_nonempty hv₀_opt hv₀_uniq (by linarith) (by simp [pace2DFamily])
      (hrc_star.trans hmin.symm)⟩,
    ⟨hl1_fam, hl1_init, hwf_l0_opt.coe_l0Norm_eq.symm.trans (by exact_mod_cast hl0_final_norm),
      hl0_init, hl0_final_norm⟩, hconf, hplaus, hguar.2.1, hguar.2.2.2.1⟩
end TwoDimensionalWitness
end Papers.arxiv_2605_06278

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

public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Data.ENat.Lattice
public import Papers.arxiv_2605_06278.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Prune-and-Compress Optimization Problems, Improving Learners, and Faithfulness

Optimization formulations and framework-level guarantees from Section 2 and Section 3 (LP
reformulation and scale invariance) of Fabian Akkerman, Julien Ferry, Théo Guyard, and Thibaut
Vidal, *PACE: Prune-And-Compress Ensemble Models* (`arXiv:2605.06278v1`).

## Main declarations

- `Papers.arxiv_2605_06278.IsArgmaxFaithfulOn`, `Papers.arxiv_2605_06278.IsStrictFaithfulOn`,
  `Papers.arxiv_2605_06278.IsL0ArgmaxFeasible`, `Papers.arxiv_2605_06278.l0ArgmaxOptimalValue`,
  `Papers.arxiv_2605_06278.IsL0PruningFeasible`, `Papers.arxiv_2605_06278.IsL0PruningOptimal`,
  `Papers.arxiv_2605_06278.l0OptimalValue`: optimistic argmax vs. tie-free sparse `ℓ₀` pruning
  problem `(P)`.
- `Papers.arxiv_2605_06278.IsMarginLPFeasible`,
  `Papers.arxiv_2605_06278.IsL1RelaxationFeasible`,
  `Papers.arxiv_2605_06278.IsL1RelaxationOptimal`,
  `l1OptimalValue`: unit-margin `ℓ₁` LP relaxation `(R)` and scale invariance.
- `Papers.arxiv_2605_06278.improvingLearnerSet`,
  `pruning_guarantee`: improving-learner set `ℒ(h)` and the Section 2 pruning guarantee.
- `Papers.arxiv_2605_06278.confidenceRegion`, `Papers.arxiv_2605_06278.plausibilityRegion`,
  `Papers.arxiv_2605_06278.separatingSamples`,
  `Papers.arxiv_2605_06278.faithfulness_guarantee`: confidence and plausibility regions `𝒳_η`,
  `𝒳_δ`, separating-sample set `𝒮_h(w)`, and the Section 2
  faithfulness guarantee.

## Source correspondence

- `sections/framework.tex` (`\label{prob:l0}`, Pruning guarantee, Faithfulness guarantee):
  `IsArgmaxFaithfulOn`, `IsStrictFaithfulOn`, `IsL0ArgmaxFeasible`, `l0ArgmaxOptimalValue`,
  `IsL0PruningFeasible`, `IsL0PruningOptimal`, `l0OptimalValue`, `IsL1RelaxationFeasible`,
  `IsL1RelaxationOptimal`, `l1OptimalValue`, `improvingLearnerSet`, `pruning_guarantee`,
  `confidenceRegion`, `plausibilityRegion`, `separatingSamples`, `faithfulness_guarantee`,
  `plausibilityRegion_zero_eq`, `confidenceRegion_zero_eq`.
- `sections/outerloop.tex` (`\label{prob:l1-ext}`, scale invariance):
  `IsMarginLPFeasible`, `isMarginLPFeasible_smul_iff`, `l0OptimalValue_eq_unitMargin`.

## Formalization Notes

See `README.md#formalization-notes` §1 (`IsArgmaxFaithfulOn` vs `IsStrictFaithfulOn` in `(P)`
and `\label{prob:l1-lp}`, `confidenceRegion_zero_eq` at `η = 0`) and §§2–4 for pricing and
separation notes.
-/

public section

open scoped ENNReal

namespace Papers.arxiv_2605_06278

/-! ### Pruning problem `(P)`, argmax vs tie-free faithfulness, LP `(R)`, and pruning guarantee -/

section OptimizationProblems

variable {X Y : Type*}

/-- Literal optimistic argmax faithfulness:
at every `x ∈ Xo`, the target label `y₀ x` attains the maximum ensemble score (allowing ties
and `w = 0`). -/
def IsArgmaxFaithfulOn (Xo : Set X) (y₀ : X → Y) (w : Learner X Y →₀ ℝ) : Prop :=
  ∀ x ∈ Xo, IsMajorityVote w x (y₀ x)

lemma isArgmaxFaithfulOn_def (Xo : Set X) (y₀ : X → Y) (w : Learner X Y →₀ ℝ) :
    IsArgmaxFaithfulOn Xo y₀ w = ∀ x ∈ Xo, IsMajorityVote w x (y₀ x) := by rfl

@[simp]
lemma isArgmaxFaithfulOn_iff {Xo : Set X} {y₀ : X → Y} {w : Learner X Y →₀ ℝ} :
    IsArgmaxFaithfulOn Xo y₀ w ↔ ∀ x ∈ Xo, IsMajorityVote w x (y₀ x) := by rfl

/-- Optimistic argmax faithfulness at `w = 0` holds trivially on any `Xo` and `y₀`. -/
theorem isArgmaxFaithfulOn_zero (Xo : Set X) (y₀ : X → Y) :
    IsArgmaxFaithfulOn Xo y₀ (0 : Learner X Y →₀ ℝ) := by
  simp [isArgmaxFaithfulOn_iff, isMajorityVote_iff]

/-- Equivalence between `IsArgmaxFaithfulOn` and the existence of a valid majority-vote selector
agreeing with `y₀` across `Xo`. -/
theorem isArgmaxFaithfulOn_iff_exists_validSelector [Finite Y] [Nonempty Y] (Xo : Set X)
    (y₀ : X → Y) (w : Learner X Y →₀ ℝ) :
    IsArgmaxFaithfulOn Xo y₀ w ↔ ∃ V : X → Y, IsValidSelector w V ∧ ∀ x ∈ Xo, V x = y₀ x := by
  classical
  constructor
  · intro harg
    have hV : ∀ x : X, ∃ y : Y, IsMajorityVote w x y ∧ (x ∈ Xo → y = y₀ x) := fun x ↦ by
      by_cases hx : x ∈ Xo
      · exact ⟨y₀ x, harg x hx, fun _ ↦ rfl⟩
      · obtain ⟨y, hy⟩ := exists_isMajorityVote w x
        exact ⟨y, hy, fun h ↦ False.elim (hx h)⟩
    choose V hVmaj hVeq using hV
    exact ⟨V, isValidSelector_iff.mpr hVmaj, hVeq⟩
  · rintro ⟨V, hV, hVeq⟩ x hx
    exact hVeq x hx ▸ isValidSelector_iff.mp hV x

/-- Strict-margin (tie-free) faithfulness of `w` to target predictions `y₀ : X → Y` over `Xo`. -/
def IsStrictFaithfulOn (Xo : Set X) (y₀ : X → Y) (w : Learner X Y →₀ ℝ) : Prop :=
  ∀ x ∈ Xo, IsStrictMajorityVote w x (y₀ x)

lemma isStrictFaithfulOn_def (Xo : Set X) (y₀ : X → Y) (w : Learner X Y →₀ ℝ) :
    IsStrictFaithfulOn Xo y₀ w = ∀ x ∈ Xo, IsStrictMajorityVote w x (y₀ x) := by rfl

@[simp]
lemma isStrictFaithfulOn_iff {Xo : Set X} {y₀ : X → Y} {w : Learner X Y →₀ ℝ} :
    IsStrictFaithfulOn Xo y₀ w ↔ ∀ x ∈ Xo, IsStrictMajorityVote w x (y₀ x) := by rfl

/-- Strict-margin faithfulness implies optimistic argmax faithfulness. -/
theorem IsStrictFaithfulOn.to_isArgmaxFaithfulOn {Xo : Set X} {y₀ : X → Y}
    {w : Learner X Y →₀ ℝ} (hf : IsStrictFaithfulOn Xo y₀ w) : IsArgmaxFaithfulOn Xo y₀ w :=
  fun x hx ↦ (hf x hx).isMajorityVote

/-- Strict-margin faithfulness on `Xo` ensures `V x = y₀ x` on `Xo` for every valid selector `V`. -/
theorem IsStrictFaithfulOn.selector_eq_on {Xo : Set X} {y₀ V : X → Y} {w : Learner X Y →₀ ℝ}
    (hf : IsStrictFaithfulOn Xo y₀ w) (hV : IsValidSelector w V) {x : X} (hx : x ∈ Xo) :
    V x = y₀ x :=
  (hf x hx).selector_eq hV

/-- Tie-free strict-margin faithfulness holds if and only if **every** valid majority-vote
selector `V` agrees with `y₀` across `Xo`. -/
theorem isStrictFaithfulOn_iff_forall_validSelector [Finite Y] [Nonempty Y] (Xo : Set X)
    (y₀ : X → Y) (w : Learner X Y →₀ ℝ) :
    IsStrictFaithfulOn Xo y₀ w ↔ ∀ V : X → Y, IsValidSelector w V → ∀ x ∈ Xo, V x = y₀ x := by
  classical
  refine ⟨fun hf _ hV _ hx ↦ hf.selector_eq_on hV hx, fun hall x hx ↦
    isStrictMajorityVote_iff.mpr fun y hy ↦ by_contra fun hnot ↦ ?_⟩
  have hle : ensembleScore w x (y₀ x) ≤ ensembleScore w x y := by
    rw [ensembleMargin_def, not_lt, sub_nonpos] at hnot
    exact hnot
  obtain ⟨V₀, hV₀⟩ : ∃ V : X → Y, IsValidSelector w V := by
    have hex : ∀ x', ∃ y', IsMajorityVote w x' y' := fun x' ↦ exists_isMajorityVote w x'
    choose V hV using hex
    exact ⟨V, isValidSelector_iff.mpr hV⟩
  have hV₀_x : V₀ x = y₀ x := hall V₀ hV₀ x hx
  have hy_maj : IsMajorityVote w x y := isMajorityVote_iff.mpr fun y' ↦
    (isMajorityVote_iff.mp (isValidSelector_iff.mp hV₀ x) y').trans
      (hV₀_x ▸ hle)
  let V' : X → Y := fun x' ↦ if x' = x then y else V₀ x'
  have hV' : IsValidSelector w V' := isValidSelector_iff.mpr fun x' ↦ by
    by_cases hx' : x' = x
    · subst hx'
      simpa [V'] using hy_maj
    · simpa [V', hx'] using isValidSelector_iff.mp hV₀ x'
  have heq := hall V' hV' x hx
  simp only [V', ite_true] at heq
  exact hy heq

/-- Literal optimistic argmax feasibility for Problem `(P)`, permitting ties
and `w = 0`. -/
def IsL0ArgmaxFeasible (Xo : Set X) (y₀ : X → Y) (ens : Set (Learner X Y))
    (w : Learner X Y →₀ ℝ) : Prop :=
  IsSupportedNonneg ens w ∧ IsArgmaxFaithfulOn Xo y₀ w

lemma isL0ArgmaxFeasible_def (Xo : Set X) (y₀ : X → Y) (ens : Set (Learner X Y))
    (w : Learner X Y →₀ ℝ) :
    IsL0ArgmaxFeasible Xo y₀ ens w =
      (IsSupportedNonneg ens w ∧ IsArgmaxFaithfulOn Xo y₀ w) := by rfl

@[simp]
lemma isL0ArgmaxFeasible_iff {Xo : Set X} {y₀ : X → Y} {ens : Set (Learner X Y)}
    {w : Learner X Y →₀ ℝ} :
    IsL0ArgmaxFeasible Xo y₀ ens w ↔
      IsSupportedNonneg ens w ∧ IsArgmaxFaithfulOn Xo y₀ w := by rfl

/-- Zero weights are trivially feasible for optimistic argmax Problem `(P)`, giving `‖0‖₀ = 0`
and `‖0‖₁ = 0`. -/
theorem isL0ArgmaxFeasible_zero (Xo : Set X) (y₀ : X → Y) (ens : Set (Learner X Y)) :
    IsL0ArgmaxFeasible Xo y₀ ens 0 :=
  ⟨isSupportedNonneg_zero ens, isArgmaxFaithfulOn_zero Xo y₀⟩

/-- Extended optimal `ℓ₀` value under literal optimistic argmax feasibility (always `0`). -/
noncomputable def l0ArgmaxOptimalValue (Xo : Set X) (y₀ : X → Y)
    (ens : Set (Learner X Y)) : ℕ∞ :=
  sInf ((fun w ↦ (l0Norm w : ℕ∞)) '' {w | IsL0ArgmaxFeasible Xo y₀ ens w})

lemma l0ArgmaxOptimalValue_def (Xo : Set X) (y₀ : X → Y) (ens : Set (Learner X Y)) :
    l0ArgmaxOptimalValue Xo y₀ ens =
      sInf ((fun w ↦ (l0Norm w : ℕ∞)) '' {w | IsL0ArgmaxFeasible Xo y₀ ens w}) := by rfl

/-- Because `w = 0` is always `IsL0ArgmaxFeasible`, the unconstrained argmax `ℓ₀` minimum is
`0`. -/
theorem l0ArgmaxOptimalValue_eq_zero (Xo : Set X) (y₀ : X → Y) (ens : Set (Learner X Y)) :
    l0ArgmaxOptimalValue Xo y₀ ens = 0 := by
  apply le_antisymm
  · exact sInf_le ⟨0, isL0ArgmaxFeasible_zero Xo y₀ ens, by simp⟩
  · exact bot_le

/-- Tie-free feasibility for the `ℓ₀` pruning problem `(P)` on ensemble
`ens`: `w ≥ 0` is supported in `ens` and achieves strict (all-selector) majority vote `y₀(x)`
across `Xo`. -/
def IsL0PruningFeasible (Xo : Set X) (y₀ : X → Y) (ens : Set (Learner X Y))
    (w : Learner X Y →₀ ℝ) : Prop :=
  IsSupportedNonneg ens w ∧ IsStrictFaithfulOn Xo y₀ w

lemma isL0PruningFeasible_def (Xo : Set X) (y₀ : X → Y) (ens : Set (Learner X Y))
    (w : Learner X Y →₀ ℝ) :
    IsL0PruningFeasible Xo y₀ ens w =
      (IsSupportedNonneg ens w ∧ IsStrictFaithfulOn Xo y₀ w) := by rfl

@[simp]
lemma isL0PruningFeasible_iff {Xo : Set X} {y₀ : X → Y} {ens : Set (Learner X Y)}
    {w : Learner X Y →₀ ℝ} :
    IsL0PruningFeasible Xo y₀ ens w ↔
      IsSupportedNonneg ens w ∧ IsStrictFaithfulOn Xo y₀ w := by rfl

/-- Every tie-free `(P)`-feasible weight vector is also optimistic argmax `(P)`-feasible. -/
theorem IsL0PruningFeasible.to_isL0ArgmaxFeasible {Xo : Set X} {y₀ : X → Y}
    {ens : Set (Learner X Y)} {w : Learner X Y →₀ ℝ}
    (hw : IsL0PruningFeasible Xo y₀ ens w) : IsL0ArgmaxFeasible Xo y₀ ens w :=
  ⟨hw.1, hw.2.to_isArgmaxFaithfulOn⟩

/-- Equivalence between `IsL0PruningFeasible` and universal selector agreement across all valid
argmax selectors. -/
theorem isL0PruningFeasible_iff_forall_validSelector [Finite Y] [Nonempty Y] (Xo : Set X)
    (y₀ : X → Y) (ens : Set (Learner X Y)) (w : Learner X Y →₀ ℝ) :
    IsL0PruningFeasible Xo y₀ ens w ↔
      IsSupportedNonneg ens w ∧ ∀ V : X → Y, IsValidSelector w V → ∀ x ∈ Xo, V x = y₀ x := by
  rw [isL0PruningFeasible_iff, isStrictFaithfulOn_iff_forall_validSelector]

/-- Monotonicity of `IsL0PruningFeasible` under ensemble enlargement `ens₁ ⊆ ens₂`. -/
theorem IsL0PruningFeasible.mono {Xo : Set X} {y₀ : X → Y} {ens₁ ens₂ : Set (Learner X Y)}
    {w : Learner X Y →₀ ℝ} (hw : IsL0PruningFeasible Xo y₀ ens₁ w) (hsub : ens₁ ⊆ ens₂) :
    IsL0PruningFeasible Xo y₀ ens₂ w :=
  ⟨hw.1.mono hsub, hw.2⟩

/-- Optimality for the tie-free `ℓ₀` pruning problem `(P)`. -/
def IsL0PruningOptimal (Xo : Set X) (y₀ : X → Y) (ens : Set (Learner X Y))
    (w : Learner X Y →₀ ℝ) : Prop :=
  IsL0PruningFeasible Xo y₀ ens w ∧
    ∀ w', IsL0PruningFeasible Xo y₀ ens w' → l0Norm w ≤ l0Norm w'

lemma isL0PruningOptimal_def (Xo : Set X) (y₀ : X → Y) (ens : Set (Learner X Y))
    (w : Learner X Y →₀ ℝ) :
    IsL0PruningOptimal Xo y₀ ens w =
      (IsL0PruningFeasible Xo y₀ ens w ∧
        ∀ w', IsL0PruningFeasible Xo y₀ ens w' → l0Norm w ≤ l0Norm w') := by rfl

@[simp]
lemma isL0PruningOptimal_iff {Xo : Set X} {y₀ : X → Y} {ens : Set (Learner X Y)}
    {w : Learner X Y →₀ ℝ} :
    IsL0PruningOptimal Xo y₀ ens w ↔
      IsL0PruningFeasible Xo y₀ ens w ∧
        ∀ w', IsL0PruningFeasible Xo y₀ ens w' → l0Norm w ≤ l0Norm w' := by rfl

/-- Extended optimal tie-free `ℓ₀` ensemble size in `ℕ∞` for Problem `(P)` (`⊤` if infeasible). -/
noncomputable def l0OptimalValue (Xo : Set X) (y₀ : X → Y) (ens : Set (Learner X Y)) : ℕ∞ :=
  sInf ((fun w ↦ (l0Norm w : ℕ∞)) '' {w | IsL0PruningFeasible Xo y₀ ens w})

lemma l0OptimalValue_def (Xo : Set X) (y₀ : X → Y) (ens : Set (Learner X Y)) :
    l0OptimalValue Xo y₀ ens =
      sInf ((fun w ↦ (l0Norm w : ℕ∞)) '' {w | IsL0PruningFeasible Xo y₀ ens w}) := by rfl

/-- Enriching the ensemble can only decrease or preserve the optimal `ℓ₀` pruning value. -/
theorem l0OptimalValue_anti {Xo : Set X} {y₀ : X → Y} {ens₁ ens₂ : Set (Learner X Y)}
    (hsub : ens₁ ⊆ ens₂) : l0OptimalValue Xo y₀ ens₂ ≤ l0OptimalValue Xo y₀ ens₁ :=
  sInf_le_sInf (Set.image_mono fun _ hw ↦ hw.mono hsub)

/-- Whenever Problem `(P)` is feasible on `ens`, its `ℓ₀` minimum is attained by an optimal
solution whose support size equals `l0OptimalValue`. -/
theorem exists_isL0PruningOptimal_of_feasible {Xo : Set X} {y₀ : X → Y} {ens : Set (Learner X Y)}
    (hfeas : ∃ w, IsL0PruningFeasible Xo y₀ ens w) :
    ∃ w, IsL0PruningOptimal Xo y₀ ens w ∧ (l0Norm w : ℕ∞) = l0OptimalValue Xo y₀ ens := by
  classical
  have hex : ∃ n : ℕ, ∃ w, IsL0PruningFeasible Xo y₀ ens w ∧ l0Norm w = n := by
    obtain ⟨w₀, hw₀⟩ := hfeas
    exact ⟨l0Norm w₀, w₀, hw₀, rfl⟩
  obtain ⟨w, hw, hlen⟩ := Nat.find_spec hex
  refine ⟨w, ⟨hw, fun w' hw' ↦ ?_⟩, ?_⟩
  · rw [hlen]
    exact Nat.find_min' hex ⟨w', hw', rfl⟩
  · apply le_antisymm
    · refine le_sInf ?_
      rintro _ ⟨w', hw', rfl⟩
      exact Nat.cast_le.mpr (hlen ▸ Nat.find_min' hex ⟨w', hw', rfl⟩)
    · exact sInf_le ⟨w, hw, rfl⟩

/-- Margin-`μ` linear-programming feasibility: `w ≥ 0` is supported in `ens` and achieves pairwise
margin at least `μ` for `y₀(x)` over every `y ≠ y₀(x)` across `x ∈ Xo`. -/
def IsMarginLPFeasible (Xo : Set X) (y₀ : X → Y) (μ : ℝ) (ens : Set (Learner X Y))
    (w : Learner X Y →₀ ℝ) : Prop :=
  IsSupportedNonneg ens w ∧ ∀ x ∈ Xo, ∀ y : Y, y ≠ y₀ x → μ ≤ ensembleMargin w x (y₀ x) y

lemma isMarginLPFeasible_def (Xo : Set X) (y₀ : X → Y) (μ : ℝ) (ens : Set (Learner X Y))
    (w : Learner X Y →₀ ℝ) :
    IsMarginLPFeasible Xo y₀ μ ens w =
      (IsSupportedNonneg ens w ∧
        ∀ x ∈ Xo, ∀ y : Y, y ≠ y₀ x → μ ≤ ensembleMargin w x (y₀ x) y) := by rfl

@[simp]
lemma isMarginLPFeasible_iff {Xo : Set X} {y₀ : X → Y} {μ : ℝ} {ens : Set (Learner X Y)}
    {w : Learner X Y →₀ ℝ} :
    IsMarginLPFeasible Xo y₀ μ ens w ↔
      IsSupportedNonneg ens w ∧
        ∀ x ∈ Xo, ∀ y : Y, y ≠ y₀ x → μ ≤ ensembleMargin w x (y₀ x) y := by rfl

/-- Feasibility for the unit-margin `ℓ₁` LP relaxation `(R)`. -/
def IsL1RelaxationFeasible (Xo : Set X) (y₀ : X → Y) (ens : Set (Learner X Y))
    (w : Learner X Y →₀ ℝ) : Prop :=
  IsMarginLPFeasible Xo y₀ 1 ens w

lemma isL1RelaxationFeasible_def (Xo : Set X) (y₀ : X → Y) (ens : Set (Learner X Y))
    (w : Learner X Y →₀ ℝ) :
    IsL1RelaxationFeasible Xo y₀ ens w = IsMarginLPFeasible Xo y₀ 1 ens w := by rfl

@[simp]
lemma isL1RelaxationFeasible_iff {Xo : Set X} {y₀ : X → Y} {ens : Set (Learner X Y)}
    {w : Learner X Y →₀ ℝ} :
    IsL1RelaxationFeasible Xo y₀ ens w ↔
      IsSupportedNonneg ens w ∧
        ∀ x ∈ Xo, ∀ y : Y, y ≠ y₀ x → 1 ≤ ensembleMargin w x (y₀ x) y := by rfl

/-- Monotonicity of `IsL1RelaxationFeasible` under ensemble enlargement `ens₁ ⊆ ens₂`. -/
theorem IsL1RelaxationFeasible.mono {Xo : Set X} {y₀ : X → Y} {ens₁ ens₂ : Set (Learner X Y)}
    {w : Learner X Y →₀ ℝ} (hw : IsL1RelaxationFeasible Xo y₀ ens₁ w) (hsub : ens₁ ⊆ ens₂) :
    IsL1RelaxationFeasible Xo y₀ ens₂ w :=
  ⟨hw.1.mono hsub, hw.2⟩

/-- Every unit-margin LP-feasible weight vector is also `ℓ₀`-pruning feasible on `Xo`. -/
theorem IsL1RelaxationFeasible.to_isL0PruningFeasible {Xo : Set X} {y₀ : X → Y}
    {ens : Set (Learner X Y)} {w : Learner X Y →₀ ℝ}
    (hw : IsL1RelaxationFeasible Xo y₀ ens w) : IsL0PruningFeasible Xo y₀ ens w :=
  ⟨hw.1, fun x hx ↦ isStrictMajorityVote_iff.mpr fun y hy ↦
    lt_of_lt_of_le zero_lt_one (hw.2 x hx y hy)⟩

/-- Positive scale invariance of the LP margin RHS (`sections/outerloop.tex`, line 33): for any
`μ > 0`, `w` is unit-margin feasible iff `μ • w` is margin-`μ` feasible. -/
theorem isMarginLPFeasible_smul_iff {Xo : Set X} {y₀ : X → Y} {μ : ℝ} (hμ : 0 < μ)
    {ens : Set (Learner X Y)} {w : Learner X Y →₀ ℝ} :
    IsMarginLPFeasible Xo y₀ μ ens (μ • w) ↔ IsL1RelaxationFeasible Xo y₀ ens w := by
  have hne : μ ≠ 0 := hμ.ne'
  simp only [isMarginLPFeasible_iff, isL1RelaxationFeasible_iff, isSupportedNonneg_iff]
  constructor
  · rintro ⟨⟨hsupp, hnn⟩, hmarg⟩
    rw [support_smul_eq_of_ne_zero hne w] at hsupp
    refine ⟨⟨hsupp, fun h ↦ ?_⟩, fun x hx y hy ↦ ?_⟩
    · have := hnn h
      simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at this
      exact nonneg_of_mul_nonneg_right this hμ
    · have hm := hmarg x hx y hy
      rw [ensembleMargin_smul] at hm
      exact le_of_mul_le_mul_left (by simpa using hm) hμ
  · rintro ⟨⟨hsupp, hnn⟩, hmarg⟩
    refine ⟨⟨?_, fun h ↦ ?_⟩, fun x hx y hy ↦ ?_⟩
    · rw [support_smul_eq_of_ne_zero hne w]
      exact hsupp
    · simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg hμ.le (hnn h)
    · rw [ensembleMargin_smul]
      simpa using mul_le_mul_of_nonneg_left (hmarg x hx y hy) hμ.le

/-- On any finite sample set `Xo : Finset X` with finite label set `Y`, any strict-margin feasible
weight vector `w` can be positively rescaled to a unit-margin LP-feasible vector with the exact
same `ℓ₀`-norm. -/
theorem exists_isL1RelaxationFeasible_same_l0Norm [Finite Y] {Xo : Finset X} {y₀ : X → Y}
    {ens : Set (Learner X Y)} {w : Learner X Y →₀ ℝ}
    (hw : IsL0PruningFeasible (Xo : Set X) y₀ ens w) :
    ∃ w', IsL1RelaxationFeasible (Xo : Set X) y₀ ens w' ∧ l0Norm w' = l0Norm w := by
  classical
  cases nonempty_fintype Y
  let P : Finset (X × Y) := (Xo ×ˢ Finset.univ).filter fun p : X × Y ↦ p.2 ≠ y₀ p.1
  by_cases hP : P.Nonempty
  · obtain ⟨p₀, hp₀, hmin⟩ :=
      Finset.exists_min_image P (fun p ↦ ensembleMargin w p.1 (y₀ p.1) p.2) hP
    have hp₀_mem : p₀.1 ∈ Xo ∧ p₀.2 ≠ y₀ p₀.1 := by
      have hmem := Finset.mem_filter.mp hp₀
      exact ⟨(Finset.mem_product.mp hmem.1).1, hmem.2⟩
    have hm_pos : 0 < ensembleMargin w p₀.1 (y₀ p₀.1) p₀.2 :=
      isStrictMajorityVote_iff.mp (hw.2 p₀.1 hp₀_mem.1) p₀.2 hp₀_mem.2
    let c : ℝ := (ensembleMargin w p₀.1 (y₀ p₀.1) p₀.2)⁻¹
    have hc_pos : 0 < c := inv_pos.mpr hm_pos
    refine ⟨c • w, isL1RelaxationFeasible_iff.mpr ⟨isSupportedNonneg_iff.mpr ⟨?_, fun h ↦ ?_⟩,
      fun x hx y hy ↦ ?_⟩, l0Norm_smul_of_ne_zero hc_pos.ne' w⟩
    · rw [support_smul_eq_of_ne_zero hc_pos.ne' w]
      exact hw.1.support_subset
    · simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg hc_pos.le (hw.1.nonneg h)
    · have hmem : (x, y) ∈ P :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, Finset.mem_univ y⟩, hy⟩
      have hle := hmin (x, y) hmem
      rw [ensembleMargin_smul]
      exact (inv_mul_cancel₀ hm_pos.ne').symm.trans_le
        (mul_le_mul_of_nonneg_left hle hc_pos.le)
  · refine ⟨w, isL1RelaxationFeasible_iff.mpr ⟨hw.1, fun x hx y hy ↦
      False.elim (hP ⟨(x, y), ?_⟩)⟩, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, Finset.mem_univ y⟩, hy⟩

/-- On any finite sample set `Xo` and finite label space `Y`, minimizing `‖w‖₀` under strict
majority vote has the exact same optimal value as minimizing `‖w‖₀` under the
unit-margin LP constraints. -/
theorem l0OptimalValue_eq_unitMargin [Finite Y] (Xo : Finset X) (y₀ : X → Y)
    (ens : Set (Learner X Y)) :
    l0OptimalValue (Xo : Set X) y₀ ens =
      sInf ((fun w ↦ (l0Norm w : ℕ∞)) '' {w | IsL1RelaxationFeasible (Xo : Set X) y₀ ens w}) := by
  apply le_antisymm
  · exact sInf_le_sInf (Set.image_mono fun _ hw ↦ hw.to_isL0PruningFeasible)
  · refine le_sInf ?_
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨w', hw', hl0⟩ := exists_isL1RelaxationFeasible_same_l0Norm hw
    have hmem : (l0Norm w : ℕ∞) ∈
        (fun u ↦ (l0Norm u : ℕ∞)) '' {u | IsL1RelaxationFeasible (Xo : Set X) y₀ ens u} :=
      ⟨w', hw', congrArg Nat.cast hl0⟩
    exact sInf_le hmem

/-- Optimality for the unit-margin `ℓ₁` LP relaxation `(R)`. -/
def IsL1RelaxationOptimal (Xo : Set X) (y₀ : X → Y) (ens : Set (Learner X Y))
    (w : Learner X Y →₀ ℝ) : Prop :=
  IsL1RelaxationFeasible Xo y₀ ens w ∧
    ∀ w', IsL1RelaxationFeasible Xo y₀ ens w' → l1Norm w ≤ l1Norm w'

lemma isL1RelaxationOptimal_def (Xo : Set X) (y₀ : X → Y) (ens : Set (Learner X Y))
    (w : Learner X Y →₀ ℝ) :
    IsL1RelaxationOptimal Xo y₀ ens w =
      (IsL1RelaxationFeasible Xo y₀ ens w ∧
        ∀ w', IsL1RelaxationFeasible Xo y₀ ens w' → l1Norm w ≤ l1Norm w') := by rfl

@[simp]
lemma isL1RelaxationOptimal_iff {Xo : Set X} {y₀ : X → Y} {ens : Set (Learner X Y)}
    {w : Learner X Y →₀ ℝ} :
    IsL1RelaxationOptimal Xo y₀ ens w ↔
      IsL1RelaxationFeasible Xo y₀ ens w ∧
        ∀ w', IsL1RelaxationFeasible Xo y₀ ens w' → l1Norm w ≤ l1Norm w' := by rfl

/-- Extended optimal value `ℓ(h) ∈ ℝ≥0∞` of Problem `(R)`, equal to `⊤` when `ens` cannot
realize unit margins on `Xo`. -/
noncomputable def l1OptimalValue (Xo : Set X) (y₀ : X → Y) (ens : Set (Learner X Y)) : ℝ≥0∞ :=
  sInf ((fun w ↦ ENNReal.ofReal (l1Norm w)) '' {w | IsL1RelaxationFeasible Xo y₀ ens w})

lemma l1OptimalValue_def (Xo : Set X) (y₀ : X → Y) (ens : Set (Learner X Y)) :
    l1OptimalValue Xo y₀ ens =
      sInf ((fun w ↦ ENNReal.ofReal (l1Norm w)) ''
        {w | IsL1RelaxationFeasible Xo y₀ ens w}) := by rfl

/-- Any optimal primal solution `w` of `(R)` achieves `ENNReal.ofReal (l1Norm w) = ℓ(ens)`. -/
theorem IsL1RelaxationOptimal.ofReal_l1Norm_eq {Xo : Set X} {y₀ : X → Y} {ens : Set (Learner X Y)}
    {w : Learner X Y →₀ ℝ} (hw : IsL1RelaxationOptimal Xo y₀ ens w) :
    ENNReal.ofReal (l1Norm w) = l1OptimalValue Xo y₀ ens := by
  apply le_antisymm
  · refine le_sInf ?_
    rintro _ ⟨w', hw', rfl⟩
    exact ENNReal.ofReal_le_ofReal (hw.2 w' hw')
  · exact sInf_le ⟨w, hw.1, rfl⟩

/-- `ℓ(ens) < ⊤` holds if and only if Problem `(R)` is feasible on `ens`. -/
theorem l1OptimalValue_lt_top_iff {Xo : Set X} {y₀ : X → Y} {ens : Set (Learner X Y)} :
    l1OptimalValue Xo y₀ ens < ⊤ ↔ ∃ w, IsL1RelaxationFeasible Xo y₀ ens w := by
  rw [l1OptimalValue_def, sInf_lt_iff]
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, _⟩
    exact ⟨w, hw⟩
  · rintro ⟨w, hw⟩
    exact ⟨ENNReal.ofReal (l1Norm w), ⟨w, hw, rfl⟩, ENNReal.ofReal_lt_top⟩

/-- Enlarging the learner subset `ens₁ ⊆ ens₂` can only reduce or preserve `ℓ(ens)`. -/
theorem l1OptimalValue_anti {Xo : Set X} {y₀ : X → Y} {ens₁ ens₂ : Set (Learner X Y)}
    (hsub : ens₁ ⊆ ens₂) : l1OptimalValue Xo y₀ ens₂ ≤ l1OptimalValue Xo y₀ ens₁ :=
  sInf_le_sInf (Set.image_mono fun _ hw ↦ hw.mono hsub)

/-- Improving learner set `ℒ(h) = {h ∈ ℋ : ℓ(h ∪ {h}) < ℓ(h)}`. -/
def improvingLearnerSet (Xo : Set X) (y₀ : X → Y) (family ens : Set (Learner X Y)) :
    Set (Learner X Y) :=
  {h ∈ family | l1OptimalValue Xo y₀ (insert h ens) < l1OptimalValue Xo y₀ ens}

lemma improvingLearnerSet_def (Xo : Set X) (y₀ : X → Y) (family ens : Set (Learner X Y)) :
    improvingLearnerSet Xo y₀ family ens =
      {h ∈ family | l1OptimalValue Xo y₀ (insert h ens) < l1OptimalValue Xo y₀ ens} := by rfl

@[simp]
lemma mem_improvingLearnerSet_iff {Xo : Set X} {y₀ : X → Y} {family ens : Set (Learner X Y)}
    {h : Learner X Y} :
    h ∈ improvingLearnerSet Xo y₀ family ens ↔
      h ∈ family ∧ l1OptimalValue Xo y₀ (insert h ens) < l1OptimalValue Xo y₀ ens := by rfl

/-- Chain inequality `ℓ(ℋ) ≤ ℓ(h ∪ {h'}) ≤ ℓ(h)` (`sections/outerloop.tex`, line 16). -/
theorem l1OptimalValue_extended_le_insert_le {Xo : Set X} {y₀ : X → Y}
    {family ens : Set (Learner X Y)} {h : Learner X Y} (hens : ens ⊆ family) (hh : h ∈ family) :
    l1OptimalValue Xo y₀ family ≤ l1OptimalValue Xo y₀ (insert h ens) ∧
      l1OptimalValue Xo y₀ (insert h ens) ≤ l1OptimalValue Xo y₀ ens :=
  ⟨l1OptimalValue_anti (Set.insert_subset hh hens), l1OptimalValue_anti (Set.subset_insert h ens)⟩

/-- **Pruning guarantee** (`sections/framework.tex`, lines 35–37): `ℒ(h) = ∅` if and only if no
candidate learner `h ∈ ℋ` can be added to `ens` to strictly improve the optimal value of `(R)`. -/
theorem pruning_guarantee (Xo : Set X) (y₀ : X → Y) (family ens : Set (Learner X Y)) :
    improvingLearnerSet Xo y₀ family ens = ∅ ↔
      ∀ h ∈ family, l1OptimalValue Xo y₀ (insert h ens) = l1OptimalValue Xo y₀ ens := by
  rw [Set.eq_empty_iff_forall_notMem]
  refine ⟨fun hemp h hh ↦ ?_, fun heq h ⟨hh, hlt⟩ ↦ hlt.ne (heq h hh)⟩
  have hle : l1OptimalValue Xo y₀ (insert h ens) ≤ l1OptimalValue Xo y₀ ens :=
    l1OptimalValue_anti (Set.subset_insert h ens)
  exact le_antisymm hle (not_lt.mp fun hlt ↦ hemp h ⟨hh, hlt⟩)

/-- When `ens ⊆ family` already achieves the extended optimal value `ℓ(ens) = ℓ(family)`, no
improving learner exists (`sections/outerloop.tex`, line 16). -/
theorem improvingLearnerSet_eq_empty_of_eq_extended {Xo : Set X} {y₀ : X → Y}
    {family ens : Set (Learner X Y)} (hens : ens ⊆ family)
    (heq : l1OptimalValue Xo y₀ ens = l1OptimalValue Xo y₀ family) :
    improvingLearnerSet Xo y₀ family ens = ∅ := by
  rw [pruning_guarantee]
  intro h hh
  have ⟨h₁, h₂⟩ := l1OptimalValue_extended_le_insert_le (Xo := Xo) (y₀ := y₀) hens hh
  exact le_antisymm h₂ (heq ▸ h₁)

end OptimizationProblems

/-! ### Confidence region, plausibility region, separating samples, and faithfulness guarantee -/

section Faithfulness

variable {X Y : Type*}

/-- Confidence region `𝒳_η` (`sections/framework.tex`, lines 50–58): samples in `Xset` where the
initial ensemble `w₀` predicts a class `y₀` with margin strictly greater than `η` over all other
labels. -/
def confidenceRegion (Xset : Set X) (w₀ : Learner X Y →₀ ℝ) (η : ℝ) : Set X :=
  {x ∈ Xset | ∃ y₀ : Y, ∀ y : Y, y ≠ y₀ → η < ensembleMargin w₀ x y₀ y}

lemma confidenceRegion_def (Xset : Set X) (w₀ : Learner X Y →₀ ℝ) (η : ℝ) :
    confidenceRegion Xset w₀ η =
      {x ∈ Xset | ∃ y₀ : Y, ∀ y : Y, y ≠ y₀ → η < ensembleMargin w₀ x y₀ y} := by rfl

@[simp]
lemma mem_confidenceRegion_iff {Xset : Set X} {w₀ : Learner X Y →₀ ℝ} {η : ℝ} {x : X} :
    x ∈ confidenceRegion Xset w₀ η ↔
      x ∈ Xset ∧ ∃ y₀ : Y, ∀ y : Y, y ≠ y₀ → η < ensembleMargin w₀ x y₀ y := by rfl

/-- For `η ≥ 0`, every sample `x ∈ 𝒳_η` admits a strict majority vote under `w₀`, which coincides
with `V₀ x` for any valid majority-vote selector `V₀`. -/
theorem confidenceRegion_eq_with_selector {Xset : Set X} {w₀ : Learner X Y →₀ ℝ} {V₀ : X → Y}
    {η : ℝ} (hη : 0 ≤ η) (hV₀ : IsValidSelector w₀ V₀) :
    confidenceRegion Xset w₀ η =
      {x ∈ Xset | ∀ y : Y, y ≠ V₀ x → η < ensembleMargin w₀ x (V₀ x) y} := by
  ext x
  simp only [mem_confidenceRegion_iff, Set.mem_ofPred_eq, and_congr_right_iff]
  intro _
  refine ⟨?_, fun h ↦ ⟨V₀ x, h⟩⟩
  rintro ⟨y₀, hy₀⟩
  have hstrict : IsStrictMajorityVote w₀ x y₀ :=
    isStrictMajorityVote_iff.mpr fun y hy ↦ lt_of_le_of_lt hη (hy₀ y hy)
  have heq : V₀ x = y₀ := hstrict.selector_eq hV₀
  rwa [heq]

/-- Monotonicity of `confidenceRegion` in the threshold `η`: larger `η` shrinks `𝒳_η`. -/
theorem confidenceRegion_anti (Xset : Set X) (w₀ : Learner X Y →₀ ℝ) {η₁ η₂ : ℝ} (hη : η₁ ≤ η₂) :
    confidenceRegion Xset w₀ η₂ ⊆ confidenceRegion Xset w₀ η₁ := by
  rintro x ⟨hx, y₀, hy₀⟩
  exact ⟨hx, y₀, fun y hy ↦ lt_of_le_of_lt hη (hy₀ y hy)⟩

/-- Setting `η = 0` recovers the full space `Xset` whenever the initial ensemble `w₀` has a
tie-free strict majority vote across `Xset` (`sections/framework.tex`, line 75). -/
theorem confidenceRegion_zero_eq {Xset : Set X} {w₀ : Learner X Y →₀ ℝ} :
    confidenceRegion Xset w₀ 0 = Xset ↔ ∀ x ∈ Xset, ∃ y₀ : Y, IsStrictMajorityVote w₀ x y₀ := by
  simp only [isStrictMajorityVote_iff]
  constructor
  · intro heq x hx
    have hmem : x ∈ confidenceRegion Xset w₀ 0 := heq.symm ▸ hx
    exact hmem.2
  · intro hstrict
    ext x
    exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, hstrict x hx⟩⟩

/-- Plausibility region `𝒳_δ = {x ∈ Xset | ∑_{t ∈ 𝒯} b_t(x) ≥ δ}` (`sections/framework.tex`,
lines 60–67). -/
def plausibilityRegion (Xset : Set X) {T : Type*} (forest : Finset T) (b : T → X → ℝ) (δ : ℝ) :
    Set X :=
  {x ∈ Xset | δ ≤ ∑ t ∈ forest, b t x}

lemma plausibilityRegion_def (Xset : Set X) {T : Type*} (forest : Finset T) (b : T → X → ℝ)
    (δ : ℝ) :
    plausibilityRegion Xset forest b δ = {x ∈ Xset | δ ≤ ∑ t ∈ forest, b t x} := by rfl

@[simp]
lemma mem_plausibilityRegion_iff {Xset : Set X} {T : Type*} {forest : Finset T} {b : T → X → ℝ}
    {δ : ℝ} {x : X} :
    x ∈ plausibilityRegion Xset forest b δ ↔ x ∈ Xset ∧ δ ≤ ∑ t ∈ forest, b t x := by rfl

/-- Monotonicity of `plausibilityRegion` in the threshold `δ`: larger `δ` shrinks `𝒳_δ`. -/
theorem plausibilityRegion_anti (Xset : Set X) {T : Type*} (forest : Finset T) (b : T → X → ℝ)
    {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    plausibilityRegion Xset forest b δ₂ ⊆ plausibilityRegion Xset forest b δ₁ :=
  fun _ ⟨hx, hle⟩ ↦ ⟨hx, hδ.trans hle⟩

/-- Setting `δ = 0` recovers the full space `Xset` whenever per-tree plausibility scores `b_t(x)`
are nonnegative (`sections/framework.tex`, line 75). -/
theorem plausibilityRegion_zero_eq {Xset : Set X} {T : Type*} {forest : Finset T} {b : T → X → ℝ}
    (hb : ∀ t ∈ forest, ∀ x ∈ Xset, 0 ≤ b t x) :
    plausibilityRegion Xset forest b 0 = Xset := by
  ext x
  exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, Finset.sum_nonneg fun t ht ↦ hb t ht x hx⟩⟩

/-- Separating sample region `𝒮_h(w) = {x ∈ 𝒳_η ∩ 𝒳_δ : V(x) ≠ V₀(x)}`
(`\label{eq:separating-samples}`, `sections/framework.tex`, lines 44–47). -/
def separatingSamples (Xset : Set X) (w₀ : Learner X Y →₀ ℝ) (V₀ V : X → Y) {T : Type*}
    (forest : Finset T) (b : T → X → ℝ) (η δ : ℝ) : Set X :=
  {x ∈ confidenceRegion Xset w₀ η ∩ plausibilityRegion Xset forest b δ | V x ≠ V₀ x}

lemma separatingSamples_def (Xset : Set X) (w₀ : Learner X Y →₀ ℝ) (V₀ V : X → Y) {T : Type*}
    (forest : Finset T) (b : T → X → ℝ) (η δ : ℝ) :
    separatingSamples Xset w₀ V₀ V forest b η δ =
      {x ∈ confidenceRegion Xset w₀ η ∩ plausibilityRegion Xset forest b δ |
        V x ≠ V₀ x} := by rfl

@[simp]
lemma mem_separatingSamples_iff {Xset : Set X} {w₀ : Learner X Y →₀ ℝ} {V₀ V : X → Y} {T : Type*}
    {forest : Finset T} {b : T → X → ℝ} {η δ : ℝ} {x : X} :
    x ∈ separatingSamples Xset w₀ V₀ V forest b η δ ↔
      (x ∈ confidenceRegion Xset w₀ η ∧ x ∈ plausibilityRegion Xset forest b δ) ∧
        V x ≠ V₀ x := by rfl

/-- Monotonicity of `separatingSamples` in `(η, δ)`: relaxing faithfulness by increasing `η` and `δ`
shrinks the separating-sample region. -/
theorem separatingSamples_anti (Xset : Set X) (w₀ : Learner X Y →₀ ℝ) (V₀ V : X → Y) {T : Type*}
    (forest : Finset T) (b : T → X → ℝ) {η₁ η₂ δ₁ δ₂ : ℝ} (hη : η₁ ≤ η₂) (hδ : δ₁ ≤ δ₂) :
    separatingSamples Xset w₀ V₀ V forest b η₂ δ₂ ⊆
      separatingSamples Xset w₀ V₀ V forest b η₁ δ₁ :=
  fun _ ⟨⟨hc, hp⟩, hne⟩ ↦ ⟨⟨confidenceRegion_anti Xset w₀ hη hc,
    plausibilityRegion_anti Xset forest b hδ hp⟩, hne⟩

/-- **Faithfulness guarantee** (`sections/framework.tex`, lines 71–73): `𝒮_h(w) = ∅` if and only if
the compressed predictor `V` matches the initial predictor `V₀` across the entire intersection
`𝒳_η ∩ 𝒳_δ`. -/
theorem faithfulness_guarantee (Xset : Set X) (w₀ : Learner X Y →₀ ℝ) (V₀ V : X → Y) {T : Type*}
    (forest : Finset T) (b : T → X → ℝ) (η δ : ℝ) :
    separatingSamples Xset w₀ V₀ V forest b η δ = ∅ ↔
      ∀ x ∈ confidenceRegion Xset w₀ η ∩ plausibilityRegion Xset forest b δ, V x = V₀ x := by
  rw [Set.eq_empty_iff_forall_notMem]
  refine ⟨fun hemp x hx ↦ by_contra fun hne ↦ hemp x ⟨hx, hne⟩,
    fun hfaith x ⟨hx, hne⟩ ↦ hne (hfaith x hx)⟩

end Faithfulness

end Papers.arxiv_2605_06278

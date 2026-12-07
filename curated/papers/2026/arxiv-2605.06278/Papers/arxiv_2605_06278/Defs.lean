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

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finsupp.Order

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Base Learners, Weighted Ensemble Voting, and Weight Norms

Foundational carriers for base learners, finitely-supported ensemble weights, weighted class scores,
pairwise prediction margins, majority-vote classification, and the
`ℓ₀` and `ℓ₁` weight norms from Sections 1–2 of Fabian Akkerman, Julien Ferry, Théo Guyard, and
Thibaut Vidal, *PACE: Prune-And-Compress Ensemble Models* (`arXiv:2605.06278v1`).

## Main declarations

- `Papers.arxiv_2605_06278.Learner`: base learner `h ∈ ℋ` assigning nonnegative class scores
  `h_y(x) ≥ 0`.
- `Papers.arxiv_2605_06278.IsSupportedNonneg`: nonnegative weight vectors `w ≥ 0` supported in a
  prescribed learner subset `ens`.
- `Papers.arxiv_2605_06278.ensembleScore`, `Papers.arxiv_2605_06278.ensembleMargin`: weighted
  ensemble class scores and pairwise class margins.
- `Papers.arxiv_2605_06278.IsMajorityVote`, `Papers.arxiv_2605_06278.IsStrictMajorityVote`,
  `Papers.arxiv_2605_06278.IsValidSelector`: majority-vote prediction.
- `Papers.arxiv_2605_06278.l0Norm`, `Papers.arxiv_2605_06278.l1Norm`: `ℓ₀` support cardinality
  and `ℓ₁` weight norm.

## Source correspondence

- `sections/introduction.tex`: `Learner`, `IsSupportedNonneg`,
  `ensembleScore`, `ensembleMargin`, `IsMajorityVote`, `IsStrictMajorityVote`, `IsValidSelector`.
- `sections/framework.tex` (`\label{prob:l0}`, `\label{prob:l1}` objectives): `l0Norm`, `l1Norm`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_06278

/-! ### Base learners, weighted ensemble scores, and majority vote -/

/-- A base learner `h ∈ ℋ` assigning a nonnegative prediction score `h.score x y ≥ 0` to each
sample `x : X` and class label `y : Y`. -/
@[ext]
structure Learner (X Y : Type*) where
  /-- Nonnegative class score `h_y(x)` assigned to sample `x` and label `y`. -/
  score : X → Y → ℝ
  /-- Every prediction score `h_y(x)` lies in `ℝ₊`. -/
  score_nonneg : ∀ x y, 0 ≤ score x y

section EnsembleVoting

variable {X Y : Type*}

/-- Nonzero scalar rescaling preserves the support of a learner weight vector. -/
theorem support_smul_eq_of_ne_zero {c : ℝ} (hc : c ≠ 0) (w : Learner X Y →₀ ℝ) :
    (c • w).support = w.support := by
  ext h
  simp [hc]

/-- Predicate that a finitely-supported weight vector `w` is supported inside the ensemble subset
`ens` and has nonnegative entries `w ≥ 0`. -/
def IsSupportedNonneg (ens : Set (Learner X Y)) (w : Learner X Y →₀ ℝ) : Prop :=
  (w.support : Set (Learner X Y)) ⊆ ens ∧ ∀ h, 0 ≤ w h

lemma isSupportedNonneg_def (ens : Set (Learner X Y)) (w : Learner X Y →₀ ℝ) :
    IsSupportedNonneg ens w = ((w.support : Set (Learner X Y)) ⊆ ens ∧ ∀ h, 0 ≤ w h) := by rfl

@[simp]
lemma isSupportedNonneg_iff {ens : Set (Learner X Y)} {w : Learner X Y →₀ ℝ} :
    IsSupportedNonneg ens w ↔ (w.support : Set (Learner X Y)) ⊆ ens ∧ ∀ h, 0 ≤ w h := by rfl

/-- Support inclusion projection from `IsSupportedNonneg`. -/
theorem IsSupportedNonneg.support_subset {ens : Set (Learner X Y)} {w : Learner X Y →₀ ℝ}
    (hw : IsSupportedNonneg ens w) : (w.support : Set (Learner X Y)) ⊆ ens := hw.1

/-- Coordinatewise nonnegativity projection from `IsSupportedNonneg`. -/
theorem IsSupportedNonneg.nonneg {ens : Set (Learner X Y)} {w : Learner X Y →₀ ℝ}
    (hw : IsSupportedNonneg ens w) (h : Learner X Y) : 0 ≤ w h := hw.2 h

/-- Monotonicity of `IsSupportedNonneg` under ensemble enlargement `ens₁ ⊆ ens₂`. -/
theorem IsSupportedNonneg.mono {ens₁ ens₂ : Set (Learner X Y)} {w : Learner X Y →₀ ℝ}
    (hw : IsSupportedNonneg ens₁ w) (hsub : ens₁ ⊆ ens₂) : IsSupportedNonneg ens₂ w :=
  ⟨hw.1.trans hsub, hw.2⟩

lemma isSupportedNonneg_zero (ens : Set (Learner X Y)) :
    IsSupportedNonneg ens (0 : Learner X Y →₀ ℝ) := by
  simp

/-- Weighted ensemble score `∑_{h ∈ h} w_h · h_y(x)` assigned to class `y` at sample `x`. -/
noncomputable def ensembleScore (w : Learner X Y →₀ ℝ) (x : X) (y : Y) : ℝ :=
  w.sum fun h wh ↦ wh * h.score x y

lemma ensembleScore_def (w : Learner X Y →₀ ℝ) (x : X) (y : Y) :
    ensembleScore w x y = w.sum fun h wh ↦ wh * h.score x y := by rfl

@[simp]
lemma ensembleScore_zero (x : X) (y : Y) :
    ensembleScore (0 : Learner X Y →₀ ℝ) x y = 0 := by
  simp [ensembleScore]

@[simp]
lemma ensembleScore_single (h : Learner X Y) (c : ℝ) (x : X) (y : Y) :
    ensembleScore (Finsupp.single h c) x y = c * h.score x y := by
  simp [ensembleScore]

lemma ensembleScore_add (w₁ w₂ : Learner X Y →₀ ℝ) (x : X) (y : Y) :
    ensembleScore (w₁ + w₂) x y = ensembleScore w₁ x y + ensembleScore w₂ x y := by
  rw [ensembleScore_def, ensembleScore_def, ensembleScore_def,
    Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]

lemma ensembleScore_smul (c : ℝ) (w : Learner X Y →₀ ℝ) (x : X) (y : Y) :
    ensembleScore (c • w) x y = c * ensembleScore w x y := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rw [ensembleScore_def, ensembleScore_def, Finsupp.sum, Finsupp.sum,
      support_smul_eq_of_ne_zero hc w, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    simp [smul_eq_mul, mul_assoc]

/-- Over a finite ensemble `ens : Finset (Learner X Y)` containing `w.support`, `ensembleScore`
coincides with the explicit finite sum `∑ h ∈ ens, w h * h.score x y`. -/
theorem ensembleScore_eq_sum_finset {ens : Finset (Learner X Y)} {w : Learner X Y →₀ ℝ}
    (hsupp : (w.support : Set (Learner X Y)) ⊆ (ens : Set (Learner X Y))) (x : X) (y : Y) :
    ensembleScore w x y = ∑ h ∈ ens, w h * h.score x y := by
  rw [ensembleScore_def, Finsupp.sum_of_support_subset w (Finset.coe_subset.mp hsupp)
    (fun h wh ↦ wh * h.score x y) (fun _ _ ↦ zero_mul _)]

/-- Weighted ensemble score is nonnegative whenever `w ≥ 0`. -/
theorem ensembleScore_nonneg {w : Learner X Y →₀ ℝ} (hw : ∀ h, 0 ≤ w h) (x : X) (y : Y) :
    0 ≤ ensembleScore w x y := by
  rw [ensembleScore_def, Finsupp.sum]
  exact Finset.sum_nonneg fun h _ ↦ mul_nonneg (hw h) (h.score_nonneg x y)

/-- Pairwise weighted margin `∑_h w_h (h_{y₁}(x) - h_{y₂}(x))` of class `y₁` over `y₂` at `x`. -/
noncomputable def ensembleMargin (w : Learner X Y →₀ ℝ) (x : X) (y₁ y₂ : Y) : ℝ :=
  ensembleScore w x y₁ - ensembleScore w x y₂

lemma ensembleMargin_def (w : Learner X Y →₀ ℝ) (x : X) (y₁ y₂ : Y) :
    ensembleMargin w x y₁ y₂ = ensembleScore w x y₁ - ensembleScore w x y₂ := by rfl

@[simp]
lemma ensembleMargin_self (w : Learner X Y →₀ ℝ) (x : X) (y : Y) :
    ensembleMargin w x y y = 0 := by
  rw [ensembleMargin_def, sub_self]

@[simp]
lemma ensembleMargin_zero (x : X) (y₁ y₂ : Y) :
    ensembleMargin (0 : Learner X Y →₀ ℝ) x y₁ y₂ = 0 := by
  simp [ensembleMargin]

lemma ensembleMargin_skew (w : Learner X Y →₀ ℝ) (x : X) (y₁ y₂ : Y) :
    ensembleMargin w x y₂ y₁ = -ensembleMargin w x y₁ y₂ := by
  rw [ensembleMargin_def, ensembleMargin_def, neg_sub]

lemma ensembleMargin_add (w₁ w₂ : Learner X Y →₀ ℝ) (x : X) (y₁ y₂ : Y) :
    ensembleMargin (w₁ + w₂) x y₁ y₂ = ensembleMargin w₁ x y₁ y₂ + ensembleMargin w₂ x y₁ y₂ := by
  rw [ensembleMargin_def, ensembleScore_add, ensembleScore_add, ensembleMargin_def,
    ensembleMargin_def]
  ring

lemma ensembleMargin_smul (c : ℝ) (w : Learner X Y →₀ ℝ) (x : X) (y₁ y₂ : Y) :
    ensembleMargin (c • w) x y₁ y₂ = c * ensembleMargin w x y₁ y₂ := by
  rw [ensembleMargin_def, ensembleScore_smul, ensembleScore_smul, ← mul_sub, ensembleMargin_def]

@[simp]
lemma ensembleMargin_single (h : Learner X Y) (c : ℝ) (x : X) (y₁ y₂ : Y) :
    ensembleMargin (Finsupp.single h c) x y₁ y₂ = c * (h.score x y₁ - h.score x y₂) := by
  rw [ensembleMargin_def, ensembleScore_single, ensembleScore_single, ← mul_sub]

/-- Expansion of `ensembleMargin` as `∑_{h ∈ w.support} w_h (h_{y₁}(x) - h_{y₂}(x))`. -/
theorem ensembleMargin_eq_finsupp_sum (w : Learner X Y →₀ ℝ) (x : X) (y₁ y₂ : Y) :
    ensembleMargin w x y₁ y₂ = w.sum fun h wh ↦ wh * (h.score x y₁ - h.score x y₂) := by
  rw [ensembleMargin_def, ensembleScore_def, ensembleScore_def, Finsupp.sum, Finsupp.sum,
    Finsupp.sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  ring

/-- Expansion of `ensembleMargin` over an ambient finite ensemble `ens : Finset (Learner X Y)`. -/
theorem ensembleMargin_eq_sum_finset {ens : Finset (Learner X Y)} {w : Learner X Y →₀ ℝ}
    (hsupp : (w.support : Set (Learner X Y)) ⊆ (ens : Set (Learner X Y))) (x : X) (y₁ y₂ : Y) :
    ensembleMargin w x y₁ y₂ = ∑ h ∈ ens, w h * (h.score x y₁ - h.score x y₂) := by
  rw [ensembleMargin_def, ensembleScore_eq_sum_finset hsupp, ensembleScore_eq_sum_finset hsupp,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  ring

/-- Majority-vote optimality `y ∈ argmax_{y' ∈ 𝒴} ∑_h w_h h_{y'}(x)`. -/
def IsMajorityVote (w : Learner X Y →₀ ℝ) (x : X) (y : Y) : Prop :=
  ∀ y' : Y, ensembleScore w x y' ≤ ensembleScore w x y

lemma isMajorityVote_def (w : Learner X Y →₀ ℝ) (x : X) (y : Y) :
    IsMajorityVote w x y = ∀ y' : Y, ensembleScore w x y' ≤ ensembleScore w x y := by rfl

@[simp]
lemma isMajorityVote_iff {w : Learner X Y →₀ ℝ} {x : X} {y : Y} :
    IsMajorityVote w x y ↔ ∀ y' : Y, ensembleScore w x y' ≤ ensembleScore w x y := by rfl

/-- Characterization of `IsMajorityVote` via nonnegative pairwise margins. -/
theorem isMajorityVote_iff_forall_margin_nonneg {w : Learner X Y →₀ ℝ} {x : X} {y : Y} :
    IsMajorityVote w x y ↔ ∀ y' : Y, 0 ≤ ensembleMargin w x y y' := by
  simp [IsMajorityVote, ensembleMargin_def, sub_nonneg]

/-- Existence of at least one majority-vote label when `Y` is finite and nonempty. -/
theorem exists_isMajorityVote [Finite Y] [Nonempty Y] (w : Learner X Y →₀ ℝ) (x : X) :
    ∃ y : Y, IsMajorityVote w x y := by
  cases nonempty_fintype Y
  obtain ⟨y, _, hy⟩ := Finset.exists_max_image Finset.univ (ensembleScore w x) Finset.univ_nonempty
  exact ⟨y, fun y' ↦ hy y' (Finset.mem_univ y')⟩

/-- Strict (tie-free) majority vote: `y` strictly beats every other label `y' ≠ y`. -/
def IsStrictMajorityVote (w : Learner X Y →₀ ℝ) (x : X) (y : Y) : Prop :=
  ∀ y' : Y, y' ≠ y → 0 < ensembleMargin w x y y'

lemma isStrictMajorityVote_def (w : Learner X Y →₀ ℝ) (x : X) (y : Y) :
    IsStrictMajorityVote w x y = ∀ y' : Y, y' ≠ y → 0 < ensembleMargin w x y y' := by rfl

@[simp]
lemma isStrictMajorityVote_iff {w : Learner X Y →₀ ℝ} {x : X} {y : Y} :
    IsStrictMajorityVote w x y ↔ ∀ y' : Y, y' ≠ y → 0 < ensembleMargin w x y y' := by rfl

/-- A strict majority vote is in particular a majority vote. -/
theorem IsStrictMajorityVote.isMajorityVote {w : Learner X Y →₀ ℝ} {x : X} {y : Y}
    (h : IsStrictMajorityVote w x y) : IsMajorityVote w x y := by
  rw [isMajorityVote_iff_forall_margin_nonneg]
  intro y'
  by_cases hy' : y' = y
  · subst hy'; simp
  · exact (h y' hy').le

/-- Uniqueness of a strict majority vote: if `y` is a strict majority vote and `y'` is any
majority vote, then `y' = y`. -/
theorem IsStrictMajorityVote.eq_of_isMajorityVote {w : Learner X Y →₀ ℝ} {x : X} {y y' : Y}
    (hstrict : IsStrictMajorityVote w x y) (hmaj : IsMajorityVote w x y') : y' = y := by
  by_contra hne
  have hpos : 0 < ensembleMargin w x y y' := hstrict y' hne
  have hle : ensembleScore w x y ≤ ensembleScore w x y' := hmaj y
  rw [ensembleMargin_def] at hpos
  linarith

/-- Uniqueness of a strict majority vote label. -/
theorem IsStrictMajorityVote.unique {w : Learner X Y →₀ ℝ} {x : X} {y₁ y₂ : Y}
    (h₁ : IsStrictMajorityVote w x y₁) (h₂ : IsStrictMajorityVote w x y₂) : y₁ = y₂ :=
  (h₁.eq_of_isMajorityVote h₂.isMajorityVote).symm

/-- Predicate that `V : X → Y` is a valid majority-vote selector `V(x) ∈ argmax_y score(x, y)`. -/
def IsValidSelector (w : Learner X Y →₀ ℝ) (V : X → Y) : Prop :=
  ∀ x : X, IsMajorityVote w x (V x)

lemma isValidSelector_def (w : Learner X Y →₀ ℝ) (V : X → Y) :
    IsValidSelector w V = ∀ x : X, IsMajorityVote w x (V x) := by rfl

@[simp]
lemma isValidSelector_iff {w : Learner X Y →₀ ℝ} {V : X → Y} :
    IsValidSelector w V ↔ ∀ x : X, IsMajorityVote w x (V x) := by rfl

/-- Every valid majority-vote selector agrees with a strict majority vote. -/
theorem IsStrictMajorityVote.selector_eq {w : Learner X Y →₀ ℝ} {V : X → Y} {x : X} {y : Y}
    (hstrict : IsStrictMajorityVote w x y) (hV : IsValidSelector w V) : V x = y :=
  hstrict.eq_of_isMajorityVote (hV x)

/-! ### `ℓ₀` and `ℓ₁` weight norms -/

/-- The `ℓ₀`-norm `‖w‖₀`, counting the number of nonzero learner weights in `w`. -/
def l0Norm (w : Learner X Y →₀ ℝ) : ℕ :=
  w.support.card

lemma l0Norm_def (w : Learner X Y →₀ ℝ) : l0Norm w = w.support.card := by rfl

@[simp]
lemma l0Norm_zero : l0Norm (0 : Learner X Y →₀ ℝ) = 0 := by
  simp [l0Norm]

@[simp]
lemma l0Norm_eq_zero_iff {w : Learner X Y →₀ ℝ} : l0Norm w = 0 ↔ w = 0 := by
  simp [l0Norm]

lemma l0Norm_single_of_ne_zero (h : Learner X Y) {c : ℝ} (hc : c ≠ 0) :
    l0Norm (Finsupp.single h c) = 1 := by
  classical
  have hsupp : (Finsupp.single h c).support = {h} := by
    ext h'
    simp [hc]
  rw [l0Norm_def, hsupp, Finset.card_singleton]

/-- Nonzero scalar rescaling leaves the `ℓ₀`-norm `‖w‖₀` invariant. -/
theorem l0Norm_smul_of_ne_zero {c : ℝ} (hc : c ≠ 0) (w : Learner X Y →₀ ℝ) :
    l0Norm (c • w) = l0Norm w := by
  rw [l0Norm_def, l0Norm_def, support_smul_eq_of_ne_zero hc w]

/-- The `ℓ₁`-norm `‖w‖₁ = ∑_h |w_h|` of a finitely-supported weight vector `w`. -/
noncomputable def l1Norm (w : Learner X Y →₀ ℝ) : ℝ :=
  w.sum fun _ wh ↦ |wh|

lemma l1Norm_def (w : Learner X Y →₀ ℝ) : l1Norm w = w.sum fun _ wh ↦ |wh| := by rfl

@[simp]
lemma l1Norm_zero : l1Norm (0 : Learner X Y →₀ ℝ) = 0 := by
  simp [l1Norm]

@[simp]
lemma l1Norm_single (h : Learner X Y) (c : ℝ) : l1Norm (Finsupp.single h c) = |c| := by
  simp [l1Norm]

/-- The `ℓ₁`-norm is nonnegative for every weight vector. -/
theorem l1Norm_nonneg (w : Learner X Y →₀ ℝ) : 0 ≤ l1Norm w := by
  rw [l1Norm_def, Finsupp.sum]
  exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- For nonnegative weights `w ≥ 0`, `‖w‖₁` equals the linear sum `∑_h w_h`. -/
theorem l1Norm_eq_sum_of_nonneg {w : Learner X Y →₀ ℝ} (hw : ∀ h, 0 ≤ w h) :
    l1Norm w = w.sum fun _ wh ↦ wh := by
  rw [l1Norm_def, Finsupp.sum, Finsupp.sum]
  exact Finset.sum_congr rfl fun h _ ↦ abs_of_nonneg (hw h)

/-- Over a finite ensemble `ens : Finset (Learner X Y)` containing `w.support` with `w ≥ 0`,
`l1Norm w = ∑ h ∈ ens, w h`. -/
theorem l1Norm_eq_sum_finset_of_nonneg {ens : Finset (Learner X Y)} {w : Learner X Y →₀ ℝ}
    (hw : IsSupportedNonneg (ens : Set (Learner X Y)) w) :
    l1Norm w = ∑ h ∈ ens, w h := by
  rw [l1Norm_eq_sum_of_nonneg hw.2,
    Finsupp.sum_of_support_subset w (Finset.coe_subset.mp hw.1) (fun _ wh ↦ wh) (fun _ _ ↦ rfl)]

lemma l1Norm_smul (c : ℝ) (w : Learner X Y →₀ ℝ) :
    l1Norm (c • w) = |c| * l1Norm w := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rw [l1Norm_def, l1Norm_def, Finsupp.sum, Finsupp.sum,
      support_smul_eq_of_ne_zero hc w, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    simp [smul_eq_mul, abs_mul]

end EnsembleVoting

end Papers.arxiv_2605_06278

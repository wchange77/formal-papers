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

public import PaperLib.Computability.DecisionTree.ObliqueDecisionTree
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith

/-!
# Functionally-Identical Ensemble Pruning: Core Definitions

Formalizes the multi-class weighted classification ensemble model, majority-voting prediction
rule with deterministic tie-breaking, functionally-identical pruning relation, minimum-size
$\ell_0$ pruning optimization problem, and piecewise-constant decision-tree ensemble interface
from Section 2 of Emine, Forel, Malek, and Vidal (`arXiv:2408.16167v1`).

## Main declarations

- `Papers.arxiv_2408_16167.ensembleClassScore`, `Papers.arxiv_2408_16167.argmaxClass`,
  `Papers.arxiv_2408_16167.ensemblePredict`: weighted multi-class ensemble scores and majority
  voting with deterministic smallest-index tie-breaking.
- `Papers.arxiv_2408_16167.IsFunctionallyIdenticalOn`,
  `Papers.arxiv_2408_16167.IsFunctionallyIdentical`,
  `Papers.arxiv_2408_16167.aggregatedLoss_eq_of_isFunctionallyIdenticalOn`: functionally-identical
  pruning on subsets and the entire feature space, with lossless preservation of arbitrary
  aggregated metrics.
- `Papers.arxiv_2408_16167.supportCard`, `Papers.arxiv_2408_16167.IsFIPEFeasible`,
  `Papers.arxiv_2408_16167.IsFIPEOptimal`, `Papers.arxiv_2408_16167.exists_isFIPEOptimal`:
  $\ell_0$ active-learner count, feasibility and optimality for minimum-size functionally-identical
  pruning, and attainment of the minimum.
- `Papers.arxiv_2408_16167.TreeClassifier`, `Papers.arxiv_2408_16167.treeScore`,
  `Papers.arxiv_2408_16167.hardVotingLeafScores`, `Papers.arxiv_2408_16167.treeEnsemblePredict`,
  `Papers.arxiv_2408_16167.treeEnsemblePredict_eq_of_all_routedLeaf_eq`: multi-class decision
  tree ensembles on `BinaryDecisionTree.ObliqueDecisionTree` and cell-wise constancy of ensemble
  predictions.

## Source correspondence

Corresponds to `sections/2-problem.tex` (`arXiv:2408.16167v1`):

- `\label{sec:prob}`: multi-class classification ensemble setup over feature space $\mathcal{X}$
  with $C$ classes and $M$ weighted classifiers.
- `\label{eq:majority-voting}`: `ensembleClassScore`, `argmaxClass`, `ensemblePredict`,
  `ensemblePredict_eq_of_strict`, `ensemblePredict_smul_pos`.
- `\label{def:faithful}`: `IsFunctionallyIdenticalOn`, `IsFunctionallyIdentical`,
  `aggregatedLoss_eq_of_isFunctionallyIdenticalOn`.
- `\label{opt:fipe}`: `supportCard`, `IsFIPEFeasible`, `IsFIPEOptimal`, `exists_isFIPEOptimal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_16167

open BinaryDecisionTree

/-! ### Section 1: Multi-Class Weighted Ensemble Voting -/

section EnsembleVoting

variable {M C : ℕ} {X : Type*}

/-- Weighted score $\sum_{m=1}^M w_m h_m^{(c)}(x)$ assigned to class
$c \in \mathrm{Fin}\, C$ at $x \in X$ under weights $w : \mathrm{Fin}\, M \to \mathbb{R}$. -/
def ensembleClassScore (h : Fin M → X → Fin C → ℝ) (w : Fin M → ℝ) (x : X) (c : Fin C) : ℝ :=
  ∑ m : Fin M, w m * h m x c

/-- Definitional equality for `ensembleClassScore`. -/
lemma ensembleClassScore_def (h : Fin M → X → Fin C → ℝ) (w : Fin M → ℝ) (x : X) (c : Fin C) :
    ensembleClassScore h w x c = ∑ m : Fin M, w m * h m x c := by
  unfold ensembleClassScore; rfl

/-- Evaluation formula for `ensembleClassScore`. -/
@[simp, grind =]
lemma ensembleClassScore_apply (h : Fin M → X → Fin C → ℝ) (w : Fin M → ℝ) (x : X) (c : Fin C) :
    ensembleClassScore h w x c = ∑ m : Fin M, w m * h m x c := by
  unfold ensembleClassScore; rfl

/-- Scaling the weight vector by $t \in \mathbb{R}$ scales every class score by $t$. -/
lemma ensembleClassScore_smul (h : Fin M → X → Fin C → ℝ) (t : ℝ) (w : Fin M → ℝ) (x : X)
    (c : Fin C) :
    ensembleClassScore h (fun m ↦ t * w m) x c = t * ensembleClassScore h w x c := by
  simp only [ensembleClassScore_apply, mul_assoc, ← Finset.mul_sum]

/-- Two weight vectors agreeing on all learners with nonzero weight produce identical scores. -/
lemma ensembleClassScore_congr_support (h : Fin M → X → Fin C → ℝ) {w₁ w₂ : Fin M → ℝ}
    (hw : ∀ m, w₁ m ≠ 0 ∨ w₂ m ≠ 0 → w₁ m = w₂ m) (x : X) (c : Fin C) :
    ensembleClassScore h w₁ x c = ensembleClassScore h w₂ x c := by
  simp only [ensembleClassScore_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases h0 : w₁ m = 0 ∧ w₂ m = 0
  · simp [h0.1, h0.2]
  · have hor : w₁ m ≠ 0 ∨ w₂ m ≠ 0 := by tauto
    rw [hw m hor]

/-- Recursive helper selecting the smallest index in `{0, ..., k}` maximizing `s`. -/
private noncomputable def argmaxAux [NeZero C] (s : Fin C → ℝ) : ℕ → Fin C
  | 0 => 0
  | k + 1 =>
    if hk : k + 1 < C then
      let prev := argmaxAux s k
      let cur : Fin C := ⟨k + 1, hk⟩
      if s prev < s cur then cur else prev
    else
      argmaxAux s k

private lemma argmaxAux_val_le [NeZero C] (s : Fin C → ℝ) (k : ℕ) :
    (argmaxAux s k).val ≤ k := by
  induction k with
  | zero => simp [argmaxAux]
  | succ k ih =>
    simp only [argmaxAux]
    split_ifs with hk hlt
    · simp
    · omega
    · omega

private lemma le_argmaxAux [NeZero C] (s : Fin C → ℝ) (k j : ℕ) (hjk : j ≤ k) (hjC : j < C) :
    s ⟨j, hjC⟩ ≤ s (argmaxAux s k) := by
  induction k with
  | zero =>
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hjk
    subst hj0
    simp [argmaxAux]
  | succ k ih =>
    simp only [argmaxAux]
    split_ifs with hk hlt
    · rcases Nat.of_le_succ hjk with hle_k | rfl
      · exact (ih hle_k).trans (le_of_lt hlt)
      · exact le_rfl
    · rcases Nat.of_le_succ hjk with hle_k | rfl
      · exact ih hle_k
      · exact le_of_not_gt hlt
    · have hle_k : j ≤ k := by omega
      exact ih hle_k

private lemma argmaxAux_val_le_of_eq [NeZero C] (s : Fin C → ℝ) (k j : ℕ) (hjk : j ≤ k)
    (hjC : j < C) (heq : s ⟨j, hjC⟩ = s (argmaxAux s k)) :
    (argmaxAux s k).val ≤ j := by
  induction k with
  | zero =>
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hjk
    subst hj0
    simp [argmaxAux]
  | succ k ih =>
    simp only [argmaxAux] at heq ⊢
    split_ifs at heq ⊢ with hk hlt
    · rcases Nat.of_le_succ hjk with hle_k | rfl
      · have h1 : s ⟨j, hjC⟩ ≤ s (argmaxAux s k) := le_argmaxAux s k j hle_k hjC
        linarith
      · exact le_rfl
    · rcases Nat.of_le_succ hjk with hle_k | rfl
      · exact ih hle_k heq
      · exact (argmaxAux_val_le s k).trans (Nat.le_succ k)
    · have hle_k : j ≤ k := by omega
      exact ih hle_k heq

/-- Canonical $\arg\max_{c \in \mathrm{Fin}\, C} s(c)$ with deterministic smallest-index
tie-breaking. -/
noncomputable def argmaxClass [NeZero C] (s : Fin C → ℝ) : Fin C :=
  argmaxAux s (C - 1)

/-- Every class score is bounded above by the score of `argmaxClass s`. -/
lemma le_argmaxClass [NeZero C] (s : Fin C → ℝ) (c : Fin C) :
    s c ≤ s (argmaxClass s) := by
  unfold argmaxClass
  have hc : c.val ≤ C - 1 := Nat.le_sub_one_of_lt c.isLt
  exact le_argmaxAux s (C - 1) c.val hc c.isLt

/-- Any class achieving the maximum score has index at least `(argmaxClass s).val`. -/
lemma argmaxClass_val_le_of_eq [NeZero C] {s : Fin C → ℝ} {c : Fin C}
    (h : s c = s (argmaxClass s)) :
    (argmaxClass s).val ≤ c.val := by
  unfold argmaxClass at h ⊢
  have hc : c.val ≤ C - 1 := Nat.le_sub_one_of_lt c.isLt
  exact argmaxAux_val_le_of_eq s (C - 1) c.val hc c.isLt h

/-- If $c^*$ strictly beats every other class $c \ne c^*$, then `argmaxClass s = c*` regardless of
tie-breaking. -/
lemma argmaxClass_eq_of_strict [NeZero C] {s : Fin C → ℝ} {cStar : Fin C}
    (h : ∀ c : Fin C, c ≠ cStar → s c < s cStar) :
    argmaxClass s = cStar := by
  by_contra hne
  have h1 := h (argmaxClass s) hne
  have h2 := le_argmaxClass s cStar
  linarith

/-- Positive scalar multiplication preserves `argmaxClass` including tie-breaking. -/
lemma argmaxClass_smul_pos [NeZero C] (s : Fin C → ℝ) {t : ℝ} (ht : 0 < t) :
    argmaxClass (fun c ↦ t * s c) = argmaxClass s := by
  apply Fin.ext
  apply le_antisymm
  · apply argmaxClass_val_le_of_eq
    have h1 : s (argmaxClass (fun c ↦ t * s c)) ≤ s (argmaxClass s) :=
      le_argmaxClass s _
    have h2 : t * s (argmaxClass s) ≤ t * s (argmaxClass (fun c ↦ t * s c)) :=
      le_argmaxClass (fun c ↦ t * s c) (argmaxClass s)
    have h3 : s (argmaxClass s) ≤ s (argmaxClass (fun c ↦ t * s c)) :=
      (mul_le_mul_iff_of_pos_left ht).mp h2
    exact congrArg (t * ·) (le_antisymm h3 h1)
  · apply argmaxClass_val_le_of_eq
    have h1 : s (argmaxClass (fun c ↦ t * s c)) ≤ s (argmaxClass s) :=
      le_argmaxClass s _
    have h2 : t * s (argmaxClass s) ≤ t * s (argmaxClass (fun c ↦ t * s c)) :=
      le_argmaxClass (fun c ↦ t * s c) (argmaxClass s)
    have h3 : s (argmaxClass s) ≤ s (argmaxClass (fun c ↦ t * s c)) :=
      (mul_le_mul_iff_of_pos_left ht).mp h2
    exact le_antisymm h1 h3

/-- Pointwise-equal score vectors yield the same `argmaxClass`. -/
lemma argmaxClass_congr [NeZero C] {s₁ s₂ : Fin C → ℝ} (h : ∀ c, s₁ c = s₂ c) :
    argmaxClass s₁ = argmaxClass s₂ := by
  have hfun : s₁ = s₂ := funext h
  rw [hfun]

/-- Multi-class ensemble prediction function $H(x; w) = \arg\max_{c \in \mathrm{Fin}\, C}
\sum_{m=1}^M w_m h_m^{(c)}(x)$ with deterministic tie-breaking. -/
noncomputable def ensemblePredict [NeZero C] (h : Fin M → X → Fin C → ℝ) (w : Fin M → ℝ)
    (x : X) : Fin C :=
  argmaxClass (ensembleClassScore h w x)

/-- Definitional equality for `ensemblePredict`. -/
lemma ensemblePredict_def [NeZero C] (h : Fin M → X → Fin C → ℝ) (w : Fin M → ℝ) (x : X) :
    ensemblePredict h w x = argmaxClass (ensembleClassScore h w x) := by
  unfold ensemblePredict; rfl

/-- Evaluation formula for `ensemblePredict`. -/
@[simp, grind =]
lemma ensemblePredict_apply [NeZero C] (h : Fin M → X → Fin C → ℝ) (w : Fin M → ℝ) (x : X) :
    ensemblePredict h w x = argmaxClass (ensembleClassScore h w x) := by
  unfold ensemblePredict; rfl

/-- The predicted class achieves at least as large a weighted score as every other class. -/
lemma le_ensemblePredict [NeZero C] (h : Fin M → X → Fin C → ℝ) (w : Fin M → ℝ) (x : X)
    (c : Fin C) :
    ensembleClassScore h w x c ≤ ensembleClassScore h w x (ensemblePredict h w x) :=
  le_argmaxClass (ensembleClassScore h w x) c

/-- If $c^*$ has strictly larger weighted score than all $c \ne c^*$, then `ensemblePredict`
returns $c^*$. -/
lemma ensemblePredict_eq_of_strict [NeZero C] (h : Fin M → X → Fin C → ℝ) (w : Fin M → ℝ) (x : X)
    {cStar : Fin C}
    (hstrict : ∀ c : Fin C, c ≠ cStar →
      ensembleClassScore h w x c < ensembleClassScore h w x cStar) :
    ensemblePredict h w x = cStar :=
  argmaxClass_eq_of_strict hstrict

/-- Scaling all learner weights by a positive scalar $t > 0$ leaves `ensemblePredict` unchanged. -/
lemma ensemblePredict_smul_pos [NeZero C] (h : Fin M → X → Fin C → ℝ) {t : ℝ} (ht : 0 < t)
    (w : Fin M → ℝ) (x : X) :
    ensemblePredict h (fun m ↦ t * w m) x = ensemblePredict h w x := by
  simp only [ensemblePredict_apply]
  have hfun : ensembleClassScore h (fun m ↦ t * w m) x =
      fun c ↦ t * ensembleClassScore h w x c :=
    funext fun c ↦ ensembleClassScore_smul h t w x c
  rw [hfun]
  exact argmaxClass_smul_pos (ensembleClassScore h w x) ht

/-- Weight vectors agreeing on active learners yield identical predictions. -/
lemma ensemblePredict_congr_support [NeZero C] (h : Fin M → X → Fin C → ℝ) {w₁ w₂ : Fin M → ℝ}
    (hw : ∀ m, w₁ m ≠ 0 ∨ w₂ m ≠ 0 → w₁ m = w₂ m) (x : X) :
    ensemblePredict h w₁ x = ensemblePredict h w₂ x := by
  simp only [ensemblePredict_apply]
  exact argmaxClass_congr fun c ↦ ensembleClassScore_congr_support h hw x c

end EnsembleVoting

/-! ### Section 2: Functionally-Identical Pruning and Minimum-Size Problem -/

section FunctionalIdentity

variable {M C : ℕ} [NeZero C] {X : Type*}

/-- A pruned ensemble with weights $w$ is functionally identical to $\alpha$ on a subset
$S \subseteq X$ if $H(x; w) = H(x; \alpha)$ for all $x \in S$. -/
def IsFunctionallyIdenticalOn (S : Set X) (h : Fin M → X → Fin C → ℝ)
    (α w : Fin M → ℝ) : Prop :=
  ∀ x ∈ S, ensemblePredict h w x = ensemblePredict h α x

/-- Definitional equality for `IsFunctionallyIdenticalOn`. -/
lemma isFunctionallyIdenticalOn_def (S : Set X) (h : Fin M → X → Fin C → ℝ)
    (α w : Fin M → ℝ) :
    IsFunctionallyIdenticalOn S h α w =
      ∀ x ∈ S, ensemblePredict h w x = ensemblePredict h α x := by
  unfold IsFunctionallyIdenticalOn; rfl

/-- Unfolding equivalence for `IsFunctionallyIdenticalOn`. -/
@[simp, grind =]
lemma isFunctionallyIdenticalOn_iff (S : Set X) (h : Fin M → X → Fin C → ℝ)
    (α w : Fin M → ℝ) :
    IsFunctionallyIdenticalOn S h α w ↔
      ∀ x ∈ S, ensemblePredict h w x = ensemblePredict h α x := by
  unfold IsFunctionallyIdenticalOn; rfl

/-- A pruned ensemble with weights $w$ is functionally identical to $\alpha$ on the entire feature
space $X$ if $H(x; w) = H(x; \alpha)$ for all $x \in X$. -/
def IsFunctionallyIdentical (h : Fin M → X → Fin C → ℝ) (α w : Fin M → ℝ) : Prop :=
  ∀ x : X, ensemblePredict h w x = ensemblePredict h α x

/-- Definitional equality for `IsFunctionallyIdentical`. -/
lemma isFunctionallyIdentical_def (h : Fin M → X → Fin C → ℝ) (α w : Fin M → ℝ) :
    IsFunctionallyIdentical h α w =
      ∀ x : X, ensemblePredict h w x = ensemblePredict h α x := by
  unfold IsFunctionallyIdentical; rfl

/-- Unfolding equivalence for `IsFunctionallyIdentical`. -/
@[simp, grind =]
lemma isFunctionallyIdentical_iff (h : Fin M → X → Fin C → ℝ) (α w : Fin M → ℝ) :
    IsFunctionallyIdentical h α w ↔
      ∀ x : X, ensemblePredict h w x = ensemblePredict h α x := by
  unfold IsFunctionallyIdentical; rfl

/-- Global functional identity is equivalent to functional identity on `Set.univ`. -/
lemma isFunctionallyIdentical_iff_on_univ (h : Fin M → X → Fin C → ℝ) (α w : Fin M → ℝ) :
    IsFunctionallyIdentical h α w ↔ IsFunctionallyIdenticalOn Set.univ h α w := by
  simp

/-- Functional identity on $S$ is reflexive. -/
lemma isFunctionallyIdenticalOn_refl (S : Set X) (h : Fin M → X → Fin C → ℝ) (α : Fin M → ℝ) :
    IsFunctionallyIdenticalOn S h α α :=
  fun _ _ ↦ rfl

/-- Functional identity on $S$ is symmetric. -/
lemma isFunctionallyIdenticalOn_symm {S : Set X} {h : Fin M → X → Fin C → ℝ}
    {α w : Fin M → ℝ} (hw : IsFunctionallyIdenticalOn S h α w) :
    IsFunctionallyIdenticalOn S h w α :=
  fun x hx ↦ (hw x hx).symm

/-- Functional identity on $S$ is transitive. -/
lemma isFunctionallyIdenticalOn_trans {S : Set X} {h : Fin M → X → Fin C → ℝ}
    {w₁ w₂ w₃ : Fin M → ℝ}
    (h12 : IsFunctionallyIdenticalOn S h w₁ w₂)
    (h23 : IsFunctionallyIdenticalOn S h w₂ w₃) :
    IsFunctionallyIdenticalOn S h w₁ w₃ :=
  fun x hx ↦ (h23 x hx).trans (h12 x hx)

/-- Functional identity restricts monotonically to smaller subsets. -/
lemma isFunctionallyIdenticalOn_mono {S₁ S₂ : Set X} (hsub : S₁ ⊆ S₂)
    {h : Fin M → X → Fin C → ℝ} {α w : Fin M → ℝ}
    (hw : IsFunctionallyIdenticalOn S₂ h α w) :
    IsFunctionallyIdenticalOn S₁ h α w :=
  fun x hx ↦ hw x (hsub hx)

/-- Global functional identity implies functional identity on any subset $S$. -/
lemma isFunctionallyIdenticalOn_of_global (S : Set X) {h : Fin M → X → Fin C → ℝ}
    {α w : Fin M → ℝ} (hw : IsFunctionallyIdentical h α w) :
    IsFunctionallyIdenticalOn S h α w :=
  fun x _ ↦ hw x

/-- Global functional identity is reflexive. -/
lemma isFunctionallyIdentical_refl (h : Fin M → X → Fin C → ℝ) (α : Fin M → ℝ) :
    IsFunctionallyIdentical h α α :=
  fun _ ↦ rfl

/-- Global functional identity is symmetric. -/
lemma isFunctionallyIdentical_symm {h : Fin M → X → Fin C → ℝ} {α w : Fin M → ℝ}
    (hw : IsFunctionallyIdentical h α w) :
    IsFunctionallyIdentical h w α :=
  fun x ↦ (hw x).symm

/-- Global functional identity is transitive. -/
lemma isFunctionallyIdentical_trans {h : Fin M → X → Fin C → ℝ} {w₁ w₂ w₃ : Fin M → ℝ}
    (h12 : IsFunctionallyIdentical h w₁ w₂) (h23 : IsFunctionallyIdentical h w₂ w₃) :
    IsFunctionallyIdentical h w₁ w₃ :=
  fun x ↦ (h23 x).trans (h12 x)

/-- Any aggregated metric or empirical loss over a dataset contained in $S$ is preserved
exactly by a functionally-identical pruned ensemble (`sections/0-abstract.tex`). -/
theorem aggregatedLoss_eq_of_isFunctionallyIdenticalOn {n : ℕ} {Y : Type*}
    {S : Set X} {h : Fin M → X → Fin C → ℝ} {α w : Fin M → ℝ}
    (hw : IsFunctionallyIdenticalOn S h α w) (xs : Fin n → X) (ys : Fin n → Y)
    (hxs : ∀ i : Fin n, xs i ∈ S) (loss : Fin C → Y → ℝ) :
    ∑ i : Fin n, loss (ensemblePredict h w (xs i)) (ys i) =
      ∑ i : Fin n, loss (ensemblePredict h α (xs i)) (ys i) := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hw (xs i) (hxs i)]

/-- Number of active learners $\|w\|_0 = |\{m \in \mathrm{Fin}\, M \mid w_m \ne 0\}|$ in an
ensemble weight vector $w$. -/
noncomputable def supportCard (w : Fin M → ℝ) : ℕ :=
  (Finset.univ.filter fun m : Fin M ↦ w m ≠ 0).card

/-- Definitional equality for `supportCard`. -/
lemma supportCard_def (w : Fin M → ℝ) :
    supportCard w = (Finset.univ.filter fun m : Fin M ↦ w m ≠ 0).card := by
  unfold supportCard; rfl

/-- The $\ell_0$ support size never exceeds the total number of learners $M$. -/
lemma supportCard_le (w : Fin M → ℝ) : supportCard w ≤ M := by
  simpa [supportCard_def] using
    (Finset.card_filter_le (s := (Finset.univ : Finset (Fin M))) (p := fun m ↦ w m ≠ 0))

/-- The zero weight vector has support size $0$. -/
@[simp]
lemma supportCard_zero : supportCard (0 : Fin M → ℝ) = 0 := by
  simp [supportCard_def]

/-- Scaling a weight vector by a nonzero scalar preserves its $\ell_0$ support size. -/
lemma supportCard_smul {t : ℝ} (ht : t ≠ 0) (w : Fin M → ℝ) :
    supportCard (fun m ↦ t * w m) = supportCard w := by
  simp only [supportCard_def]
  congr 1
  ext m
  simp [ht]

/-- Support size is $0$ if and only if all weights vanish. -/
lemma supportCard_eq_zero_iff (w : Fin M → ℝ) :
    supportCard w = 0 ↔ ∀ m, w m = 0 := by
  simp [supportCard_def]

/-- Any nonzero coordinate guarantees positive support size. -/
lemma supportCard_pos_of_ne_zero {w : Fin M → ℝ} {m : Fin M} (hm : w m ≠ 0) :
    0 < supportCard w := by
  rw [supportCard_def, Finset.card_pos]
  exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩⟩

/-- Feasibility in the minimum-size functionally-identical pruning problem:
nonnegative weights $w \ge 0$ yielding global functional identity on $X$. -/
def IsFIPEFeasible (h : Fin M → X → Fin C → ℝ) (α w : Fin M → ℝ) : Prop :=
  (∀ m, 0 ≤ w m) ∧ IsFunctionallyIdentical h α w

/-- Definitional equality for `IsFIPEFeasible`. -/
lemma isFIPEFeasible_def (h : Fin M → X → Fin C → ℝ) (α w : Fin M → ℝ) :
    IsFIPEFeasible h α w = ((∀ m, 0 ≤ w m) ∧ IsFunctionallyIdentical h α w) := by
  unfold IsFIPEFeasible; rfl

/-- Unfolding equivalence for `IsFIPEFeasible`. -/
@[simp, grind =]
lemma isFIPEFeasible_iff (h : Fin M → X → Fin C → ℝ) (α w : Fin M → ℝ) :
    IsFIPEFeasible h α w ↔ (∀ m, 0 ≤ w m) ∧ IsFunctionallyIdentical h α w := by
  unfold IsFIPEFeasible; rfl

/-- Optimality in Problem: $w$ is feasible and minimizes $\|w\|_0$ over all
feasible weight vectors. -/
def IsFIPEOptimal (h : Fin M → X → Fin C → ℝ) (α w : Fin M → ℝ) : Prop :=
  IsFIPEFeasible h α w ∧ ∀ w', IsFIPEFeasible h α w' → supportCard w ≤ supportCard w'

/-- Definitional equality for `IsFIPEOptimal`. -/
lemma isFIPEOptimal_def (h : Fin M → X → Fin C → ℝ) (α w : Fin M → ℝ) :
    IsFIPEOptimal h α w =
      (IsFIPEFeasible h α w ∧ ∀ w', IsFIPEFeasible h α w' → supportCard w ≤ supportCard w') := by
  unfold IsFIPEOptimal; rfl

/-- Unfolding equivalence for `IsFIPEOptimal`. -/
@[simp, grind =]
lemma isFIPEOptimal_iff (h : Fin M → X → Fin C → ℝ) (α w : Fin M → ℝ) :
    IsFIPEOptimal h α w ↔
      IsFIPEFeasible h α w ∧ ∀ w', IsFIPEFeasible h α w' → supportCard w ≤ supportCard w' := by
  unfold IsFIPEOptimal; rfl

/-- Whenever the original ensemble has nonnegative weights $\alpha \ge 0$, Problem attains its
minimum support size. -/
theorem exists_isFIPEOptimal (h : Fin M → X → Fin C → ℝ) {α : Fin M → ℝ}
    (hα : ∀ m, 0 ≤ α m) :
    ∃ w : Fin M → ℝ, IsFIPEOptimal h α w := by
  classical
  let P : ℕ → Prop := fun k ↦ ∃ w : Fin M → ℝ, IsFIPEFeasible h α w ∧ supportCard w = k
  have hP_ex : ∃ k, P k := ⟨supportCard α, α, ⟨hα, isFunctionallyIdentical_refl h α⟩, rfl⟩
  obtain ⟨wStar, hwStar_feas, hwStar_card⟩ := Nat.find_spec hP_ex
  refine ⟨wStar, hwStar_feas, fun w' hw' ↦ ?_⟩
  rw [hwStar_card]
  exact Nat.find_min' hP_ex ⟨w', hw', rfl⟩

end FunctionalIdentity

/-! ### Section 3: Multi-Class Decision Tree Ensembles -/

section TreeEnsembles

/-- A multi-class decision-tree classifier over $p$ features and $C$ classes, pairing a binary
decision tree `ObliqueDecisionTree (Fin p) ℝ` with leaf score vectors
$\mathbb{N} \to \mathrm{Fin}\, C \to \mathbb{R}$. -/
abbrev TreeClassifier (p C : ℕ) : Type :=
  ObliqueDecisionTree (Fin p) ℝ × (ℕ → Fin C → ℝ)

/-- Class score vector evaluated by a `TreeClassifier` at input
$x : \mathrm{Fin}\, p \to \mathbb{R}$ by routing $x$ to its terminal leaf $\ell_T(x)$ and reading
the leaf's score for class $c$. -/
noncomputable def treeScore {p C : ℕ} (tc : TreeClassifier p C) (x : Fin p → ℝ) (c : Fin C) : ℝ :=
  tc.2 (tc.1.routedLeaf x) c

/-- Definitional equality for `treeScore`. -/
lemma treeScore_def {p C : ℕ} (tc : TreeClassifier p C) (x : Fin p → ℝ) (c : Fin C) :
    treeScore tc x c = tc.2 (tc.1.routedLeaf x) c := by
  unfold treeScore; rfl

/-- Evaluation formula for `treeScore`. -/
@[simp, grind =]
lemma treeScore_apply {p C : ℕ} (tc : TreeClassifier p C) (x : Fin p → ℝ) (c : Fin C) :
    treeScore tc x c = tc.2 (tc.1.routedLeaf x) c := by
  unfold treeScore; rfl

/-- Hard-voting binary leaf score vector $h_m^{(c)}(x) \in \{0, 1\}$
(`sections/2-problem.tex:15`), assigning $1$ to the leaf's predicted class `leafLabel ℓ` and $0$ to
all other classes. -/
def hardVotingLeafScores {C : ℕ} (leafLabel : ℕ → Fin C) (ℓ : ℕ) (c : Fin C) : ℝ :=
  if c = leafLabel ℓ then 1 else 0

/-- Definitional equality for `hardVotingLeafScores`. -/
lemma hardVotingLeafScores_def {C : ℕ} (leafLabel : ℕ → Fin C) (ℓ : ℕ) (c : Fin C) :
    hardVotingLeafScores leafLabel ℓ c = if c = leafLabel ℓ then 1 else 0 := by
  unfold hardVotingLeafScores; rfl

/-- Evaluation formula for `hardVotingLeafScores`. -/
@[simp, grind =]
lemma hardVotingLeafScores_apply {C : ℕ} (leafLabel : ℕ → Fin C) (ℓ : ℕ) (c : Fin C) :
    hardVotingLeafScores leafLabel ℓ c = if c = leafLabel ℓ then 1 else 0 := by
  unfold hardVotingLeafScores; rfl

/-- Hard-voting leaf scores lie in $[0, 1]$. -/
lemma hardVotingLeafScores_mem_Icc {C : ℕ} (leafLabel : ℕ → Fin C) (ℓ : ℕ) (c : Fin C) :
    hardVotingLeafScores leafLabel ℓ c ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [hardVotingLeafScores_apply, Set.mem_Icc]
  split_ifs <;> constructor <;> norm_num

/-- Weighted ensemble prediction of $M$ decision-tree classifiers at
$x : \mathrm{Fin}\, p \to \mathbb{R}$. -/
noncomputable def treeEnsemblePredict {M p C : ℕ} [NeZero C] (trees : Fin M → TreeClassifier p C)
    (w : Fin M → ℝ) (x : Fin p → ℝ) : Fin C :=
  ensemblePredict (fun m ↦ treeScore (trees m)) w x

/-- Definitional equality for `treeEnsemblePredict`. -/
lemma treeEnsemblePredict_def {M p C : ℕ} [NeZero C] (trees : Fin M → TreeClassifier p C)
    (w : Fin M → ℝ) (x : Fin p → ℝ) :
    treeEnsemblePredict trees w x = ensemblePredict (fun m ↦ treeScore (trees m)) w x := by
  unfold treeEnsemblePredict; rfl

/-- Evaluation formula for `treeEnsemblePredict`. -/
@[simp, grind =]
lemma treeEnsemblePredict_apply {M p C : ℕ} [NeZero C] (trees : Fin M → TreeClassifier p C)
    (w : Fin M → ℝ) (x : Fin p → ℝ) :
    treeEnsemblePredict trees w x = ensemblePredict (fun m ↦ treeScore (trees m)) w x := by
  unfold treeEnsemblePredict; rfl

/-- Two inputs routed to the same leaf of a tree receive identical class scores. -/
lemma treeScore_eq_of_routedLeaf_eq {p C : ℕ} (tc : TreeClassifier p C) {x y : Fin p → ℝ}
    (hleaf : tc.1.routedLeaf x = tc.1.routedLeaf y) (c : Fin C) :
    treeScore tc x c = treeScore tc y c := by
  simp only [treeScore_apply]
  rw [hleaf]

/-- On any joint leaf cell $\bigcap_{m=1}^M R_{m, \ell_m}$, every weighted tree ensemble produces
the exact same class prediction (`proofs/fipe-terminates.tex`). -/
theorem treeEnsemblePredict_eq_of_all_routedLeaf_eq {M p C : ℕ} [NeZero C]
    (trees : Fin M → TreeClassifier p C) (w : Fin M → ℝ) {x y : Fin p → ℝ}
    (hcells : ∀ m : Fin M, (trees m).1.routedLeaf x = (trees m).1.routedLeaf y) :
    treeEnsemblePredict trees w x = treeEnsemblePredict trees w y := by
  simp only [treeEnsemblePredict_apply, ensemblePredict_apply]
  refine argmaxClass_congr fun c ↦ ?_
  simp only [ensembleClassScore_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [treeScore_eq_of_routedLeaf_eq (trees m) (hcells m) c]

end TreeEnsembles

end Papers.arxiv_2408_16167

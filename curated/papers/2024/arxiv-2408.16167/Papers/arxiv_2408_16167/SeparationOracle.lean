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

import Mathlib.Tactic.Linarith

/-!
# Separation Oracle, Path Flow Linearization, and Feature Consistency

Formalizes the separation oracle and its mixed-integer linear programming formulation for additive
tree ensembles from Section 3.2 and Appendix A.2
(`sections/a-method.tex`) of Emine, Forel, Malek, and Vidal (`arXiv:2408.16167v1`):

- Pairwise separation problem, strict-margin original-class formulation, and
  $\varepsilon$-margin formulation, proving certification of global functional identity when no
  class
  pair admits a positive separation objective (`isFunctionallyIdentical_of_nonpos_separation`).
- Tree path flow equations (`\label{eq:sep-pair-cons-lin-root}`–
  `\label{eq:sep-pair-cons-lin-final}`) on `BinaryDecisionTree.ObliqueDecisionTree`
  (`BreadthFirstIndexing` breadth-first trees), proving that continuous flow variables `f v ≥ 0`
  satisfying the root, child-conservation, and depth-wise branching consistency constraints are
  forced to `{0, 1}`-valued unique root-to-leaf path indicators matching `routedLeaf`.
- Linearized leaf-flow separation objective and constraints and
  proof of equivalence with the point-wise ensemble scores when `f` encodes a point's routed paths.
- Feature-consistency linear constraints for continuous thresholds
  (`\label{eq:sep-pair-cons-lin-continuous-order}`–
  `\label{eq:sep-pair-cons-lin-continuous-right}`), binary features
  (`\label{eq:sep-pair-cons-lin-binary-left}`–`\label{eq:sep-pair-cons-lin-binary-right}`), and
  categorical features (`\label{eq:sep-pair-cons-lin-categorical-sum}`–
  `\label{eq:sep-pair-cons-lin-categorical-right}`), proving both soundness (every feature vector
  yields valid consistent auxiliary and path-flow values) and completeness (every valid
  feature-consistent flow solution corresponds to a realizable input point `x` in the intersection
  of active leaf cells).

## Main declarations

- `Papers.arxiv_2408_16167.IsSeparationOracle`,
  `Papers.arxiv_2408_16167.pairSeparationObjective`,
  `Papers.arxiv_2408_16167.isFunctionallyIdentical_of_nonpos_separation`: pairwise separation
  oracle specification and equivalence certification.
- `Papers.arxiv_2408_16167.SatisfiesTreeFlowConstraints`,
  `Papers.arxiv_2408_16167.treeFlow_eq_zero_or_one`,
  `Papers.arxiv_2408_16167.treeFlow_unique_active_leaf`: binary forcing of continuous tree path
  flows and exact identification of the unique active leaf.
- `Papers.arxiv_2408_16167.treePointFlow`,
  `Papers.arxiv_2408_16167.treePointFlow_satisfiesTreeFlowConstraints`,
  `Papers.arxiv_2408_16167.leafFlowScoreDiff_eq_pairSeparationObjective`: canonical point-induced
  flows and exact agreement of leaf-flow separation sums with ensemble score differences.
- `Papers.arxiv_2408_16167.SatisfiesContinuousConsistency`,
  `Papers.arxiv_2408_16167.SatisfiesBinaryConsistency`,
  `Papers.arxiv_2408_16167.SatisfiesCategoricalConsistency`,
  `Papers.arxiv_2408_16167.continuousConsistency_realizes_thresholds`,
  `Papers.arxiv_2408_16167.binaryConsistency_realizes_values`,
  `Papers.arxiv_2408_16167.categoricalConsistency_realizes_values`: soundness and witness
  realizability for continuous, binary, and categorical feature consistency constraints.

## Source correspondence

Corresponds to `sections/4-oracle.tex` and
`sections/a-method.tex` (`arXiv:2408.16167v1`):

- `\label{subsec:separation-oracle}`, `\label{eq:sep-pair}`: `IsSeparationOracle`,
  `pairSeparationObjective`, `ensemblePredict_ne_of_pairSeparation_pos`,
  `isFunctionallyIdentical_of_nonpos_separation`.
- `\label{eq:sep-pair-cons-inequality}`, `\label{eq:sep-pair-diff}`:
  `SatisfiesStrictOrigMargin`, `SatisfiesEpsOrigMargin`, `origPredict_eq_of_strictOrigMargin`,
  `origPredict_eq_of_epsOrigMargin`.
- `\label{eq:sep-pair-cons-lin-root}`,
  `\label{eq:sep-pair-cons-lin-final}`: `SatisfiesTreeFlowConstraints`, `treeFlow_eq_zero_or_one`,
  `treeFlow_unique_active_leaf`, `treePointFlow_satisfiesTreeFlowConstraints`.
- `\label{eq:sep-pair-cons-lin}`, `\label{rem:cell}`: `leafFlowScoreDiff`,
  `leafFlowScoreDiff_eq_pairSeparationObjective`,
  `treeEnsemblePredict_eq_on_cell_of_leafFlows`.
- `\label{eq:sep-pair-cons-lin-continuous-order}`,
  `\label{eq:sep-pair-cons-lin-continuous-right}`: `SatisfiesContinuousConsistency`,
  `continuousConsistency_sound`, `continuousConsistency_realizes_thresholds`.
- `\label{eq:sep-pair-cons-lin-binary-left}`, `\label{eq:sep-pair-cons-lin-binary-right}`:
  `SatisfiesBinaryConsistency`, `binaryConsistency_sound`, `binaryConsistency_realizes_values`.
- `\label{eq:sep-pair-cons-lin-categorical-sum}`,
  `\label{eq:sep-pair-cons-lin-categorical-right}`: `SatisfiesCategoricalConsistency`,
  `categoricalConsistency_sound`, `categoricalConsistency_realizes_values`.

## Formalization Notes

- In `sections/4-oracle.tex:18`, non-positivity ($\le 0$) of `pairSeparationObjective` across all
  $x \in \mathcal{X}$ allows exact score ties ($= 0$) that can flip predictions under deterministic
  tie-breaking (`nonpos_separation_tie_counterexample` in `Examples.lean`); strict negativity
  (`isFunctionallyIdentical_of_nonpos_separation`) certifies functional identity.
-/

public section

namespace Papers.arxiv_2408_16167

open BinaryDecisionTree

/-! ### Section 1: Pairwise Separation Oracle (`\label{eq:sep-pair}`–`\label{eq:sep-pair-diff}`) -/

section SeparationOracle

section CoreOracle

variable {M C : ℕ} [NeZero C] {X : Type*}

/-- Abstract specification of a separation oracle (`sections/3-prune.tex:12`): given candidate
weights $w$, it returns a finite set
$\mathcal{S} \subset X$ of separating points where $H(x; w) \ne H(x; \alpha)$, and returns
$\varnothing$ if and only if $w$ is functionally identical to $\alpha$ on the entire space $X$. -/
def IsSeparationOracle (h : Fin M → X → Fin C → ℝ) (α : Fin M → ℝ)
    (oracle : (Fin M → ℝ) → Finset X) : Prop :=
  ∀ w : Fin M → ℝ,
    (∀ x ∈ oracle w, ensemblePredict h w x ≠ ensemblePredict h α x) ∧
    (oracle w = ∅ ↔ IsFunctionallyIdentical h α w)

/-- Definitional equality for `IsSeparationOracle`. -/
lemma isSeparationOracle_def (h : Fin M → X → Fin C → ℝ) (α : Fin M → ℝ)
    (oracle : (Fin M → ℝ) → Finset X) :
    IsSeparationOracle h α oracle =
      ∀ w : Fin M → ℝ,
        (∀ x ∈ oracle w, ensemblePredict h w x ≠ ensemblePredict h α x) ∧
        (oracle w = ∅ ↔ IsFunctionallyIdentical h α w) := by
  unfold IsSeparationOracle; rfl

/-- Unfolding equivalence for `IsSeparationOracle`. -/
@[simp, grind =]
lemma isSeparationOracle_iff (h : Fin M → X → Fin C → ℝ) (α : Fin M → ℝ)
    (oracle : (Fin M → ℝ) → Finset X) :
    IsSeparationOracle h α oracle ↔
      ∀ w : Fin M → ℝ,
        (∀ x ∈ oracle w, ensemblePredict h w x ≠ ensemblePredict h α x) ∧
        (oracle w = ∅ ↔ IsFunctionallyIdentical h α w) := by
  unfold IsSeparationOracle; rfl

/-- Canonical separation oracle selecting a single separating point whenever $w$ is not
functionally identical to $\alpha$ on $X$. -/
noncomputable def canonicalPointOracle (h : Fin M → X → Fin C → ℝ) (α : Fin M → ℝ)
    (w : Fin M → ℝ) : Finset X := by
  classical
  exact if hex : ∃ x : X, ensemblePredict h w x ≠ ensemblePredict h α x then
    {Classical.choose hex}
  else
    ∅

/-- `canonicalPointOracle` satisfies `IsSeparationOracle`. -/
theorem canonicalPointOracle_isSeparationOracle (h : Fin M → X → Fin C → ℝ) (α : Fin M → ℝ) :
    IsSeparationOracle h α (canonicalPointOracle h α) := by
  classical
  rw [isSeparationOracle_iff]
  intro w
  constructor
  · intro x hx
    simp only [canonicalPointOracle] at hx
    split_ifs at hx with hex
    · rw [Finset.mem_singleton] at hx
      subst hx
      exact Classical.choose_spec hex
    · exact absurd hx (Finset.notMem_empty _)
  · simp only [canonicalPointOracle]
    split_ifs with hex
    · constructor
      · intro hne
        exact absurd hne (Finset.singleton_ne_empty _)
      · intro hfid
        rw [isFunctionallyIdentical_iff] at hfid
        obtain ⟨x, hx⟩ := hex
        exact absurd (hfid x) hx
    · push Not at hex
      refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
      rw [isFunctionallyIdentical_iff]
      exact hex

end CoreOracle

section PairObjective

variable {M C : ℕ} {X : Type*}

/-- Objective of the pairwise separation problem:
$\sum_{m=1}^M w_m (h_m^{(c)}(x) - h_m^{(y)}(x))$. -/
def pairSeparationObjective (h : Fin M → X → Fin C → ℝ) (w : Fin M → ℝ) (c y : Fin C)
    (x : X) : ℝ :=
  ∑ m : Fin M, w m * (h m x c - h m x y)

/-- Definitional equality for `pairSeparationObjective`. -/
lemma pairSeparationObjective_def (h : Fin M → X → Fin C → ℝ) (w : Fin M → ℝ) (c y : Fin C)
    (x : X) :
    pairSeparationObjective h w c y x = ∑ m : Fin M, w m * (h m x c - h m x y) := by
  unfold pairSeparationObjective; rfl

/-- Evaluation formula for `pairSeparationObjective`. -/
@[simp, grind =]
lemma pairSeparationObjective_apply (h : Fin M → X → Fin C → ℝ) (w : Fin M → ℝ) (c y : Fin C)
    (x : X) :
    pairSeparationObjective h w c y x = ∑ m : Fin M, w m * (h m x c - h m x y) := by
  unfold pairSeparationObjective; rfl

/-- `pairSeparationObjective` equals the difference between the weighted scores of class $c$ and
class $y$. -/
lemma pairSeparationObjective_eq_score_sub (h : Fin M → X → Fin C → ℝ) (w : Fin M → ℝ)
    (c y : Fin C) (x : X) :
    pairSeparationObjective h w c y x =
      ensembleClassScore h w x c - ensembleClassScore h w x y := by
  simp only [pairSeparationObjective_apply, ensembleClassScore_apply, mul_sub,
    Finset.sum_sub_distrib]

/-- Strict original-ensemble margin constraint:
$\sum_{m=1}^M \alpha_m (h_m^{(y)}(x) - h_m^{(y')}(x)) > 0$ for all $y' \ne y$. -/
def SatisfiesStrictOrigMargin (h : Fin M → X → Fin C → ℝ) (α : Fin M → ℝ) (y : Fin C)
    (x : X) : Prop :=
  ∀ y' : Fin C, y' ≠ y → 0 < ∑ m : Fin M, α m * (h m x y - h m x y')

/-- Definitional equality for `SatisfiesStrictOrigMargin`. -/
lemma satisfiesStrictOrigMargin_def (h : Fin M → X → Fin C → ℝ) (α : Fin M → ℝ) (y : Fin C)
    (x : X) :
    SatisfiesStrictOrigMargin h α y x =
      ∀ y' : Fin C, y' ≠ y → 0 < ∑ m : Fin M, α m * (h m x y - h m x y') := by
  unfold SatisfiesStrictOrigMargin; rfl

/-- Unfolding equivalence for `SatisfiesStrictOrigMargin`. -/
@[simp, grind =]
lemma satisfiesStrictOrigMargin_iff (h : Fin M → X → Fin C → ℝ) (α : Fin M → ℝ) (y : Fin C)
    (x : X) :
    SatisfiesStrictOrigMargin h α y x ↔
      ∀ y' : Fin C, y' ≠ y → 0 < ∑ m : Fin M, α m * (h m x y - h m x y') := by
  unfold SatisfiesStrictOrigMargin; rfl

/-- $\varepsilon$-margin original-ensemble constraint:
$\sum_{m=1}^M \alpha_m (h_m^{(y)}(x) - h_m^{(y')}(x)) \ge \varepsilon$ for all $y' \ne y$. -/
def SatisfiesEpsOrigMargin (h : Fin M → X → Fin C → ℝ) (α : Fin M → ℝ) (y : Fin C)
    (ε : ℝ) (x : X) : Prop :=
  ∀ y' : Fin C, y' ≠ y → ε ≤ ∑ m : Fin M, α m * (h m x y - h m x y')

/-- Definitional equality for `SatisfiesEpsOrigMargin`. -/
lemma satisfiesEpsOrigMargin_def (h : Fin M → X → Fin C → ℝ) (α : Fin M → ℝ) (y : Fin C)
    (ε : ℝ) (x : X) :
    SatisfiesEpsOrigMargin h α y ε x =
      ∀ y' : Fin C, y' ≠ y → ε ≤ ∑ m : Fin M, α m * (h m x y - h m x y') := by
  unfold SatisfiesEpsOrigMargin; rfl

/-- Unfolding equivalence for `SatisfiesEpsOrigMargin`. -/
@[simp, grind =]
lemma satisfiesEpsOrigMargin_iff (h : Fin M → X → Fin C → ℝ) (α : Fin M → ℝ) (y : Fin C)
    (ε : ℝ) (x : X) :
    SatisfiesEpsOrigMargin h α y ε x ↔
      ∀ y' : Fin C, y' ≠ y → ε ≤ ∑ m : Fin M, α m * (h m x y - h m x y') := by
  unfold SatisfiesEpsOrigMargin; rfl

end PairObjective

section PairOraclePredict

variable {M C : ℕ} [NeZero C] {X : Type*}

/-- If the pairwise separation objective at $(c, y)$ is strictly positive at a point $x$ where the
original ensemble predicts $y = H(x; \alpha)$, then the pruned ensemble cannot predict $y$
(`sections/4-oracle.tex:13`). -/
theorem ensemblePredict_ne_of_pairSeparation_pos (h : Fin M → X → Fin C → ℝ) (α w : Fin M → ℝ)
    (c y : Fin C) {x : X} (hy : y = ensemblePredict h α x)
    (hpos : 0 < pairSeparationObjective h w c y x) :
    ensemblePredict h w x ≠ ensemblePredict h α x := by
  intro heq
  rw [pairSeparationObjective_eq_score_sub] at hpos
  have hle : ensembleClassScore h w x c ≤ ensembleClassScore h w x y := by
    rw [hy, ← heq]
    exact le_ensemblePredict h w x c
  linarith

/-- Strictly negative separation objective for all $c \ne H(x; \alpha)$ certifies global
functional identity on $X$ (`sections/4-oracle.tex:18`). -/
theorem isFunctionallyIdentical_of_nonpos_separation (h : Fin M → X → Fin C → ℝ)
    (α w : Fin M → ℝ)
    (hneg : ∀ x : X, ∀ c : Fin C, c ≠ ensemblePredict h α x →
      pairSeparationObjective h w c (ensemblePredict h α x) x < 0) :
    IsFunctionallyIdentical h α w := by
  rw [isFunctionallyIdentical_iff]
  intro x
  apply ensemblePredict_eq_of_strict
  intro c hc
  have hlt := hneg x c hc
  rw [pairSeparationObjective_eq_score_sub] at hlt
  linarith

/-- Non-positive separation objective certifies that no class achieves strictly higher pruned
score than $H(x; \alpha)$. -/
theorem score_le_of_nonpos_separation (h : Fin M → X → Fin C → ℝ) (α w : Fin M → ℝ)
    (hnonpos : ∀ x : X, ∀ c y : Fin C, y = ensemblePredict h α x →
      pairSeparationObjective h w c y x ≤ 0) (x : X) (c : Fin C) :
    ensembleClassScore h w x c ≤ ensembleClassScore h w x (ensemblePredict h α x) := by
  have hle := hnonpos x c (ensemblePredict h α x) rfl
  rw [pairSeparationObjective_eq_score_sub] at hle
  linarith

/-- Strict original-ensemble margin implies $H(x; \alpha) = y$. -/
theorem origPredict_eq_of_strictOrigMargin {h : Fin M → X → Fin C → ℝ} {α : Fin M → ℝ} {y : Fin C}
    {x : X} (hm : SatisfiesStrictOrigMargin h α y x) :
    ensemblePredict h α x = y := by
  rw [satisfiesStrictOrigMargin_iff] at hm
  apply ensemblePredict_eq_of_strict
  intro y' hy'
  have hpos := hm y' hy'
  have hsub : ∑ m : Fin M, α m * (h m x y - h m x y') =
      ensembleClassScore h α x y - ensembleClassScore h α x y' := by
    simp only [ensembleClassScore_apply, mul_sub, Finset.sum_sub_distrib]
  linarith

/-- For $\varepsilon > 0$, the $\varepsilon$-margin constraint implies
$H(x; \alpha) = y$. -/
theorem origPredict_eq_of_epsOrigMargin {h : Fin M → X → Fin C → ℝ} {α : Fin M → ℝ} {y : Fin C}
    {ε : ℝ} (hε : 0 < ε) {x : X} (hm : SatisfiesEpsOrigMargin h α y ε x) :
    ensemblePredict h α x = y := by
  rw [satisfiesEpsOrigMargin_iff] at hm
  apply origPredict_eq_of_strictOrigMargin
  rw [satisfiesStrictOrigMargin_iff]
  exact fun y' hy' ↦ lt_of_lt_of_le hε (hm y' hy')

end PairOraclePredict

end SeparationOracle

/-! ### Section 2: Path Flow Linearization for Complete Binary Trees -/

section PathFlow

/-- Path consistency flow constraints (`\label{eq:sep-pair-cons-lin-root}`–
`\label{eq:sep-pair-cons-lin-final}`) for a complete binary tree of depth $D$:
1. Unit flow at the root $0$ (`f 0 = 1`);
2. Flow conservation at all internal nodes $v \in \bigcup_{d < D} \mathcal{B}(d)$:
   `f (leftChild v) + f (rightChild v) = f v`;
3. Depth-wise left-branch synchronization `lam d = ∑ v ∈ levelBranchNodes d, f (leftChild v)`
   with `lam d ∈ {0, 1}` for $d < D$, and continuous nonnegativity `0 ≤ f v`. -/
def SatisfiesTreeFlowConstraints (D : ℕ) (f : ℕ → ℝ) (lam : ℕ → ℝ) : Prop :=
  f 0 = 1 ∧
    (∀ v : ℕ, 0 ≤ f v) ∧
    (∀ d < D, (lam d = 0 ∨ lam d = 1) ∧
      (∑ v ∈ levelBranchNodes d, f (leftChild v) = lam d) ∧
      ∀ v ∈ levelBranchNodes d, f (leftChild v) + f (rightChild v) = f v)

/-- Definitional equality for `SatisfiesTreeFlowConstraints`. -/
lemma satisfiesTreeFlowConstraints_def (D : ℕ) (f : ℕ → ℝ) (lam : ℕ → ℝ) :
    SatisfiesTreeFlowConstraints D f lam =
      (f 0 = 1 ∧ (∀ v : ℕ, 0 ≤ f v) ∧
        (∀ d < D, (lam d = 0 ∨ lam d = 1) ∧
          (∑ v ∈ levelBranchNodes d, f (leftChild v) = lam d) ∧
          ∀ v ∈ levelBranchNodes d, f (leftChild v) + f (rightChild v) = f v)) := by
  unfold SatisfiesTreeFlowConstraints; rfl

/-- Unfolding equivalence for `SatisfiesTreeFlowConstraints`. -/
@[simp, grind =]
lemma satisfiesTreeFlowConstraints_iff (D : ℕ) (f : ℕ → ℝ) (lam : ℕ → ℝ) :
    SatisfiesTreeFlowConstraints D f lam ↔
      f 0 = 1 ∧ (∀ v : ℕ, 0 ≤ f v) ∧
        (∀ d < D, (lam d = 0 ∨ lam d = 1) ∧
          (∑ v ∈ levelBranchNodes d, f (leftChild v) = lam d) ∧
          ∀ v ∈ levelBranchNodes d, f (leftChild v) + f (rightChild v) = f v) := by
  unfold SatisfiesTreeFlowConstraints; rfl

private lemma mem_level_succ_parent_cases {d u : ℕ} (hu : u ∈ levelBranchNodes (d + 1)) :
    ∃ v ∈ levelBranchNodes d, u = leftChild v ∨ u = rightChild v := by
  have hu_pos : 0 < u := by
    rw [mem_levelNodes] at hu
    have hpow : 1 < 2 ^ (d + 1) := by
      have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      rw [pow_succ]
      omega
    omega
  refine ⟨parentNode u, parentNode_mem_level hu, eq_leftChild_or_rightChild_parentNode hu_pos⟩

private lemma sum_levelBranchNodes_succ (d : ℕ) (f : ℕ → ℝ) :
    ∑ v ∈ levelBranchNodes (d + 1), f v =
      ∑ v ∈ levelBranchNodes d, (f (leftChild v) + f (rightChild v)) := by
  have himg : levelBranchNodes (d + 1) =
      (levelBranchNodes d).image leftChild ∪ (levelBranchNodes d).image rightChild := by
    ext u
    simp only [Finset.mem_union, Finset.mem_image]
    constructor
    · intro hu
      obtain ⟨v, hv, hchild⟩ := mem_level_succ_parent_cases hu
      rcases hchild with rfl | rfl
      · exact Or.inl ⟨v, hv, rfl⟩
      · exact Or.inr ⟨v, hv, rfl⟩
    · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
      · exact left_mem_level hv
      · exact right_mem_level hv
  have hdisj : Disjoint ((levelBranchNodes d).image leftChild)
      ((levelBranchNodes d).image rightChild) := by
    rw [Finset.disjoint_left]
    intro u huL huR
    obtain ⟨v₁, _, rfl⟩ := Finset.mem_image.mp huL
    obtain ⟨v₂, _, h2⟩ := Finset.mem_image.mp huR
    exact leftChild_ne_rightChild v₁ v₂ h2.symm
  rw [himg, Finset.sum_union hdisj,
    Finset.sum_image (fun a _ b _ hab ↦ leftChild_injective hab),
    Finset.sum_image (fun a _ b _ hab ↦ rightChild_injective hab),
    ← Finset.sum_add_distrib]

/-- Sum of node flows across level $d \le D$ equals $1$. -/
theorem treeFlow_level_sum {D : ℕ} {f lam : ℕ → ℝ}
    (hf : SatisfiesTreeFlowConstraints D f lam) :
    ∀ d ≤ D, ∑ v ∈ levelBranchNodes d, f v = 1 := by
  rw [satisfiesTreeFlowConstraints_iff] at hf
  intro d
  induction d with
  | zero =>
    intro _
    simp [levelNodes_zero, hf.1]
  | succ d ih =>
    intro hd
    have hd_lt : d < D := hd
    have ihd := ih (Nat.le_of_lt hd_lt)
    have hstep := (hf.2.2 d hd_lt).2.2
    rw [sum_levelBranchNodes_succ]
    calc
      ∑ v ∈ levelBranchNodes d, (f (leftChild v) + f (rightChild v))
          = ∑ v ∈ levelBranchNodes d, f v := Finset.sum_congr rfl fun v hv ↦ hstep v hv
      _ = 1 := ihd

/-- Total flow on the leaf nodes $\mathcal{L}_D$ equals $1$. -/
theorem treeFlow_leaf_sum {D : ℕ} {f lam : ℕ → ℝ}
    (hf : SatisfiesTreeFlowConstraints D f lam) :
    ∑ ℓ ∈ leafNodes D, f ℓ = 1 := by
  rw [← levelNodes_eq_leaf]
  exact treeFlow_level_sum hf D le_rfl

/-- Every node at level $d \le D$ carries binary flow $f(v) \in \{0, 1\}$, proving the continuous
relaxation remark (`sections/4-oracle.tex:78`). -/
theorem treeFlow_eq_zero_or_one {D : ℕ} {f lam : ℕ → ℝ}
    (hf : SatisfiesTreeFlowConstraints D f lam) :
    ∀ d ≤ D, ∀ v ∈ levelBranchNodes d, f v = 0 ∨ f v = 1 := by
  have hsum := treeFlow_level_sum hf
  rw [satisfiesTreeFlowConstraints_iff] at hf
  intro d
  induction d with
  | zero =>
    intro _ v hv
    rw [levelNodes_zero, Finset.mem_singleton] at hv
    subst hv
    exact Or.inr hf.1
  | succ d ih =>
    intro hd v hv
    have hd_lt : d < D := hd
    have ihd := ih (Nat.le_of_lt hd_lt)
    obtain ⟨u, hu, hchild⟩ := mem_level_succ_parent_cases hv
    have hcons := (hf.2.2 d hd_lt).2.2 u hu
    have hlam_bin := (hf.2.2 d hd_lt).1
    have hlam_sum := (hf.2.2 d hd_lt).2.1
    have hleft_le_lam : f (leftChild u) ≤ lam d := by
      have := Finset.single_le_sum (fun w _ ↦ hf.2.1 (leftChild w)) hu
      linarith
    have hright_sum : ∑ w ∈ levelBranchNodes d, f (rightChild w) = 1 - lam d := by
      have htot := hsum d (Nat.le_of_lt hd_lt)
      have hsplit : ∑ w ∈ levelBranchNodes d, (f (leftChild w) + f (rightChild w)) =
          ∑ w ∈ levelBranchNodes d, f w :=
        Finset.sum_congr rfl fun w hw ↦ (hf.2.2 d hd_lt).2.2 w hw
      rw [Finset.sum_add_distrib, hlam_sum, htot] at hsplit
      linarith
    have hright_le : f (rightChild u) ≤ 1 - lam d := by
      have := Finset.single_le_sum (fun w _ ↦ hf.2.1 (rightChild w)) hu
      linarith
    rcases ihd u hu with hu0 | hu1
    · have hl0 : f (leftChild u) = 0 :=
        le_antisymm (by linarith [hf.2.1 (rightChild u)]) (hf.2.1 _)
      have hr0 : f (rightChild u) = 0 :=
        le_antisymm (by linarith [hf.2.1 (leftChild u)]) (hf.2.1 _)
      rcases hchild with rfl | rfl
      · exact Or.inl hl0
      · exact Or.inl hr0
    · rcases hchild with rfl | rfl
      · rcases hlam_bin with h0 | h1
        · exact Or.inl (le_antisymm (by linarith) (hf.2.1 _))
        · have hr0 : f (rightChild u) = 0 :=
            le_antisymm (by linarith) (hf.2.1 _)
          exact Or.inr (by linarith)
      · rcases hlam_bin with h0 | h1
        · have hl0 : f (leftChild u) = 0 :=
            le_antisymm (by linarith) (hf.2.1 _)
          exact Or.inr (by linarith)
        · exact Or.inl (le_antisymm (by linarith) (hf.2.1 _))

/-- There exists a unique leaf $\ell^* \in \mathcal{L}_D$ with flow $1$, and all other leaves
carry flow $0$. -/
theorem treeFlow_unique_active_leaf {D : ℕ} {f lam : ℕ → ℝ}
    (hf : SatisfiesTreeFlowConstraints D f lam) :
    ∃! ℓStar ∈ leafNodes D, f ℓStar = 1 ∧ ∀ ℓ ∈ leafNodes D, ℓ ≠ ℓStar → f ℓ = 0 := by
  have hsum := treeFlow_leaf_sum hf
  have hbin : ∀ ℓ ∈ leafNodes D, f ℓ = 0 ∨ f ℓ = 1 := by
    intro ℓ hℓ
    rw [← levelNodes_eq_leaf] at hℓ
    exact treeFlow_eq_zero_or_one hf D le_rfl ℓ hℓ
  have hnonneg : ∀ ℓ ∈ leafNodes D, 0 ≤ f ℓ := by
    rw [satisfiesTreeFlowConstraints_iff] at hf
    exact fun ℓ _ ↦ hf.2.1 ℓ
  have hex : ∃ ℓStar ∈ leafNodes D, f ℓStar = 1 := by
    by_contra hnone
    push Not at hnone
    have hall0 : ∀ ℓ ∈ leafNodes D, f ℓ = 0 := fun ℓ hℓ ↦
      (hbin ℓ hℓ).elim id (fun h1 ↦ absurd h1 (hnone ℓ hℓ))
    have h0 : ∑ ℓ ∈ leafNodes D, f ℓ = 0 := Finset.sum_eq_zero hall0
    linarith
  obtain ⟨ℓStar, hℓStar, hℓ1⟩ := hex
  have hother : ∀ ℓ ∈ leafNodes D, ℓ ≠ ℓStar → f ℓ = 0 := by
    intro ℓ hℓ hne
    rcases hbin ℓ hℓ with h0 | h1
    · exact h0
    · exfalso
      have hsub : f ℓStar + f ℓ ≤ ∑ k ∈ leafNodes D, f k := by
        have hpair : ({ℓStar, ℓ} : Finset ℕ) ⊆ leafNodes D := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have hs := Finset.sum_le_sum_of_subset_of_nonneg hpair (fun z hz _ ↦ hnonneg z hz)
        rw [Finset.sum_pair hne.symm] at hs
        exact hs
      linarith
  refine ⟨ℓStar, ⟨hℓStar, hℓ1, hother⟩, ?_⟩
  rintro ℓ' ⟨hℓ', hℓ'1, _⟩
  by_contra hne
  have := hother ℓ' hℓ' hne
  linarith

/-- Flow indicator along the root-to-leaf path of input $x : \mathrm{Fin}\, p \to \mathbb{R}$ in a
tree $T$: $f(v) = 1$ iff node $v$ is visited by `T.routeFrom (nodeDepth v) 0 x = v`. -/
noncomputable def treePointFlow {p : ℕ} (T : ObliqueDecisionTree (Fin p) ℝ)
    (x : Fin p → ℝ) (v : ℕ) : ℝ :=
  if T.routeFrom (nodeDepth v) 0 x = v then 1 else 0

/-- Definitional equality for `treePointFlow`. -/
lemma treePointFlow_def {p : ℕ} (T : ObliqueDecisionTree (Fin p) ℝ)
    (x : Fin p → ℝ) (v : ℕ) :
    treePointFlow T x v = if T.routeFrom (nodeDepth v) 0 x = v then 1 else 0 := by
  unfold treePointFlow; rfl

/-- Evaluation formula for `treePointFlow`. -/
@[simp, grind =]
lemma treePointFlow_apply {p : ℕ} (T : ObliqueDecisionTree (Fin p) ℝ)
    (x : Fin p → ℝ) (v : ℕ) :
    treePointFlow T x v = if T.routeFrom (nodeDepth v) 0 x = v then 1 else 0 := by
  unfold treePointFlow; rfl

/-- Left-branch depth indicator $\lambda_d(x) \in \{0, 1\}$ for tree $T$ at depth $d$: $1$ iff at
the visited depth-$d$ node $u$, $x$ routes to `leftChild u`. -/
noncomputable def treePointLam {p : ℕ} (T : ObliqueDecisionTree (Fin p) ℝ)
    (x : Fin p → ℝ) (d : ℕ) : ℝ :=
  let u := T.routeFrom d 0 x
  if routeStep (T.weight u) (T.intercept u) u x = leftChild u then 1 else 0

private lemma routeFrom_level_mem {p : ℕ} (T : ObliqueDecisionTree (Fin p) ℝ)
    (d : ℕ) (x : Fin p → ℝ) :
    T.routeFrom d 0 x ∈ levelBranchNodes d := by
  have h0 : (0 : ℕ) ∈ levelBranchNodes 0 := by simp [levelNodes_zero]
  simpa using T.routeFrom_level d h0 x

private lemma treePointFlow_child_cases {p : ℕ} (T : ObliqueDecisionTree (Fin p) ℝ)
    (x : Fin p → ℝ) {v : ℕ} :
    (treePointFlow T x (leftChild v) = 1 ↔
        T.routeFrom (nodeDepth v) 0 x = v ∧
          routeStep (T.weight v) (T.intercept v) v x = leftChild v) ∧
      (treePointFlow T x (rightChild v) = 1 ↔
        T.routeFrom (nodeDepth v) 0 x = v ∧
          routeStep (T.weight v) (T.intercept v) v x = rightChild v) := by
  have hadd : T.routeFrom (nodeDepth v + 1) 0 x =
      routeStep (T.weight (T.routeFrom (nodeDepth v) 0 x))
        (T.intercept (T.routeFrom (nodeDepth v) 0 x)) (T.routeFrom (nodeDepth v) 0 x) x := by
    rw [T.routeFrom_add (nodeDepth v) 1 0 x, T.routeFrom_succ, T.routeFrom_zero]
  have hdl : nodeDepth (leftChild v) = nodeDepth v + 1 := depth_leftChild v
  have hdr : nodeDepth (rightChild v) = nodeDepth v + 1 := depth_rightChild v
  constructor
  · simp only [treePointFlow, hdl, hadd]
    split_ifs with h
    · refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
      rcases routeStep_cases (T.weight (T.routeFrom (nodeDepth v) 0 x))
          (T.intercept (T.routeFrom (nodeDepth v) 0 x))
          (T.routeFrom (nodeDepth v) 0 x) x with hl | hr
      · rw [hl] at h
        have hv_eq : T.routeFrom (nodeDepth v) 0 x = v := leftChild_injective h
        refine ⟨hv_eq, ?_⟩
        rw [← hv_eq]
        exact hl
      · rw [hr] at h
        exact absurd h.symm (leftChild_ne_rightChild v _)
    · refine ⟨fun h01 ↦ by norm_num at h01, fun ⟨h1, h2⟩ ↦ absurd ?_ h⟩
      rw [h1]
      exact h2
  · simp only [treePointFlow, hdr, hadd]
    split_ifs with h
    · refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
      rcases routeStep_cases (T.weight (T.routeFrom (nodeDepth v) 0 x))
          (T.intercept (T.routeFrom (nodeDepth v) 0 x))
          (T.routeFrom (nodeDepth v) 0 x) x with hl | hr
      · rw [hl] at h
        exact absurd h (leftChild_ne_rightChild _ v)
      · rw [hr] at h
        have hv_eq : T.routeFrom (nodeDepth v) 0 x = v := rightChild_injective h
        refine ⟨hv_eq, ?_⟩
        rw [← hv_eq]
        exact hr
    · refine ⟨fun h01 ↦ by norm_num at h01, fun ⟨h1, h2⟩ ↦ absurd ?_ h⟩
      rw [h1]
      exact h2

/-- Canonical point-induced flow `(treePointFlow T x, treePointLam T x)` satisfies all path
consistency constraints
(`\label{eq:sep-pair-cons-lin-root}`–`\label{eq:sep-pair-cons-lin-final}`). -/
theorem treePointFlow_satisfiesTreeFlowConstraints {p : ℕ} (T : ObliqueDecisionTree (Fin p) ℝ)
    (x : Fin p → ℝ) :
    SatisfiesTreeFlowConstraints T.depth (treePointFlow T x) (treePointLam T x) := by
  rw [satisfiesTreeFlowConstraints_iff]
  refine ⟨?_, ?_, ?_⟩
  · simp [treePointFlow]
  · intro v
    simp only [treePointFlow]
    split_ifs <;> norm_num
  · intro d _
    let r := T.routeFrom d 0 x
    have hr_mem : r ∈ levelBranchNodes d := routeFrom_level_mem T d x
    have hchild_val : ∀ v ∈ levelBranchNodes d,
        treePointFlow T x (leftChild v) =
          (if v = r ∧ routeStep (T.weight r) (T.intercept r) r x = leftChild r then 1 else 0) ∧
        treePointFlow T x (rightChild v) =
          (if v = r ∧ routeStep (T.weight r) (T.intercept r) r x = rightChild r then 1 else 0) := by
      intro v hv
      have hdv : nodeDepth v = d := nodeDepth_eq_level hv
      have hcases := treePointFlow_child_cases T x (v := v)
      have hleft_bool : treePointFlow T x (leftChild v) = 0 ∨
          treePointFlow T x (leftChild v) = 1 := by
        simp only [treePointFlow]; split_ifs <;> simp
      have hright_bool : treePointFlow T x (rightChild v) = 0 ∨
          treePointFlow T x (rightChild v) = 1 := by
        simp only [treePointFlow]; split_ifs <;> simp
      constructor
      · split_ifs with hc
        · rw [hcases.1, hdv]
          refine ⟨hc.1.symm, ?_⟩
          rw [hc.1]
          exact hc.2
        · rcases hleft_bool with h0 | h1
          · exact h0
          · exfalso
            have h1' := (hcases.1).mp h1
            rw [hdv] at h1'
            refine hc ⟨h1'.1.symm, ?_⟩
            dsimp only [r]
            rw [h1'.1]
            exact h1'.2
      · split_ifs with hc
        · rw [hcases.2, hdv]
          refine ⟨hc.1.symm, ?_⟩
          rw [hc.1]
          exact hc.2
        · rcases hright_bool with h0 | h1
          · exact h0
          · exfalso
            have h1' := (hcases.2).mp h1
            rw [hdv] at h1'
            refine hc ⟨h1'.1.symm, ?_⟩
            dsimp only [r]
            rw [h1'.1]
            exact h1'.2
    refine ⟨?_, ?_, ?_⟩
    · simp only [treePointLam]
      split_ifs <;> simp
    · calc
        ∑ v ∈ levelBranchNodes d, treePointFlow T x (leftChild v)
            = ∑ v ∈ levelBranchNodes d,
                (if v = r ∧ routeStep (T.weight r) (T.intercept r) r x = leftChild r
                  then (1 : ℝ) else 0) :=
              Finset.sum_congr rfl fun v hv ↦ (hchild_val v hv).1
        _ = if routeStep (T.weight r) (T.intercept r) r x = leftChild r then 1 else 0 := by
            by_cases hleft : routeStep (T.weight r) (T.intercept r) r x = leftChild r
            · simp [hleft, hr_mem]
            · simp only [hleft, and_false, ↓reduceIte, Finset.sum_const_zero]
        _ = treePointLam T x d := rfl
    · intro v hv
      have hpair := hchild_val v hv
      have hd_v : nodeDepth v = d := nodeDepth_eq_level hv
      have hv_flow : treePointFlow T x v = if r = v then (1 : ℝ) else 0 := by
        simp [treePointFlow, hd_v, r]
      rw [hpair.1, hpair.2, hv_flow]
      by_cases hvr : v = r
      · subst hvr
        rcases routeStep_cases (T.weight r) (T.intercept r) r x with hl | hr
        · simp [hl]
        · simp [hr]
      · simp [hvr, Ne.symm hvr]

/-- Point-induced leaf flow evaluates to $1$ precisely at `T.routedLeaf x`. -/
theorem treePointFlow_leaf_eq_one_iff {p : ℕ} (T : ObliqueDecisionTree (Fin p) ℝ)
    (x : Fin p → ℝ) {ℓ : ℕ} (hℓ : ℓ ∈ leafNodes T.depth) :
    treePointFlow T x ℓ = 1 ↔ T.routedLeaf x = ℓ := by
  have hd : nodeDepth ℓ = T.depth := mem_leafNodes_iff_nodeDepth.mp hℓ
  simp only [treePointFlow, hd, T.routedLeaf_apply]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h01 ↦ by norm_num at h01, fun heq ↦ absurd heq h⟩

/-- Linearized leaf-flow objective:
$\sum_{m=1}^M \sum_{\ell \in \mathcal{L}_m} w_m (h_m^{(c)}(\ell) - h_m^{(y)}(\ell)) f_{m,\ell}$. -/
def leafFlowScoreDiff {M p C : ℕ} (trees : Fin M → TreeClassifier p C) (w : Fin M → ℝ)
    (c y : Fin C) (f : Fin M → ℕ → ℝ) : ℝ :=
  ∑ m : Fin M, ∑ ℓ ∈ leafNodes (trees m).1.depth,
    w m * ((trees m).2 ℓ c - (trees m).2 ℓ y) * f m ℓ

/-- When each `f m` is the point-induced flow `treePointFlow (trees m).1 x`, the linearized
leaf-flow sum equals `pairSeparationObjective`. -/
theorem leafFlowScoreDiff_eq_pairSeparationObjective {M p C : ℕ}
    (trees : Fin M → TreeClassifier p C) (w : Fin M → ℝ) (c y : Fin C) (x : Fin p → ℝ) :
    leafFlowScoreDiff trees w c y (fun m ↦ treePointFlow (trees m).1 x) =
      pairSeparationObjective (fun m ↦ treeScore (trees m)) w c y x := by
  simp only [leafFlowScoreDiff, pairSeparationObjective_apply, treeScore_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hmem : (trees m).1.routedLeaf x ∈ leafNodes (trees m).1.depth :=
    (trees m).1.routedLeaf_mem x
  rw [Finset.sum_eq_single ((trees m).1.routedLeaf x)]
  · have h1 : treePointFlow (trees m).1 x ((trees m).1.routedLeaf x) = 1 :=
      (treePointFlow_leaf_eq_one_iff (trees m).1 x hmem).mpr rfl
    rw [h1, mul_one]
  · intro ℓ hℓ hne
    have hd : nodeDepth ℓ = (trees m).1.depth := mem_leafNodes_iff_nodeDepth.mp hℓ
    have h0 : treePointFlow (trees m).1 x ℓ = 0 := by
      simp only [treePointFlow, hd, ← (trees m).1.routedLeaf_apply]
      rw [ite_eq_right_iff]
      intro heq
      exact absurd heq.symm hne
    rw [h0, mul_zero]
  · intro hnot
    exact absurd hmem hnot

/-- Remark: any point $x$ realizing the unique active leaf cell
`f m ℓ_m = 1` produces the exact class prediction fixed by the leaf flows. -/
theorem treeEnsemblePredict_eq_on_cell_of_leafFlows {M p C : ℕ} [NeZero C]
    (trees : Fin M → TreeClassifier p C) (w : Fin M → ℝ) {f : Fin M → ℕ → ℝ}
    {x₁ x₂ : Fin p → ℝ}
    (h1 : ∀ m : Fin M, f m ((trees m).1.routedLeaf x₁) = 1)
    (h2 : ∀ m : Fin M, f m ((trees m).1.routedLeaf x₂) = 1)
    (huniq : ∀ m : Fin M, ∃! ℓ ∈ leafNodes (trees m).1.depth, f m ℓ = 1) :
    treeEnsemblePredict trees w x₁ = treeEnsemblePredict trees w x₂ := by
  apply treeEnsemblePredict_eq_of_all_routedLeaf_eq
  intro m
  obtain ⟨ℓ, _, hℓ_uniq⟩ := huniq m
  have e1 : (trees m).1.routedLeaf x₁ = ℓ :=
    hℓ_uniq _ ⟨(trees m).1.routedLeaf_mem x₁, h1 m⟩
  have e2 : (trees m).1.routedLeaf x₂ = ℓ :=
    hℓ_uniq _ ⟨(trees m).1.routedLeaf_mem x₂, h2 m⟩
  exact e1.trans e2.symm

end PathFlow

/-! ### Section 3: Feature Consistency Constraints (Section 3.2 & Appendix A.2) -/

section FeatureConsistency

/-- Continuous feature consistency constraints
(`\label{eq:sep-pair-cons-lin-continuous-order}`–`\label{eq:sep-pair-cons-lin-continuous-right}`):
given sorted thresholds $t_0 \le t_1 \le \dots \le t_{R-1}$ for feature $j$, auxiliary variables
$\mu_r \in [0, 1]$ satisfy $\mu_r \ge \mu_{r+1}$, and for every node $v$ splitting on feature $j$
at threshold rank $r$, `f (leftChild v) ≤ 1 - μ r` and `f (rightChild v) ≤ μ r`. -/
def SatisfiesContinuousConsistency (R : ℕ) (mu : Fin R → ℝ) (splitNodes : Fin R → Finset ℕ)
    (f : ℕ → ℝ) : Prop :=
  (∀ r : Fin R, 0 ≤ mu r ∧ mu r ≤ 1) ∧
    (∀ (r : ℕ) (h : r + 1 < R), mu ⟨r + 1, h⟩ ≤ mu ⟨r, Nat.lt_of_succ_lt h⟩) ∧
    (∀ r : Fin R, ∀ v ∈ splitNodes r, f (leftChild v) ≤ 1 - mu r ∧ f (rightChild v) ≤ mu r)

/-- Definitional equality for `SatisfiesContinuousConsistency`. -/
lemma satisfiesContinuousConsistency_def (R : ℕ) (mu : Fin R → ℝ)
    (splitNodes : Fin R → Finset ℕ) (f : ℕ → ℝ) :
    SatisfiesContinuousConsistency R mu splitNodes f =
      ((∀ r : Fin R, 0 ≤ mu r ∧ mu r ≤ 1) ∧
        (∀ (r : ℕ) (h : r + 1 < R), mu ⟨r + 1, h⟩ ≤ mu ⟨r, Nat.lt_of_succ_lt h⟩) ∧
        (∀ r : Fin R, ∀ v ∈ splitNodes r,
          f (leftChild v) ≤ 1 - mu r ∧ f (rightChild v) ≤ mu r)) := by
  unfold SatisfiesContinuousConsistency; rfl

/-- Unfolding equivalence for `SatisfiesContinuousConsistency`. -/
@[simp, grind =]
lemma satisfiesContinuousConsistency_iff (R : ℕ) (mu : Fin R → ℝ)
    (splitNodes : Fin R → Finset ℕ) (f : ℕ → ℝ) :
    SatisfiesContinuousConsistency R mu splitNodes f ↔
      (∀ r : Fin R, 0 ≤ mu r ∧ mu r ≤ 1) ∧
        (∀ (r : ℕ) (h : r + 1 < R), mu ⟨r + 1, h⟩ ≤ mu ⟨r, Nat.lt_of_succ_lt h⟩) ∧
        (∀ r : Fin R, ∀ v ∈ splitNodes r,
          f (leftChild v) ≤ 1 - mu r ∧ f (rightChild v) ≤ mu r) := by
  unfold SatisfiesContinuousConsistency; rfl

/-- Binary-valued feature threshold indicator $\mu_r(z) \in \{0, 1\}$ with $\mu_r(z) = 0$ iff
$z \le t_r$ (`sections/4-oracle.tex:82`). -/
noncomputable def continuousThresholdIndicator {R : ℕ} (t : Fin R → ℝ) (z : ℝ)
    (r : Fin R) : ℝ :=
  if z ≤ t r then 0 else 1

/-- Definitional equality for `continuousThresholdIndicator`. -/
lemma continuousThresholdIndicator_def {R : ℕ} (t : Fin R → ℝ) (z : ℝ) (r : Fin R) :
    continuousThresholdIndicator t z r = if z ≤ t r then 0 else 1 := by
  unfold continuousThresholdIndicator; rfl

/-- Evaluation formula for `continuousThresholdIndicator`. -/
@[simp, grind =]
lemma continuousThresholdIndicator_apply {R : ℕ} (t : Fin R → ℝ) (z : ℝ) (r : Fin R) :
    continuousThresholdIndicator t z r = if z ≤ t r then 0 else 1 := by
  unfold continuousThresholdIndicator; rfl

/-- Soundness of the continuous feature consistency constraints: for any coordinate vector $x$ and
tree $T$ whose nodes in `splitNodes r` perform univariate threshold splits `x j ≤ t r`,
`continuousThresholdIndicator t (x j)` and `treePointFlow T x` satisfy
`SatisfiesContinuousConsistency`. -/
theorem continuousConsistency_sound {p R : ℕ} (T : ObliqueDecisionTree (Fin p) ℝ)
    (j : Fin p) (t : Fin R → ℝ) (ht : Monotone t) (splitNodes : Fin R → Finset ℕ)
    (hsplit : ∀ r : Fin R, ∀ v ∈ splitNodes r,
      T.weight v = univariateWeight j ∧ T.intercept v = univariateIntercept (t r))
    (x : Fin p → ℝ) :
    SatisfiesContinuousConsistency R (continuousThresholdIndicator t (x j)) splitNodes
      (treePointFlow T x) := by
  rw [satisfiesContinuousConsistency_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro r
    simp only [continuousThresholdIndicator_apply]
    split_ifs <;> norm_num
  · intro r hr
    simp only [continuousThresholdIndicator_apply]
    have htle : t ⟨r, Nat.lt_of_succ_lt hr⟩ ≤ t ⟨r + 1, hr⟩ :=
      ht (Fin.mk_le_mk.mpr (Nat.le_succ r))
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact zero_le_one
    · exfalso; linarith
    · exact le_rfl
  · intro r v hv
    obtain ⟨hw, hb⟩ := hsplit r v hv
    have hcases := treePointFlow_child_cases T x (v := v)
    have hstep_le : routeStep (T.weight v) (T.intercept v) v x = leftChild v ↔
        x j ≤ t r := by
      rw [hw, hb, routeStep_apply, eval_univariate]
      have hne : leftChild v ≠ rightChild v := leftChild_ne_rightChild v v
      constructor
      · intro hstep
        by_contra hnot
        have hnot' : ¬ (x j - t r ≤ 0) := by linarith
        rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hnot')] at hstep
        exact hne hstep.symm
      · intro hx
        have hx' : x j - t r ≤ 0 := by linarith
        rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hx' hnot)]
    have hstep_gt : routeStep (T.weight v) (T.intercept v) v x = rightChild v ↔
        ¬ (x j ≤ t r) := by
      rw [hw, hb, routeStep_apply, eval_univariate]
      have hne : leftChild v ≠ rightChild v := leftChild_ne_rightChild v v
      constructor
      · intro hstep hx
        have hx' : x j - t r ≤ 0 := by linarith
        rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hx' hnot)] at hstep
        exact hne hstep
      · intro hnot
        have hnot' : ¬ (x j - t r ≤ 0) := by linarith
        rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hnot')]
    have hflow_l : treePointFlow T x (leftChild v) = 0 ∨
        treePointFlow T x (leftChild v) = 1 := by
      simp only [treePointFlow]; split_ifs <;> simp
    have hflow_r : treePointFlow T x (rightChild v) = 0 ∨
        treePointFlow T x (rightChild v) = 1 := by
      simp only [treePointFlow]; split_ifs <;> simp
    simp only [continuousThresholdIndicator_apply]
    split_ifs with hx
    · constructor
      · rcases hflow_l with h0 | h1 <;> linarith
      · rcases hflow_r with h0 | h1
        · linarith
        · exfalso
          have hr1 := (hcases.2).mp h1
          exact (hstep_gt.mp hr1.2) hx
    · constructor
      · rcases hflow_l with h0 | h1
        · linarith
        · exfalso
          have hl1 := (hcases.1).mp h1
          exact hx (hstep_le.mp hl1.2)
      · rcases hflow_r with h0 | h1 <;> linarith

/-- Completeness (realizability) of continuous threshold consistency: given sorted thresholds
$t_0 < t_1 < \dots < t_{R-1}$ and any continuous vector $\mu : \mathrm{Fin}\, R \to [0, 1]$
satisfying `SatisfiesContinuousConsistency`, there exists a scalar coordinate value
$z \in \mathbb{R}$ matching every active left/right split choice (`f (leftChild v) = 1` implies
`z ≤ t r`, `f (rightChild v) = 1` implies `t r < z`). -/
theorem continuousConsistency_realizes_thresholds {R : ℕ} (t : Fin R → ℝ)
    (ht : StrictMono t) {mu : Fin R → ℝ} {splitNodes : Fin R → Finset ℕ} {f : ℕ → ℝ}
    (hcons : SatisfiesContinuousConsistency R mu splitNodes f) :
    ∃ z : ℝ,
      (∀ r : Fin R, ∀ v ∈ splitNodes r, f (leftChild v) = 1 → z ≤ t r) ∧
      (∀ r : Fin R, ∀ v ∈ splitNodes r, f (rightChild v) = 1 → t r < z) := by
  classical
  rw [satisfiesContinuousConsistency_iff] at hcons
  let rightActive : Fin R → Prop := fun r ↦ ∃ v ∈ splitNodes r, f (rightChild v) = 1
  let leftActive : Fin R → Prop := fun r ↦ ∃ v ∈ splitNodes r, f (leftChild v) = 1
  have hanti_nat : ∀ k a : ℕ, ∀ (ha : a < R) (hb : a + k < R),
      mu ⟨a + k, hb⟩ ≤ mu ⟨a, ha⟩ := by
    intro k
    induction k with
    | zero =>
      intro a ha hb
      simp
    | succ k ih =>
      intro a ha hb
      have hmid : a + k < R := by omega
      have hstep := hcons.2.1 (a + k) hb
      exact hstep.trans (ih a ha hmid)
  have hanti : ∀ a b : Fin R, a.1 ≤ b.1 → mu b ≤ mu a := by
    intro a b hab
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hab
    have h := hanti_nat k a.1 a.isLt (by rw [← hk]; exact b.isLt)
    have hbeq : b = ⟨a.1 + k, by rw [← hk]; exact b.isLt⟩ := Fin.ext hk
    simpa [hbeq] using h
  have hdisj : ∀ r₁ r₂ : Fin R, rightActive r₁ → leftActive r₂ → r₁.1 < r₂.1 := by
    rintro r₁ r₂ ⟨v₁, hv₁, hr₁⟩ ⟨v₂, hv₂, hl₂⟩
    have hmu₁ : 1 ≤ mu r₁ := by
      have := (hcons.2.2 r₁ v₁ hv₁).2
      linarith
    have hmu₂ : mu r₂ ≤ 0 := by
      have := (hcons.2.2 r₂ v₂ hv₂).1
      linarith
    by_contra hnot
    have hle : r₂.1 ≤ r₁.1 := Nat.le_of_not_lt hnot
    have hle_mu := hanti r₂ r₁ hle
    linarith
  by_cases hrEx : ∃ r : Fin R, rightActive r
  · let rSet : Finset (Fin R) := (Finset.univ : Finset (Fin R)).filter rightActive
    have hrSet_ne : rSet.Nonempty := by
      obtain ⟨r, hr⟩ := hrEx
      exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩
    let rMax : Fin R := rSet.max' hrSet_ne
    have hrMax_mem : rightActive rMax := (Finset.mem_filter.mp (Finset.max'_mem rSet hrSet_ne)).2
    have hr_le : ∀ r : Fin R, rightActive r → r ≤ rMax := fun r hr ↦
      Finset.le_max' rSet r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩)
    by_cases hlEx : ∃ r : Fin R, leftActive r
    · let lSet : Finset (Fin R) := (Finset.univ : Finset (Fin R)).filter leftActive
      have hlSet_ne : lSet.Nonempty := by
        obtain ⟨r, hr⟩ := hlEx
        exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩
      let lMin : Fin R := lSet.min' hlSet_ne
      have hlMin_mem : leftActive lMin :=
        (Finset.mem_filter.mp (Finset.min'_mem lSet hlSet_ne)).2
      have hl_le : ∀ r : Fin R, leftActive r → lMin ≤ r := fun r hr ↦
        Finset.min'_le lSet r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩)
      have hrl : rMax.1 < lMin.1 := hdisj rMax lMin hrMax_mem hlMin_mem
      have hlt_t : t rMax < t lMin := ht (Fin.mk_lt_mk.mpr hrl)
      refine ⟨(t rMax + t lMin) / 2, ?_, ?_⟩
      · intro r v hv hfl
        have hle_min : lMin ≤ r := hl_le r ⟨v, hv, hfl⟩
        have ht_le : t lMin ≤ t r := ht.monotone hle_min
        linarith
      · intro r v hv hfr
        have hle_max : r ≤ rMax := hr_le r ⟨v, hv, hfr⟩
        have ht_le : t r ≤ t rMax := ht.monotone hle_max
        linarith
    · push Not at hlEx
      refine ⟨t rMax + 1, ?_, ?_⟩
      · intro r v hv hfl
        exact absurd ⟨v, hv, hfl⟩ (hlEx r)
      · intro r v hv hfr
        have hle_max : r ≤ rMax := hr_le r ⟨v, hv, hfr⟩
        have ht_le : t r ≤ t rMax := ht.monotone hle_max
        linarith
  · push Not at hrEx
    rcases Nat.eq_zero_or_pos R with rfl | hRpos
    · refine ⟨0, fun r ↦ Fin.elim0 r, fun r ↦ Fin.elim0 r⟩
    · refine ⟨t ⟨0, hRpos⟩, ?_, ?_⟩
      · intro r v hv _
        exact ht.monotone (Fin.mk_le_mk.mpr (Nat.zero_le r.1))
      · intro r v hv hfr
        exact absurd ⟨v, hv, hfr⟩ (hrEx r)

/-- Binary feature consistency constraints
(`\label{eq:sep-pair-cons-lin-binary-left}`–`\label{eq:sep-pair-cons-lin-binary-right}`):
`xj ∈ {0, 1}`, and for every node $v$ splitting on binary feature $j$, `f (leftChild v) ≤ 1 - xj`
and `f (rightChild v) ≤ xj`. -/
def SatisfiesBinaryConsistency (xj : ℝ) (splitNodes : Finset ℕ) (f : ℕ → ℝ) : Prop :=
  (xj = 0 ∨ xj = 1) ∧ ∀ v ∈ splitNodes, f (leftChild v) ≤ 1 - xj ∧ f (rightChild v) ≤ xj

/-- Definitional equality for `SatisfiesBinaryConsistency`. -/
lemma satisfiesBinaryConsistency_def (xj : ℝ) (splitNodes : Finset ℕ) (f : ℕ → ℝ) :
    SatisfiesBinaryConsistency xj splitNodes f =
      ((xj = 0 ∨ xj = 1) ∧ ∀ v ∈ splitNodes, f (leftChild v) ≤ 1 - xj ∧ f (rightChild v) ≤ xj) := by
  unfold SatisfiesBinaryConsistency; rfl

/-- Unfolding equivalence for `SatisfiesBinaryConsistency`. -/
@[simp, grind =]
lemma satisfiesBinaryConsistency_iff (xj : ℝ) (splitNodes : Finset ℕ) (f : ℕ → ℝ) :
    SatisfiesBinaryConsistency xj splitNodes f ↔
      (xj = 0 ∨ xj = 1) ∧ ∀ v ∈ splitNodes, f (leftChild v) ≤ 1 - xj ∧ f (rightChild v) ≤ xj := by
  unfold SatisfiesBinaryConsistency; rfl

/-- Soundness of the binary feature consistency constraints. -/
theorem binaryConsistency_sound {p : ℕ} (T : ObliqueDecisionTree (Fin p) ℝ) (j : Fin p)
    (splitNodes : Finset ℕ)
    (hsplit : ∀ v ∈ splitNodes,
      T.weight v = univariateWeight j ∧ T.intercept v = univariateIntercept 0)
    (x : Fin p → ℝ) (hx : x j = 0 ∨ x j = 1) :
    SatisfiesBinaryConsistency (x j) splitNodes (treePointFlow T x) := by
  rw [satisfiesBinaryConsistency_iff]
  refine ⟨hx, fun v hv ↦ ?_⟩
  obtain ⟨hw, hb⟩ := hsplit v hv
  have hcases := treePointFlow_child_cases T x (v := v)
  have hflow_l : treePointFlow T x (leftChild v) = 0 ∨
      treePointFlow T x (leftChild v) = 1 := by
    simp only [treePointFlow]; split_ifs <;> simp
  have hflow_r : treePointFlow T x (rightChild v) = 0 ∨
      treePointFlow T x (rightChild v) = 1 := by
    simp only [treePointFlow]; split_ifs <;> simp
  rcases hx with h0 | h1
  · constructor
    · rcases hflow_l with hl0 | hl1 <;> linarith
    · rcases hflow_r with hr0 | hr1
      · linarith
      · exfalso
        have hr1' := (hcases.2).mp hr1
        have hs := hr1'.2
        rw [hw, hb, routeStep_apply, eval_univariate, h0] at hs
        simp only [sub_zero, le_rfl, ↓reduceIte] at hs
        exact leftChild_ne_rightChild v v hs
  · constructor
    · rcases hflow_l with hl0 | hl1
      · linarith
      · exfalso
        have hl1' := (hcases.1).mp hl1
        have hs := hl1'.2
        rw [hw, hb, routeStep_apply, eval_univariate, h1] at hs
        have hnot : ¬ ((1 : ℝ) - 0 ≤ 0) := by norm_num
        rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hnot)] at hs
        exact leftChild_ne_rightChild v v hs.symm
    · rcases hflow_r with hr0 | hr1 <;> linarith

/-- Realizability of the binary feature consistency constraints: the binary variable `xj ∈ {0, 1}`
forces `f (leftChild v) = 1 → xj = 0` and `f (rightChild v) = 1 → xj = 1`. -/
theorem binaryConsistency_realizes_values {xj : ℝ} {splitNodes : Finset ℕ} {f : ℕ → ℝ}
    (hcons : SatisfiesBinaryConsistency xj splitNodes f) :
    (∀ v ∈ splitNodes, f (leftChild v) = 1 → xj = 0) ∧
      (∀ v ∈ splitNodes, f (rightChild v) = 1 → xj = 1) := by
  rw [satisfiesBinaryConsistency_iff] at hcons
  constructor
  · intro v hv hfl
    have hle := (hcons.2 v hv).1
    rcases hcons.1 with h0 | h1
    · exact h0
    · linarith
  · intro v hv hfr
    have hle := (hcons.2 v hv).2
    rcases hcons.1 with h0 | h1
    · linarith
    · exact h1

/-- Categorical feature consistency constraints (`\label{eq:sep-pair-cons-lin-categorical-sum}`–
`\label{eq:sep-pair-cons-lin-categorical-right}`): one-hot indicators $\nu_z \in \{0, 1\}$ with
$\sum_{z \in \mathrm{Fin}\, Z} \nu_z = 1$, and for each node $v$ branching right iff $x_j = z$,
`f (leftChild v) ≤ 1 - ν z` and `f (rightChild v) ≤ ν z`. -/
def SatisfiesCategoricalConsistency (Z : ℕ) (nu : Fin Z → ℝ) (splitNodes : Fin Z → Finset ℕ)
    (f : ℕ → ℝ) : Prop :=
  (∀ z : Fin Z, nu z = 0 ∨ nu z = 1) ∧
    (∑ z : Fin Z, nu z = 1) ∧
    (∀ z : Fin Z, ∀ v ∈ splitNodes z, f (leftChild v) ≤ 1 - nu z ∧ f (rightChild v) ≤ nu z)

/-- Definitional equality for `SatisfiesCategoricalConsistency`. -/
lemma satisfiesCategoricalConsistency_def (Z : ℕ) (nu : Fin Z → ℝ)
    (splitNodes : Fin Z → Finset ℕ) (f : ℕ → ℝ) :
    SatisfiesCategoricalConsistency Z nu splitNodes f =
      ((∀ z : Fin Z, nu z = 0 ∨ nu z = 1) ∧
        (∑ z : Fin Z, nu z = 1) ∧
        (∀ z : Fin Z, ∀ v ∈ splitNodes z,
          f (leftChild v) ≤ 1 - nu z ∧ f (rightChild v) ≤ nu z)) := by
  unfold SatisfiesCategoricalConsistency; rfl

/-- Unfolding equivalence for `SatisfiesCategoricalConsistency`. -/
@[simp, grind =]
lemma satisfiesCategoricalConsistency_iff (Z : ℕ) (nu : Fin Z → ℝ)
    (splitNodes : Fin Z → Finset ℕ) (f : ℕ → ℝ) :
    SatisfiesCategoricalConsistency Z nu splitNodes f ↔
      (∀ z : Fin Z, nu z = 0 ∨ nu z = 1) ∧
        (∑ z : Fin Z, nu z = 1) ∧
        (∀ z : Fin Z, ∀ v ∈ splitNodes z,
          f (leftChild v) ≤ 1 - nu z ∧ f (rightChild v) ≤ nu z) := by
  unfold SatisfiesCategoricalConsistency; rfl

/-- One-hot indicator vector $\nu(z^*)_z = [z = z^*]$ for categorical feature consistency. -/
def categoricalOneHot {Z : ℕ} [DecidableEq (Fin Z)] (zStar z : Fin Z) : ℝ :=
  if z = zStar then 1 else 0

/-- Soundness of categorical feature consistency: given any category $z^* \in \mathrm{Fin}\, Z$
and a tree flow routing left at nodes $v \in \mathrm{splitNodes}\, z$ whenever $z \ne z^*$ and
right whenever $z = z^*$, `categoricalOneHot zStar` satisfies
`SatisfiesCategoricalConsistency`. -/
theorem categoricalConsistency_sound {Z : ℕ} (zStar : Fin Z) (splitNodes : Fin Z → Finset ℕ)
    (f : ℕ → ℝ) (hf_bound : ∀ v : ℕ, 0 ≤ f v ∧ f v ≤ 1)
    (hbranch : ∀ z : Fin Z, ∀ v ∈ splitNodes z,
      (z = zStar → f (leftChild v) = 0) ∧ (z ≠ zStar → f (rightChild v) = 0)) :
    SatisfiesCategoricalConsistency Z (categoricalOneHot zStar) splitNodes f := by
  classical
  rw [satisfiesCategoricalConsistency_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro z
    simp only [categoricalOneHot]
    split_ifs <;> simp
  · simp [categoricalOneHot]
  · intro z v hv
    simp only [categoricalOneHot]
    split_ifs with hz
    · have hl0 := (hbranch z v hv).1 hz
      exact ⟨by linarith, (hf_bound (rightChild v)).2⟩
    · have hr0 := (hbranch z v hv).2 hz
      exact ⟨by linarith [(hf_bound (leftChild v)).2], by linarith⟩

/-- Realizability of categorical feature consistency: there exists a unique active category
$z^* \in \mathrm{Fin}\, Z$ with $\nu_{z^*} = 1$, and every active branch matches $z = z^*$ on
right branches and $z \ne z^*$ on left branches. -/
theorem categoricalConsistency_realizes_values {Z : ℕ} {nu : Fin Z → ℝ}
    {splitNodes : Fin Z → Finset ℕ} {f : ℕ → ℝ}
    (hcons : SatisfiesCategoricalConsistency Z nu splitNodes f) :
    ∃! zStar : Fin Z, nu zStar = 1 ∧
      (∀ z : Fin Z, ∀ v ∈ splitNodes z, f (rightChild v) = 1 → z = zStar) ∧
      (∀ z : Fin Z, ∀ v ∈ splitNodes z, f (leftChild v) = 1 → z ≠ zStar) := by
  rw [satisfiesCategoricalConsistency_iff] at hcons
  have hex : ∃ zStar : Fin Z, nu zStar = 1 := by
    by_contra hnone
    push Not at hnone
    have hall0 : ∀ z : Fin Z, nu z = 0 := fun z ↦
      (hcons.1 z).elim id (fun h1 ↦ absurd h1 (hnone z))
    have hsum0 : ∑ z : Fin Z, nu z = 0 := Finset.sum_eq_zero fun z _ ↦ hall0 z
    linarith [hcons.2.1]
  obtain ⟨zStar, hzStar⟩ := hex
  have hother : ∀ z : Fin Z, z ≠ zStar → nu z = 0 := by
    intro z hne
    rcases hcons.1 z with h0 | h1
    · exact h0
    · exfalso
      have hnonneg : ∀ k : Fin Z, 0 ≤ nu k := fun k ↦
        (hcons.1 k).elim (fun h ↦ h ▸ le_rfl) (fun h ↦ h ▸ zero_le_one)
      have hpair : ({zStar, z} : Finset (Fin Z)) ⊆ Finset.univ := Finset.subset_univ _
      have hs := Finset.sum_le_sum_of_subset_of_nonneg hpair (fun k _ _ ↦ hnonneg k)
      rw [Finset.sum_pair hne.symm, hcons.2.1] at hs
      linarith
  refine ⟨zStar, ⟨hzStar, ?_, ?_⟩, ?_⟩
  · intro z v hv hfr
    by_contra hne
    have h0 := hother z hne
    have hle := (hcons.2.2 z v hv).2
    linarith
  · intro z v hv hfl heq
    subst heq
    have hle := (hcons.2.2 z v hv).1
    linarith
  · rintro z' ⟨hz', _⟩
    by_contra hne
    have h0 := hother z' hne
    linarith

end FeatureConsistency

end Papers.arxiv_2408_16167

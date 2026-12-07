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

public import Papers.arxiv_2408_16167.FinitePruner
public import Papers.arxiv_2408_16167.SeparationOracle

import Mathlib.Tactic.Linarith

/-!
# FIPE Iterative Algorithm and Finite Termination Theorem

Formalizes Algorithm 1 and Theorem 1 (`\label{thm:fipe-terminates}`, proof in
`proofs/fipe-terminates.tex`) of Emine, Forel, Malek, and Vidal (`arXiv:2408.16167v1`):

- State evolution of the FIPE loop `(D_k, w_k)` alternating between a faithful finite-set pruner
  (`IsFaithfulPruner`) and a separation oracle (`IsSeparationOracle`) via
  `D_{k+1} = D_k ∪ S_k`, `w_k = pruner D_k`.
- Joint leaf-cell signature `jointLeafSignature trees x : Fin M → ℕ` mapping each input point $x$
  to its tuple of terminal leaves `(trees m).1.routedLeaf x ∈ leafNodes (trees m).1.depth`.
- Cell-constancy invariant: if $x$ and $y$ share the same joint leaf signature, then for any
  weights $w$ that are faithful on a set containing $x$, $w$ is also faithful at $y$
  (`same_cell_preserves_faithfulness`).
- Finite cell-cardinality bound
  `card_allJointLeafCells : (allJointLeafCells trees).card = ∏ m : Fin M, 2 ^ (trees m).1.depth`
  and strict decrease of remaining unvisited joint leaf cells at every non-terminating FIPE step.
- Explicit finite termination theorem `fipe_terminates`: FIPE terminates within at most
  `∏ m : Fin M, 2 ^ (trees m).1.depth` oracle calls (`thm:fipe-terminates`), returning weights
  $w^*$ that are nonnegative and globally functionally identical to $\alpha$ over the entire
  feature space $\mathbb{R}^p$ (and optimal when using `canonicalMinimalPruner` / exact MILP).

## Main declarations

- `Papers.arxiv_2408_16167.fipePoints`, `Papers.arxiv_2408_16167.fipeWeights`: the iterative
  FIPE state sequences $\mathcal{D}^k$ and $w^k$.
- `Papers.arxiv_2408_16167.jointLeafSignature`,
  `Papers.arxiv_2408_16167.allJointLeafCells`,
  `Papers.arxiv_2408_16167.card_allJointLeafCells`: joint leaf partition of $\mathbb{R}^p$
  and exact cell count $\prod_{m=1}^M J_m = \prod_{m=1}^M 2^{D_m}$.
- `Papers.arxiv_2408_16167.visitedJointCells`,
  `Papers.arxiv_2408_16167.visitedJointCells_strict_mono_of_nonempty`: strict increase of the
  visited leaf-cell count at each non-terminating oracle call.
- `Papers.arxiv_2408_16167.fipe_terminates`,
  `Papers.arxiv_2408_16167.fipe_output_isFunctionallyIdentical`,
  `Papers.arxiv_2408_16167.fipe_with_minimalPruner_isFIPEOptimal`: finite termination within
  $\prod_{m=1}^M J_m$ steps, global faithfulness of output, and
  $\ell_0$ optimality under an exact minimal-size pruner.

## Source correspondence

Corresponds to `sections/3-prune.tex`,
`algorithms/fipe.tex`, and
`proofs/fipe-terminates.tex` (`arXiv:2408.16167v1`):

- `\label{alg:fipe}`: `fipePoints`, `fipeWeights`.
- `\label{thm:fipe-terminates}`: `jointLeafSignature`, `allJointLeafCells`,
  `card_allJointLeafCells`, `fipe_terminates`, `fipe_output_isFunctionallyIdentical`,
  `fipe_with_minimalPruner_isFIPEOptimal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_16167

open BinaryDecisionTree

section FIPEAlgorithm

section LoopDefs

variable {M : ℕ} {X : Type*} [DecidableEq X]

/-- Sequence of finite training sets $\mathcal{D}^k$ produced by Algorithm 1:
starting from $\mathcal{D}^0$, each step adds $\mathcal{S}^k = \mathrm{Oracle}(w^k)$ where
$w^k = \mathrm{Pruner}(\mathcal{D}^k)$. -/
def fipePoints (pruner : Finset X → Fin M → ℝ) (oracle : (Fin M → ℝ) → Finset X)
    (D0 : Finset X) : ℕ → Finset X :=
  Nat.rec D0 (fun _ Dk ↦ Dk ∪ oracle (pruner Dk))

/-- Definitional equality for `fipePoints` at step $0$. -/
@[simp, grind =]
lemma fipePoints_zero (pruner : Finset X → Fin M → ℝ) (oracle : (Fin M → ℝ) → Finset X)
    (D0 : Finset X) :
    fipePoints pruner oracle D0 0 = D0 := by
  unfold fipePoints; rfl

/-- Definitional equality for `fipePoints` at step $k + 1$. -/
@[simp, grind =]
lemma fipePoints_succ (pruner : Finset X → Fin M → ℝ) (oracle : (Fin M → ℝ) → Finset X)
    (D0 : Finset X) (k : ℕ) :
    fipePoints pruner oracle D0 (k + 1) =
      fipePoints pruner oracle D0 k ∪ oracle (pruner (fipePoints pruner oracle D0 k)) := by
  unfold fipePoints; rfl

/-- Candidate weight sequence $w^k = \mathrm{Pruner}(\mathcal{D}^k)$ at iteration $k$ of FIPE. -/
def fipeWeights (pruner : Finset X → Fin M → ℝ) (oracle : (Fin M → ℝ) → Finset X)
    (D0 : Finset X) (k : ℕ) : Fin M → ℝ :=
  pruner (fipePoints pruner oracle D0 k)

/-- Definitional equality for `fipeWeights`. -/
lemma fipeWeights_def (pruner : Finset X → Fin M → ℝ) (oracle : (Fin M → ℝ) → Finset X)
    (D0 : Finset X) (k : ℕ) :
    fipeWeights pruner oracle D0 k = pruner (fipePoints pruner oracle D0 k) := by
  unfold fipeWeights; rfl

/-- Evaluation formula for `fipeWeights`. -/
@[simp, grind =]
lemma fipeWeights_apply (pruner : Finset X → Fin M → ℝ) (oracle : (Fin M → ℝ) → Finset X)
    (D0 : Finset X) (k : ℕ) :
    fipeWeights pruner oracle D0 k = pruner (fipePoints pruner oracle D0 k) := by
  unfold fipeWeights; rfl

/-- The set sequence $\mathcal{D}^k$ is monotone under inclusion. -/
lemma fipePoints_subset_succ (pruner : Finset X → Fin M → ℝ) (oracle : (Fin M → ℝ) → Finset X)
    (D0 : Finset X) (k : ℕ) :
    fipePoints pruner oracle D0 k ⊆ fipePoints pruner oracle D0 (k + 1) := by
  rw [fipePoints_succ]
  exact Finset.subset_union_left

/-- Monotonicity of $\mathcal{D}^k$ for all $j \le k$. -/
lemma fipePoints_mono (pruner : Finset X → Fin M → ℝ) (oracle : (Fin M → ℝ) → Finset X)
    (D0 : Finset X) {j k : ℕ} (hjk : j ≤ k) :
    fipePoints pruner oracle D0 j ⊆ fipePoints pruner oracle D0 k := by
  induction k with
  | zero =>
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hjk
    subst hj0; exact Finset.Subset.rfl
  | succ k ih =>
    rcases Nat.of_le_succ hjk with hle | rfl
    · exact (ih hle).trans (fipePoints_subset_succ pruner oracle D0 k)
    · exact Finset.Subset.rfl

end LoopDefs

section LoopInvariant

variable {M C : ℕ} [NeZero C] {X : Type*} [DecidableEq X]

/-- At every iteration $k$ of FIPE, a faithful pruner returns weights that are nonnegative and
functionally identical to $\alpha$ on $\mathcal{D}^k$. -/
lemma fipeWeights_faithful_on_points {h : Fin M → X → Fin C → ℝ} {α : Fin M → ℝ}
    {pruner : Finset X → Fin M → ℝ} (hpruner : IsFaithfulPruner h α pruner)
    (oracle : (Fin M → ℝ) → Finset X) (D0 : Finset X) (k : ℕ) :
    (∀ m : Fin M, 0 ≤ fipeWeights pruner oracle D0 k m) ∧
      IsFunctionallyIdenticalOn (↑(fipePoints pruner oracle D0 k)) h α
        (fipeWeights pruner oracle D0 k) := by
  rw [isFaithfulPruner_iff] at hpruner
  exact hpruner (fipePoints pruner oracle D0 k)

/-- If the separation oracle returns $\varnothing$ at iteration $k$, then $w^k$ is globally
functionally identical to $\alpha$ on the entire space $X$. -/
theorem fipe_output_isFunctionallyIdentical {h : Fin M → X → Fin C → ℝ} {α : Fin M → ℝ}
    (pruner : Finset X → Fin M → ℝ) {oracle : (Fin M → ℝ) → Finset X}
    (horacle : IsSeparationOracle h α oracle) (D0 : Finset X) {k : ℕ}
    (hterm : oracle (fipeWeights pruner oracle D0 k) = ∅) :
    IsFunctionallyIdentical h α (fipeWeights pruner oracle D0 k) := by
  rw [isSeparationOracle_iff] at horacle
  exact (horacle (fipeWeights pruner oracle D0 k)).2.mp hterm

end LoopInvariant

end FIPEAlgorithm

section TreePartitionDefs

variable {M p C : ℕ}

/-- Joint leaf cell signature of input $x : \mathrm{Fin}\, p \to \mathbb{R}$ across an ensemble of
$M$ decision trees: the tuple `(fun m ↦ (trees m).1.routedLeaf x)`. -/
noncomputable def jointLeafSignature (trees : Fin M → TreeClassifier p C) (x : Fin p → ℝ) :
    Fin M → ℕ :=
  fun m ↦ (trees m).1.routedLeaf x

/-- Definitional equality for `jointLeafSignature`. -/
lemma jointLeafSignature_def (trees : Fin M → TreeClassifier p C) (x : Fin p → ℝ) :
    jointLeafSignature trees x = fun m ↦ (trees m).1.routedLeaf x := by
  unfold jointLeafSignature; rfl

/-- Evaluation formula for `jointLeafSignature`. -/
@[simp, grind =]
lemma jointLeafSignature_apply (trees : Fin M → TreeClassifier p C) (x : Fin p → ℝ)
    (m : Fin M) :
    jointLeafSignature trees x m = (trees m).1.routedLeaf x := by
  unfold jointLeafSignature; rfl

/-- Finite set of all joint leaf tuples $\prod_{m=1}^M \mathcal{L}_m$ for an ensemble of $M$
decision trees. -/
noncomputable def allJointLeafCells (trees : Fin M → TreeClassifier p C) :
    Finset (Fin M → ℕ) :=
  Fintype.piFinset fun m ↦ leafNodes (trees m).1.depth

/-- Every input $x : \mathrm{Fin}\, p \to \mathbb{R}$ maps into `allJointLeafCells trees`. -/
lemma jointLeafSignature_mem_allJointLeafCells (trees : Fin M → TreeClassifier p C)
    (x : Fin p → ℝ) :
    jointLeafSignature trees x ∈ allJointLeafCells trees := by
  rw [allJointLeafCells, Fintype.mem_piFinset]
  intro m
  exact (trees m).1.routedLeaf_mem x

/-- Exact cardinality of the joint leaf-cell partition: $\prod_{m=1}^M J_m = \prod_{m=1}^M 2^{D_m}$
(`proofs/fipe-terminates.tex`). -/
theorem card_allJointLeafCells (trees : Fin M → TreeClassifier p C) :
    (allJointLeafCells trees).card = ∏ m : Fin M, 2 ^ (trees m).1.depth := by
  rw [allJointLeafCells, Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  exact card_leafNodes (trees m).1.depth

/-- Finite set of joint leaf cells already visited by a finite point set $\mathcal{D}$. -/
noncomputable def visitedJointCells (trees : Fin M → TreeClassifier p C)
    (D : Finset (Fin p → ℝ)) : Finset (Fin M → ℕ) :=
  D.image (jointLeafSignature trees)

/-- Every visited joint cell lies inside `allJointLeafCells trees`. -/
lemma visitedJointCells_subset (trees : Fin M → TreeClassifier p C) (D : Finset (Fin p → ℝ)) :
    visitedJointCells trees D ⊆ allJointLeafCells trees := by
  intro σ hσ
  rw [visitedJointCells, Finset.mem_image] at hσ
  obtain ⟨x, _, rfl⟩ := hσ
  exact jointLeafSignature_mem_allJointLeafCells trees x

/-- The number of visited joint cells never exceeds $\prod_{m=1}^M 2^{D_m}$. -/
lemma card_visitedJointCells_le (trees : Fin M → TreeClassifier p C) (D : Finset (Fin p → ℝ)) :
    (visitedJointCells trees D).card ≤ ∏ m : Fin M, 2 ^ (trees m).1.depth := by
  rw [← card_allJointLeafCells trees]
  exact Finset.card_le_card (visitedJointCells_subset trees D)

end TreePartitionDefs

section TreePartitionTermination

variable {M p C : ℕ} [NeZero C]

/-- Any two points $x, y$ in the same joint leaf cell receive identical predictions under *both*
the original ensemble and any pruned ensemble, so faithfulness at $x$ propagates to $y$. -/
theorem same_cell_preserves_faithfulness (trees : Fin M → TreeClassifier p C)
    (α w : Fin M → ℝ) {x y : Fin p → ℝ}
    (hcell : jointLeafSignature trees x = jointLeafSignature trees y)
    (hx : treeEnsemblePredict trees w x = treeEnsemblePredict trees α x) :
    treeEnsemblePredict trees w y = treeEnsemblePredict trees α y := by
  have hleaves : ∀ m : Fin M, (trees m).1.routedLeaf x = (trees m).1.routedLeaf y := fun m ↦
    congrFun hcell m
  have hw_eq := treeEnsemblePredict_eq_of_all_routedLeaf_eq trees w hleaves
  have hα_eq := treeEnsemblePredict_eq_of_all_routedLeaf_eq trees α hleaves
  exact hw_eq.symm.trans (hx.trans hα_eq)

/-- Every separating point $x \in \mathrm{Oracle}(w^k)$ returned by the separation oracle must lie
in a *fresh* joint leaf cell not yet visited in $\mathcal{D}^k$. -/
theorem separating_point_fresh_cell (trees : Fin M → TreeClassifier p C)
    {α : Fin M → ℝ} {pruner : Finset (Fin p → ℝ) → Fin M → ℝ}
    (hpruner : IsFaithfulPruner (fun m ↦ treeScore (trees m)) α pruner)
    {oracle : (Fin M → ℝ) → Finset (Fin p → ℝ)}
    (horacle : IsSeparationOracle (fun m ↦ treeScore (trees m)) α oracle)
    (D0 : Finset (Fin p → ℝ)) (k : ℕ) {x : Fin p → ℝ}
    (hx : x ∈ oracle (fipeWeights pruner oracle D0 k)) :
    jointLeafSignature trees x ∉
      visitedJointCells trees (fipePoints pruner oracle D0 k) := by
  rw [isSeparationOracle_iff] at horacle
  have hdiff : treeEnsemblePredict trees (fipeWeights pruner oracle D0 k) x ≠
      treeEnsemblePredict trees α x := by
    simpa only [treeEnsemblePredict_apply] using (horacle (fipeWeights pruner oracle D0 k)).1 x hx
  intro hmem
  rw [visitedJointCells, Finset.mem_image] at hmem
  obtain ⟨y, hyD, hy_cell⟩ := hmem
  have hfaith := (fipeWeights_faithful_on_points hpruner oracle D0 k).2
  rw [isFunctionallyIdenticalOn_iff] at hfaith
  have hy_eq : treeEnsemblePredict trees (fipeWeights pruner oracle D0 k) y =
      treeEnsemblePredict trees α y := by
    simpa only [treeEnsemblePredict_apply] using hfaith y (Finset.mem_coe.mpr hyD)
  exact hdiff
    (same_cell_preserves_faithfulness trees α (fipeWeights pruner oracle D0 k) hy_cell hy_eq)

/-- Every non-terminating step of FIPE strictly increases the number of visited joint leaf
cells (`proofs/fipe-terminates.tex`). -/
theorem visitedJointCells_strict_mono_of_nonempty (trees : Fin M → TreeClassifier p C)
    {α : Fin M → ℝ} {pruner : Finset (Fin p → ℝ) → Fin M → ℝ}
    (hpruner : IsFaithfulPruner (fun m ↦ treeScore (trees m)) α pruner)
    {oracle : (Fin M → ℝ) → Finset (Fin p → ℝ)}
    (horacle : IsSeparationOracle (fun m ↦ treeScore (trees m)) α oracle)
    (D0 : Finset (Fin p → ℝ)) (k : ℕ)
    (hne : oracle (fipeWeights pruner oracle D0 k) ≠ ∅) :
    (visitedJointCells trees (fipePoints pruner oracle D0 k)).card <
      (visitedJointCells trees (fipePoints pruner oracle D0 (k + 1))).card := by
  obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  have hfresh := separating_point_fresh_cell trees hpruner horacle D0 k hx
  have hsub : visitedJointCells trees (fipePoints pruner oracle D0 k) ⊂
      visitedJointCells trees (fipePoints pruner oracle D0 (k + 1)) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro σ hσ
      rw [visitedJointCells, Finset.mem_image] at hσ ⊢
      obtain ⟨y, hy, rfl⟩ := hσ
      exact ⟨y, fipePoints_subset_succ pruner oracle D0 k hy, rfl⟩
    · intro heq
      have hmem_succ : jointLeafSignature trees x ∈
          visitedJointCells trees (fipePoints pruner oracle D0 (k + 1)) := by
        rw [visitedJointCells, Finset.mem_image]
        refine ⟨x, ?_, rfl⟩
        rw [fipePoints_succ, Finset.mem_union]
        exact Or.inr hx
      rw [← heq] at hmem_succ
      exact hfresh hmem_succ
  exact Finset.card_lt_card hsub

/-- **Theorem 1**: For any ensemble of $M$ decision trees of
depths $D_m$, FIPE terminates after at most $\prod_{m=1}^M 2^{D_m}$ calls to the separation oracle
(and returns nonnegative weights $w^k$ functionally identical to $\alpha$ on the entire feature
space $\mathbb{R}^p$). -/
theorem fipe_terminates (trees : Fin M → TreeClassifier p C)
    (α : Fin M → ℝ) {pruner : Finset (Fin p → ℝ) → Fin M → ℝ}
    (hpruner : IsFaithfulPruner (fun m ↦ treeScore (trees m)) α pruner)
    {oracle : (Fin M → ℝ) → Finset (Fin p → ℝ)}
    (horacle : IsSeparationOracle (fun m ↦ treeScore (trees m)) α oracle)
    (D0 : Finset (Fin p → ℝ)) :
    ∃ k ≤ ∏ m : Fin M, 2 ^ (trees m).1.depth,
      oracle (fipeWeights pruner oracle D0 k) = ∅ ∧
      (∀ m : Fin M, 0 ≤ fipeWeights pruner oracle D0 k m) ∧
      IsFunctionallyIdentical (fun m ↦ treeScore (trees m)) α (fipeWeights pruner oracle D0 k) := by
  let B : ℕ := ∏ m : Fin M, 2 ^ (trees m).1.depth
  have hprogress : ∀ k : ℕ,
      (∀ j < k, oracle (fipeWeights pruner oracle D0 j) ≠ ∅) →
      (visitedJointCells trees D0).card + k ≤
        (visitedJointCells trees (fipePoints pruner oracle D0 k)).card := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hne
      have hk_prev := ih fun j hj ↦ hne j (Nat.lt_trans hj (Nat.lt_succ_self k))
      have hlt := visitedJointCells_strict_mono_of_nonempty trees hpruner horacle D0 k
        (hne k (Nat.lt_succ_self k))
      omega
  by_cases hex : ∃ k ≤ B, oracle (fipeWeights pruner oracle D0 k) = ∅
  · obtain ⟨k, hkB, hterm⟩ := hex
    exact ⟨k, hkB, hterm, (fipeWeights_faithful_on_points hpruner oracle D0 k).1,
      fipe_output_isFunctionallyIdentical pruner horacle D0 hterm⟩
  · exfalso
    push Not at hex
    have hex' : ∀ k ≤ B, oracle (fipeWeights pruner oracle D0 k) ≠ ∅ := fun k hk ↦
      Finset.nonempty_iff_ne_empty.mp (hex k hk)
    have hge : (visitedJointCells trees D0).card + B ≤
        (visitedJointCells trees (fipePoints pruner oracle D0 B)).card :=
      hprogress B fun j hj ↦ hex' j (Nat.le_of_lt hj)
    have hle : (visitedJointCells trees (fipePoints pruner oracle D0 B)).card ≤ B :=
      card_visitedJointCells_le trees (fipePoints pruner oracle D0 B)
    rcases eq_or_ne (visitedJointCells trees D0).card 0 with h0 | hpos
    · have hcard_all : (visitedJointCells trees (fipePoints pruner oracle D0 B)).card = B := by
        omega
      have hall_eq : visitedJointCells trees (fipePoints pruner oracle D0 B) =
          allJointLeafCells trees := by
        apply Finset.eq_of_subset_of_card_le (visitedJointCells_subset trees _)
        rw [card_allJointLeafCells, hcard_all]
      have hneB : oracle (fipeWeights pruner oracle D0 B) ≠ ∅ := hex' B le_rfl
      obtain ⟨xB, hxB⟩ := Finset.nonempty_iff_ne_empty.mpr hneB
      have hfresh := separating_point_fresh_cell trees hpruner horacle D0 B hxB
      rw [hall_eq] at hfresh
      exact hfresh (jointLeafSignature_mem_allJointLeafCells trees xB)
    · omega

/-- Exactness guarantee: when FIPE is instantiated with `canonicalMinimalPruner` (or any
minimal-support pruner), the terminating weight vector solves Problem, i.e.,
it has minimum $\ell_0$ support size among all globally functionally-identical nonnegative
weight vectors. -/
theorem fipe_with_minimalPruner_isFIPEOptimal (trees : Fin M → TreeClassifier p C)
    {α : Fin M → ℝ} (hα : ∀ m : Fin M, 0 ≤ α m)
    {oracle : (Fin M → ℝ) → Finset (Fin p → ℝ)}
    (horacle : IsSeparationOracle (fun m ↦ treeScore (trees m)) α oracle)
    (D0 : Finset (Fin p → ℝ)) :
    ∃ k ≤ ∏ m : Fin M, 2 ^ (trees m).1.depth,
      oracle (fipeWeights (canonicalMinimalPruner (fun m ↦ treeScore (trees m)) α hα)
        oracle D0 k) = ∅ ∧
      IsFIPEOptimal (fun m ↦ treeScore (trees m)) α
        (fipeWeights (canonicalMinimalPruner (fun m ↦ treeScore (trees m)) α hα)
          oracle D0 k) := by
  let h := fun m ↦ treeScore (trees m)
  let pruner := canonicalMinimalPruner h α hα
  have hpruner := canonicalMinimalPruner_isFaithfulPruner h α hα
  obtain ⟨k, hkB, hterm, hnonneg, hglob⟩ := fipe_terminates trees α hpruner horacle D0
  refine ⟨k, hkB, hterm, ?_⟩
  rw [isFIPEOptimal_iff]
  refine ⟨?_, ?_⟩
  · rw [isFIPEFeasible_iff]
    exact ⟨hnonneg, hglob⟩
  · intro w' hw'
    rw [isFIPEFeasible_iff] at hw'
    have hw'_on : IsFunctionallyIdenticalOn
        (↑(fipePoints pruner oracle D0 k)) h α w' :=
      isFunctionallyIdenticalOn_of_global _ hw'.2
    exact canonicalMinimalPruner_min_support h α hα (fipePoints pruner oracle D0 k)
      hw'.1 hw'_on

end TreePartitionTermination

end Papers.arxiv_2408_16167

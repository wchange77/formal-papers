module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Oslandsbotn, Zeljko Kereta,
   Valeriya Naumova, Yoav Freund, Alexander Cloninger, "StreaMRAK a Streaming Multi-Resolution
   Adaptive Kernel Algorithm", arXiv:2108.10411 (v1), https://arxiv.org/abs/2108.10411. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The Damped Cover Tree (DCT) for StreaMRAK

Formalization under standard Lean axioms of the Damped Cover Tree (DCT) data structure, its
three structural invariants, the running-average covering-fraction estimator, the Bernoulli
separation-relaxation probability, landmark sets, and level covering fractions from Andreas
Oslandsbotn, Željko Kereta, Valeriya Naumova, Yoav Freund, and Alexander Cloninger,
*StreaMRAK: a Streaming Multi-Resolution Adaptive Kernel Algorithm* (`arXiv:2108.10411v1`).
Single-level and top-down insertion algorithms (`CanInsertChild`, `insertChildAt`,
`insertDescend`), covering-fraction updates (`updateCoverFraction`), and insertion witnesses
reside in `Papers.arxiv_2108_10411.DampedCoverTreeInsertion`.

## Main declarations

- **Dyadic radii and volume covering fraction**:
  - `Papers.arxiv_2108_10411.levelRadius`, `levelRadius_pos`, `levelRadius_succ`
  - `Papers.arxiv_2108_10411.coveringFraction`, `coveringFraction_nonneg`,
    `coveringFraction_le_one`, `coveringFraction_empty`, `coveringFraction_mono`,
    `coveringFraction_eq_one_of_subset`, `coveringFraction_ge_two_pow_neg_of_ball_subset`
- **Damped Cover Tree structure and invariants**:
  - `Papers.arxiv_2108_10411.DampedCoverTree`, `DampedCoverTree.children`,
    `DampedCoverTree.nodeCoveringFraction`
  - `DampedCoverTree.HasCoveringInvariant`, `DampedCoverTree.HasSeparationInvariant`,
    `DampedCoverTree.HasDampingInvariant`, `DampedCoverTree.IsWellFormed`
- **Running-average covering-fraction estimator and Bernoulli separation relaxation**:
  - `Papers.arxiv_2108_10411.cfEstimator`, `cfEstimator_eq_sum`, `cfEstimator_nonneg`,
    `cfEstimator_le_one`, `cfEstimator_mem_Icc`
  - `Papers.arxiv_2108_10411.bernoulliFailProb`, `bernoulliFailProb_pos`,
    `bernoulliFailProb_lt_one`, `bernoulliFailProb_strictMonoOn`, `bernoulliFailProb_half`
- **Candidate landmarks, landmark sets, and level covering fraction**:
  - `DampedCoverTree.candidateLandmarks`, `DampedCoverTree.IsLandmarkSet`,
    `DampedCoverTree.landmarks_separated`,
    `DampedCoverTree.children_eq_empty_of_notMem_candidateLandmarks`
  - `DampedCoverTree.levelUnionBall`, `DampedCoverTree.levelCfEstimator`,
    `DampedCoverTree.IsLevelSufficientlyCovered`
- **Concrete multi-level non-vacuity witness**:
  - `Papers.arxiv_2108_10411.witnessTree`,
    `witnessTree_nodeCoveringFraction_root_ge_quarter`, `witnessTree_isWellFormed`,
    `witnessTree_candidateLandmarks_zero_nonempty`, `witnessTree_card_levels`

## Source correspondence

- `manuscript.tex`, Section 3:
  - Dyadic level radius `r_l = 2^{-l} r_0`: `levelRadius`, `levelRadius_pos`, `levelRadius_succ`.
  - Definition 3.1: `coveringFraction`,
    `coveringFraction_nonneg`, `coveringFraction_le_one`, `coveringFraction_empty`,
    `coveringFraction_mono`, `coveringFraction_eq_one_of_subset`.
  - Invariants `(I1)`–`(I3)`: `DampedCoverTree`, `DampedCoverTree.children`,
    `DampedCoverTree.nodeCoveringFraction`, `DampedCoverTree.HasCoveringInvariant`,
    `DampedCoverTree.HasSeparationInvariant`, `DampedCoverTree.HasDampingInvariant`,
    `DampedCoverTree.IsWellFormed`.
  - Section 3.1, Equation (3.1): `cfEstimator`, `cfEstimator_eq_sum`,
    `cfEstimator_nonneg`, `cfEstimator_le_one`.
  - Section 3.1, Equation (3.2): `bernoulliFailProb`, `bernoulliFailProb_pos`,
    `bernoulliFailProb_lt_one`, `bernoulliFailProb_strictMonoOn`.
  - Section 3.2, Definition 3.2 and Equation (3.4):
    `DampedCoverTree.candidateLandmarks`, `DampedCoverTree.IsLandmarkSet`,
    `DampedCoverTree.landmarks_separated`,
    `DampedCoverTree.children_eq_empty_of_notMem_candidateLandmarks`,
    `DampedCoverTree.levelUnionBall`, `DampedCoverTree.levelCfEstimator`,
    `DampedCoverTree.IsLevelSufficientlyCovered`.
- `Appendix.tex`, Appendix B.1:
  - Finite-sum expansion of the running-average covering-fraction estimator: `cfEstimator_eq_sum`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2108_10411

noncomputable section

/-! ### Dyadic Level Radius and Volume Covering Fraction -/

/-- The dyadic scale radius $r_l = 2^{-l} r_0$ at tree level $l \in \mathbb{N}$ starting from
root radius $r_0 \in \mathbb{R}$. -/
def levelRadius (r₀ : ℝ) (l : ℕ) : ℝ :=
  (2 : ℝ)⁻¹ ^ l * r₀

/-- Unfolding lemma for `levelRadius`. -/
theorem levelRadius_def (r₀ : ℝ) (l : ℕ) :
    levelRadius r₀ l = (2 : ℝ)⁻¹ ^ l * r₀ :=
  rfl

/-- At level `0`, the dyadic level radius equals the root radius `r₀`. -/
@[simp, grind =]
theorem levelRadius_zero (r₀ : ℝ) : levelRadius r₀ 0 = r₀ := by
  simp [levelRadius]

/-- Descending one level halves the dyadic level radius. -/
theorem levelRadius_succ (r₀ : ℝ) (l : ℕ) :
    levelRadius r₀ (l + 1) = levelRadius r₀ l / 2 := by
  simp only [levelRadius, pow_succ, div_eq_mul_inv]
  ring

/-- The dyadic level radius is strictly positive at every level whenever `0 < r₀`. -/
theorem levelRadius_pos {r₀ : ℝ} (hr₀ : 0 < r₀) (l : ℕ) : 0 < levelRadius r₀ l := by
  unfold levelRadius
  positivity

/-- The dyadic level radius is nonnegative at every level whenever `0 ≤ r₀`. -/
theorem levelRadius_nonneg {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (l : ℕ) : 0 ≤ levelRadius r₀ l := by
  unfold levelRadius
  positivity

/-- The volume covering fraction of a ball `Metric.ball p r` in `EuclideanSpace ℝ (Fin D)` by
half-radius balls centered at `C`, defined as
$$\frac{\mathrm{vol}\big(B(p, r) \cap \bigcup_{c \in C} B(c, r / 2)\big)}{\mathrm{vol}(B(p, r))}.$$
-/
def coveringFraction (D : ℕ) (r : ℝ) (p : EuclideanSpace ℝ (Fin D))
    (C : Finset (EuclideanSpace ℝ (Fin D))) : ℝ :=
  (MeasureTheory.volume (Metric.ball p r ∩ ⋃ c ∈ C, Metric.ball c (r / 2))).toReal /
    (MeasureTheory.volume (Metric.ball p r)).toReal

/-- Unfolding lemma for `coveringFraction`. -/
theorem coveringFraction_def (D : ℕ) (r : ℝ) (p : EuclideanSpace ℝ (Fin D))
    (C : Finset (EuclideanSpace ℝ (Fin D))) :
    coveringFraction D r p C =
      (MeasureTheory.volume (Metric.ball p r ∩ ⋃ c ∈ C, Metric.ball c (r / 2))).toReal /
        (MeasureTheory.volume (Metric.ball p r)).toReal :=
  rfl

private lemma ball_volume_toReal_pos {D : ℕ} {r : ℝ} (hr : 0 < r)
    (p : EuclideanSpace ℝ (Fin D)) :
    0 < (MeasureTheory.volume (Metric.ball p r)).toReal := by
  refine ENNReal.toReal_pos ?_ MeasureTheory.measure_ball_lt_top.ne
  exact (Metric.isOpen_ball.measure_pos MeasureTheory.volume (Metric.nonempty_ball.mpr hr)).ne'

/-- The covering fraction is always nonnegative. -/
theorem coveringFraction_nonneg (D : ℕ) (r : ℝ) (p : EuclideanSpace ℝ (Fin D))
    (C : Finset (EuclideanSpace ℝ (Fin D))) :
    0 ≤ coveringFraction D r p C :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- For any positive radius `r > 0`, the covering fraction is at most `1`. -/
theorem coveringFraction_le_one {D : ℕ} {r : ℝ} (hr : 0 < r) (p : EuclideanSpace ℝ (Fin D))
    (C : Finset (EuclideanSpace ℝ (Fin D))) :
    coveringFraction D r p C ≤ 1 := by
  unfold coveringFraction
  refine (div_le_one (ball_volume_toReal_pos hr p)).mpr ?_
  exact ENNReal.toReal_mono MeasureTheory.measure_ball_lt_top.ne
    (MeasureTheory.measure_mono Set.inter_subset_left)

/-- An empty child set has covering fraction `0`. -/
@[simp]
theorem coveringFraction_empty (D : ℕ) (r : ℝ) (p : EuclideanSpace ℝ (Fin D)) :
    coveringFraction D r p ∅ = 0 := by
  simp [coveringFraction]

/-- The covering fraction is monotone with respect to inclusion of the center set `C`. -/
theorem coveringFraction_mono {D : ℕ} {r : ℝ} {p : EuclideanSpace ℝ (Fin D)}
    {C₁ C₂ : Finset (EuclideanSpace ℝ (Fin D))} (h : C₁ ⊆ C₂) :
    coveringFraction D r p C₁ ≤ coveringFraction D r p C₂ := by
  unfold coveringFraction
  have hfin : MeasureTheory.volume (Metric.ball p r ∩ ⋃ c ∈ C₂, Metric.ball c (r / 2)) ≠ ⊤ :=
    ((MeasureTheory.measure_mono Set.inter_subset_left).trans_lt
      MeasureTheory.measure_ball_lt_top).ne
  refine div_le_div_of_nonneg_right (ENNReal.toReal_mono hfin ?_) ENNReal.toReal_nonneg
  exact MeasureTheory.measure_mono
    (Set.inter_subset_inter_right _ (Set.biUnion_subset_biUnion_left h))

/-- If `0 < r` and the half-radius balls centered at `C` cover `Metric.ball p r`, then the
covering fraction equals `1`. -/
theorem coveringFraction_eq_one_of_subset {D : ℕ} {r : ℝ} (hr : 0 < r)
    {p : EuclideanSpace ℝ (Fin D)} {C : Finset (EuclideanSpace ℝ (Fin D))}
    (hsub : Metric.ball p r ⊆ ⋃ c ∈ C, Metric.ball c (r / 2)) :
    coveringFraction D r p C = 1 := by
  unfold coveringFraction
  rw [Set.inter_eq_left.mpr hsub]
  exact div_self (ball_volume_toReal_pos hr p).ne'

/-- If some center `c ∈ C` satisfies `Metric.ball c (r / 2) ⊆ Metric.ball p r` for `0 < r`,
then the covering fraction is at least `2⁻¹ ^ D`. -/
theorem coveringFraction_ge_two_pow_neg_of_ball_subset {D : ℕ} {r : ℝ} (hr : 0 < r)
    {p c : EuclideanSpace ℝ (Fin D)} {C : Finset (EuclideanSpace ℝ (Fin D))}
    (hc : c ∈ C) (hsub : Metric.ball c (r / 2) ⊆ Metric.ball p r) :
    (2 : ℝ)⁻¹ ^ D ≤ coveringFraction D r p C := by
  have hsub' : Metric.ball c (r / 2) ⊆ Metric.ball p r ∩ ⋃ c' ∈ C, Metric.ball c' (r / 2) :=
    Set.subset_inter hsub (Set.subset_biUnion_of_mem (u := fun c' ↦ Metric.ball c' (r / 2)) hc)
  have hfin : MeasureTheory.volume (Metric.ball p r ∩ ⋃ c' ∈ C, Metric.ball c' (r / 2)) ≠ ⊤ :=
    ((MeasureTheory.measure_mono Set.inter_subset_left).trans_lt
      MeasureTheory.measure_ball_lt_top).ne
  have hle : (MeasureTheory.volume (Metric.ball c (r / 2))).toReal /
      (MeasureTheory.volume (Metric.ball p r)).toReal ≤ coveringFraction D r p C := by
    unfold coveringFraction
    exact div_le_div_of_nonneg_right
      (ENNReal.toReal_mono hfin (MeasureTheory.measure_mono hsub')) ENNReal.toReal_nonneg
  have hvc : MeasureTheory.volume (Metric.ball c (r / 2)) =
      ENNReal.ofReal ((r / 2) ^ D) *
        MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin D)) 1) := by
    simpa [finrank_euclideanSpace_fin] using
      MeasureTheory.Measure.addHaar_ball_of_pos MeasureTheory.volume c (half_pos hr)
  have hvp : MeasureTheory.volume (Metric.ball p r) =
      ENNReal.ofReal (r ^ D) *
        MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin D)) 1) := by
    simpa [finrank_euclideanSpace_fin] using
      MeasureTheory.Measure.addHaar_ball_of_pos MeasureTheory.volume p hr
  have hv0 : 0 < (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin D)) 1)).toReal :=
    ball_volume_toReal_pos zero_lt_one 0
  have hratio : (MeasureTheory.volume (Metric.ball c (r / 2))).toReal /
      (MeasureTheory.volume (Metric.ball p r)).toReal = (2 : ℝ)⁻¹ ^ D := by
    rw [hvc, hvp, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
      mul_div_mul_right _ _ hv0.ne', ← div_pow]
    congr 1
    field_simp [hr.ne']
  exact hratio ▸ hle

/-! ### Damped Cover Tree Structure and Invariants -/

/-- A Damped Cover Tree (DCT) on `EuclideanSpace ℝ (Fin D)` with root radius `r₀ > 0`,
damping threshold `dampingThreshold ∈ (0, 1)`, finite maximum occupied level `maxLevel`,
level cover sets `coverSet l`, and level-indexed parent map `parent l`. -/
structure DampedCoverTree (D : ℕ) where
  /-- Initial radius $r_0 > 0$ at root level `0`. -/
  rootRadius : ℝ
  /-- Positivity of the root radius. -/
  rootRadius_pos : 0 < rootRadius
  /-- Damping threshold $\mathcal{D}_{\mathrm{cf}} \in (0, 1)$. -/
  dampingThreshold : ℝ
  /-- Positivity of the damping threshold. -/
  dampingThreshold_pos : 0 < dampingThreshold
  /-- Upper bound `< 1` on the damping threshold. -/
  dampingThreshold_lt_one : dampingThreshold < 1
  /-- Maximum level index containing nodes in the tree. -/
  maxLevel : ℕ
  /-- Cover set $Q_l$ of nodes at level $l \in \mathbb{N}$. -/
  coverSet : ℕ → Finset (EuclideanSpace ℝ (Fin D))
  /-- The root level `0` contains a unique root node. -/
  coverSet_root_card : (coverSet 0).card = 1
  /-- All levels strictly deeper than `maxLevel` are empty. -/
  coverSet_eq_empty_of_gt : ∀ l, maxLevel < l → coverSet l = ∅
  /-- Parent assignment sending a node at level `l + 1` to its parent at level `l`. -/
  parent : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)

namespace DampedCoverTree

variable {D : ℕ}

/-- The finite set of children of `p` at level `l`, consisting of all nodes `q ∈ T.coverSet (l + 1)`
whose level-`l` parent is `p`. -/
def children (T : DampedCoverTree D) (l : ℕ) (p : EuclideanSpace ℝ (Fin D)) :
    Finset (EuclideanSpace ℝ (Fin D)) :=
  (T.coverSet (l + 1)).filter (fun q ↦ T.parent l q = p)

/-- Unfolding lemma for `DampedCoverTree.children`. -/
theorem children_def (T : DampedCoverTree D) (l : ℕ) (p : EuclideanSpace ℝ (Fin D)) :
    T.children l p = (T.coverSet (l + 1)).filter (fun q ↦ T.parent l q = p) :=
  rfl

/-- Membership characterization for `DampedCoverTree.children`. -/
@[simp, grind =]
theorem mem_children_iff {T : DampedCoverTree D} {l : ℕ} {p q : EuclideanSpace ℝ (Fin D)} :
    q ∈ T.children l p ↔ q ∈ T.coverSet (l + 1) ∧ T.parent l q = p := by
  simp [children]

/-- Every child of a node at level `l` belongs to `T.coverSet (l + 1)`. -/
theorem children_subset_coverSet (T : DampedCoverTree D) (l : ℕ) (p : EuclideanSpace ℝ (Fin D)) :
    T.children l p ⊆ T.coverSet (l + 1) :=
  Finset.filter_subset _ _

/-- At or beyond `T.maxLevel`, every node has no children. -/
theorem children_eq_empty_of_maxLevel_le (T : DampedCoverTree D) {l : ℕ} (hl : T.maxLevel ≤ l)
    (p : EuclideanSpace ℝ (Fin D)) :
    T.children l p = ∅ := by
  have hemp : T.coverSet (l + 1) = ∅ := T.coverSet_eq_empty_of_gt (l + 1) (Nat.lt_succ_of_le hl)
  simp [children, hemp]

/-- The volume covering fraction $\mathrm{cf}(p)$ of a node `p` at level `l` in `T`. -/
def nodeCoveringFraction (T : DampedCoverTree D) (l : ℕ) (p : EuclideanSpace ℝ (Fin D)) : ℝ :=
  coveringFraction D (levelRadius T.rootRadius l) p (T.children l p)

/-- Unfolding lemma for `DampedCoverTree.nodeCoveringFraction`. -/
theorem nodeCoveringFraction_def (T : DampedCoverTree D) (l : ℕ) (p : EuclideanSpace ℝ (Fin D)) :
    T.nodeCoveringFraction l p =
      coveringFraction D (levelRadius T.rootRadius l) p (T.children l p) :=
  rfl

/-- Every node covering fraction is nonnegative. -/
theorem nodeCoveringFraction_nonneg (T : DampedCoverTree D) (l : ℕ)
    (p : EuclideanSpace ℝ (Fin D)) :
    0 ≤ T.nodeCoveringFraction l p :=
  coveringFraction_nonneg D (levelRadius T.rootRadius l) p (T.children l p)

/-- Every node covering fraction is at most `1`. -/
theorem nodeCoveringFraction_le_one (T : DampedCoverTree D) (l : ℕ)
    (p : EuclideanSpace ℝ (Fin D)) :
    T.nodeCoveringFraction l p ≤ 1 :=
  coveringFraction_le_one (levelRadius_pos T.rootRadius_pos l) p (T.children l p)

/-- If `p` has no children at level `l`, then its node covering fraction is `0`. -/
@[simp]
theorem nodeCoveringFraction_eq_zero_of_children_eq_empty {T : DampedCoverTree D} {l : ℕ}
    {p : EuclideanSpace ℝ (Fin D)} (h : T.children l p = ∅) :
    T.nodeCoveringFraction l p = 0 := by
  simp [nodeCoveringFraction, h]

/-- Covering invariant: every node `q ∈ T.coverSet (l + 1)` has its parent `T.parent l q` in
`T.coverSet l` at distance strictly less than `levelRadius T.rootRadius l`. -/
def HasCoveringInvariant (T : DampedCoverTree D) : Prop :=
  ∀ l : ℕ, ∀ q ∈ T.coverSet (l + 1),
    T.parent l q ∈ T.coverSet l ∧ ‖T.parent l q - q‖ < levelRadius T.rootRadius l

/-- Unfolding lemma for `DampedCoverTree.HasCoveringInvariant`. -/
theorem hasCoveringInvariant_def (T : DampedCoverTree D) :
    T.HasCoveringInvariant ↔
      ∀ l : ℕ, ∀ q ∈ T.coverSet (l + 1),
        T.parent l q ∈ T.coverSet l ∧ ‖T.parent l q - q‖ < levelRadius T.rootRadius l :=
  Iff.rfl

/-- Every node `q ∈ T.coverSet (l + 1)` belongs to the child set of its parent `T.parent l q`. -/
theorem mem_children_parent {T : DampedCoverTree D} {l : ℕ} {q : EuclideanSpace ℝ (Fin D)}
    (hq : q ∈ T.coverSet (l + 1)) :
    q ∈ T.children l (T.parent l q) :=
  mem_children_iff.mpr ⟨hq, rfl⟩

/-- Under `HasCoveringInvariant`, the parent of any node in `T.coverSet (l + 1)` lies in
`T.coverSet l`. -/
theorem HasCoveringInvariant.parent_mem_coverSet {T : DampedCoverTree D}
    (hcov : T.HasCoveringInvariant) {l : ℕ} {q : EuclideanSpace ℝ (Fin D)}
    (hq : q ∈ T.coverSet (l + 1)) :
    T.parent l q ∈ T.coverSet l :=
  (hcov l q hq).1

/-- Separation invariant: distinct nodes `p, q ∈ T.coverSet l` at the same level `l` lie at
distance strictly greater than `levelRadius T.rootRadius l`. -/
def HasSeparationInvariant (T : DampedCoverTree D) : Prop :=
  ∀ l : ℕ, ∀ p ∈ T.coverSet l, ∀ q ∈ T.coverSet l,
    p ≠ q → levelRadius T.rootRadius l < ‖p - q‖

/-- Unfolding lemma for `DampedCoverTree.HasSeparationInvariant`. -/
theorem hasSeparationInvariant_def (T : DampedCoverTree D) :
    T.HasSeparationInvariant ↔
      ∀ l : ℕ, ∀ p ∈ T.coverSet l, ∀ q ∈ T.coverSet l,
        p ≠ q → levelRadius T.rootRadius l < ‖p - q‖ :=
  Iff.rfl

/-- Damping invariant: if a node `p ∈ T.coverSet l` has covering fraction strictly below
`T.dampingThreshold`, then no child `q ∈ T.children l p` has children of its own at level
`l + 1`. -/
def HasDampingInvariant (T : DampedCoverTree D) : Prop :=
  ∀ l : ℕ, ∀ p ∈ T.coverSet l, ∀ q ∈ T.children l p,
    T.nodeCoveringFraction l p < T.dampingThreshold → T.children (l + 1) q = ∅

/-- Unfolding lemma for `DampedCoverTree.HasDampingInvariant`. -/
theorem hasDampingInvariant_def (T : DampedCoverTree D) :
    T.HasDampingInvariant ↔
      ∀ l : ℕ, ∀ p ∈ T.coverSet l, ∀ q ∈ T.children l p,
        T.nodeCoveringFraction l p < T.dampingThreshold → T.children (l + 1) q = ∅ :=
  Iff.rfl

/-- Contrapositive of `HasDampingInvariant`: if a child `q ∈ T.children l p` of `p ∈ T.coverSet l`
has a nonempty child set at level `l + 1`, then `T.dampingThreshold ≤ T.nodeCoveringFraction l p`.
-/
theorem HasDampingInvariant.dampingThreshold_le_of_children_nonempty {T : DampedCoverTree D}
    (hdamp : T.HasDampingInvariant) {l : ℕ} {p q : EuclideanSpace ℝ (Fin D)}
    (hp : p ∈ T.coverSet l) (hq : q ∈ T.children l p) (hne : (T.children (l + 1) q).Nonempty) :
    T.dampingThreshold ≤ T.nodeCoveringFraction l p := by
  by_contra hlt
  push Not at hlt
  exact hne.ne_empty (hdamp l p hp q hq hlt)

/-- A Damped Cover Tree is well-formed when it satisfies the covering, separation, and damping
invariants. -/
def IsWellFormed (T : DampedCoverTree D) : Prop :=
  T.HasCoveringInvariant ∧ T.HasSeparationInvariant ∧ T.HasDampingInvariant

/-- Unfolding lemma for `DampedCoverTree.IsWellFormed`. -/
theorem isWellFormed_def (T : DampedCoverTree D) :
    T.IsWellFormed ↔
      T.HasCoveringInvariant ∧ T.HasSeparationInvariant ∧ T.HasDampingInvariant :=
  Iff.rfl

/-- Componentwise characterization of `DampedCoverTree.IsWellFormed`. -/
theorem isWellFormed_iff (T : DampedCoverTree D) :
    T.IsWellFormed ↔
      T.HasCoveringInvariant ∧ T.HasSeparationInvariant ∧ T.HasDampingInvariant :=
  Iff.rfl

end DampedCoverTree

/-! ### Running-Average Covering-Fraction Estimator -/

/-- Recursive exponential running-average estimator $(\mathrm{cf})_0 = \mathrm{init}$ and
$(\mathrm{cf})_{t+1} = (1 - \alpha)(\mathrm{cf})_t + \alpha \, \mathrm{ind}(t + 1)$. -/
def cfEstimator (α init : ℝ) (ind : ℕ → ℝ) : ℕ → ℝ
  | 0 => init
  | t + 1 => (1 - α) * cfEstimator α init ind t + α * ind (t + 1)

/-- Unfolding lemma for `cfEstimator` at `0`. -/
@[simp, grind =]
theorem cfEstimator_zero (α init : ℝ) (ind : ℕ → ℝ) :
    cfEstimator α init ind 0 = init :=
  rfl

/-- Unfolding lemma for `cfEstimator` at `t + 1`. -/
@[simp, grind =]
theorem cfEstimator_succ (α init : ℝ) (ind : ℕ → ℝ) (t : ℕ) :
    cfEstimator α init ind (t + 1) = (1 - α) * cfEstimator α init ind t + α * ind (t + 1) :=
  rfl

/-- Exact geometric-series expansion of `cfEstimator` at step `t`. -/
theorem cfEstimator_eq_sum (α init : ℝ) (ind : ℕ → ℝ) (t : ℕ) :
    cfEstimator α init ind t =
      (1 - α) ^ t * init + α * ∑ i ∈ Finset.range t, (1 - α) ^ i * ind (t - i) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [cfEstimator_succ, ih, Finset.sum_range_succ']
    simp only [Nat.sub_zero, pow_zero, one_mul, Nat.add_sub_add_right]
    have hsum :
        (1 - α) * (α * ∑ i ∈ Finset.range t, (1 - α) ^ i * ind (t - i)) =
          α * ∑ i ∈ Finset.range t, (1 - α) ^ (i + 1) * ind (t - i) := by
      rw [← mul_assoc, mul_comm (1 - α) α, mul_assoc, Finset.mul_sum]
      refine congrArg (α * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [pow_succ']
      ring
    calc (1 - α) * ((1 - α) ^ t * init + α * ∑ i ∈ Finset.range t, (1 - α) ^ i * ind (t - i)) +
          α * ind (t + 1)
      _ = (1 - α) ^ (t + 1) * init +
            (1 - α) * (α * ∑ i ∈ Finset.range t, (1 - α) ^ i * ind (t - i)) +
            α * ind (t + 1) := by
          rw [mul_add, ← mul_assoc, ← pow_succ']
      _ = (1 - α) ^ (t + 1) * init +
            (α * ∑ i ∈ Finset.range t, (1 - α) ^ (i + 1) * ind (t - i) + α * ind (t + 1)) := by
          rw [hsum, add_assoc]
      _ = (1 - α) ^ (t + 1) * init +
            α * (∑ i ∈ Finset.range t, (1 - α) ^ (i + 1) * ind (t - i) + ind (t + 1)) := by
          ring

/-- The running-average estimator remains nonnegative whenever `α ∈ [0, 1]`, `0 ≤ init`, and
`0 ≤ ind s` for all `s`. -/
theorem cfEstimator_nonneg {α init : ℝ} {ind : ℕ → ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hinit : 0 ≤ init) (hind : ∀ s, 0 ≤ ind s) (t : ℕ) :
    0 ≤ cfEstimator α init ind t := by
  induction t with
  | zero => exact hinit
  | succ t ih =>
    rw [cfEstimator_succ]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hα₁) ih) (mul_nonneg hα₀ (hind (t + 1)))

/-- The running-average estimator remains at most `1` whenever `α ∈ [0, 1]`, `init ≤ 1`, and
`ind s ≤ 1` for all `s`. -/
theorem cfEstimator_le_one {α init : ℝ} {ind : ℕ → ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hinit : init ≤ 1) (hind : ∀ s, ind s ≤ 1) (t : ℕ) :
    cfEstimator α init ind t ≤ 1 := by
  induction t with
  | zero => exact hinit
  | succ t ih =>
    rw [cfEstimator_succ]
    calc
      (1 - α) * cfEstimator α init ind t + α * ind (t + 1)
          ≤ (1 - α) * 1 + α * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hα₁))
          (mul_le_mul_of_nonneg_left (hind (t + 1)) hα₀)
      _ = 1 := by ring

/-- Combined `[0, 1]` invariance of `cfEstimator` when `α`, `init`, and all trials `ind s` lie in
`[0, 1]`. -/
theorem cfEstimator_mem_Icc {α init : ℝ} {ind : ℕ → ℝ} (hα : α ∈ Set.Icc 0 1)
    (hinit : init ∈ Set.Icc 0 1) (hind : ∀ s, ind s ∈ Set.Icc 0 1) (t : ℕ) :
    cfEstimator α init ind t ∈ Set.Icc 0 1 :=
  ⟨cfEstimator_nonneg hα.1 hα.2 hinit.1 (fun s ↦ (hind s).1) t,
    cfEstimator_le_one hα.1 hα.2 hinit.2 (fun s ↦ (hind s).2) t⟩

/-! ### Bernoulli Separation Relaxation -/

/-- The Bernoulli separation-relaxation failure probability
$$q(d) = \frac{1}{1 + \exp\big(-h \tan\big(\pi (d / r_l - \tfrac{1}{2})\big)\big)}$$
as a function of hardness `h`, level radius `r_l`, and distance `d`. -/
def bernoulliFailProb (h r_l d : ℝ) : ℝ :=
  1 / (1 + Real.exp (-h * Real.tan (Real.pi * (d / r_l - 1 / 2))))

/-- Unfolding lemma for `bernoulliFailProb`. -/
theorem bernoulliFailProb_def (h r_l d : ℝ) :
    bernoulliFailProb h r_l d =
      1 / (1 + Real.exp (-h * Real.tan (Real.pi * (d / r_l - 1 / 2)))) :=
  rfl

/-- The Bernoulli failure probability is strictly positive for all parameters. -/
theorem bernoulliFailProb_pos (h r_l d : ℝ) : 0 < bernoulliFailProb h r_l d := by
  unfold bernoulliFailProb
  positivity

/-- The Bernoulli failure probability is strictly less than `1` for all parameters. -/
theorem bernoulliFailProb_lt_one (h r_l d : ℝ) : bernoulliFailProb h r_l d < 1 := by
  unfold bernoulliFailProb
  have hexp : 0 < Real.exp (-h * Real.tan (Real.pi * (d / r_l - 1 / 2))) := Real.exp_pos _
  exact div_lt_one (by linarith) |>.mpr (by linarith)

/-- At half the level radius (`d = r_l / 2`, with `r_l ≠ 0`), the Bernoulli failure probability
equals `1 / 2`. -/
theorem bernoulliFailProb_half (h : ℝ) {r_l : ℝ} (hr : r_l ≠ 0) :
    bernoulliFailProb h r_l (r_l / 2) = 1 / 2 := by
  unfold bernoulliFailProb
  have hdiv : r_l / 2 / r_l = 1 / 2 := by field_simp [hr]
  rw [hdiv]
  norm_num

/-- For `0 < h` and `0 < r_l`, `bernoulliFailProb h r_l` is strictly increasing in the distance
`d` on the open interval `(0, r_l)`. -/
theorem bernoulliFailProb_strictMonoOn {h r_l : ℝ} (hh : 0 < h) (hr : 0 < r_l) :
    StrictMonoOn (bernoulliFailProb h r_l) (Set.Ioo 0 r_l) := by
  intro d₁ hd₁ d₂ hd₂ hdd
  have hpi : 0 < Real.pi := Real.pi_pos
  have hq₁ : 0 < d₁ / r_l := div_pos hd₁.1 hr
  have hq₂ : d₂ / r_l < 1 := (div_lt_one hr).mpr hd₂.2
  have hqq : d₁ / r_l < d₂ / r_l := div_lt_div_of_pos_right hdd hr
  have harg_gt : -(Real.pi / 2) < Real.pi * (d₁ / r_l - 1 / 2) := by
    have : -(1 / 2 : ℝ) < d₁ / r_l - 1 / 2 := by linarith
    nlinarith
  have harg_lt : Real.pi * (d₂ / r_l - 1 / 2) < Real.pi / 2 := by
    have : d₂ / r_l - 1 / 2 < 1 / 2 := by linarith
    nlinarith
  have harg_mono : Real.pi * (d₁ / r_l - 1 / 2) < Real.pi * (d₂ / r_l - 1 / 2) :=
    mul_lt_mul_of_pos_left (by linarith) hpi
  have htan : Real.tan (Real.pi * (d₁ / r_l - 1 / 2)) <
      Real.tan (Real.pi * (d₂ / r_l - 1 / 2)) :=
    Real.tan_lt_tan_of_lt_of_lt_pi_div_two harg_gt harg_lt harg_mono
  have hexp : Real.exp (-h * Real.tan (Real.pi * (d₂ / r_l - 1 / 2))) <
      Real.exp (-h * Real.tan (Real.pi * (d₁ / r_l - 1 / 2))) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  have hden : 0 < 1 + Real.exp (-h * Real.tan (Real.pi * (d₂ / r_l - 1 / 2))) := by
    linarith [Real.exp_pos (-h * Real.tan (Real.pi * (d₂ / r_l - 1 / 2)))]
  unfold bernoulliFailProb
  exact one_div_lt_one_div_of_lt hden (by linarith)

/-! ### Candidate Landmarks, Landmarks, and Level Covering Fraction -/

namespace DampedCoverTree

variable {D : ℕ}

/-- The candidate landmarks
$\widetilde{\Gamma}^{(l)} = \{p \in Q_l \mid \mathrm{cf}(p) \ge \mathcal{D}_{\mathrm{cf}}\}$
at level `l`. -/
def candidateLandmarks (T : DampedCoverTree D) (l : ℕ) :
    Finset (EuclideanSpace ℝ (Fin D)) :=
  (T.coverSet l).filter (fun p ↦ T.dampingThreshold ≤ T.nodeCoveringFraction l p)

/-- Unfolding lemma for `DampedCoverTree.candidateLandmarks`. -/
theorem candidateLandmarks_def (T : DampedCoverTree D) (l : ℕ) :
    T.candidateLandmarks l =
      (T.coverSet l).filter (fun p ↦ T.dampingThreshold ≤ T.nodeCoveringFraction l p) :=
  rfl

/-- Membership characterization for `DampedCoverTree.candidateLandmarks`. -/
@[simp, grind =]
theorem mem_candidateLandmarks_iff {T : DampedCoverTree D} {l : ℕ}
    {p : EuclideanSpace ℝ (Fin D)} :
    p ∈ T.candidateLandmarks l ↔
      p ∈ T.coverSet l ∧ T.dampingThreshold ≤ T.nodeCoveringFraction l p := by
  simp [candidateLandmarks]

/-- Every candidate landmark at level `l` belongs to the cover set `T.coverSet l`. -/
theorem candidateLandmarks_subset_coverSet (T : DampedCoverTree D) (l : ℕ) :
    T.candidateLandmarks l ⊆ T.coverSet l :=
  Finset.filter_subset _ _

/-- A finite set `L` is a level-`l` landmark set of size `m` when `L ⊆ T.candidateLandmarks l` and
`L.card = m`. -/
def IsLandmarkSet (T : DampedCoverTree D) (l m : ℕ)
    (L : Finset (EuclideanSpace ℝ (Fin D))) : Prop :=
  L ⊆ T.candidateLandmarks l ∧ L.card = m

/-- Unfolding lemma for `DampedCoverTree.IsLandmarkSet`. -/
theorem isLandmarkSet_def (T : DampedCoverTree D) (l m : ℕ)
    (L : Finset (EuclideanSpace ℝ (Fin D))) :
    T.IsLandmarkSet l m L ↔ L ⊆ T.candidateLandmarks l ∧ L.card = m :=
  Iff.rfl

/-- Componentwise characterization of `DampedCoverTree.IsLandmarkSet`. -/
theorem isLandmarkSet_iff (T : DampedCoverTree D) (l m : ℕ)
    (L : Finset (EuclideanSpace ℝ (Fin D))) :
    T.IsLandmarkSet l m L ↔ L ⊆ T.candidateLandmarks l ∧ L.card = m :=
  Iff.rfl

/-- Every landmark set at level `l` is a subset of `T.coverSet l`. -/
theorem IsLandmarkSet.subset_coverSet {T : DampedCoverTree D} {l m : ℕ}
    {L : Finset (EuclideanSpace ℝ (Fin D))} (hL : T.IsLandmarkSet l m L) :
    L ⊆ T.coverSet l :=
  hL.1.trans (T.candidateLandmarks_subset_coverSet l)

/-- Under the separation invariant, distinct landmarks at level `l` lie at distance strictly
greater than `levelRadius T.rootRadius l`. -/
theorem landmarks_separated {T : DampedCoverTree D} (hsep : T.HasSeparationInvariant)
    {l m : ℕ} {L : Finset (EuclideanSpace ℝ (Fin D))} (hL : T.IsLandmarkSet l m L)
    {p q : EuclideanSpace ℝ (Fin D)} (hp : p ∈ L) (hq : q ∈ L) (hpq : p ≠ q) :
    levelRadius T.rootRadius l < ‖p - q‖ :=
  hsep l p (hL.subset_coverSet hp) q (hL.subset_coverSet hq) hpq

/-- Under the damping invariant, any child `q` of a node `p ∈ T.coverSet l` that is not a
candidate landmark has no children of its own at level `l + 1`. -/
theorem children_eq_empty_of_notMem_candidateLandmarks {T : DampedCoverTree D}
    (hdamp : T.HasDampingInvariant) {l : ℕ} {p : EuclideanSpace ℝ (Fin D)}
    (hp : p ∈ T.coverSet l) (hp_not : p ∉ T.candidateLandmarks l)
    {q : EuclideanSpace ℝ (Fin D)} (hq : q ∈ T.children l p) :
    T.children (l + 1) q = ∅ := by
  have hlt : T.nodeCoveringFraction l p < T.dampingThreshold := by
    rw [mem_candidateLandmarks_iff, not_and, not_le] at hp_not
    exact hp_not hp
  exact hdamp l p hp q hq hlt

/-- The union of level-`l` balls $\mathcal{B}_{\mathrm{level}} = \bigcup_{p \in Q_l} B(p, r_l)$.
-/
def levelUnionBall (T : DampedCoverTree D) (l : ℕ) : Set (EuclideanSpace ℝ (Fin D)) :=
  ⋃ p ∈ T.coverSet l, Metric.ball p (levelRadius T.rootRadius l)

/-- Unfolding lemma for `DampedCoverTree.levelUnionBall`. -/
theorem levelUnionBall_def (T : DampedCoverTree D) (l : ℕ) :
    T.levelUnionBall l = ⋃ p ∈ T.coverSet l, Metric.ball p (levelRadius T.rootRadius l) :=
  rfl

/-- Membership characterization for `DampedCoverTree.levelUnionBall`. -/
@[simp]
theorem mem_levelUnionBall_iff {T : DampedCoverTree D} {l : ℕ} {x : EuclideanSpace ℝ (Fin D)} :
    x ∈ T.levelUnionBall l ↔
      ∃ p ∈ T.coverSet l, x ∈ Metric.ball p (levelRadius T.rootRadius l) := by
  simp [levelUnionBall]

/-- The running-average level covering-fraction estimator $(\mathrm{cf}_{\mathrm{level}}(l))_t$
along a stream of points `xs : ℕ → EuclideanSpace ℝ (Fin D)`. -/
def levelCfEstimator (T : DampedCoverTree D) (l : ℕ) (α init : ℝ)
    (xs : ℕ → EuclideanSpace ℝ (Fin D)) : ℕ → ℝ :=
  cfEstimator α init (fun s ↦ @ite ℝ (xs s ∈ T.levelUnionBall l) (Classical.propDecidable _) 1 0)

/-- Unfolding lemma for `DampedCoverTree.levelCfEstimator`. -/
theorem levelCfEstimator_def (T : DampedCoverTree D) (l : ℕ) (α init : ℝ)
    (xs : ℕ → EuclideanSpace ℝ (Fin D)) :
    T.levelCfEstimator l α init xs =
      cfEstimator α init
        (fun s ↦ @ite ℝ (xs s ∈ T.levelUnionBall l) (Classical.propDecidable _) 1 0) :=
  rfl

/-- At `t = 0`, `levelCfEstimator` equals `init`. -/
@[simp, grind =]
theorem levelCfEstimator_zero (T : DampedCoverTree D) (l : ℕ) (α init : ℝ)
    (xs : ℕ → EuclideanSpace ℝ (Fin D)) :
    T.levelCfEstimator l α init xs 0 = init :=
  rfl

/-- Recurrence step for `levelCfEstimator` at `t + 1`. -/
@[simp, grind =]
theorem levelCfEstimator_succ (T : DampedCoverTree D) (l : ℕ) (α init : ℝ)
    (xs : ℕ → EuclideanSpace ℝ (Fin D)) (t : ℕ) :
    T.levelCfEstimator l α init xs (t + 1) =
      (1 - α) * T.levelCfEstimator l α init xs t +
        α * @ite ℝ (xs (t + 1) ∈ T.levelUnionBall l) (Classical.propDecidable _) 1 0 :=
  rfl

/-- Nonnegativity of `levelCfEstimator` for `α ∈ [0, 1]` and `0 ≤ init`. -/
theorem levelCfEstimator_nonneg (T : DampedCoverTree D) (l : ℕ) {α init : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hinit : 0 ≤ init)
    (xs : ℕ → EuclideanSpace ℝ (Fin D)) (t : ℕ) :
    0 ≤ T.levelCfEstimator l α init xs t := by
  classical
  refine cfEstimator_nonneg hα₀ hα₁ hinit (fun s ↦ ?_) t
  split_ifs <;> norm_num

/-- Upper bound `≤ 1` on `levelCfEstimator` for `α ∈ [0, 1]` and `init ≤ 1`. -/
theorem levelCfEstimator_le_one (T : DampedCoverTree D) (l : ℕ) {α init : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hinit : init ≤ 1)
    (xs : ℕ → EuclideanSpace ℝ (Fin D)) (t : ℕ) :
    T.levelCfEstimator l α init xs t ≤ 1 := by
  classical
  refine cfEstimator_le_one hα₀ hα₁ hinit (fun s ↦ ?_) t
  split_ifs <;> norm_num

/-- Level `l` is sufficiently covered at step `t` with threshold `dLevel` when
`dLevel ≤ T.levelCfEstimator l α init xs t`. -/
def IsLevelSufficientlyCovered (T : DampedCoverTree D) (l : ℕ) (α init dLevel : ℝ)
    (xs : ℕ → EuclideanSpace ℝ (Fin D)) (t : ℕ) : Prop :=
  dLevel ≤ T.levelCfEstimator l α init xs t

/-- Unfolding lemma for `DampedCoverTree.IsLevelSufficientlyCovered`. -/
theorem isLevelSufficientlyCovered_def (T : DampedCoverTree D) (l : ℕ) (α init dLevel : ℝ)
    (xs : ℕ → EuclideanSpace ℝ (Fin D)) (t : ℕ) :
    T.IsLevelSufficientlyCovered l α init dLevel xs t ↔
      dLevel ≤ T.levelCfEstimator l α init xs t :=
  Iff.rfl

/-- Equivalence characterization of `DampedCoverTree.IsLevelSufficientlyCovered`. -/
theorem isLevelSufficientlyCovered_iff (T : DampedCoverTree D) (l : ℕ) (α init dLevel : ℝ)
    (xs : ℕ → EuclideanSpace ℝ (Fin D)) (t : ℕ) :
    T.IsLevelSufficientlyCovered l α init dLevel xs t ↔
      dLevel ≤ T.levelCfEstimator l α init xs t :=
  Iff.rfl

end DampedCoverTree

/-! ### Concrete Multi-Level Intended-Domain Non-Vacuity Witness -/

/-- Root node `(0, 0)` of the concrete 2D witness tree. -/
def witnessRoot : EuclideanSpace ℝ (Fin 2) := 0

/-- First level-`1` node `(-1, 0)` of the concrete 2D witness tree. -/
def witnessLeft : EuclideanSpace ℝ (Fin 2) := !₂[-1, 0]

/-- Second level-`1` node `(2, 0)` of the concrete 2D witness tree. -/
def witnessRight : EuclideanSpace ℝ (Fin 2) := !₂[2, 0]

/-- Level-`2` child `(-1, 1)` of `witnessLeft` in the concrete 2D witness tree. -/
def witnessGrandchild : EuclideanSpace ℝ (Fin 2) := !₂[-1, 1]

/-- Level-wise cover sets of `witnessTree`. -/
def witnessCoverSet : ℕ → Finset (EuclideanSpace ℝ (Fin 2))
  | 0 => {witnessRoot}
  | 1 => {witnessLeft, witnessRight}
  | 2 => {witnessGrandchild}
  | _ + 3 => ∅

/-- Level-wise parent map of `witnessTree`. -/
def witnessParent : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)
  | 0, _ => witnessRoot
  | 1, _ => witnessLeft
  | _, _ => 0

/-- Explicit 2-level (`maxLevel = 2`), 4-node Damped Cover Tree in `EuclideanSpace ℝ (Fin 2)` with
root `0` at level `0`, two nodes `(-1, 0)` and `(2, 0)` at level `1`, and one grandchild `(-1, 1)`
at level `2`. -/
def witnessTree : DampedCoverTree 2 where
  rootRadius := 4
  rootRadius_pos := by norm_num
  dampingThreshold := 1 / 8
  dampingThreshold_pos := by norm_num
  dampingThreshold_lt_one := by norm_num
  maxLevel := 2
  coverSet := witnessCoverSet
  coverSet_root_card := Finset.card_singleton witnessRoot
  coverSet_eq_empty_of_gt := fun l hl ↦ by
    obtain ⟨k, rfl⟩ : ∃ k, l = k + 3 := ⟨l - 3, by omega⟩
    rfl
  parent := witnessParent

/-- Unfolding lemma for `witnessRoot`. -/
theorem witnessRoot_def : witnessRoot = (0 : EuclideanSpace ℝ (Fin 2)) := rfl

/-- Unfolding lemma for `witnessLeft`. -/
theorem witnessLeft_def : witnessLeft = (!₂[-1, 0] : EuclideanSpace ℝ (Fin 2)) := rfl

/-- Unfolding lemma for `witnessRight`. -/
theorem witnessRight_def : witnessRight = (!₂[2, 0] : EuclideanSpace ℝ (Fin 2)) := rfl

/-- Unfolding lemma for `witnessGrandchild`. -/
theorem witnessGrandchild_def : witnessGrandchild = (!₂[-1, 1] : EuclideanSpace ℝ (Fin 2)) := rfl

/-- Level-`0` cover set of `witnessTree`. -/
theorem witnessCoverSet_zero : witnessCoverSet 0 = {witnessRoot} := rfl

/-- Level-`1` cover set of `witnessTree`. -/
theorem witnessCoverSet_one : witnessCoverSet 1 = {witnessLeft, witnessRight} := rfl

/-- Level-`2` cover set of `witnessTree`. -/
theorem witnessCoverSet_two : witnessCoverSet 2 = {witnessGrandchild} := rfl

/-- Higher-level (`≥ 3`) cover sets of `witnessTree` are empty. -/
theorem witnessCoverSet_add_three (k : ℕ) : witnessCoverSet (k + 3) = ∅ := rfl

/-- Level-`0` parent map of `witnessTree`. -/
theorem witnessParent_zero (q : EuclideanSpace ℝ (Fin 2)) :
    witnessParent 0 q = witnessRoot := rfl

/-- Level-`1` parent map of `witnessTree`. -/
theorem witnessParent_one (q : EuclideanSpace ℝ (Fin 2)) :
    witnessParent 1 q = witnessLeft := rfl

/-- Cover-set projection of `witnessTree`. -/
theorem witnessTree_coverSet : witnessTree.coverSet = witnessCoverSet := rfl

/-- Parent-map projection of `witnessTree`. -/
theorem witnessTree_parent : witnessTree.parent = witnessParent := rfl

private lemma witnessLeft_ne_witnessRight : witnessLeft ≠ witnessRight := by
  intro h
  have h0 : witnessLeft 0 = witnessRight 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  simp [witnessLeft, witnessRight] at h0
  norm_num at h0

private lemma norm_witnessRoot_sub_witnessLeft_lt :
    ‖witnessRoot - witnessLeft‖ < levelRadius 4 0 := by
  rw [levelRadius_zero, ← sq_lt_sq₀ (norm_nonneg _) (by norm_num)]
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp [witnessRoot, witnessLeft]

private lemma norm_witnessRoot_sub_witnessRight_lt :
    ‖witnessRoot - witnessRight‖ < levelRadius 4 0 := by
  rw [levelRadius_zero, ← sq_lt_sq₀ (norm_nonneg _) (by norm_num)]
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp [witnessRoot, witnessRight]
  norm_num

private lemma levelRadius_lt_norm_witnessLeft_sub_witnessRight :
    levelRadius 4 1 < ‖witnessLeft - witnessRight‖ := by
  have hr : levelRadius 4 1 = 2 := by
    rw [levelRadius_succ, levelRadius_zero]
    norm_num
  rw [hr, ← sq_lt_sq₀ (by norm_num) (norm_nonneg _)]
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp [witnessLeft, witnessRight]
  norm_num

private lemma norm_witnessLeft_sub_witnessGrandchild_lt :
    ‖witnessLeft - witnessGrandchild‖ < levelRadius 4 1 := by
  have hr : levelRadius 4 1 = 2 := by
    rw [levelRadius_succ, levelRadius_zero]
    norm_num
  rw [hr, ← sq_lt_sq₀ (norm_nonneg _) (by norm_num)]
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp [witnessLeft, witnessGrandchild]

private lemma norm_witnessLeft_sub_witnessRoot_lt_two :
    ‖witnessLeft - witnessRoot‖ < 2 := by
  rw [← sq_lt_sq₀ (norm_nonneg _) (by norm_num)]
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp [witnessLeft, witnessRoot]

/-- The root node of `witnessTree` has node covering fraction at least `1 / 4`. -/
theorem witnessTree_nodeCoveringFraction_root_ge_quarter :
    (1 / 4 : ℝ) ≤ witnessTree.nodeCoveringFraction 0 witnessRoot := by
  have hmem : witnessLeft ∈ witnessTree.children 0 witnessRoot := by
    simp [DampedCoverTree.children, witnessTree, witnessCoverSet, witnessParent]
  have hball_sub : Metric.ball witnessLeft (levelRadius 4 0 / 2) ⊆
      Metric.ball witnessRoot (levelRadius 4 0) := by
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
    rw [levelRadius_zero] at hy ⊢
    calc
      ‖y - witnessRoot‖ = ‖(y - witnessLeft) + (witnessLeft - witnessRoot)‖ := by
        rw [sub_add_sub_cancel]
      _ ≤ ‖y - witnessLeft‖ + ‖witnessLeft - witnessRoot‖ := norm_add_le _ _
      _ < 4 / 2 + 2 := add_lt_add hy norm_witnessLeft_sub_witnessRoot_lt_two
      _ = 4 := by norm_num
  calc
    (1 / 4 : ℝ) = (2 : ℝ)⁻¹ ^ 2 := by norm_num
    _ ≤ witnessTree.nodeCoveringFraction 0 witnessRoot :=
      coveringFraction_ge_two_pow_neg_of_ball_subset
        (levelRadius_pos witnessTree.rootRadius_pos 0) hmem hball_sub

/-- The concrete 4-node, 2-level tree `witnessTree` satisfies all three DCT invariants
(`IsWellFormed`). -/
theorem witnessTree_isWellFormed : witnessTree.IsWellFormed := by
  refine ⟨?_, ?_, ?_⟩
  · intro l q hq
    match l with
    | 0 =>
      simp only [witnessTree, witnessCoverSet, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact ⟨Finset.mem_singleton_self _, norm_witnessRoot_sub_witnessLeft_lt⟩
      · exact ⟨Finset.mem_singleton_self _, norm_witnessRoot_sub_witnessRight_lt⟩
    | 1 =>
      simp only [witnessTree, witnessCoverSet, Finset.mem_singleton] at hq
      subst hq
      refine ⟨?_, norm_witnessLeft_sub_witnessGrandchild_lt⟩
      simp [witnessTree, witnessCoverSet, witnessParent]
    | l + 2 =>
      simp [witnessTree, witnessCoverSet] at hq
  · intro l p hp q hq hpq
    match l with
    | 0 =>
      simp only [witnessTree, witnessCoverSet, Finset.mem_singleton] at hp hq
      exact False.elim (hpq (hp.trans hq.symm))
    | 1 =>
      simp only [witnessTree, witnessCoverSet, Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
      · exact False.elim (hpq rfl)
      · exact levelRadius_lt_norm_witnessLeft_sub_witnessRight
      · rw [norm_sub_rev]
        exact levelRadius_lt_norm_witnessLeft_sub_witnessRight
      · exact False.elim (hpq rfl)
    | 2 =>
      simp only [witnessTree, witnessCoverSet, Finset.mem_singleton] at hp hq
      exact False.elim (hpq (hp.trans hq.symm))
    | l + 3 =>
      simp [witnessTree, witnessCoverSet] at hp
  · intro l p hp q hq hlt
    match l with
    | 0 =>
      simp only [witnessTree, witnessCoverSet, Finset.mem_singleton] at hp
      subst hp
      have hge : witnessTree.dampingThreshold ≤ witnessTree.nodeCoveringFraction 0 witnessRoot := by
        have hth : witnessTree.dampingThreshold = 1 / 8 := rfl
        linarith [witnessTree_nodeCoveringFraction_root_ge_quarter]
      exact False.elim (not_lt_of_ge hge hlt)
    | 1 =>
      ext x
      simp [DampedCoverTree.children, witnessTree, witnessCoverSet]
    | l + 2 =>
      ext x
      simp [DampedCoverTree.children, witnessTree, witnessCoverSet]

/-- The root node `0` is a candidate landmark at level `0` of `witnessTree`, so
`witnessTree.candidateLandmarks 0` is nonempty. -/
theorem witnessTree_candidateLandmarks_zero_nonempty :
    (witnessTree.candidateLandmarks 0).Nonempty := by
  refine ⟨witnessRoot, DampedCoverTree.mem_candidateLandmarks_iff.mpr ⟨?_, ?_⟩⟩
  · simp [witnessTree, witnessCoverSet]
  · have hth : witnessTree.dampingThreshold = 1 / 8 := rfl
    linarith [witnessTree_nodeCoveringFraction_root_ge_quarter]

/-- Total node count and per-level cardinalities of `witnessTree`: 1 root at level `0`, 2 nodes at
level `1`, and 1 node at level `2` (4 nodes total). -/
theorem witnessTree_card_levels :
    (witnessTree.coverSet 0).card = 1 ∧
      (witnessTree.coverSet 1).card = 2 ∧
      (witnessTree.coverSet 2).card = 1 ∧
      (witnessTree.coverSet 0).card + (witnessTree.coverSet 1).card +
        (witnessTree.coverSet 2).card = 4 := by
  have hc0 : (witnessTree.coverSet 0).card = 1 := Finset.card_singleton witnessRoot
  have hc1 : (witnessTree.coverSet 1).card = 2 :=
    Finset.card_pair witnessLeft_ne_witnessRight
  have hc2 : (witnessTree.coverSet 2).card = 1 := Finset.card_singleton witnessGrandchild
  exact ⟨hc0, hc1, hc2, by omega⟩

end

end Papers.arxiv_2108_10411

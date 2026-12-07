module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Maria Gottschling, Jakob Gawlikowski,
   Michele Caprio, "Deterministic Bounds on Accuracy and Stability of Metric-Space Regression
   and Classification", arXiv:2610.22564 (v1), https://arxiv.org/abs/2610.22564v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.Basic
public import Papers.arxiv_2610_22564.Defs
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Fintype.Card
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Accuracy-Stability Trade-Off, Algorithm Admissibility, and Dataset Comparison

Formalizes the deterministic accuracy-stability trade-off for upper hemicontinuous compact-valued
predictors, its global Lipschitz consequence, the pointwise feasible-set diameter floor,
admissibility and enlargement properties of the threshold-based feasible-set construction, and the
graph-based comparison bound between empirical errors on the constructed and original datasets
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_22564.localLipConst_ge_of_uhc`,
  `Papers.arxiv_2610_22564.accuracy_stability_tradeoff`: geometric and dataset-level lower
  bounds on the local `\epsilon`-Lipschitz constant of an accurate upper hemicontinuous predictor.
- `Papers.arxiv_2610_22564.globalLipConst_ge_of_uhc`: induced lower bound on the supremum of
  local Lipschitz constants and on the global Lipschitz constant.
- `Papers.arxiv_2610_22564.pointwise_error_ge_half_diam`: worst-case pointwise Hausdorff error
  floor by half the feasible-set diameter.
- `Papers.arxiv_2610_22564.approxFeasibleSets_toMultiset_subset`,
  `Papers.arxiv_2610_22564.approxFeasibleSets_isAdmissibleEnlargement`: admissibility in `R`
  and admissible dataset enlargement guaranteed by threshold-compatible feasible-set construction.
- `Papers.arxiv_2610_22564.reassignedMultiset`,
  `Papers.arxiv_2610_22564.approxReassignmentEdges`,
  `Papers.arxiv_2610_22564.origPointwiseLoss`,
  `Papers.arxiv_2610_22564.refIndex`,
  `Papers.arxiv_2610_22564.reassignmentError`,
  `Papers.arxiv_2610_22564.refWeight`,
  `Papers.arxiv_2610_22564.avgReassignmentError`,
  `Papers.arxiv_2610_22564.maxPointwiseLoss`: reassignment-graph quantities comparing the
  constructed dataset against the original dataset.
- `Papers.arxiv_2610_22564.abs_hausdorffDist_sub_origPointwiseLoss_le`,
  `Papers.arxiv_2610_22564.abs_empiricalError_reassigned_sub_le`,
  `Papers.arxiv_2610_22564.abs_empiricalError_approxFeasibleSets_sub_le`: reverse Hausdorff
  triangle bound and deterministic comparison bound between constructed and original empirical
  errors.
- `Papers.arxiv_2610_22564.avgReassignmentError_le_max_thresholds`,
  `Papers.arxiv_2610_22564.abs_empiricalError_sub_le_max_thresholds_of_balanced`: threshold
  control of the geometric reassignment error under Lipschitz regularity and balanced reference
  weights.

## Source correspondence

- `arXiv:2610.22564v1`, `arxiv_draft.tex`:
  - Proposition `\label{prop:instabilityaccuracy}`:
    `localLipConst_ge_of_uhc`, `accuracy_stability_tradeoff`
  - Global Lipschitz consequence of Proposition `\label{prop:instabilityaccuracy}`:
    `globalLipConst_ge_of_uhc`
  - Pointwise feasible-set diameter floor (`\eta \ge \frac{1}{2} \mathrm{diam}(F_x)`):
    `pointwise_error_ge_half_diam`
  - Scope remark on Assumption `\label{as:levelstauxy}` and Algorithm `\label{alg:feasset}`
    enlargement property: `IsThresholdCompatible.subset_admissible`,
    `approxFeasibleSets_toMultiset_subset`, `datasetOfFn_le_approxFeasibleSets_toMultiset`,
    `approxFeasibleSets_isAdmissibleEnlargement`
  - Reassignment-graph construction and Proposition `\label{prop:originalenlarged}`:
    `reassignedMultiset`, `approxReassignmentEdges`, `reassignedMultiset_approxReassignmentEdges`,
    `origPointwiseLoss`, `refIndex`, `reassignmentError`,
    `abs_hausdorffDist_sub_origPointwiseLoss_le`, `refWeight`, `sum_refWeight`,
    `avgReassignmentError`, `maxPointwiseLoss`, `abs_empiricalError_reassigned_sub_le`,
    `abs_empiricalError_approxFeasibleSets_sub_le`
  - Remark on the role of the thresholds (`\tau_{\mathcal X}, \tau_{\mathcal Y}`):
    `reassignmentError_le_max_thresholds`, `avgReassignmentError_le_max_thresholds`,
    `abs_empiricalError_sub_le_max_thresholds_of_balanced`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_22564

open scoped ENNReal NNReal Topology
open Metric Filter Set

/-! ### Accuracy-stability trade-off and pointwise feasible-set diameter floor -/

section AccuracyStabilityTradeoff

private lemma div_lt_hausdorff_quotient {a H d τ_X : ℝ} (hτ : 0 < τ_X) (hd_pos : 0 < d)
    (hd_lt : d < τ_X) (haH : a < H) (hH_nn : 0 ≤ H) :
    a / τ_X < H / d := by
  rcases lt_or_ge a 0 with ha_neg | ha_nn
  · exact (div_neg_of_neg_of_pos ha_neg hτ).trans_le (div_nonneg hH_nn hd_pos.le)
  · rcases eq_or_lt_of_le ha_nn with rfl | ha_pos
    · simpa using div_pos haH hd_pos
    · exact (div_lt_div_of_pos_left ha_pos hd_pos hd_lt).trans
        ((div_lt_div_iff_of_pos_right hd_pos).mpr haH)

private lemma ereal_le_of_ennreal_ofReal_le {c : ℝ} {L : ℝ≥0∞} (h : ENNReal.ofReal c ≤ L) :
    (c : EReal) ≤ (L : EReal) :=
  (EReal.coe_le_coe_iff.mpr (le_max_left c 0)).trans
    (EReal.coe_ennreal_ofReal.symm ▸ EReal.coe_ennreal_le_coe_ennreal_iff.mpr h)

/-- Geometric accuracy-stability trade-off: if an upper hemicontinuous compact-valued map
`\phi : M₂ → Set Y` predicts `y` within Hausdorff error `\eta` at `x` and `y''` within `\eta` at a
distinct point `x'` with `d_X(x, x') < \tau_X`, then on an open ball around `x` in `M₂` the local
`\epsilon`-Lipschitz constant for every `\epsilon \ge \tau_X` is bounded below by
`(d_Y(y, y'') - 2\eta) / \tau_X`. -/
theorem localLipConst_ge_of_uhc {X Y : Type*} [MetricSpace X] [MetricSpace Y] {M₂ : Set X}
    {η τ_X : ℝ} {φ : M₂ → Set Y} {x x' : M₂} {y y'' : Y} (hτ : 0 < τ_X)
    (huhc : UpperHemicontinuous φ) (hφ : ∀ z, (φ z).Nonempty ∧ IsCompact (φ z))
    (hxη : Metric.hausdorffDist (φ x) {y} < η) (hx'η : Metric.hausdorffDist (φ x') {y''} < η)
    (hxx'_pos : 0 < dist x x') (hxx'_lt : dist x x' < τ_X) :
    ∃ r > 0, ∀ z ∈ Metric.ball x r, ∀ ε : ℝ, τ_X ≤ ε →
      (((dist y y'' - 2 * η) / τ_X : ℝ) : EReal) ≤ (localLipConst φ ε z : EReal) ∧
        ENNReal.ofReal ((dist y y'' - 2 * η) / τ_X) ≤ localLipConst φ ε z := by
  set δ : ℝ := (η - Metric.hausdorffDist (φ x) {y}) / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hδ_sum : Metric.hausdorffDist (φ x) {y} + δ < η := by dsimp [δ]; linarith
  have hnhds : upperInverse φ (Metric.thickening δ (φ x)) ∈ 𝓝 x :=
    (upperHemicontinuousAt_iff_upperInverse.mp (huhc x)) _
      (Metric.thickening_mem_nhdsSet (φ x) hδ_pos)
  rcases Metric.mem_nhds_iff.mp hnhds with ⟨r₁, hr₁_pos, hr₁_sub⟩
  set r₂ : ℝ := min (dist x x') (τ_X - dist x x')
  refine ⟨min r₁ r₂, lt_min hr₁_pos (lt_min hxx'_pos (sub_pos.mpr hxx'_lt)), fun z hz ε hε ↦ ?_⟩
  have hz_r₁ : dist z x < r₁ := (Metric.mem_ball.mp hz).trans_le (min_le_left r₁ r₂)
  have hz_r₂ : dist z x < r₂ := (Metric.mem_ball.mp hz).trans_le (min_le_right r₁ r₂)
  have hz_thick : φ z ⊆ Metric.thickening δ (φ x) :=
    mem_upperInverse_iff.mp (hr₁_sub (Metric.mem_ball.mpr hz_r₁))
  have hz_lt_η : Metric.hausdorffDist {y} (φ z) < η := by
    rw [hausdorffDist_singleton_left_eq_ciSup (hφ z).1 (hφ z).2.isBounded]
    have _ : Nonempty (φ z) := (hφ z).1.to_subtype
    refine (ciSup_le fun u ↦ ?_).trans_lt hδ_sum
    rcases Metric.mem_thickening_iff.mp (hz_thick u.2) with ⟨v, hv, huv⟩
    have hvy := dist_le_hausdorffDist_singleton_right (y := y) hv (hφ x).2.isBounded
    linarith [dist_comm y u.1, dist_triangle u.1 v y]
  have hfin₁ : Metric.hausdorffEDist {y} (φ z) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (Set.singleton_nonempty y) (hφ z).1
      Bornology.isBounded_singleton (hφ z).2.isBounded
  have hfin₂ : Metric.hausdorffEDist (φ z) (φ x') ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (hφ z).1 (hφ x').1
      (hφ z).2.isBounded (hφ x').2.isBounded
  have htri : dist y y'' - 2 * η < Metric.hausdorffDist (φ z) (φ x') := by
    have h₁ : dist y y'' ≤ Metric.hausdorffDist {y} (φ z) + Metric.hausdorffDist (φ z) {y''} := by
      rw [← Metric.hausdorffDist_singleton]
      exact Metric.hausdorffDist_triangle hfin₁
    linarith [Metric.hausdorffDist_triangle (u := {y''}) hfin₂]
  have hdx'_pos : 0 < dist x' z := by
    have hlt_xx' : dist z x < dist x x' := hz_r₂.trans_le (min_le_left _ _)
    linarith [dist_triangle x z x', dist_comm x z, dist_comm z x']
  have hdx'_lt_τ : dist x' z < τ_X := by
    have hlt_sub : dist z x < τ_X - dist x x' := hz_r₂.trans_le (min_le_right _ _)
    linarith [dist_triangle x' x z, dist_comm x' x, dist_comm x z]
  have hquot : (dist y y'' - 2 * η) / τ_X < Metric.hausdorffDist (φ z) (φ x') / dist z x' := by
    rw [dist_comm z x']
    exact div_lt_hausdorff_quotient hτ hdx'_pos hdx'_lt_τ htri Metric.hausdorffDist_nonneg
  have henn : ENNReal.ofReal ((dist y y'' - 2 * η) / τ_X) ≤ localLipConst φ ε z := by
    rw [localLipConst_def]
    exact (ENNReal.ofReal_le_ofReal hquot.le).trans (le_iSup
      (fun w : {w : M₂ // 0 < dist w z ∧ dist w z ≤ ε} ↦
        ENNReal.ofReal (Metric.hausdorffDist (φ z) (φ w.val) / dist z w.val))
      ⟨x', ⟨hdx'_pos, hdx'_lt_τ.le.trans hε⟩⟩)
  exact ⟨ereal_le_of_ennreal_ofReal_le henn, henn⟩

/-- Dataset-level accuracy-stability trade-off: if a dataset `D_M` contains `(y, x)` together with
pairs `p', p'' ∈ D_M` where `p''.1 = y''`, `0 < d_X(x, p'.2) < \tau_X`, and an upper
hemicontinuous compact-valued predictor `\phi` achieves Hausdorff error strictly below `\eta` at
`(x, y)` and `(p'.2, y'')`, then `\phi` has local `\epsilon`-Lipschitz constant at least
`(d_Y(y, y'') - 2\eta) / \tau_X` on an open ball around `x` for all `\epsilon \ge \tau_X`. -/
theorem accuracy_stability_tradeoff {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {M₁ : Set Y} {M₂ : Set X} {D_M : Multiset (M₁ × M₂)} {η τ_X : ℝ} {φ : M₂ → Set Y}
    {x : M₂} {y y'' : M₁} (hτ : 0 < τ_X) (huhc : UpperHemicontinuous φ)
    (hφ : ∀ z, (φ z).Nonempty ∧ IsCompact (φ z))
    (hD : ∃ p' p'' : M₁ × M₂, (y, x) ∈ D_M ∧ p' ∈ D_M ∧ p'' ∈ D_M ∧ p''.1 = y'' ∧
      Metric.hausdorffDist (φ x) {(y : Y)} < η ∧
      Metric.hausdorffDist (φ p'.2) {(y'' : Y)} < η ∧
      0 < dist x p'.2 ∧ dist x p'.2 < τ_X) :
    ∃ r > 0, ∀ z ∈ Metric.ball x r, ∀ ε : ℝ, τ_X ≤ ε →
      (((dist (y : Y) (y'' : Y) - 2 * η) / τ_X : ℝ) : EReal) ≤ (localLipConst φ ε z : EReal) ∧
        ENNReal.ofReal ((dist (y : Y) (y'' : Y) - 2 * η) / τ_X) ≤ localLipConst φ ε z := by
  rcases hD with ⟨_, _, _, _, _, _, hxη, hx'η, hpos, hlt⟩
  exact localLipConst_ge_of_uhc hτ huhc hφ hxη hx'η hpos hlt

/-- Global Lipschitz consequence of the accuracy-stability trade-off: for every `\epsilon \ge
\tau_X`, the supremum of local `\epsilon`-Lipschitz constants over `M₂` lies between
`(d_Y(y, y'') - 2\eta) / \tau_X` and `globalLipConst φ`. -/
theorem globalLipConst_ge_of_uhc {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {M₁ : Set Y} {M₂ : Set X} {D_M : Multiset (M₁ × M₂)} {η τ_X ε : ℝ} {φ : M₂ → Set Y}
    {x : M₂} {y y'' : M₁} (hτ : 0 < τ_X) (hε : τ_X ≤ ε) (huhc : UpperHemicontinuous φ)
    (hφ : ∀ z, (φ z).Nonempty ∧ IsCompact (φ z))
    (hD : ∃ p' p'' : M₁ × M₂, (y, x) ∈ D_M ∧ p' ∈ D_M ∧ p'' ∈ D_M ∧ p''.1 = y'' ∧
      Metric.hausdorffDist (φ x) {(y : Y)} < η ∧
      Metric.hausdorffDist (φ p'.2) {(y'' : Y)} < η ∧
      0 < dist x p'.2 ∧ dist x p'.2 < τ_X) :
    (((dist (y : Y) (y'' : Y) - 2 * η) / τ_X : ℝ) : EReal) ≤
      ((⨆ z : M₂, localLipConst φ ε z : ℝ≥0∞) : EReal) ∧
      ENNReal.ofReal ((dist (y : Y) (y'' : Y) - 2 * η) / τ_X) ≤
        (⨆ z : M₂, localLipConst φ ε z) ∧
      (⨆ z : M₂, localLipConst φ ε z) ≤ globalLipConst φ := by
  rcases accuracy_stability_tradeoff hτ huhc hφ hD with ⟨r, hr, hball⟩
  have hsup_ge : ENNReal.ofReal ((dist (y : Y) (y'' : Y) - 2 * η) / τ_X) ≤
      ⨆ z : M₂, localLipConst φ ε z :=
    (hball x (Metric.mem_ball_self hr) ε hε).2.trans
      (le_iSup (fun z : M₂ ↦ localLipConst φ ε z) x)
  exact ⟨ereal_le_of_ennreal_ofReal_le hsup_ge, hsup_ge,
    iSup_le (localLipConst_le_globalLipConst φ ε)⟩

/-- Pointwise worst-case feasible-set diameter floor: if `\phi(x)` is nonempty and bounded and
every feasible target `y ∈ F_x` is predicted with Hausdorff error at most `\eta \ge 0`, then
`\eta \ge \frac{1}{2} d_Y(y, y')` for all `y, y' ∈ F_x` and `\eta \ge \frac{1}{2}
\mathrm{diam}(F_x)`. -/
theorem pointwise_error_ge_half_diam {X Y : Type*} [MetricSpace Y] {M₁ : Set Y} {M₂ : Set X}
    {R : Multiset (M₁ × M₂)} {φ : M₂ → Set Y} {x : M₂} {η : ℝ}
    (hφ_ne : (φ x).Nonempty) (hφ_bdd : Bornology.IsBounded (φ x)) (hη_nn : 0 ≤ η)
    (herr : ∀ y ∈ feasibleSet R x, Metric.hausdorffDist {(y : Y)} (φ x) ≤ η) :
    (∀ y ∈ feasibleSet R x, ∀ y' ∈ feasibleSet R x,
      (1 / 2 : ℝ) * dist (y : Y) (y' : Y) ≤ η) ∧
      Bornology.IsBounded ((Subtype.val : M₁ → Y) '' {y | y ∈ feasibleSet R x}) ∧
      (1 / 2 : ℝ) * Metric.diam ((Subtype.val : M₁ → Y) '' {y | y ∈ feasibleSet R x}) ≤ η := by
  have hpair : ∀ y ∈ feasibleSet R x, ∀ y' ∈ feasibleSet R x, dist (y : Y) (y' : Y) ≤ 2 * η := by
    intro y hy y' hy'
    rcases hφ_ne with ⟨z, hz⟩
    linarith [dist_le_hausdorffDist_singleton_left (y := (y : Y)) hz hφ_bdd,
      dist_le_hausdorffDist_singleton_left (y := (y' : Y)) hz hφ_bdd,
      dist_triangle (y : Y) z (y' : Y), dist_comm z (y' : Y), herr y hy, herr y' hy']
  have hbdd : Bornology.IsBounded ((Subtype.val : M₁ → Y) '' {y | y ∈ feasibleSet R x}) := by
    rw [Metric.isBounded_iff]
    refine ⟨2 * η, ?_⟩
    rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩
    exact hpair y hy y' hy'
  have hdiam : Metric.diam ((Subtype.val : M₁ → Y) '' {y | y ∈ feasibleSet R x}) ≤ 2 * η := by
    refine Metric.diam_le_of_forall_dist_le (by linarith) ?_
    rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩
    exact hpair y hy y' hy'
  exact ⟨fun y hy y' hy' ↦ by linarith [hpair y hy y' hy'], hbdd, by linarith⟩

end AccuracyStabilityTradeoff

/-! ### Admissibility and dataset enlargement properties of the feasible-set construction -/

section AlgorithmAdmissibility

variable {X Y : Type*} [PseudoMetricSpace X] [MetricSpace Y] {M₁ : Set Y} {M₂ : Set X}

private lemma multiset_bind_mono {α β : Type*} (s : Multiset α) {f g : α → Multiset β}
    (h : ∀ a ∈ s, f a ≤ g a) : s.bind f ≤ s.bind g := by
  induction s using Multiset.induction_on with
  | empty => exact le_rfl
  | cons a s ih =>
    rw [Multiset.cons_bind, Multiset.cons_bind]
    exact add_le_add (h a (Multiset.mem_cons_self a s))
      (ih fun b hb ↦ h b (Multiset.mem_cons_of_mem hb))

/-- Any dataset `D_M` satisfying threshold compatibility with `R` is itself contained in `R`, as
every pair `p ∈ D_M` satisfies `d_Y(p.1, p.1) = 0 \le \tau_Y(p.1)`. -/
theorem IsThresholdCompatible.subset_admissible {D_M R : Multiset (M₁ × M₂)}
    {τ_X : M₂ → ℝ} {τ_Y : M₁ → ℝ} (hcompat : IsThresholdCompatible D_M R τ_X τ_Y) :
    D_M ⊆ R := by
  rcases isThresholdCompatible_iff.mp hcompat with ⟨_, hτ_Y, hmem⟩
  intro p hp
  simpa using hmem p p hp hp (Or.inl (by rw [dist_self]; exact (hτ_Y p.1).le))

/-- Under threshold compatibility with `R`, every input-target tuple generated by
`approxFeasibleSets` belongs to the admissible multiset `R`. -/
theorem approxFeasibleSets_toMultiset_subset {M K : ℕ} {d : Fin M → M₁ × M₂} {N_max : ℕ}
    {τ_X : M₂ → ℝ} {τ_Y : M₁ → ℝ} {ancIdx : Fin K ↪ Fin M} {candOrder : Fin K → List (Fin M)}
    {R : Multiset (M₁ × M₂)} (hcompat : IsThresholdCompatible (datasetOfFn d) R τ_X τ_Y) :
    (approxFeasibleSets d N_max τ_X τ_Y ancIdx candOrder).toMultiset ⊆ R := by
  rcases isThresholdCompatible_iff.mp hcompat with ⟨_, _, hmem⟩
  intro q hq
  rcases (approxFeasibleSets d N_max τ_X τ_Y ancIdx candOrder).mem_toMultiset_iff q |>.mp hq with
    ⟨k, n, rfl⟩
  rw [approxFeasibleSets_target, approxFeasibleSets_anchor]
  set j : Fin M :=
    (approxAcceptedIndices d N_max τ_X τ_Y ancIdx candOrder k).get
      (Fin.cast (approxFeasibleSets_cardFeasible d N_max τ_X τ_Y ancIdx candOrder k) n)
  exact hmem (d (ancIdx k)) (d j) (mem_datasetOfFn_iff.mpr ⟨ancIdx k, rfl⟩)
    (mem_datasetOfFn_iff.mpr ⟨j, rfl⟩) (mem_approxAcceptedIndices_criterion (List.get_mem _ _)).2

/-- When `K = M` anchors are sampled without replacement (`ancIdx : Fin M ↪ Fin M`) and each
anchor's own index is accepted into its feasible set, the constructed dataset multiset contains
`datasetOfFn d` with multiplicities (`datasetOfFn d ≤ C.toMultiset`). -/
theorem datasetOfFn_le_approxFeasibleSets_toMultiset {M : ℕ} {d : Fin M → M₁ × M₂} {N_max : ℕ}
    {τ_X : M₂ → ℝ} {τ_Y : M₁ → ℝ} {ancIdx : Fin M ↪ Fin M} {candOrder : Fin M → List (Fin M)}
    (hself : ∀ k : Fin M, ancIdx k ∈ approxAcceptedIndices d N_max τ_X τ_Y ancIdx candOrder k) :
    datasetOfFn d ≤ (approxFeasibleSets d N_max τ_X τ_Y ancIdx candOrder).toMultiset := by
  set C := approxFeasibleSets d N_max τ_X τ_Y ancIdx candOrder
  have huniv : Finset.univ.map ancIdx = (Finset.univ : Finset (Fin M)) :=
    Finset.eq_univ_of_card _ (by simp)
  have hmap : datasetOfFn d = Finset.univ.val.bind (fun k : Fin M ↦ {d (ancIdx k)}) := by
    calc
      datasetOfFn d = (Finset.univ : Finset (Fin M)).val.map d := datasetOfFn_def d
      _ = (Finset.univ.map ancIdx).val.map d := by rw [huniv]
      _ = Finset.univ.val.map (fun k ↦ d (ancIdx k)) := by
          rw [Finset.map_val, Multiset.map_map]; rfl
      _ = Finset.univ.val.bind (fun k ↦ {d (ancIdx k)}) := by simp
  rw [hmap, C.toMultiset_def]
  refine multiset_bind_mono Finset.univ.val fun k _ ↦ ?_
  rw [Multiset.singleton_le, mem_datasetOfFn_iff]
  rcases List.mem_iff_get.mp (hself k) with ⟨idx, hidx⟩
  refine ⟨Fin.cast (approxFeasibleSets_cardFeasible d N_max τ_X τ_Y ancIdx candOrder k).symm idx,
    ?_⟩
  rw [approxFeasibleSets_target, approxFeasibleSets_anchor]
  have hcast : Fin.cast (approxFeasibleSets_cardFeasible d N_max τ_X τ_Y ancIdx candOrder k)
      (Fin.cast (approxFeasibleSets_cardFeasible d N_max τ_X τ_Y ancIdx candOrder k).symm idx) =
      idx := by
    ext
    rfl
  rw [hcast, hidx, Prod.mk.eta]

/-- When `K = M` anchors are sampled without replacement, thresholds are compatible with `R`, each
anchor's own pair is accepted into its feasible set, and at least one constructed feasible set
contains two distinct targets, the output of `approxFeasibleSets` forms an admissible dataset
enlargement of `datasetOfFn d` in `R`. -/
theorem approxFeasibleSets_isAdmissibleEnlargement {M : ℕ} {d : Fin M → M₁ × M₂} {N_max : ℕ}
    {τ_X : M₂ → ℝ} {τ_Y : M₁ → ℝ} {ancIdx : Fin M ↪ Fin M} {candOrder : Fin M → List (Fin M)}
    {R : Multiset (M₁ × M₂)} (hcompat : IsThresholdCompatible (datasetOfFn d) R τ_X τ_Y)
    (hself : ∀ k : Fin M, ancIdx k ∈ approxAcceptedIndices d N_max τ_X τ_Y ancIdx candOrder k)
    (hnondeg : ∃ (k : Fin M)
      (n n' : Fin ((approxFeasibleSets d N_max τ_X τ_Y ancIdx candOrder).cardFeasible k)),
      (approxFeasibleSets d N_max τ_X τ_Y ancIdx candOrder).target k n ≠
        (approxFeasibleSets d N_max τ_X τ_Y ancIdx candOrder).target k n') :
    IsAdmissibleEnlargement (datasetOfFn d)
      (approxFeasibleSets d N_max τ_X τ_Y ancIdx candOrder).toMultiset R := by
  set C := approxFeasibleSets d N_max τ_X τ_Y ancIdx candOrder
  rcases hnondeg with ⟨k, n, n', hne⟩
  exact isAdmissibleEnlargement_iff.mpr
    ⟨datasetOfFn_le_approxFeasibleSets_toMultiset hself, hcompat.subset_admissible,
      approxFeasibleSets_toMultiset_subset hcompat, C.anchor k, C.target k n, C.target k n', hne,
      mem_feasibleSet_iff.mpr ((C.mem_toMultiset_iff _).mpr ⟨k, n, rfl⟩),
      mem_feasibleSet_iff.mpr ((C.mem_toMultiset_iff _).mpr ⟨k, n', rfl⟩)⟩

end AlgorithmAdmissibility

/-! ### Original versus constructed dataset empirical loss -/

section ReassignedMultisetAndPointwiseLoss

variable {X Y : Type*} {M₁ : Set Y} {M₂ : Set X} {M : ℕ}

/-- Dataset multiset generated by a collection of reassignment edges `E ⊆ Fin M × Fin M`, where an
edge `e = (k, j)` reassigns target `y_j = (d j).1` to anchor input `x_k = (d k).2`. -/
def reassignedMultiset (d : Fin M → M₁ × M₂) (E : Finset (Fin M × Fin M)) :
    Multiset (M₁ × M₂) :=
  E.val.map fun e ↦ ((d e.2).1, (d e.1).2)

theorem reassignedMultiset_def (d : Fin M → M₁ × M₂) (E : Finset (Fin M × Fin M)) :
    reassignedMultiset d E = E.val.map fun e ↦ ((d e.2).1, (d e.1).2) := by
  rfl

@[simp]
theorem card_reassignedMultiset (d : Fin M → M₁ × M₂) (E : Finset (Fin M × Fin M)) :
    (reassignedMultiset d E).card = E.card := by
  simp [reassignedMultiset]

section MetricTarget

variable [MetricSpace Y]

theorem empiricalError_reassignedMultiset (d : Fin M → M₁ × M₂) (E : Finset (Fin M × Fin M))
    (φ : M₂ → Set Y) (p : ℝ) :
    empiricalError (reassignedMultiset d E) φ p =
      ((1 / (E.card : ℝ)) *
        ∑ e ∈ E, Metric.hausdorffDist {((d e.2).1 : Y)} (φ (d e.1).2) ^ p) ^ (1 / p) := by
  rw [empiricalError_def, card_reassignedMultiset, reassignedMultiset_def, Multiset.map_map]
  rfl

/-- Original pointwise Hausdorff loss `\ell_m(\phi) = d_Y^H(\{y_m\}, \phi(x_m))` at sample `m`. -/
noncomputable def origPointwiseLoss (d : Fin M → M₁ × M₂) (φ : M₂ → Set Y) (m : Fin M) : ℝ :=
  Metric.hausdorffDist {((d m).1 : Y)} (φ (d m).2)

theorem origPointwiseLoss_def (d : Fin M → M₁ × M₂) (φ : M₂ → Set Y) :
    origPointwiseLoss d φ = fun m ↦ Metric.hausdorffDist {((d m).1 : Y)} (φ (d m).2) := by
  rfl

@[simp]
theorem origPointwiseLoss_apply (d : Fin M → M₁ × M₂) (φ : M₂ → Set Y) (m : Fin M) :
    origPointwiseLoss d φ m = Metric.hausdorffDist {((d m).1 : Y)} (φ (d m).2) := by
  rfl

theorem origPointwiseLoss_nonneg (d : Fin M → M₁ × M₂) (φ : M₂ → Set Y) (m : Fin M) :
    0 ≤ origPointwiseLoss d φ m :=
  Metric.hausdorffDist_nonneg

/-- Worst-case original pointwise loss `B_\phi = \max_{1 \le m \le M} \ell_m(\phi)` on a nonempty
indexed dataset. -/
noncomputable def maxPointwiseLoss [NeZero M] (d : Fin M → M₁ × M₂) (φ : M₂ → Set Y) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (origPointwiseLoss d φ)

theorem maxPointwiseLoss_def [NeZero M] (d : Fin M → M₁ × M₂) (φ : M₂ → Set Y) :
    maxPointwiseLoss d φ = Finset.univ.sup' Finset.univ_nonempty (origPointwiseLoss d φ) := by
  rfl

theorem origPointwiseLoss_le_maxPointwiseLoss [NeZero M] (d : Fin M → M₁ × M₂) (φ : M₂ → Set Y)
    (m : Fin M) :
    origPointwiseLoss d φ m ≤ maxPointwiseLoss d φ :=
  Finset.le_sup' (origPointwiseLoss d φ) (Finset.mem_univ m)

theorem maxPointwiseLoss_nonneg [NeZero M] (d : Fin M → M₁ × M₂) (φ : M₂ → Set Y) :
    0 ≤ maxPointwiseLoss d φ :=
  (origPointwiseLoss_nonneg d φ 0).trans (origPointwiseLoss_le_maxPointwiseLoss d φ 0)

end MetricTarget

end ReassignedMultisetAndPointwiseLoss

section OriginalVsConstructedComparison

variable {X Y : Type*} [PseudoMetricSpace X] [MetricSpace Y] {M₁ : Set Y} {M₂ : Set X} {M : ℕ}

/-- Collection of reassignment edges `(ancIdx k, j) ∈ Fin M × Fin M` generated by
`approxFeasibleSets` across anchors `k : Fin K` and accepted candidate indices `j`. -/
noncomputable def approxReassignmentEdges {K : ℕ} (d : Fin M → M₁ × M₂) (N_max : ℕ)
    (τ_X : M₂ → ℝ) (τ_Y : M₁ → ℝ) (ancIdx : Fin K ↪ Fin M)
    (candOrder : Fin K → List (Fin M)) : Finset (Fin M × Fin M) :=
  Finset.univ.biUnion fun k : Fin K ↦
    (approxAcceptedIndices d N_max τ_X τ_Y ancIdx candOrder k).toFinset.map
      ⟨fun j ↦ (ancIdx k, j), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩

theorem approxReassignmentEdges_def {K : ℕ} (d : Fin M → M₁ × M₂) (N_max : ℕ)
    (τ_X : M₂ → ℝ) (τ_Y : M₁ → ℝ) (ancIdx : Fin K ↪ Fin M)
    (candOrder : Fin K → List (Fin M)) :
    approxReassignmentEdges d N_max τ_X τ_Y ancIdx candOrder =
      Finset.univ.biUnion fun k : Fin K ↦
        (approxAcceptedIndices d N_max τ_X τ_Y ancIdx candOrder k).toFinset.map
          ⟨fun j ↦ (ancIdx k, j), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩ := by
  rfl

@[simp]
theorem mem_approxReassignmentEdges_iff {K : ℕ} {d : Fin M → M₁ × M₂} {N_max : ℕ}
    {τ_X : M₂ → ℝ} {τ_Y : M₁ → ℝ} {ancIdx : Fin K ↪ Fin M} {candOrder : Fin K → List (Fin M)}
    {e : Fin M × Fin M} :
    e ∈ approxReassignmentEdges d N_max τ_X τ_Y ancIdx candOrder ↔
      ∃ k : Fin K, ancIdx k = e.1 ∧
        e.2 ∈ approxAcceptedIndices d N_max τ_X τ_Y ancIdx candOrder k := by
  simp only [approxReassignmentEdges, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_map, List.mem_toFinset]
  constructor
  · rintro ⟨k, j, hj, rfl⟩
    exact ⟨k, rfl, hj⟩
  · rintro ⟨k, hk, hj⟩
    exact ⟨k, e.2, hj, Prod.ext hk rfl⟩

theorem approxReassignmentEdges_criterion {K : ℕ} {d : Fin M → M₁ × M₂} {N_max : ℕ}
    {τ_X : M₂ → ℝ} {τ_Y : M₁ → ℝ} {ancIdx : Fin K ↪ Fin M} {candOrder : Fin K → List (Fin M)}
    {e : Fin M × Fin M} (he : e ∈ approxReassignmentEdges d N_max τ_X τ_Y ancIdx candOrder) :
    dist (d e.2).2 (d e.1).2 ≤ τ_X (d e.1).2 ∨
      dist ((d e.2).1 : Y) ((d e.1).1 : Y) ≤ τ_Y (d e.1).1 := by
  rcases mem_approxReassignmentEdges_iff.mp he with ⟨k, hk, hj⟩
  have hcrit := (mem_approxAcceptedIndices_criterion hj).2
  rw [hk] at hcrit
  exact hcrit.symm

theorem approxReassignmentEdges_nonempty {K : ℕ} [NeZero K] {d : Fin M → M₁ × M₂} {N_max : ℕ}
    {τ_X : M₂ → ℝ} {τ_Y : M₁ → ℝ} {ancIdx : Fin K ↪ Fin M} {candOrder : Fin K → List (Fin M)}
    (hcard : ∀ k : Fin K,
      1 ≤ (approxFeasibleSets d N_max τ_X τ_Y ancIdx candOrder).cardFeasible k) :
    (approxReassignmentEdges d N_max τ_X τ_Y ancIdx candOrder).Nonempty := by
  have hk_len : 0 < (approxAcceptedIndices d N_max τ_X τ_Y ancIdx candOrder (0 : Fin K)).length :=
    Nat.succ_le_iff.mp (by simpa [approxFeasibleSets_cardFeasible] using hcard 0)
  set j := (approxAcceptedIndices d N_max τ_X τ_Y ancIdx candOrder 0).get ⟨0, hk_len⟩
  exact ⟨(ancIdx 0, j), mem_approxReassignmentEdges_iff.mpr ⟨0, rfl, List.get_mem _ _⟩⟩

private lemma univ_val_map_get_eq_toFinset_val {α : Type*} [DecidableEq α] {l : List α}
    (hl : l.Nodup) :
    (Finset.univ : Finset (Fin l.length)).val.map l.get = l.toFinset.val :=
  (Multiset.Nodup.ext (Finset.univ.nodup.map (List.nodup_iff_injective_get.mp hl))
    l.toFinset.nodup).mpr fun a ↦ by
    simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and, List.mem_toFinset,
      List.mem_iff_get]

private lemma univ_val_map_fin_cast {β : Type*} {n₁ n₂ : ℕ} (h : n₁ = n₂) (g : Fin n₂ → β) :
    (Finset.univ : Finset (Fin n₁)).val.map (fun x ↦ g (Fin.cast h x)) =
      (Finset.univ : Finset (Fin n₂)).val.map g := by
  cases h
  rfl

/-- When candidate sampling orders have no duplicates (`Nodup`), the multiset generated by the
reassignment edge set `approxReassignmentEdges` coincides with the constructed dataset multiset of
`approxFeasibleSets`. -/
theorem reassignedMultiset_approxReassignmentEdges {K : ℕ} (d : Fin M → M₁ × M₂) (N_max : ℕ)
    (τ_X : M₂ → ℝ) (τ_Y : M₁ → ℝ) (ancIdx : Fin K ↪ Fin M) (candOrder : Fin K → List (Fin M))
    (hcand : ∀ k : Fin K, (candOrder k).Nodup) :
    reassignedMultiset d (approxReassignmentEdges d N_max τ_X τ_Y ancIdx candOrder) =
      (approxFeasibleSets d N_max τ_X τ_Y ancIdx candOrder).toMultiset := by
  set t : Fin K → Finset (Fin M × Fin M) := fun k ↦
    (approxAcceptedIndices d N_max τ_X τ_Y ancIdx candOrder k).toFinset.map
      ⟨fun j ↦ (ancIdx k, j), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩
  have hdisj : ((Finset.univ : Finset (Fin K)) : Set (Fin K)).PairwiseDisjoint t := by
    intro k₁ _ k₂ _ hk_ne
    refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ hk_ne (ancIdx.injective ?_)
    rcases Finset.mem_map.mp he₁ with ⟨j₁, _, rfl⟩
    rcases Finset.mem_map.mp he₂ with ⟨j₂, _, h_eq⟩
    exact (Prod.ext_iff.mp h_eq).1.symm
  have hbi : approxReassignmentEdges d N_max τ_X τ_Y ancIdx candOrder =
      Finset.univ.disjiUnion t hdisj := by
    rw [approxReassignmentEdges_def, Finset.disjiUnion_eq_biUnion]
  rw [reassignedMultiset_def, hbi, Finset.disjiUnion_val, Multiset.map_bind,
    (approxFeasibleSets d N_max τ_X τ_Y ancIdx candOrder).toMultiset_def]
  congr 1
  funext k
  have ht_val : (t k).val =
      (approxAcceptedIndices d N_max τ_X τ_Y ancIdx candOrder k).toFinset.val.map
        (fun j ↦ (ancIdx k, j)) := rfl
  have hrhs : datasetOfFn (fun n ↦
      ((approxFeasibleSets d N_max τ_X τ_Y ancIdx candOrder).target k n,
        (approxFeasibleSets d N_max τ_X τ_Y ancIdx candOrder).anchor k)) =
      (Finset.univ : Finset
        (Fin (approxAcceptedIndices d N_max τ_X τ_Y ancIdx candOrder k).length)).val.map
        (fun n ↦ ((d ((approxAcceptedIndices d N_max τ_X τ_Y ancIdx candOrder k).get n)).1,
          (d (ancIdx k)).2)) := by
    rw [datasetOfFn_def]
    simp only [approxFeasibleSets_target, approxFeasibleSets_anchor]
    exact univ_val_map_fin_cast
      (approxFeasibleSets_cardFeasible d N_max τ_X τ_Y ancIdx candOrder k)
      (fun n ↦ ((d ((approxAcceptedIndices d N_max τ_X τ_Y ancIdx candOrder k).get n)).1,
        (d (ancIdx k)).2))
  rw [ht_val, hrhs, ← univ_val_map_get_eq_toFinset_val (approxAcceptedIndices_nodup (hcand k)),
    Multiset.map_map, Multiset.map_map]
  rfl

/-- Reference index `r(e) ∈ Fin M` associated with a reassignment edge `e = (k, j)`, choosing `j`
under the input-distance criterion, `k` under the target-distance criterion, and whichever gives
the smaller error bound when both criteria apply. -/
noncomputable def refIndex (d : Fin M → M₁ × M₂) (τ_X : M₂ → ℝ) (τ_Y : M₁ → ℝ)
    (φ : M₂ → Set Y) (e : Fin M × Fin M) : Fin M :=
  @ite _ (dist (d e.2).2 (d e.1).2 ≤ τ_X (d e.1).2 ∧
      dist ((d e.2).1 : Y) ((d e.1).1 : Y) ≤ τ_Y (d e.1).1) (Classical.propDecidable _)
    (@ite _ (Metric.hausdorffDist (φ (d e.1).2) (φ (d e.2).2) ≤
        dist ((d e.2).1 : Y) ((d e.1).1 : Y)) (Classical.propDecidable _) e.2 e.1)
    (@ite _ (dist (d e.2).2 (d e.1).2 ≤ τ_X (d e.1).2) (Classical.propDecidable _) e.2 e.1)

theorem refIndex_def (d : Fin M → M₁ × M₂) (τ_X : M₂ → ℝ) (τ_Y : M₁ → ℝ)
    (φ : M₂ → Set Y) (e : Fin M × Fin M) :
    refIndex d τ_X τ_Y φ e =
      @ite _ (dist (d e.2).2 (d e.1).2 ≤ τ_X (d e.1).2 ∧
          dist ((d e.2).1 : Y) ((d e.1).1 : Y) ≤ τ_Y (d e.1).1) (Classical.propDecidable _)
        (@ite _ (Metric.hausdorffDist (φ (d e.1).2) (φ (d e.2).2) ≤
            dist ((d e.2).1 : Y) ((d e.1).1 : Y)) (Classical.propDecidable _) e.2 e.1)
        (@ite _ (dist (d e.2).2 (d e.1).2 ≤ τ_X (d e.1).2) (Classical.propDecidable _)
          e.2 e.1) := by
  rfl

/-- Edgewise reassignment error `\gamma_e` pairing `d_Y^H(\phi(x_k), \phi(x_j))` with `r(e) = j`
and `d_Y(y_j, y_k)` with `r(e) = k`, taking the minimum when both criteria hold. -/
noncomputable def reassignmentError (d : Fin M → M₁ × M₂) (τ_X : M₂ → ℝ) (τ_Y : M₁ → ℝ)
    (φ : M₂ → Set Y) (e : Fin M × Fin M) : ℝ :=
  @ite _ (dist (d e.2).2 (d e.1).2 ≤ τ_X (d e.1).2 ∧
      dist ((d e.2).1 : Y) ((d e.1).1 : Y) ≤ τ_Y (d e.1).1) (Classical.propDecidable _)
    (@ite _ (Metric.hausdorffDist (φ (d e.1).2) (φ (d e.2).2) ≤
        dist ((d e.2).1 : Y) ((d e.1).1 : Y)) (Classical.propDecidable _)
      (Metric.hausdorffDist (φ (d e.1).2) (φ (d e.2).2))
      (dist ((d e.2).1 : Y) ((d e.1).1 : Y)))
    (@ite _ (dist (d e.2).2 (d e.1).2 ≤ τ_X (d e.1).2) (Classical.propDecidable _)
      (Metric.hausdorffDist (φ (d e.1).2) (φ (d e.2).2))
      (dist ((d e.2).1 : Y) ((d e.1).1 : Y)))

theorem reassignmentError_def (d : Fin M → M₁ × M₂) (τ_X : M₂ → ℝ) (τ_Y : M₁ → ℝ)
    (φ : M₂ → Set Y) (e : Fin M × Fin M) :
    reassignmentError d τ_X τ_Y φ e =
      @ite _ (dist (d e.2).2 (d e.1).2 ≤ τ_X (d e.1).2 ∧
          dist ((d e.2).1 : Y) ((d e.1).1 : Y) ≤ τ_Y (d e.1).1) (Classical.propDecidable _)
        (@ite _ (Metric.hausdorffDist (φ (d e.1).2) (φ (d e.2).2) ≤
            dist ((d e.2).1 : Y) ((d e.1).1 : Y)) (Classical.propDecidable _)
          (Metric.hausdorffDist (φ (d e.1).2) (φ (d e.2).2))
          (dist ((d e.2).1 : Y) ((d e.1).1 : Y)))
        (@ite _ (dist (d e.2).2 (d e.1).2 ≤ τ_X (d e.1).2) (Classical.propDecidable _)
          (Metric.hausdorffDist (φ (d e.1).2) (φ (d e.2).2))
          (dist ((d e.2).1 : Y) ((d e.1).1 : Y))) := by
  rfl

theorem reassignmentError_nonneg (d : Fin M → M₁ × M₂) (τ_X : M₂ → ℝ) (τ_Y : M₁ → ℝ)
    (φ : M₂ → Set Y) (e : Fin M × Fin M) :
    0 ≤ reassignmentError d τ_X τ_Y φ e := by
  classical
  rw [reassignmentError_def]
  split_ifs
  · exact Metric.hausdorffDist_nonneg
  · exact dist_nonneg
  · exact Metric.hausdorffDist_nonneg
  · exact dist_nonneg

/-- Reverse Hausdorff triangle inequality for a reassignment edge `e = (k, j)`: when `\phi(x_k)`
and `\phi(x_j)` are nonempty and bounded, the difference between the reassigned pointwise loss
`d_Y^H(\{y_j\}, \phi(x_k))` and `\ell_{r(e)}(\phi)` is at most `\gamma_e`. -/
theorem abs_hausdorffDist_sub_origPointwiseLoss_le (d : Fin M → M₁ × M₂)
    (τ_X : M₂ → ℝ) (τ_Y : M₁ → ℝ) (φ : M₂ → Set Y) (e : Fin M × Fin M)
    (hne₁ : (φ (d e.1).2).Nonempty) (hbdd₁ : Bornology.IsBounded (φ (d e.1).2))
    (hne₂ : (φ (d e.2).2).Nonempty) (hbdd₂ : Bornology.IsBounded (φ (d e.2).2)) :
    |Metric.hausdorffDist {((d e.2).1 : Y)} (φ (d e.1).2) -
        origPointwiseLoss d φ (refIndex d τ_X τ_Y φ e)| ≤
      reassignmentError d τ_X τ_Y φ e := by
  have hin : |Metric.hausdorffDist {((d e.2).1 : Y)} (φ (d e.1).2) - origPointwiseLoss d φ e.2| ≤
      Metric.hausdorffDist (φ (d e.1).2) (φ (d e.2).2) := by
    rw [origPointwiseLoss_apply, abs_sub_le_iff]
    have hfin₁₂ := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hne₁ hne₂ hbdd₁ hbdd₂
    have hfin₂₁ := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hne₂ hne₁ hbdd₂ hbdd₁
    refine ⟨?_, ?_⟩
    · have h := Metric.hausdorffDist_triangle' (s := {((d e.2).1 : Y)}) hfin₂₁
      rw [Metric.hausdorffDist_comm (s := φ (d e.2).2)] at h
      linarith
    · linarith [Metric.hausdorffDist_triangle' (s := {((d e.2).1 : Y)}) hfin₁₂]
  have htar : |Metric.hausdorffDist {((d e.2).1 : Y)} (φ (d e.1).2) - origPointwiseLoss d φ e.1| ≤
      dist ((d e.2).1 : Y) ((d e.1).1 : Y) := by
    rw [origPointwiseLoss_apply, abs_sub_le_iff]
    have hfin₂₁ := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
      (Set.singleton_nonempty ((d e.2).1 : Y)) (Set.singleton_nonempty ((d e.1).1 : Y))
      Bornology.isBounded_singleton Bornology.isBounded_singleton
    have hfin₁₂ := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
      (Set.singleton_nonempty ((d e.1).1 : Y)) (Set.singleton_nonempty ((d e.2).1 : Y))
      Bornology.isBounded_singleton Bornology.isBounded_singleton
    refine ⟨?_, ?_⟩
    · have h := Metric.hausdorffDist_triangle (u := φ (d e.1).2) hfin₂₁
      rw [Metric.hausdorffDist_singleton] at h
      linarith
    · have h := Metric.hausdorffDist_triangle (u := φ (d e.1).2) hfin₁₂
      rw [Metric.hausdorffDist_singleton, dist_comm ((d e.1).1 : Y) ((d e.2).1 : Y)] at h
      linarith
  classical
  rw [refIndex_def, reassignmentError_def]
  split_ifs
  · exact hin
  · exact htar
  · exact hin
  · exact htar

/-- Induced reference weight `w_m = \frac{1}{|E|} \#\{e ∈ E : r(e) = m\}` measuring the fraction
of constructed reassignment edges attributed to original sample `m`. -/
noncomputable def refWeight (d : Fin M → M₁ × M₂) (τ_X : M₂ → ℝ) (τ_Y : M₁ → ℝ)
    (φ : M₂ → Set Y) (E : Finset (Fin M × Fin M)) (m : Fin M) : ℝ :=
  (1 / (E.card : ℝ)) * ((E.filter fun e ↦ refIndex d τ_X τ_Y φ e = m).card : ℝ)

theorem refWeight_def (d : Fin M → M₁ × M₂) (τ_X : M₂ → ℝ) (τ_Y : M₁ → ℝ)
    (φ : M₂ → Set Y) (E : Finset (Fin M × Fin M)) (m : Fin M) :
    refWeight d τ_X τ_Y φ E m =
      (1 / (E.card : ℝ)) * ((E.filter fun e ↦ refIndex d τ_X τ_Y φ e = m).card : ℝ) := by
  rfl

theorem refWeight_nonneg (d : Fin M → M₁ × M₂) (τ_X : M₂ → ℝ) (τ_Y : M₁ → ℝ)
    (φ : M₂ → Set Y) (E : Finset (Fin M × Fin M)) (m : Fin M) :
    0 ≤ refWeight d τ_X τ_Y φ E m := by
  rw [refWeight_def]; positivity

/-- For any nonempty reassignment edge set `E`, the induced reference weights `w_m` sum to `1`. -/
theorem sum_refWeight (d : Fin M → M₁ × M₂) (τ_X : M₂ → ℝ) (τ_Y : M₁ → ℝ)
    (φ : M₂ → Set Y) {E : Finset (Fin M × Fin M)} (hE : E.Nonempty) :
    ∑ m : Fin M, refWeight d τ_X τ_Y φ E m = 1 := by
  simp only [refWeight_def, ← Finset.mul_sum]
  have hcard_nat : ∑ m ∈ (Finset.univ : Finset (Fin M)),
      (E.filter fun e ↦ refIndex d τ_X τ_Y φ e = m).card = E.card :=
    (Finset.card_eq_sum_card_fiberwise fun _ _ ↦ Finset.mem_univ _).symm
  have hcard_real : (∑ m : Fin M,
      ((E.filter fun e ↦ refIndex d τ_X τ_Y φ e = m).card : ℝ)) = (E.card : ℝ) := by
    exact_mod_cast hcard_nat
  rw [hcard_real, one_div_mul_cancel (Nat.cast_ne_zero.mpr hE.card_pos.ne')]

private lemma one_div_card_sum_refIndex_eq (d : Fin M → M₁ × M₂) (τ_X : M₂ → ℝ) (τ_Y : M₁ → ℝ)
    (φ : M₂ → Set Y) (E : Finset (Fin M × Fin M)) (g : Fin M → ℝ) :
    (1 / (E.card : ℝ)) * ∑ e ∈ E, g (refIndex d τ_X τ_Y φ e) =
      ∑ m : Fin M, refWeight d τ_X τ_Y φ E m * g m := by
  have hfib : ∑ e ∈ E, g (refIndex d τ_X τ_Y φ e) =
      ∑ m ∈ (Finset.univ : Finset (Fin M)),
        ∑ e ∈ E.filter (fun e ↦ refIndex d τ_X τ_Y φ e = m), g (refIndex d τ_X τ_Y φ e) :=
    (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _)
      (fun e ↦ g (refIndex d τ_X τ_Y φ e))).symm
  rw [hfib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hconst : ∑ e ∈ E.filter (fun e ↦ refIndex d τ_X τ_Y φ e = m),
      g (refIndex d τ_X τ_Y φ e) =
      ((E.filter (fun e ↦ refIndex d τ_X τ_Y φ e = m)).card : ℝ) * g m := by
    calc
      ∑ e ∈ E.filter (fun e ↦ refIndex d τ_X τ_Y φ e = m), g (refIndex d τ_X τ_Y φ e)
        = ∑ _e ∈ E.filter (fun e ↦ refIndex d τ_X τ_Y φ e = m), g m :=
            Finset.sum_congr rfl fun e he ↦ by rw [(Finset.mem_filter.mp he).2]
      _ = ((E.filter (fun e ↦ refIndex d τ_X τ_Y φ e = m)).card : ℝ) * g m := by
            simp [nsmul_eq_mul]
  rw [hconst, refWeight_def, mul_assoc]

/-- Average geometric reassignment error `\Gamma_p(\phi) = (\frac{1}{|E|} \sum_{e ∈ E}
\gamma_e^p)^{1/p}`. -/
noncomputable def avgReassignmentError (d : Fin M → M₁ × M₂) (τ_X : M₂ → ℝ) (τ_Y : M₁ → ℝ)
    (φ : M₂ → Set Y) (E : Finset (Fin M × Fin M)) (p : ℝ) : ℝ :=
  ((1 / (E.card : ℝ)) * ∑ e ∈ E, reassignmentError d τ_X τ_Y φ e ^ p) ^ (1 / p)

theorem avgReassignmentError_def (d : Fin M → M₁ × M₂) (τ_X : M₂ → ℝ) (τ_Y : M₁ → ℝ)
    (φ : M₂ → Set Y) (E : Finset (Fin M × Fin M)) (p : ℝ) :
    avgReassignmentError d τ_X τ_Y φ E p =
      ((1 / (E.card : ℝ)) * ∑ e ∈ E, reassignmentError d τ_X τ_Y φ e ^ p) ^ (1 / p) := by
  rfl

theorem avgReassignmentError_nonneg (d : Fin M → M₁ × M₂) (τ_X : M₂ → ℝ) (τ_Y : M₁ → ℝ)
    (φ : M₂ → Set Y) (E : Finset (Fin M × Fin M)) (p : ℝ) :
    0 ≤ avgReassignmentError d τ_X τ_Y φ E p := by
  rw [avgReassignmentError_def]
  exact Real.rpow_nonneg (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun e _ ↦ Real.rpow_nonneg (reassignmentError_nonneg d τ_X τ_Y φ e) p)) _

private lemma rpow_sum_le_add_rpow_sum_abs {α : Type*} (E : Finset α) {f g : α → ℝ} {p : ℝ}
    (hf : ∀ e ∈ E, 0 ≤ f e) (hg : ∀ e ∈ E, 0 ≤ g e) (hp : 1 ≤ p) :
    (∑ e ∈ E, f e ^ p) ^ (1 / p) ≤
      (∑ e ∈ E, g e ^ p) ^ (1 / p) + (∑ e ∈ E, |f e - g e| ^ p) ^ (1 / p) := by
  have hp0 : 0 ≤ p := by linarith
  have hinv : 0 ≤ 1 / p := by positivity
  have hle_sum : ∑ e ∈ E, f e ^ p ≤ ∑ e ∈ E, abs (g e + |f e - g e|) ^ p := by
    refine Finset.sum_le_sum fun e he ↦ ?_
    rw [abs_of_nonneg (add_nonneg (hg e he) (abs_nonneg _))]
    exact Real.rpow_le_rpow (hf e he) (by linarith [le_abs_self (f e - g e)]) hp0
  calc
    (∑ e ∈ E, f e ^ p) ^ (1 / p)
      ≤ (∑ e ∈ E, abs (g e + |f e - g e|) ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun e he ↦ Real.rpow_nonneg (hf e he) p)
            hle_sum hinv
    _ ≤ (∑ e ∈ E, |g e| ^ p) ^ (1 / p) + (∑ e ∈ E, abs |f e - g e| ^ p) ^ (1 / p) :=
          Real.Lp_add_le E g (fun e ↦ |f e - g e|) hp
    _ = (∑ e ∈ E, g e ^ p) ^ (1 / p) + (∑ e ∈ E, |f e - g e| ^ p) ^ (1 / p) := by
          congr 2
          · exact Finset.sum_congr rfl fun e he ↦ by rw [abs_of_nonneg (hg e he)]
          · exact Finset.sum_congr rfl fun _ _ ↦ by rw [abs_abs]

private lemma abs_rpow_sum_sub_le {α : Type*} (E : Finset α) {f g : α → ℝ} {p : ℝ}
    (hf : ∀ e ∈ E, 0 ≤ f e) (hg : ∀ e ∈ E, 0 ≤ g e) (hp : 1 ≤ p) :
    |(∑ e ∈ E, f e ^ p) ^ (1 / p) - (∑ e ∈ E, g e ^ p) ^ (1 / p)| ≤
      (∑ e ∈ E, |f e - g e| ^ p) ^ (1 / p) := by
  rw [abs_sub_le_iff]
  refine ⟨by linarith [rpow_sum_le_add_rpow_sum_abs E hf hg hp], ?_⟩
  have hsym := rpow_sum_le_add_rpow_sum_abs E hg hf hp
  have hcomm : ∑ e ∈ E, |g e - f e| ^ p = ∑ e ∈ E, |f e - g e| ^ p :=
    Finset.sum_congr rfl fun _ _ ↦ by rw [abs_sub_comm]
  rw [hcomm] at hsym
  linarith

private lemma abs_rpow_inv_sub_le {s t p : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hp : 1 ≤ p) :
    |s ^ (1 / p) - t ^ (1 / p)| ≤ |s - t| ^ (1 / p) := by
  have hp_pos : 0 < p := by linarith
  have hinv_nn : 0 ≤ 1 / p := by positivity
  have hinv_le : 1 / p ≤ 1 := div_le_one_of_le₀ hp hp_pos.le
  rcases le_total t s with hts | hst
  · have hsub_nn : 0 ≤ s - t := sub_nonneg.mpr hts
    have hmono : t ^ (1 / p) ≤ s ^ (1 / p) := Real.rpow_le_rpow ht hts hinv_nn
    have hsub_add : s ^ (1 / p) ≤ t ^ (1 / p) + (s - t) ^ (1 / p) := by
      simpa [add_sub_cancel] using Real.rpow_add_le_add_rpow ht hsub_nn hinv_nn hinv_le
    rw [abs_of_nonneg (sub_nonneg.mpr hmono), abs_of_nonneg hsub_nn]
    linarith
  · have hsub_nn : 0 ≤ t - s := sub_nonneg.mpr hst
    have hmono : s ^ (1 / p) ≤ t ^ (1 / p) := Real.rpow_le_rpow hs hst hinv_nn
    have hsub_add : t ^ (1 / p) ≤ s ^ (1 / p) + (t - s) ^ (1 / p) := by
      simpa [add_sub_cancel] using Real.rpow_add_le_add_rpow hs hsub_nn hinv_nn hinv_le
    rw [abs_sub_comm (s ^ (1 / p)) (t ^ (1 / p)), abs_sub_comm s t,
      abs_of_nonneg (sub_nonneg.mpr hmono), abs_of_nonneg hsub_nn]
    linarith

/-- Deterministic comparison bound between the empirical regression loss on a reassigned dataset
and the original empirical loss: for `p \ge 1` and any predictor `\phi` with nonempty bounded
values, `|\mathcal{L}(D_{M'}, \phi, p) - \mathcal{L}(D_M, \phi, p)| \le \Gamma_p(\phi) + B_\phi
(\sum_{m=1}^M |w_m - 1/M|)^{1/p}`. -/
theorem abs_empiricalError_reassigned_sub_le [NeZero M] (d : Fin M → M₁ × M₂)
    (τ_X : M₂ → ℝ) (τ_Y : M₁ → ℝ) (φ : M₂ → Set Y) (E : Finset (Fin M × Fin M)) {p : ℝ}
    (hp : 1 ≤ p) (hφ : ∀ x, (φ x).Nonempty ∧ Bornology.IsBounded (φ x)) :
    |empiricalError (reassignedMultiset d E) φ p - empiricalError (datasetOfFn d) φ p| ≤
      avgReassignmentError d τ_X τ_Y φ E p +
        maxPointwiseLoss d φ * (∑ m : Fin M, |refWeight d τ_X τ_Y φ E m - 1 / (M : ℝ)|) ^
          (1 / p) := by
  have hp_pos : 0 < p := by linarith
  have hp_nn : 0 ≤ p := hp_pos.le
  have hinv_nn : 0 ≤ 1 / p := by positivity
  set a : Fin M × Fin M → ℝ := fun e ↦ Metric.hausdorffDist {((d e.2).1 : Y)} (φ (d e.1).2)
  set b : Fin M × Fin M → ℝ := fun e ↦ origPointwiseLoss d φ (refIndex d τ_X τ_Y φ e)
  set cE : ℝ := 1 / (E.card : ℝ)
  have hcE_nn : 0 ≤ cE := by positivity
  have ha_nn : ∀ e ∈ E, 0 ≤ a e := fun _ _ ↦ Metric.hausdorffDist_nonneg
  have hb_nn : ∀ e ∈ E, 0 ≤ b e := fun _ _ ↦ origPointwiseLoss_nonneg d φ _
  have hstep₁ : |(cE * ∑ e ∈ E, a e ^ p) ^ (1 / p) - (cE * ∑ e ∈ E, b e ^ p) ^ (1 / p)| ≤
      avgReassignmentError d τ_X τ_Y φ E p := by
    have hsum_a : 0 ≤ ∑ e ∈ E, a e ^ p :=
      Finset.sum_nonneg fun e he ↦ Real.rpow_nonneg (ha_nn e he) p
    have hsum_b : 0 ≤ ∑ e ∈ E, b e ^ p :=
      Finset.sum_nonneg fun e he ↦ Real.rpow_nonneg (hb_nn e he) p
    have hsum_ab : 0 ≤ ∑ e ∈ E, |a e - b e| ^ p :=
      Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p
    rw [Real.mul_rpow hcE_nn hsum_a, Real.mul_rpow hcE_nn hsum_b, ← mul_sub, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg hcE_nn (1 / p))]
    refine (mul_le_mul_of_nonneg_left (abs_rpow_sum_sub_le E ha_nn hb_nn hp)
      (Real.rpow_nonneg hcE_nn (1 / p))).trans ?_
    rw [← Real.mul_rpow hcE_nn hsum_ab, avgReassignmentError_def]
    refine Real.rpow_le_rpow (mul_nonneg hcE_nn hsum_ab) (mul_le_mul_of_nonneg_left ?_ hcE_nn)
      hinv_nn
    refine Finset.sum_le_sum fun e _ ↦ Real.rpow_le_rpow (abs_nonneg _) ?_ hp_nn
    exact abs_hausdorffDist_sub_origPointwiseLoss_le d τ_X τ_Y φ e (hφ (d e.1).2).1
      (hφ (d e.1).2).2 (hφ (d e.2).2).1 (hφ (d e.2).2).2
  set s : ℝ := ∑ m : Fin M, refWeight d τ_X τ_Y φ E m * origPointwiseLoss d φ m ^ p
  set t : ℝ := (1 / (M : ℝ)) * ∑ m : Fin M, origPointwiseLoss d φ m ^ p
  have hs_eq : cE * ∑ e ∈ E, b e ^ p = s :=
    one_div_card_sum_refIndex_eq d τ_X τ_Y φ E (fun m ↦ origPointwiseLoss d φ m ^ p)
  have hs_nn : 0 ≤ s := Finset.sum_nonneg fun m _ ↦ mul_nonneg (refWeight_nonneg d τ_X τ_Y φ E m)
    (Real.rpow_nonneg (origPointwiseLoss_nonneg d φ m) p)
  have ht_nn : 0 ≤ t := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun m _ ↦ Real.rpow_nonneg (origPointwiseLoss_nonneg d φ m) p)
  have hst_bound : |s - t| ≤
      maxPointwiseLoss d φ ^ p * ∑ m : Fin M, |refWeight d τ_X τ_Y φ E m - 1 / (M : ℝ)| := by
    have ht_sum : t = ∑ m : Fin M, (1 / (M : ℝ)) * origPointwiseLoss d φ m ^ p := by
      simp [t, Finset.mul_sum]
    have hdiff : s - t =
        ∑ m : Fin M, (refWeight d τ_X τ_Y φ E m - 1 / (M : ℝ)) * origPointwiseLoss d φ m ^ p := by
      rw [ht_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hdiff, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
    have hℓ_nn : 0 ≤ origPointwiseLoss d φ m ^ p :=
      Real.rpow_nonneg (origPointwiseLoss_nonneg d φ m) p
    have hℓ_le : origPointwiseLoss d φ m ^ p ≤ maxPointwiseLoss d φ ^ p :=
      Real.rpow_le_rpow (origPointwiseLoss_nonneg d φ m)
        (origPointwiseLoss_le_maxPointwiseLoss d φ m) hp_nn
    rw [abs_mul, abs_of_nonneg hℓ_nn, mul_comm (maxPointwiseLoss d φ ^ p)]
    exact mul_le_mul_of_nonneg_left hℓ_le (abs_nonneg _)
  have hstep₂ : |s ^ (1 / p) - t ^ (1 / p)| ≤
      maxPointwiseLoss d φ * (∑ m : Fin M, |refWeight d τ_X τ_Y φ E m - 1 / (M : ℝ)|) ^
        (1 / p) := by
    have hw_nn : 0 ≤ ∑ m : Fin M, |refWeight d τ_X τ_Y φ E m - 1 / (M : ℝ)| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hB_nn : 0 ≤ maxPointwiseLoss d φ := maxPointwiseLoss_nonneg d φ
    calc
      |s ^ (1 / p) - t ^ (1 / p)| ≤ |s - t| ^ (1 / p) := abs_rpow_inv_sub_le hs_nn ht_nn hp
      _ ≤ (maxPointwiseLoss d φ ^ p *
            ∑ m : Fin M, |refWeight d τ_X τ_Y φ E m - 1 / (M : ℝ)|) ^ (1 / p) :=
          Real.rpow_le_rpow (abs_nonneg _) hst_bound hinv_nn
      _ = (maxPointwiseLoss d φ ^ p) ^ (1 / p) *
            (∑ m : Fin M, |refWeight d τ_X τ_Y φ E m - 1 / (M : ℝ)|) ^ (1 / p) :=
          Real.mul_rpow (Real.rpow_nonneg hB_nn p) hw_nn
      _ = maxPointwiseLoss d φ *
            (∑ m : Fin M, |refWeight d τ_X τ_Y φ E m - 1 / (M : ℝ)|) ^ (1 / p) := by
          rw [← Real.rpow_mul hB_nn, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  rw [empiricalError_reassignedMultiset, empiricalError_datasetOfFn]
  have horig_eq : ((1 / (M : ℝ)) *
      ∑ m : Fin M, Metric.hausdorffDist {((d m).1 : Y)} (φ (d m).2) ^ p) ^ (1 / p) =
      t ^ (1 / p) := rfl
  rw [horig_eq]
  rw [hs_eq] at hstep₁
  exact (abs_sub_le _ (s ^ (1 / p)) _).trans (add_le_add hstep₁ hstep₂)

/-- Specialization of the dataset empirical-loss comparison bound directly to the constructed
dataset returned by `approxFeasibleSets` when candidate orders are duplicate-free. -/
theorem abs_empiricalError_approxFeasibleSets_sub_le {K : ℕ} [NeZero M] (d : Fin M → M₁ × M₂)
    (N_max : ℕ) (τ_X : M₂ → ℝ) (τ_Y : M₁ → ℝ) (ancIdx : Fin K ↪ Fin M)
    (candOrder : Fin K → List (Fin M)) (hcand : ∀ k : Fin K, (candOrder k).Nodup)
    (φ : M₂ → Set Y) {p : ℝ} (hp : 1 ≤ p)
    (hφ : ∀ x, (φ x).Nonempty ∧ Bornology.IsBounded (φ x)) :
    |empiricalError (approxFeasibleSets d N_max τ_X τ_Y ancIdx candOrder).toMultiset φ p -
        empiricalError (datasetOfFn d) φ p| ≤
      avgReassignmentError d τ_X τ_Y φ
        (approxReassignmentEdges d N_max τ_X τ_Y ancIdx candOrder) p +
        maxPointwiseLoss d φ *
          (∑ m : Fin M,
            |refWeight d τ_X τ_Y φ (approxReassignmentEdges d N_max τ_X τ_Y ancIdx candOrder) m -
              1 / (M : ℝ)|) ^ (1 / p) := by
  rw [← reassignedMultiset_approxReassignmentEdges d N_max τ_X τ_Y ancIdx candOrder hcand]
  exact abs_empiricalError_reassigned_sub_le d τ_X τ_Y φ _ hp hφ

/-- Pointwise threshold bound on `\gamma_e`: if `e` satisfies the input or target threshold
criterion, `\phi` is `L`-Lipschitz, `\tau_X \le \bar\tau_X`, and `\tau_Y \le \bar\tau_Y`, then
`\gamma_e \le \max(L \bar\tau_X, \bar\tau_Y)`. -/
theorem reassignmentError_le_max_thresholds {d : Fin M → M₁ × M₂} {τ_X : M₂ → ℝ} {τ_Y : M₁ → ℝ}
    {φ : M₂ → Set Y} {L τ_X_bar τ_Y_bar : ℝ} {e : Fin M × Fin M}
    (hLip : IsSetLipschitz L φ)
    (hτ_X : ∀ x, τ_X x ≤ τ_X_bar) (hτ_Y : ∀ y, τ_Y y ≤ τ_Y_bar)
    (hcrit : dist (d e.2).2 (d e.1).2 ≤ τ_X (d e.1).2 ∨
      dist ((d e.2).1 : Y) ((d e.1).1 : Y) ≤ τ_Y (d e.1).1) :
    reassignmentError d τ_X τ_Y φ e ≤ max (L * τ_X_bar) τ_Y_bar := by
  rcases isSetLipschitz_iff.mp hLip with ⟨hL_nn, hL_lip⟩
  have hin_bound : dist (d e.2).2 (d e.1).2 ≤ τ_X (d e.1).2 →
      Metric.hausdorffDist (φ (d e.1).2) (φ (d e.2).2) ≤ max (L * τ_X_bar) τ_Y_bar := fun hin ↦
    (hL_lip (d e.1).2 (d e.2).2).trans ((mul_le_mul_of_nonneg_left
      (by rw [dist_comm]; exact hin.trans (hτ_X (d e.1).2)) hL_nn).trans (le_max_left _ _))
  have htar_bound : dist ((d e.2).1 : Y) ((d e.1).1 : Y) ≤ τ_Y (d e.1).1 →
      dist ((d e.2).1 : Y) ((d e.1).1 : Y) ≤ max (L * τ_X_bar) τ_Y_bar := fun htar ↦
    (htar.trans (hτ_Y (d e.1).1)).trans (le_max_right _ _)
  classical
  rw [reassignmentError_def]
  split_ifs with hboth hcmp hin
  · exact hin_bound hboth.1
  · exact htar_bound hboth.2
  · exact hin_bound hin
  · exact hcrit.elim (fun h_in ↦ absurd h_in hin) htar_bound

/-- Threshold control of the average reassignment error: on any nonempty edge set `E` whose edges
satisfy the threshold criterion, an `L`-Lipschitz predictor satisfies
`\Gamma_p(\phi) \le \max(L \bar\tau_X, \bar\tau_Y)` for `p > 0`. -/
theorem avgReassignmentError_le_max_thresholds {d : Fin M → M₁ × M₂} {τ_X : M₂ → ℝ}
    {τ_Y : M₁ → ℝ} {φ : M₂ → Set Y} {E : Finset (Fin M × Fin M)} {L τ_X_bar τ_Y_bar p : ℝ}
    (hE : E.Nonempty) (hp : 0 < p) (hLip : IsSetLipschitz L φ)
    (hτ_X : ∀ x, τ_X x ≤ τ_X_bar) (hτ_Y : ∀ y, τ_Y y ≤ τ_Y_bar)
    (hcrit : ∀ e ∈ E, dist (d e.2).2 (d e.1).2 ≤ τ_X (d e.1).2 ∨
      dist ((d e.2).1 : Y) ((d e.1).1 : Y) ≤ τ_Y (d e.1).1) :
    avgReassignmentError d τ_X τ_Y φ E p ≤ max (L * τ_X_bar) τ_Y_bar := by
  set C : ℝ := max (L * τ_X_bar) τ_Y_bar
  rcases hE with ⟨e₀, he₀⟩
  have hC_nn : 0 ≤ C := (reassignmentError_nonneg d τ_X τ_Y φ e₀).trans
    (reassignmentError_le_max_thresholds hLip hτ_X hτ_Y (hcrit e₀ he₀))
  have hcard_ne : (E.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨e₀, he₀⟩).ne'
  have hsum_nn : 0 ≤ (1 / (E.card : ℝ)) * ∑ e ∈ E, reassignmentError d τ_X τ_Y φ e ^ p :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun e _ ↦
      Real.rpow_nonneg (reassignmentError_nonneg d τ_X τ_Y φ e) p)
  have hsum_le : (1 / (E.card : ℝ)) * ∑ e ∈ E, reassignmentError d τ_X τ_Y φ e ^ p ≤ C ^ p := by
    calc
      (1 / (E.card : ℝ)) * ∑ e ∈ E, reassignmentError d τ_X τ_Y φ e ^ p
        ≤ (1 / (E.card : ℝ)) * ∑ _e ∈ E, C ^ p :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e he ↦
              Real.rpow_le_rpow (reassignmentError_nonneg d τ_X τ_Y φ e)
                (reassignmentError_le_max_thresholds hLip hτ_X hτ_Y (hcrit e he)) hp.le)
              (by positivity)
      _ = (1 / (E.card : ℝ)) * ((E.card : ℝ) * C ^ p) := by simp [nsmul_eq_mul]
      _ = C ^ p := by rw [← mul_assoc, one_div_mul_cancel hcard_ne, one_mul]
  rw [avgReassignmentError_def]
  calc
    ((1 / (E.card : ℝ)) * ∑ e ∈ E, reassignmentError d τ_X τ_Y φ e ^ p) ^ (1 / p)
      ≤ (C ^ p) ^ (1 / p) := Real.rpow_le_rpow hsum_nn hsum_le (by positivity)
    _ = C := by rw [← Real.rpow_mul hC_nn, mul_one_div_cancel hp.ne', Real.rpow_one]

/-- When reference weights are balanced (`w_m = 1 / M` for every `m`) and `\phi` is `L`-Lipschitz
with nonempty bounded values, the empirical loss gap between the reassigned and original datasets
is bounded directly by `\max(L \bar\tau_X, \bar\tau_Y)`. -/
theorem abs_empiricalError_sub_le_max_thresholds_of_balanced [NeZero M] {d : Fin M → M₁ × M₂}
    {τ_X : M₂ → ℝ} {τ_Y : M₁ → ℝ} {φ : M₂ → Set Y} {E : Finset (Fin M × Fin M)}
    {L τ_X_bar τ_Y_bar p : ℝ} (hE : E.Nonempty) (hp : 1 ≤ p)
    (hφ : ∀ x, (φ x).Nonempty ∧ Bornology.IsBounded (φ x)) (hLip : IsSetLipschitz L φ)
    (hτ_X : ∀ x, τ_X x ≤ τ_X_bar) (hτ_Y : ∀ y, τ_Y y ≤ τ_Y_bar)
    (hcrit : ∀ e ∈ E, dist (d e.2).2 (d e.1).2 ≤ τ_X (d e.1).2 ∨
      dist ((d e.2).1 : Y) ((d e.1).1 : Y) ≤ τ_Y (d e.1).1)
    (hbal : ∀ m : Fin M, refWeight d τ_X τ_Y φ E m = 1 / (M : ℝ)) :
    |empiricalError (reassignedMultiset d E) φ p - empiricalError (datasetOfFn d) φ p| ≤
      max (L * τ_X_bar) τ_Y_bar := by
  have hp_pos : 0 < p := by linarith
  have hmain := abs_empiricalError_reassigned_sub_le d τ_X τ_Y φ E hp hφ
  have hzero : (∑ m : Fin M, |refWeight d τ_X τ_Y φ E m - 1 / (M : ℝ)|) ^ (1 / p) = 0 := by
    have hsum : (∑ m : Fin M, |refWeight d τ_X τ_Y φ E m - 1 / (M : ℝ)|) = 0 :=
      Finset.sum_eq_zero fun m _ ↦ by rw [hbal m, sub_self, abs_zero]
    rw [hsum, Real.zero_rpow (one_div_ne_zero hp_pos.ne')]
  rw [hzero, mul_zero, add_zero] at hmain
  exact hmain.trans (avgReassignmentError_le_max_thresholds hE hp_pos hLip hτ_X hτ_Y hcrit)

end OriginalVsConstructedComparison

end Papers.arxiv_2610_22564

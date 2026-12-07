module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathaniel Gorski, Xin Liang, Hanqi Guo, Bei
   Wang, "FeatureZ: A General Framework for Feature-Preserving Compression via Pointwise Bounds
   and Star Classification", arXiv:2610.12371 (v1), https://arxiv.org/abs/2610.12371. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.RelClasses
public import Mathlib.Topology.Connected.PathConnected
public import Papers.arxiv_2610_12371.ContourTree
public import Papers.arxiv_2610_12371.ContourTreeBounds
public import Papers.arxiv_2610_12371.MergeTree
public import Papers.arxiv_2610_12371.PersistenceDiagram
public import Papers.arxiv_2610_12371.SimplifiedMergeTree
public import Papers.arxiv_2610_12371.SimulationOfSimplicity

import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-!
# Elder-Rule Persistence Preservation and False-Positive Persistence Bounds

Formalizes the persistence preservation, path persistence, and false-positive persistence upper
bound results (Lemmas 11–13 of Gorski, Liang, Guo, and Wang, `arXiv:2610.12371v1`,
Section 3.2 and Appendix A.4.2), together with their tie-breaking `*By` counterparts for
arbitrary strict total orders `lt'` extending `<` on `f'` (without assuming output injectivity).

## Main declarations

- `Papers.arxiv_2610_12371.globalMaxBy_eq_of_isEpsBounded`,
  `Papers.arxiv_2610_12371.globalMinBy_eq_of_isEpsBounded`,
  `Papers.arxiv_2610_12371.globalMax_eq_of_isEpsBounded`,
  `Papers.arxiv_2610_12371.globalMin_eq_of_isEpsBounded`: preservation of global extrema under
  `IsEpsBounded`.
- `Papers.arxiv_2610_12371.simplifiedMin_preserved_of_isEpsBoundedBy`,
  `Papers.arxiv_2610_12371.simplifiedMax_preserved_of_isEpsBoundedBy`,
  `Papers.arxiv_2610_12371.saddles_preserved_persistence_by`,
  `Papers.arxiv_2610_12371.splitSaddles_preserved_persistence_by` and non-`By` counterparts
  (Lemma 11): preservation of surviving extrema, Elder-rule death vertices, and join/split
  saddles under `IsEpsBounded`.
- `Papers.arxiv_2610_12371.minPersistenceBy_le_of_edgePath`,
  `Papers.arxiv_2610_12371.minPersistenceBy_path_lower_bound`,
  `Papers.arxiv_2610_12371.minPersistence_le_of_edgePath`,
  `Papers.arxiv_2610_12371.minPersistence_path_lower_bound` (Lemma 12): upper bounds on
  minimum persistence via path maxima.
- `Papers.arxiv_2610_12371.false_positive_persistence_le_by`,
  `Papers.arxiv_2610_12371.minPersistenceBy_le_of_not_simplifiedMin`,
  `Papers.arxiv_2610_12371.false_positive_persistence_le`,
  `Papers.arxiv_2610_12371.minPersistence_le_of_not_simplifiedMin` (Lemma 13): upper bound
  `η + 2ξ` on false-positive local minima under `IsEpsBounded`.
-/

@[expose] public section

open AbstractSimplicialComplex Set

namespace Papers.arxiv_2610_12371

section SupportingPersistenceLemmas

variable {V : Type*} (K : AbstractSimplicialComplex V) [DecidableEq V] [Fintype V]

omit [DecidableEq V] in
private lemma pb_neg_range_eq [Nonempty V] (f : V → ℝ) :
    (-f) (globalMax fun z ↦ -f z) - (-f) (globalMin fun z ↦ -f z) =
      f (globalMax f) - f (globalMin f) := by
  change -f (globalMax fun z ↦ -f z) - -f (globalMin fun z ↦ -f z) =
    f (globalMax f) - f (globalMin f)
  linarith [isGlobalMax_globalMax (fun z ↦ -f z) (globalMin f),
    isGlobalMin_globalMin (fun z ↦ -f z) (globalMax f),
    isGlobalMax_globalMax f (globalMin fun z ↦ -f z),
    isGlobalMin_globalMin f (globalMax fun z ↦ -f z)]

private lemma pb_compMin_edgePath (f : V → ℝ) (s w : V) :
    EdgePathIn K (fun z ↦ f z < f s) w (compMin K f s w) :=
  (mem_sublevelComp_iff K).mp (compMin_mem K f s w)

private lemma pb_edgePath_single_symm {P : V → Prop} {a b : V}
    (ha : P a) (hb : P b) (hab : a ∈ linkVertices K b) : EdgePathIn K P a b :=
  EdgePathIn.single K ha hb (Finset.pair_comm b a ▸ ((mem_linkVertices_iff K).mp hab).2)

omit [DecidableEq V] in
private lemma pb_plExtension_lt_globalMax_of_ne [Nonempty V] {f : V → ℝ}
    (hinj : Function.Injective f) (x : V) (hx : x ≠ globalMax f) :
    plExtension K f (vertex K x) < f (globalMax f) := by
  rw [plExtension_vertex]; exact lt_of_le_of_ne (isGlobalMax_globalMax f x) fun h ↦ hx (hinj h)

/-- Backtracking strict sublevel paths from `f'` to `f` descending from a simplified merge node
`s`. -/
theorem edgePath_lt_of_edgePath' [Nonempty V] (hconn : IsConnectedComplex K)
    {f f' : V → ℝ} (hinj : Function.Injective f) {η : ℝ} (hbnd : IsEpsBounded K f η f')
    {c s x : V} (hs : IsSimplifiedMergeNode K f η s) (hcs : MergeTreeLe K f c s)
    (hcs_lt : f c < f s) (hp' : EdgePathIn K (fun z ↦ f' z < f' s) c x) :
    EdgePathIn K (fun z ↦ f z < f s) c x :=
  by_contra fun hnot ↦ sublevel_components_separated K hconn hinj hbnd hs hcs hcs_lt hnot hp'

/-- Backtracking sublevel paths from strict total order `lt'` extending `<` on `f'` to `<` on `f`
descending from a simplified merge node `s`. -/
theorem edgePath_lt_of_edgePath'By [Nonempty V] (hconn : IsConnectedComplex K)
    {f f' : V → ℝ} (hinj : Function.Injective f) {lt' : V → V → Prop} [IsStrictTotalOrder V lt']
    (hlt' : ∀ {u v : V}, f' u < f' v → lt' u v) {η : ℝ} (hbnd : IsEpsBounded K f η f')
    {c s x : V} (hs : IsSimplifiedMergeNode K f η s) (hcs : MergeTreeLe K f c s)
    (hcs_lt : f c < f s) (hp' : EdgePathIn K (fun z ↦ lt' z s) c x) :
    EdgePathIn K (fun z ↦ f z < f s) c x :=
  by_contra fun hnot ↦
    sublevel_components_separated_by K hconn hinj hlt' hbnd hs hcs hcs_lt hnot hp'

private lemma pb_mergeTreeLe_edgePath {f : V → ℝ} (hinj : Function.Injective f)
    {a b : V} (hab : MergeTreeLe K f a b) : EdgePathIn K (fun z ↦ f z ≤ f b) a b :=
  ((mergeTreeLe_iff_edgePath K hinj a b).mp hab).2

omit [Fintype V] in
/-- Minimum-bottleneck vertex along a simplicial edge path strictly below `f B`. -/
theorem exists_min_bottleneck_vertex {f : V → ℝ} (U : Finset V) {a b B : V}
    (hU : ∀ s, s ∈ U) (hab : f a < f B) (hpath : EdgePathIn K (fun z ↦ f z < f B) a b) :
    ∃ s : V, f a ≤ f s ∧ f b ≤ f s ∧ f s < f B ∧ EdgePathIn K (fun z ↦ f z ≤ f s) a b ∧
      ∀ s' : V, f a ≤ f s' → f b ≤ f s' → f s' < f B →
        EdgePathIn K (fun z ↦ f z ≤ f s') a b → f s ≤ f s' := by
  classical
  let S : Finset V := U.filter fun s ↦
    f a ≤ f s ∧ f b ≤ f s ∧ f s < f B ∧ EdgePathIn K (fun z ↦ f z ≤ f s) a b
  obtain ⟨s₀, hs₀_lt, has₀, hbs₀, hpaths₀⟩ := exists_max_on_edgePath K f hab hpath
  obtain ⟨s, hs_mem, hs_min⟩ := S.exists_min_image f
    ⟨s₀, Finset.mem_filter.mpr ⟨hU s₀, has₀, hbs₀, hs₀_lt, hpaths₀⟩⟩
  rw [Finset.mem_filter] at hs_mem
  exact ⟨s, hs_mem.2.1, hs_mem.2.2.1, hs_mem.2.2.2.1, hs_mem.2.2.2.2, fun s' ha' hb' hB' hp' ↦
    hs_min s' (Finset.mem_filter.mpr ⟨hU s', ha', hb', hB', hp'⟩)⟩

/-- Preservation of the global maximum vertex under `IsEpsBounded` for any strict total order `lt'`
extending `<` on `f'`. -/
theorem globalMaxBy_eq_of_isEpsBounded [Nonempty V] (hconn : IsConnectedComplex K)
    {f f' : V → ℝ} (hinj : Function.Injective f) {lt' : V → V → Prop} [IsStrictTotalOrder V lt']
    (hlt' : ∀ {u v : V}, f' u < f' v → lt' u v) {η : ℝ}
    (hη : η < f (globalMax f) - f (globalMin f)) (hbnd : IsEpsBounded K f η f') :
    globalMaxBy lt' = globalMax f := by
  refine (globalMaxBy_eq_iff lt' (globalMax f)).mpr fun z hlt ↦ ?_
  by_cases hz : z = globalMax f
  · exact irrefl_of lt' z (hz ▸ hlt)
  · have hlt_f' : f' z < f' (globalMax f) := by
      rw [(hbnd (globalMax f)).1 (Or.inl (isSimplifiedMergeNode_globalMax K f η))]
      by_cases hz_node : IsSimplifiedContourTreeNode K f η z
      · rw [(hbnd z).1 hz_node]
        exact lt_of_le_of_ne (isGlobalMax_globalMax f z) fun h ↦ hz (hinj h)
      · exact (hbnd.lt_upper_of_inMergeRegion K hinj
          (inSimplifiedMergeRegion_simplifiedMergeEdge K hconn hinj hη
            (pb_plExtension_lt_globalMax_of_ne K hinj z hz))).trans_le
          (isGlobalMax_globalMax f _)
    exact asymm_of lt' hlt (hlt' hlt_f')

/-- Preservation of the global minimum vertex under `IsEpsBounded` for any strict total order `lt'`
extending `<` on `f'`. -/
theorem globalMinBy_eq_of_isEpsBounded [Nonempty V] (hconn : IsConnectedComplex K)
    {f f' : V → ℝ} (hinj : Function.Injective f) {lt' : V → V → Prop} [IsStrictTotalOrder V lt']
    (hlt' : ∀ {u v : V}, f' u < f' v → lt' u v) {η : ℝ}
    (hη : η < f (globalMax f) - f (globalMin f)) (hbnd : IsEpsBounded K f η f') :
    globalMinBy lt' = globalMin f := by
  have hinj_neg : Function.Injective (fun z ↦ -f z) := fun _ _ h ↦ hinj (neg_inj.mp h)
  have hmax := globalMaxBy_eq_of_isEpsBounded K hconn hinj_neg (f' := fun z ↦ -f' z)
    (lt' := fun u v ↦ lt' v u) (fun h ↦ hlt' (neg_lt_neg_iff.mp h))
    ((pb_neg_range_eq f).symm ▸ hη) (isEpsBounded_neg K hbnd)
  have hmin_eq : globalMin f = globalMax (fun z ↦ -f z) := by
    rw [globalMin_eq_iff hinj]
    exact fun v ↦ neg_le_neg_iff.mp (isGlobalMax_globalMax (fun z ↦ -f z) v)
  rw [globalMinBy_eq_iff, hmin_eq]
  exact (globalMaxBy_eq_iff (fun u v ↦ lt' v u) (globalMax (fun z ↦ -f z))).mp hmax

/-- Preservation of `globalMax` under `IsEpsBounded` for vertex-injective `f'`. -/
theorem globalMax_eq_of_isEpsBounded [Nonempty V] (hconn : IsConnectedComplex K)
    {f f' : V → ℝ} (hinj : Function.Injective f) (hinj' : Function.Injective f')
    {η : ℝ} (hη : η < f (globalMax f) - f (globalMin f)) (hbnd : IsEpsBounded K f η f') :
    globalMax f' = globalMax f := by
  have := isStrictTotalOrder_lt_of_injective hinj'
  rw [← globalMaxBy_eq_globalMax hinj']
  exact globalMaxBy_eq_of_isEpsBounded K hconn hinj (fun h ↦ h) hη hbnd

/-- Preservation of `globalMin` under `IsEpsBounded` for vertex-injective `f'`. -/
theorem globalMin_eq_of_isEpsBounded [Nonempty V] (hconn : IsConnectedComplex K)
    {f f' : V → ℝ} (hinj : Function.Injective f) (hinj' : Function.Injective f')
    {η : ℝ} (hη : η < f (globalMax f) - f (globalMin f)) (hbnd : IsEpsBounded K f η f') :
    globalMin f' = globalMin f := by
  have := isStrictTotalOrder_lt_of_injective hinj'
  rw [← globalMinBy_eq_globalMin hinj']
  exact globalMinBy_eq_of_isEpsBounded K hconn hinj (fun h ↦ h) hη hbnd

/-- Existence of a simplified merge-tree edge `(a, b)` terminating at `b` above an ancestor edge
`c < b`. -/
theorem exists_isSimplifiedMergeEdge_between [Nonempty V] {f : V → ℝ}
    (hinj : Function.Injective f) {η : ℝ} {c b : V} (hc : IsSimplifiedMergeNode K f η c)
    (hb : IsSimplifiedMergeNode K f η b) (hcb : MergeTreeLe K f c b) (hlt : f c < f b) :
    ∃ a : V, IsSimplifiedMergeEdge K f η a b ∧ MergeTreeLe K f c a := by
  classical
  let S : Finset V := Finset.univ.filter fun a ↦
    IsSimplifiedMergeNode K f η a ∧ MergeTreeLe K f c a ∧ MergeTreeLe K f a b ∧ a ≠ b
  have hS : S.Nonempty := ⟨c, Finset.mem_filter.mpr
    ⟨Finset.mem_univ c, hc, mergeTreeLe_refl K f c, hcb, fun h ↦ absurd (h ▸ hlt) (lt_irrefl _)⟩⟩
  obtain ⟨a, ha_mem, ha_max⟩ := S.exists_max_image f hS
  rw [Finset.mem_filter] at ha_mem
  refine ⟨a, ⟨ha_mem.2.1, hb, ha_mem.2.2.2.1, ha_mem.2.2.2.2, fun e he hae heb ↦ ?_⟩,
    ha_mem.2.2.1⟩
  by_cases heb_eq : e = b
  · exact Or.inr heb_eq
  · exact Or.inl (hinj (le_antisymm (ha_max e (Finset.mem_filter.mpr
      ⟨Finset.mem_univ e, he, mergeTreeLe_trans K ha_mem.2.2.1 hae, heb, heb_eq⟩))
      (mergeTreeLe_le K hae)))

private lemma isLocalMin_of_isSimplifiedMin_of_isEpsBounded [Nonempty V]
    (hconn : IsConnectedComplex K) {f f' : V → ℝ} (hinj : Function.Injective f) {η : ℝ}
    (hη : η < f (globalMax f) - f (globalMin f)) (hbnd : IsEpsBounded K f η f')
    {m : V} (hm : IsSimplifiedMin K f η m) : IsLocalMin K f' m := by
  intro w hw
  have hmw : f m < f w := hm.1 w hw
  rw [(hbnd m).1 (Or.inl (Or.inl hm))]
  by_cases hw_node : IsSimplifiedContourTreeNode K f η w
  · rw [(hbnd w).1 hw_node]; exact hmw
  · classical
    have hm_lt_max : f m < f (globalMax f) := lt_of_lt_of_le hmw (isGlobalMax_globalMax f w)
    let S : Finset V := Finset.univ.filter fun b ↦
      IsSimplifiedMergeNode K f η b ∧ MergeTreeLe K f m b ∧ m ≠ b
    have hmax_mem : globalMax f ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_univ (globalMax f), isSimplifiedMergeNode_globalMax K f η,
        mergeTreeLe_globalMax K hconn hinj (isGlobalMax_globalMax f) m,
        fun h ↦ absurd (h ▸ hm_lt_max) (lt_irrefl _)⟩
    obtain ⟨b, hb_mem, hb_min⟩ := S.exists_min_image f ⟨globalMax f, hmax_mem⟩
    rw [Finset.mem_filter] at hb_mem
    have he : IsSimplifiedMergeEdge K f η m b :=
      ⟨Or.inl hm, hb_mem.2.1, hb_mem.2.2.1, hb_mem.2.2.2, fun c hc hmc hcb ↦ by
        by_cases hmc_eq : c = m
        · exact Or.inl hmc_eq
        · exact Or.inr (hinj (le_antisymm (mergeTreeLe_le K hcb) (hb_min c (Finset.mem_filter.mpr
            ⟨Finset.mem_univ c, hc, hmc, fun h ↦ hmc_eq h.symm⟩))))⟩
    have hm_reg := inSimplifiedMergeRegion_of_edge K hinj he
    have hm_lt_b : f m < f b := he.lt
    have hw_lt_max := pb_plExtension_lt_globalMax_of_ne K hinj w
      fun h ↦ hw_node (Or.inl (Or.inr (Or.inr fun v ↦ h ▸ isGlobalMax_globalMax f v)))
    set e := simplifiedMergeEdge K f η (vertex K w)
    have hw_reg := inSimplifiedMergeRegion_simplifiedMergeEdge K hconn hinj hη hw_lt_max
    have hspec := (hbnd w).2 hw_node; dsimp only at hspec
    by_cases heq : (m, b) = e
    · have he1 : e.1 = m := (congrArg Prod.fst heq).symm; rw [he1] at hspec; exact hspec.2.2.1 hmw
    · obtain ⟨_, hbe, _⟩ := adjacent_increasing_region K hinj
        ((mem_linkVertices_iff K).mp hw).2 hmw hm_reg hw_reg heq
      rcases lt_or_ge (f e.1) (f w) with hew | hwe
      · exact lt_trans (lt_of_lt_of_le hm_lt_b hbe) (hspec.2.2.1 hew)
      · exact lt_of_lt_of_le hmw (hspec.2.2.2.1 hwe)

/-- Combinatorial path persistence bound under any strict total order `lt` extending `<` on `f`:
if `m₁` is joined to `m₂` with `lt m₂ m₁` by a simplicial edge path satisfying `¬ lt s z`, then
`minPersistenceBy K f lt m₁ ≤ f s - f m₁`. -/
theorem minPersistenceBy_le_of_edgePath [Nonempty V] {f : V → ℝ} {lt : V → V → Prop}
    [IsStrictTotalOrder V lt] (hlt : ∀ {u v : V}, f u < f v → lt u v) {m₁ m₂ s : V}
    (hm₂ : lt m₂ m₁) (hpath : EdgePathIn K (fun z ↦ ¬ lt s z) m₁ m₂) :
    minPersistenceBy K f lt m₁ ≤ f s - f m₁ := by
  classical
  have hm₁_le_s : ¬ lt s m₁ := by
    cases hpath using Relation.ReflTransGen.head_induction_on with
    | refl => exact absurd hm₂ (irrefl_of lt _)
    | @head _ _ hab _ => exact hab.1
  have hne : closedCompMinBy K lt s m₁ ≠ m₁ := fun heq ↦
    closedCompMinBy_not_lt K lt s m₁ ((mem_closedSublevelCompBy_iff K).mpr hpath)
      (by rw [heq]; exact hm₂)
  have hcand : (deathCandidatesBy K lt m₁).Nonempty :=
    ⟨s, (mem_deathCandidatesBy_iff K).mpr ⟨hm₁_le_s, hne⟩⟩
  have hdeath_le : ¬ lt s (elderDeathBy K lt m₁) :=
    (elderDeathBy_spec_of_nonempty K hcand).2 s
      ((mem_deathCandidatesBy_iff K).mpr ⟨hm₁_le_s, hne⟩)
  have hdeath_f : f (elderDeathBy K lt m₁) ≤ f s :=
    le_of_not_lt_extend (f := f) (lt := lt) (fun {_ _} h ↦ hlt h) hdeath_le
  change f (elderDeathBy K lt m₁) - f m₁ ≤ f s - f m₁
  linarith

/-- Combinatorial path persistence bound: if `m₁` is joined to a strictly lower vertex `m₂`
(`f m₂ < f m₁`) by a simplicial edge path staying at or below `f s`, then
`minPersistence K f m₁ ≤ f s - f m₁`. -/
theorem minPersistence_le_of_edgePath [Nonempty V] {f : V → ℝ} {m₁ m₂ s : V}
    (hm₂ : f m₂ < f m₁) (hpath : EdgePathIn K (fun z ↦ f z ≤ f s) m₁ m₂) :
    minPersistence K f m₁ ≤ f s - f m₁ := by
  classical
  have hm₁_le_s : f m₁ ≤ f s := by
    cases hpath using Relation.ReflTransGen.head_induction_on with
    | refl => exact absurd hm₂ (lt_irrefl _)
    | @head _ _ hab _ => exact hab.1
  have hne : closedCompMin K f s m₁ ≠ m₁ := fun heq ↦
    absurd (lt_of_le_of_lt (closedCompMin_le K f s m₁
      ((mem_closedSublevelComp_iff K).mpr hpath)) hm₂) (by rw [heq]; exact lt_irrefl _)
  have hcand : (deathCandidates K f m₁).Nonempty :=
    ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hm₁_le_s, hne⟩⟩
  have hdef : elderDeath K f m₁ =
      Classical.choose ((deathCandidates K f m₁).exists_min_image f hcand) := dite_eq_left hcand
  have hdeath_le : f (elderDeath K f m₁) ≤ f s := hdef ▸
    (Classical.choose_spec ((deathCandidates K f m₁).exists_min_image f hcand)).2 s
      (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hm₁_le_s, hne⟩)
  rw [minPersistence_def]; linarith

private lemma pb_lt_of_mem_sublevelCompBy {lt : V → V → Prop} {s x z : V} (hx : lt x s)
    (hz : z ∈ sublevelCompBy K lt s x) : lt z s := by
  rw [mem_sublevelCompBy_iff] at hz
  induction hz with
  | refl => exact hx
  | @tail _ _ _ hab _ => exact hab.2.1

/-- Every branch minimum of `compMinBy` with persistence strictly exceeding `η` belongs to
`IsSimplifiedMinBy` and descends from `s` in `MergeTreeLeBy`. -/
theorem isSimplifiedMinBy_compMinBy_branch [Nonempty V] {f : V → ℝ} {lt : V → V → Prop}
    [IsStrictTotalOrder V lt] (hlt : ∀ {u v : V}, f u < f v → lt u v) (η : ℝ) {s w : V}
    (hw : w ∈ belowLinkVerticesBy K lt s) (hpers : η < f s - f (compMinBy K lt s w)) :
    IsSimplifiedMinBy K f lt η (compMinBy K lt s w) ∧
      MergeTreeLeBy K lt (compMinBy K lt s w) s := by
  have hw_lk := (mem_belowLinkVerticesBy_iff K).mp hw
  have hmin_lt : lt (compMinBy K lt s w) s :=
    pb_lt_of_mem_sublevelCompBy K hw_lk.2 (compMinBy_mem K lt s w)
  refine ⟨⟨isLocalMinBy_compMinBy K lt hw_lk.2, ?_⟩,
    Or.inr ⟨hmin_lt, w, hw_lk.1, hw_lk.2, (compMinBy_edgePath K (lt := lt) s w).symm⟩⟩
  change η < f (elderDeathBy K lt (compMinBy K lt s w)) - f (compMinBy K lt s w)
  have hle : f s ≤ f (elderDeathBy K lt (compMinBy K lt s w)) :=
    le_of_not_lt_extend (f := f) (lt := lt) (fun {_ _} h ↦ hlt h)
      (le_elderDeathBy_compMinBy K lt s w)
  linarith

private lemma isSimplifiedMin_compMin_branch [Nonempty V] {f : V → ℝ}
    (hinj : Function.Injective f) (η : ℝ) {s w : V} (hw : w ∈ belowLinkVertices K f s)
    (hpers : η < f s - f (compMin K f s w)) :
    IsSimplifiedMin K f η (compMin K f s w) ∧ MergeTreeLe K f (compMin K f s w) s := by
  have := isStrictTotalOrder_lt_of_injective hinj
  have h := isSimplifiedMinBy_compMinBy_branch K (lt := fun u v ↦ f u < f v) (fun h ↦ h) η hw
    (by simpa only [compMinBy_eq_compMin K hinj] using hpers)
  rw [compMinBy_eq_compMin K hinj] at h
  exact ⟨(isSimplifiedMinBy_eq_isSimplifiedMin K hinj η _).mp h.1, h.2⟩

private lemma isSimplifiedMin_compMin_of_mergeNode [Nonempty V] {f : V → ℝ}
    (hinj : Function.Injective f) {η : ℝ} {u s w : V} (hu : IsSimplifiedMergeNode K f η u)
    (hus : f u < f s) (hw : w ∈ belowLinkVertices K f s)
    (huw : EdgePathIn K (fun z ↦ f z < f s) u w)
    (hm' : IsSimplifiedMin K f η u → ∃ m', EdgePathIn K (fun z ↦ f z ≤ f s) u m' ∧ f m' < f u) :
    IsSimplifiedMin K f η (compMin K f s w) := by
  have hm_le_u := compMin_le K f s w ((mem_sublevelComp_iff K).mpr huw.symm)
  refine (isSimplifiedMin_compMin_branch K hinj η hw ?_).1
  rcases hu with hu_min | hu_sad | hu_max
  · obtain ⟨m', hum', hm'u⟩ := hm' hu_min
    have hpers := minPersistence_le_of_edgePath K hm'u hum'
    rw [minPersistence_def] at hpers
    have hmp := hu_min.2; rw [minPersistence_def] at hmp; linarith
  · obtain ⟨v₁, hv₁, _, _, _, hpv₁, _⟩ := hu_sad
    have hv₁_lk := (mem_belowLinkVertices_iff K).mp hv₁
    have huv1 : EdgePathIn K (fun z ↦ f z < f s) u v₁ :=
      EdgePathIn.single K hus (lt_trans hv₁_lk.2 hus) ((mem_linkVertices_iff K).mp hv₁_lk.1).2
    have hle := compMin_le K f s w ((mem_sublevelComp_iff K).mpr ((huw.symm.trans huv1).trans
      (edgePath_mono K (fun _ hz ↦ lt_trans hz hus) (pb_compMin_edgePath K f u v₁))))
    linarith
  · exact absurd (lt_of_lt_of_le hus (hu_max s)) (lt_irrefl _)

/-- Extracting a split into two distinct sublevel branches of `belowLinkVertices K f s` at a minimal
bottleneck vertex `s`. -/
theorem exists_split_at_min_maxVertex {f : V → ℝ}
    (hinj : Function.Injective f) {u v s B : V} (hus : f u < f s) (hvs : f v < f s)
    (hsB : f s < f B) (hpaths : EdgePathIn K (fun z ↦ f z ≤ f s) u v)
    (hmin : ∀ s' : V, f u ≤ f s' → f v ≤ f s' → f s' < f B →
      EdgePathIn K (fun z ↦ f z ≤ f s') u v → f s ≤ f s') :
    ∃ w₁ ∈ belowLinkVertices K f s, ∃ w₂ ∈ belowLinkVertices K f s,
      EdgePathIn K (fun z ↦ f z < f s) u w₁ ∧ EdgePathIn K (fun z ↦ f z < f s) v w₂ ∧
      ¬ EdgePathIn K (fun z ↦ f z < f s) w₁ w₂ := by
  rcases edgePath_le_split K hinj (fun h ↦ absurd (h ▸ hus) (lt_irrefl _))
    hus.le hpaths with ⟨_, hst⟩ | ⟨w₁, hw₁, huw₁, hvs_eq | ⟨w₂, hw₂, hvw₂⟩⟩
  · obtain ⟨s', hs'_lt, hus', hvs', hpaths'⟩ := exists_max_on_edgePath K f hus hst
    exact absurd (hmin s' hus' hvs' (lt_trans hs'_lt hsB) hpaths') (not_le_of_gt hs'_lt)
  · exact absurd (hvs_eq ▸ hvs) (lt_irrefl _)
  · refine ⟨w₁, hw₁, w₂, hw₂, huw₁, hvw₂, fun hw12 ↦ ?_⟩
    obtain ⟨s', hs'_lt, hus', hvs', hpaths'⟩ :=
      exists_max_on_edgePath K f hus (huw₁.trans (hw12.trans hvw₂.symm))
    exact absurd (hmin s' hus' hvs' (lt_trans hs'_lt hsB) hpaths') (not_le_of_gt hs'_lt)

/-- Persistence lower bound on a sublevel branch meeting a simplified merge node `c` when another
branch descends below `f c`. -/
theorem branch_pers_gt_of_mergeNode [Nonempty V] {f : V → ℝ} (hinj : Function.Injective f)
    {η : ℝ} {c s B u₁ u₂ x : V} (hc : IsSimplifiedMergeNode K f η c) (hcs : f c < f s)
    (hcb : f c < f B) (hu₁ : u₁ ∈ belowLinkVertices K f s) (hu₂ : u₂ ∈ belowLinkVertices K f s)
    (hnotu12 : ¬ EdgePathIn K (fun z ↦ f z < f s) u₁ u₂)
    (hcu1 : EdgePathIn K (fun z ↦ f z < f s) c u₁)
    (hxu2 : EdgePathIn K (fun z ↦ f z < f s) x u₂) (hxc : f x ≤ f c) :
    η < f s - f (compMin K f s u₁) := by
  have hu1_lk := (mem_belowLinkVertices_iff K).mp hu₁
  have hu2_lk := (mem_belowLinkVertices_iff K).mp hu₂
  rcases hc with hc_min | hc_sad | hc_max
  · have hpath_cm2 : EdgePathIn K (fun z ↦ f z ≤ f s) c (compMin K f s u₂) :=
      (edgePath_mono K (fun _ hz ↦ le_of_lt hz) hcu1).trans
        (((pb_edgePath_single_symm K (P := fun z ↦ f z ≤ f s) hu1_lk.2.le le_rfl hu1_lk.1).trans
          (EdgePathIn.single K le_rfl hu2_lk.2.le ((mem_linkVertices_iff K).mp hu2_lk.1).2)).trans
          (edgePath_mono K (fun _ hz ↦ le_of_lt hz) (pb_compMin_edgePath K f s u₂)))
    have hm2_le_x := compMin_le K f s u₂ ((mem_sublevelComp_iff K).mpr hxu2.symm)
    have hne : compMin K f s u₂ ≠ c := fun heq ↦
      hnotu12 (hcu1.symm.trans (heq ▸ (pb_compMin_edgePath K f s u₂).symm))
    have hm2_lt_c : f (compMin K f s u₂) < f c :=
      lt_of_le_of_ne (le_trans hm2_le_x hxc) fun h ↦ hne (hinj h)
    have hpers := minPersistence_le_of_edgePath K hm2_lt_c hpath_cm2
    have hle_c1 := compMin_le K f s u₁ ((mem_sublevelComp_iff K).mpr hcu1.symm)
    linarith [hc_min.2]
  · obtain ⟨v₁, hv₁, _, _, _, hpv₁, _⟩ := hc_sad
    have hv1_lk := (mem_belowLinkVertices_iff K).mp hv₁
    have hv1_mem : compMin K f c v₁ ∈ sublevelComp K f s u₁ :=
      (mem_sublevelComp_iff K).mpr ((hcu1.symm.trans
        (EdgePathIn.single K hcs (lt_trans hv1_lk.2 hcs)
          ((mem_linkVertices_iff K).mp hv1_lk.1).2)).trans
        (edgePath_mono K (fun _ hz ↦ lt_trans hz hcs) (pb_compMin_edgePath K f c v₁)))
    have := compMin_le K f s u₁ hv1_mem; linarith
  · exact absurd (lt_of_lt_of_le hcb (hc_max B)) (lt_irrefl _)

/-- Finding the join saddle lowest common ancestor `s₁` strictly below `s` witnessing a strict
sublevel path between two incomparable simplified merge nodes. -/
theorem exists_joinSaddle_lca_of_edgePath [Nonempty V] {f : V → ℝ}
    (hinj : Function.Injective f) {η : ℝ} {a b s : V} (ha : IsSimplifiedMergeNode K f η a)
    (hb : IsSimplifiedMergeNode K f η b) (hab : f a < f b) (hbs : f b < f s)
    (hnot : ¬ MergeTreeLe K f a b) (hpath : EdgePathIn K (fun z ↦ f z < f s) a b) :
    ∃ s₁ : V, f b < f s₁ ∧ f s₁ < f s ∧ IsSimplifiedJoinSaddle K f η s₁ ∧
      MergeTreeLe K f a s₁ ∧ MergeTreeLe K f b s₁ := by
  obtain ⟨s₁, has1, hbs1, hs1s, hpaths1, hs1_min⟩ :=
    exists_min_bottleneck_vertex K Finset.univ (fun _ ↦ Finset.mem_univ _) (lt_trans hab hbs) hpath
  have hb_ne_s1 : b ≠ s₁ := fun h ↦
    hnot ((mergeTreeLe_iff_edgePath K hinj a b).mpr ⟨hab.le, h ▸ hpaths1⟩)
  have hbs1_lt : f b < f s₁ := lt_of_le_of_ne hbs1 fun h ↦ hb_ne_s1 (hinj h)
  have has1_lt : f a < f s₁ := lt_trans hab hbs1_lt
  obtain ⟨w₁, hw₁, w₂, hw₂, haw₁, hbw₂, hnotw12⟩ :=
    exists_split_at_min_maxVertex K hinj has1_lt hbs1_lt hs1s hpaths1 hs1_min
  have hw1_lk := (mem_belowLinkVertices_iff K).mp hw₁
  have hw2_lk := (mem_belowLinkVertices_iff K).mp hw₂
  have hpers2 := branch_pers_gt_of_mergeNode K hinj hb hbs1_lt (lt_trans hbs1_lt hs1s)
    hw₂ hw₁ (fun h ↦ hnotw12 h.symm) hbw₂ haw₁ hab.le
  have hpers1 : η < f s₁ - f (compMin K f s₁ w₁) := by
    rcases lt_or_ge (f (compMin K f s₁ w₂)) (f a) with hm2a | ham2
    · exact branch_pers_gt_of_mergeNode K hinj ha has1_lt (lt_trans hab hbs1_lt) hw₁ hw₂
        hnotw12 haw₁ (pb_compMin_edgePath K f s₁ w₂).symm hm2a.le
    · have := compMin_le K f s₁ w₁ ((mem_sublevelComp_iff K).mpr haw₁.symm); linarith
  exact ⟨s₁, hbs1_lt, hs1s, ⟨w₁, hw₁, w₂, hw₂, hnotw12, hpers1, hpers2⟩,
    Or.inr ⟨has1_lt, w₁, hw1_lk.1, hw1_lk.2, haw₁⟩,
    Or.inr ⟨hbs1_lt, w₂, hw2_lk.1, hw2_lk.2, hbw₂⟩⟩

/-- Witness characterization of `elderDeath K f m` for non-global simplified local minima. -/
theorem elderDeath_witness_of_ne_globalMin [Nonempty V] (hconn : IsConnectedComplex K)
    {f : V → ℝ} (hinj : Function.Injective f) {η : ℝ} {m : V}
    (hm : IsSimplifiedMin K f η m) (hne : m ≠ globalMin f) :
    (deathCandidates K f m).Nonempty ∧ IsSimplifiedMergeNode K f η (elderDeath K f m) ∧
      MergeTreeLe K f m (elderDeath K f m) ∧ (∃ m₁ : V, IsSimplifiedMin K f η m₁ ∧
        MergeTreeLe K f m₁ (elderDeath K f m) ∧ f m₁ < f m) ∧
      ∀ c : V, MergeTreeLe K f m c →
        (∃ m' : V, MergeTreeLe K f m' c ∧ f m' < f m) → f (elderDeath K f m) ≤ f c := by
  classical
  have hmin_lt : f (globalMin f) < f m :=
    lt_of_le_of_ne (isGlobalMin_globalMin f m) fun h ↦ hne (hinj h.symm)
  have hcand : (deathCandidates K f m).Nonempty := ⟨globalMax f, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, isGlobalMax_globalMax f m, fun heq ↦
      absurd (lt_of_le_of_lt (closedCompMin_le K f (globalMax f) m
        ((mem_closedSublevelComp_iff K).mpr
          (edgePath_mono K (fun z _ ↦ isGlobalMax_globalMax f z) (hconn m (globalMin f)))))
        hmin_lt) (by rw [heq]; exact lt_irrefl _)⟩⟩
  set s := elderDeath K f m
  have hdef : s = Classical.choose ((deathCandidates K f m).exists_min_image f hcand) :=
    dite_eq_left hcand
  have hs_spec := Classical.choose_spec ((deathCandidates K f m).exists_min_image f hcand)
  have hs_mem := Finset.mem_filter.mp (hdef ▸ hs_spec.1)
  have hm_le_s : f m ≤ f s := hs_mem.2.1
  set v := closedCompMin K f s m
  have hv_lt_m : f v < f m :=
    lt_of_le_of_ne (closedCompMin_le K f s m (self_mem_closedSublevelComp K f s m))
      fun h ↦ hs_mem.2.2 (hinj h)
  have hm_ne_s : m ≠ s := fun heq ↦ hs_mem.2.2 (by
    dsimp [v]; rw [← heq]; exact closedCompMin_self_of_isLocalMin K hinj hm.1)
  rcases edgePath_le_split K hinj hm_ne_s hm_le_s
    ((mem_closedSublevelComp_iff K).mp (closedCompMin_mem K f s m)) with
    ⟨_, hlt⟩ | ⟨w₁, hw₁, hmw₁, hvs | ⟨w₂, hw₂, hvw₂⟩⟩
  · exact absurd hlt (not_edgePath_lt_of_elderDeath K hcand hv_lt_m)
  · exact absurd (lt_of_lt_of_le hv_lt_m hm_le_s) (by rw [← hvs]; exact lt_irrefl _)
  · have hnotw12 : ¬ EdgePathIn K (fun z ↦ f z < f s) w₁ w₂ := fun hw12 ↦
      not_edgePath_lt_of_elderDeath K hcand hv_lt_m (hmw₁.trans (hw12.trans hvw₂.symm))
    have hm_le_c1 := compMin_le K f s w₁ ((mem_sublevelComp_iff K).mpr hmw₁.symm)
    have hc2_le_v := compMin_le K f s w₂ ((mem_sublevelComp_iff K).mpr hvw₂.symm)
    have hmp := hm.2; rw [minPersistence_def] at hmp
    obtain ⟨hc2_min, hc2_mt⟩ := isSimplifiedMin_compMin_branch K hinj η hw₂ (by linarith)
    refine ⟨hcand, Or.inr (Or.inl ⟨w₁, hw₁, w₂, hw₂, hnotw12, by linarith, by linarith⟩),
      elderDeath_mergeTreeLe K hconn hinj hm.1,
      ⟨compMin K f s w₂, hc2_min, hc2_mt, lt_of_le_of_lt hc2_le_v hv_lt_m⟩,
      fun c hmc ⟨m', hm'c, hm'm⟩ ↦ ?_⟩
    obtain ⟨hm_le_c, hmc_path⟩ := (mergeTreeLe_iff_edgePath K hinj m c).mp hmc
    have hm'c_path := pb_mergeTreeLe_edgePath K hinj hm'c
    rw [hdef]; exact hs_spec.2 c (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hm_le_c, fun heq ↦
      absurd (lt_of_le_of_lt (closedCompMin_le K f c m
        ((mem_closedSublevelComp_iff K).mpr (hmc_path.trans hm'c_path.symm))) hm'm)
        (by rw [heq]; exact lt_irrefl _)⟩)

/-- **Lemma 11 (minima, `*By`)**: Under `IsEpsBounded K f η f'` with `0 ≤ η`, every surviving
local minimum `m` of `M_η(f)` remains a surviving local minimum under `lt'` with identical Elder
Rule death vertex `elderDeathBy K lt' m = elderDeath K f m`, without assuming injectivity of `f'`.
-/
theorem simplifiedMin_preserved_of_isEpsBoundedBy [Nonempty V] (hconn : IsConnectedComplex K)
    {f f' : V → ℝ} (hinj : Function.Injective f) {lt' : V → V → Prop} [IsStrictTotalOrder V lt']
    (hlt' : ∀ {u v : V}, f' u < f' v → lt' u v) {η : ℝ}
    (hη_nn : 0 ≤ η) (hbnd : IsEpsBounded K f η f') {m : V} (hm : IsSimplifiedMin K f η m) :
    IsSimplifiedMinBy K f' lt' η m ∧ elderDeathBy K lt' m = elderDeath K f m := by
  classical
  have hη : η < f (globalMax f) - f (globalMin f) := by
    have h1 := isGlobalMax_globalMax f (elderDeath K f m)
    have h2 := isGlobalMin_globalMin f m
    have hmp := hm.2; rw [minPersistence_def] at hmp; linarith
  have hm'_loc : IsLocalMinBy K lt' m := fun w hw ↦
    hlt' (isLocalMin_of_isSimplifiedMin_of_isEpsBounded K hconn hinj hη hbnd hm w hw)
  have hm_node : IsSimplifiedMergeNode K f η m := Or.inl hm
  have hf'm : f' m = f m := (hbnd m).1 (Or.inl hm_node)
  set s := elderDeath K f m
  have hm_lt_s : f m < f s := by
    have hmp := hm.2; rw [minPersistence_def] at hmp; linarith [hη_nn]
  have hdeath_eq : elderDeathBy K lt' m = s := by
    by_cases hm_min : m = globalMin f
    · have hmin_eq := globalMinBy_eq_of_isEpsBounded K hconn hinj hlt' hη hbnd
      have hmax_eq := globalMaxBy_eq_of_isEpsBounded K hconn hinj hlt' hη hbnd
      have hs_eq : s = globalMax f := by
        change elderDeath K f m = globalMax f; rw [hm_min, elderDeath_globalMin K hinj]
      change elderDeathBy K lt' m = s
      rw [hm_min, ← hmin_eq, elderDeathBy_globalMinBy K lt', hmax_eq, hs_eq]
    · obtain ⟨hcand, hs_node, hms, ⟨m₁, hm1_min, hm1_mt, hm1_lt⟩, hmin_s⟩ :=
        elderDeath_witness_of_ne_globalMin K hconn hinj hm hm_min
      have hms' := mergeTreeLeBy_preserved_of_isEpsBounded K hconn hinj hlt' hbnd hs_node hms
      obtain ⟨hm_le_s', hms'_path⟩ := (mergeTreeLeBy_iff_edgePath K m s).mp hms'
      have hf'm1 : f' m₁ = f m₁ := (hbnd m₁).1 (Or.inl (Or.inl hm1_min))
      have hm1_lt_m' : lt' m₁ m := hlt' (by rw [hf'm1, hf'm]; exact hm1_lt)
      have hm1s'_path := ((mergeTreeLeBy_iff_edgePath K m₁ s).mp
        (mergeTreeLeBy_preserved_of_isEpsBounded K hconn hinj hlt' hbnd hs_node hm1_mt)).2
      have hs_cand' : s ∈ deathCandidatesBy K lt' m := (mem_deathCandidatesBy_iff K).mpr
        ⟨hm_le_s', fun heq ↦ closedCompMinBy_not_lt K lt' s m
          ((mem_closedSublevelCompBy_iff K).mpr (hms'_path.trans hm1s'_path.symm))
          (by rw [heq]; exact hm1_lt_m')⟩
      have hcand' : (deathCandidatesBy K lt' m).Nonempty := ⟨s, hs_cand'⟩
      set s' := elderDeathBy K lt' m
      have hs'_spec := elderDeathBy_spec_of_nonempty K hcand'
      have hs'_le_s : ¬ lt' s s' := hs'_spec.2 s hs_cand'
      have hs_le_s' : ¬ lt' s' s := by
        intro hs'_lt_s
        have hs'_mem := (mem_deathCandidatesBy_iff K).mp hs'_spec.1
        set m₂ := closedCompMinBy K lt' s' m
        have hm2_ne' : m₂ ≠ m := hs'_mem.2
        have hm2_lt_m' : lt' m₂ m := (trichotomous_of lt' m₂ m).resolve_right (Or.rec hm2_ne'
          (closedCompMinBy_not_lt K lt' s' m (self_mem_closedSublevelCompBy K lt' s' m)))
        have hf'm2_le : f' m₂ ≤ f' m :=
          le_of_lt_extend (f := f') (lt := lt') (fun {_ _} h ↦ hlt' h) hm2_lt_m'
        have hlt_s_path : EdgePathIn K (fun z ↦ lt' z s) m m₂ :=
          edgePath_mono K (fun z hz ↦ by
            rcases trichotomous_of lt' z s' with h | rfl | h
            · exact trans_of lt' h hs'_lt_s
            · exact hs'_lt_s
            · exact absurd h hz)
            ((mem_closedSublevelCompBy_iff K).mp (closedCompMinBy_mem K lt' s' m))
        have hpath_mm2 := edgePath_lt_of_edgePath'By K hconn hinj hlt' hbnd hs_node hms hm_lt_s
          hlt_s_path
        have hm_lt_m2 : f m < f m₂ := lt_of_le_of_ne
          (not_lt.mp fun hlt2 ↦ not_edgePath_lt_of_elderDeath K hcand hlt2 hpath_mm2)
          fun h ↦ hm2_ne' (hinj h).symm
        have hm2_not : ¬ IsSimplifiedContourTreeNode K f η m₂ := fun hnode ↦ by
          have hm2_gt' : lt' m m₂ := hlt' (by rw [(hbnd m₂).1 hnode, hf'm]; exact hm_lt_m2)
          exact asymm_of lt' hm2_gt' hm2_lt_m'
        have hm2_lt_max := pb_plExtension_lt_globalMax_of_ne K hinj m₂
          fun h ↦ hm2_not (Or.inl (Or.inr (Or.inr fun v ↦ h ▸ isGlobalMax_globalMax f v)))
        obtain ⟨a, b, hm2_reg⟩ := exists_inSimplifiedMergeRegion K hconn hinj hη hm2_lt_max
        have ha_lt_m : f a < f m := by
          have hs2 := (hbnd m₂).2 hm2_not; dsimp only at hs2
          rw [simplifiedMergeEdge_eq_of_inRegion K hinj hm2_reg] at hs2
          rcases lt_or_ge (f a) (f m₂) with ham2 | hm2a
          · exact lt_of_lt_of_le (hs2.2.2.1 ham2) (by linarith [hf'm, hf'm2_le])
          · exact absurd (lt_of_lt_of_le hm_lt_m2 (hs2.2.2.2.1 hm2a))
              (not_lt_of_ge (hf'm ▸ hf'm2_le))
        have hm2_lt_s : f m₂ < f s := by
          rcases Relation.ReflTransGen.cases_tail hpath_mm2 with heq | ⟨_, _, hc⟩
          · exact absurd (heq : m₂ = m) hm2_ne'
          · exact hc.2.1
        obtain ⟨_, w_s, hw_s_lk, hw_s_lt, hmw_s⟩ :=
          hms.resolve_left fun h ↦ absurd (h ▸ hm_lt_s) (lt_irrefl _)
        have hb_le_s : f b ≤ f s := hm2_reg.2.2.1 s ((mem_mergeNodeAncestors_iff K).mpr
          ⟨hs_node, by simpa using hm2_lt_s, w_s,
            (mem_belowLinkVertices_iff K).mpr ⟨hw_s_lk, hw_s_lt⟩,
            joinedIn_strictSublevel_of_edgePath K hm2_lt_s (hpath_mm2.symm.trans hmw_s)⟩)
        have hmb : MergeTreeLe K f m b := by
          by_contra hnot_mb
          have hb_lt_s : f b < f s := lt_of_le_of_ne hb_le_s fun h ↦ hnot_mb ((hinj h) ▸ hms)
          have hm_lt_b : f m < f b := lt_trans hm_lt_m2 (by simpa using hm2_reg.lt_upper)
          have hpath_mb : EdgePathIn K (fun z ↦ f z < f s) m b := hpath_mm2.trans
            (edgePath_mono K (fun _ hz ↦ lt_of_le_of_lt hz hb_lt_s)
              (pb_mergeTreeLe_edgePath K hinj hm2_reg.mergeTreeLe))
          obtain ⟨s₁, _, hs1s, _, hms1, hbs1_mt⟩ := exists_joinSaddle_lca_of_edgePath K hinj
            hm_node hm2_reg.1.2.1 hm_lt_b hb_lt_s hnot_mb hpath_mb
          exact absurd (lt_of_lt_of_le hs1s (hmin_s s₁ hms1
            ⟨a, mergeTreeLe_trans K hm2_reg.1.2.2.1 hbs1_mt, ha_lt_m⟩)) (lt_irrefl _)
        have hbs_eq : b = s :=
          hinj (le_antisymm hb_le_s (hmin_s b hmb ⟨a, hm2_reg.1.2.2.1, ha_lt_m⟩))
        rw [hbs_eq] at hm2_reg
        obtain ⟨a', ha', hma'⟩ :=
          exists_isSimplifiedMergeEdge_between K hinj hm_node hs_node hms hm_lt_s
        have ha'_ne_a : a' ≠ a := fun h ↦
          absurd (lt_of_lt_of_le ha_lt_m (mergeTreeLe_le K (h ▸ hma'))) (lt_irrefl _)
        have hma'_join := joinedIn_strictSublevel_of_edgePath K hm_lt_s
          (edgePath_mono K (fun _ hz ↦ lt_of_le_of_lt hz ha'.lt)
            (pb_mergeTreeLe_edgePath K hinj hma'))
        have hmm2_join := joinedIn_strictSublevel_of_edgePath K hm_lt_s hpath_mm2
        rcases hm2_reg.2.2.2 with ⟨w, _, hm2w, haw⟩ | ⟨hno, _⟩
        · exact ha'_ne_a (eq_of_isSimplifiedMergeEdge_joinedIn K hinj ha' hm2_reg.1
            ((hma'_join.symm.trans hmm2_join).trans (hm2w.trans haw.symm)))
        · have hmw_join := joinedIn_strictSublevel_of_edgePath K hm_lt_s hmw_s
          exact hno a' ha' ⟨w_s, (mem_belowLinkVertices_iff K).mpr ⟨hw_s_lk, hw_s_lt⟩,
            hmm2_join.symm.trans hmw_join, hma'_join.symm.trans hmw_join⟩
      exact (trichotomous_of lt' s' s).resolve_left hs_le_s' |>.resolve_right hs'_le_s
  refine ⟨⟨hm'_loc, ?_⟩, hdeath_eq⟩
  change η < f' (elderDeathBy K lt' m) - f' m
  have hs_node : IsSimplifiedMergeNode K f η s := by
    by_cases hm_min : m = globalMin f
    · rw [show s = globalMax f from by
        change elderDeath K f m = globalMax f; rw [hm_min, elderDeath_globalMin K hinj]]
      exact isSimplifiedMergeNode_globalMax K f η
    · exact (elderDeath_witness_of_ne_globalMin K hconn hinj hm hm_min).2.1
  rw [hdeath_eq, (hbnd s).1 (Or.inl hs_node), hf'm]
  exact hm.2

/-- **Lemma 11 (maxima, `*By`)**: Dual of `simplifiedMin_preserved_of_isEpsBoundedBy` for
surviving local maxima under `IsEpsBounded`, without assuming injectivity of `f'`. -/
theorem simplifiedMax_preserved_of_isEpsBoundedBy [Nonempty V] (hconn : IsConnectedComplex K)
    {f f' : V → ℝ} (hinj : Function.Injective f) {lt' : V → V → Prop} [IsStrictTotalOrder V lt']
    (hlt' : ∀ {u v : V}, f' u < f' v → lt' u v) {η : ℝ}
    (hη_nn : 0 ≤ η) (hbnd : IsEpsBounded K f η f') {m : V} (hm : IsSimplifiedMax K f η m) :
    IsSimplifiedMaxBy K f' lt' η m ∧
      elderDeathBy K (fun u v ↦ lt' v u) m = elderDeath K (fun z ↦ -f z) m :=
  simplifiedMin_preserved_of_isEpsBoundedBy K hconn (f' := fun z ↦ -f' z)
    (lt' := fun u v ↦ lt' v u) (fun _ _ h ↦ hinj (neg_inj.mp h))
    (fun h ↦ hlt' (neg_lt_neg_iff.mp h)) hη_nn (isEpsBounded_neg K hbnd) hm

/-- **Lemma 11 (minima)**: Under `IsEpsBounded K f η f'` with `0 ≤ η`, every surviving local
minimum `m` of `M_η(f)` remains a surviving local minimum of `M_η(f')` with identical Elder Rule
death vertex `elderDeath K f' m = elderDeath K f m`. -/
theorem simplifiedMin_preserved_of_isEpsBounded [Nonempty V] (hconn : IsConnectedComplex K)
    {f f' : V → ℝ} (hinj : Function.Injective f) (hinj' : Function.Injective f') {η : ℝ}
    (hη_nn : 0 ≤ η) (hbnd : IsEpsBounded K f η f') {m : V} (hm : IsSimplifiedMin K f η m) :
    IsSimplifiedMin K f' η m ∧ elderDeath K f' m = elderDeath K f m := by
  have := isStrictTotalOrder_lt_of_injective hinj'
  obtain ⟨hm', hdeath⟩ := simplifiedMin_preserved_of_isEpsBoundedBy K hconn hinj
    (lt' := fun u v ↦ f' u < f' v) (fun h ↦ h) hη_nn hbnd hm
  exact ⟨(isSimplifiedMinBy_eq_isSimplifiedMin K hinj' η m).mp hm',
    (elderDeathBy_eq_elderDeath K hinj' m).symm.trans hdeath⟩

/-- **Lemma 11 (maxima)**: Dual of `simplifiedMin_preserved_of_isEpsBounded` for surviving local
maxima under `IsEpsBounded`. -/
theorem simplifiedMax_preserved_of_isEpsBounded [Nonempty V] (hconn : IsConnectedComplex K)
    {f f' : V → ℝ} (hinj : Function.Injective f) (hinj' : Function.Injective f') {η : ℝ}
    (hη_nn : 0 ≤ η) (hbnd : IsEpsBounded K f η f') {m : V} (hm : IsSimplifiedMax K f η m) :
    IsSimplifiedMax K f' η m ∧ elderDeath K (fun z ↦ -f' z) m = elderDeath K (fun z ↦ -f z) m :=
  simplifiedMin_preserved_of_isEpsBounded K hconn (fun _ _ h ↦ hinj (neg_inj.mp h))
    (fun _ _ h ↦ hinj' (neg_inj.mp h)) hη_nn (isEpsBounded_neg K hbnd) hm

/-- Under `IsEpsBounded K f η f'` with `η ≤ ε`, every join saddle of `M_ε(f)` remains a join
saddle of `M_ε` under any strict total order `lt'` extending `<` on `f'`. -/
theorem saddles_preserved_persistence_of_le_by [Nonempty V] (hconn : IsConnectedComplex K)
    {f f' : V → ℝ} (hinj : Function.Injective f) {lt' : V → V → Prop} [IsStrictTotalOrder V lt']
    (hlt' : ∀ {u v : V}, f' u < f' v → lt' u v) {η ε : ℝ} (hηε : η ≤ ε)
    (hbnd : IsEpsBounded K f η f') {s : V} (hs : IsSimplifiedJoinSaddle K f ε s) :
    IsSimplifiedJoinSaddleBy K f' lt' ε s := by
  obtain ⟨w₁, hw₁, w₂, hw₂, hnot12, hpers1, hpers2⟩ := hs
  have hs_node : IsSimplifiedMergeNode K f η s := Or.inr
    (Or.inl ⟨w₁, hw₁, w₂, hw₂, hnot12, lt_of_le_of_lt hηε hpers1, lt_of_le_of_lt hηε hpers2⟩)
  have hf's : f' s = f s := (hbnd s).1 (Or.inl hs_node)
  set m₁ := compMin K f s w₁; set m₂ := compMin K f s w₂
  obtain ⟨hm1_min, hm1s⟩ := isSimplifiedMin_compMin_branch K hinj η hw₁ (lt_of_le_of_lt hηε hpers1)
  obtain ⟨hm2_min, hm2s⟩ := isSimplifiedMin_compMin_branch K hinj η hw₂ (lt_of_le_of_lt hηε hpers2)
  have hm1_lt_s : f m₁ < f s := lt_of_le_of_lt
    (compMin_le K f s w₁ (self_mem_sublevelComp K f s w₁)) ((mem_belowLinkVertices_iff K).mp hw₁).2
  have hm2_lt_s : f m₂ < f s := lt_of_le_of_lt
    (compMin_le K f s w₂ (self_mem_sublevelComp K f s w₂)) ((mem_belowLinkVertices_iff K).mp hw₂).2
  have hf'm1 : f' m₁ = f m₁ := (hbnd m₁).1 (Or.inl (Or.inl hm1_min))
  have hf'm2 : f' m₂ = f m₂ := (hbnd m₂).1 (Or.inl (Or.inl hm2_min))
  have hm1_ne_s : m₁ ≠ s := fun h ↦ absurd (h ▸ hm1_lt_s) (lt_irrefl _)
  have hm2_ne_s : m₂ ≠ s := fun h ↦ absurd (h ▸ hm2_lt_s) (lt_irrefl _)
  obtain ⟨_, w₁', hw₁'_lk, hw₁'_lt, hm1w1'⟩ :=
    (mergeTreeLeBy_preserved_of_isEpsBounded K hconn hinj hlt' hbnd hs_node hm1s).resolve_left
      hm1_ne_s
  obtain ⟨_, w₂', hw₂'_lk, hw₂'_lt, hm2w2'⟩ :=
    (mergeTreeLeBy_preserved_of_isEpsBounded K hconn hinj hlt' hbnd hs_node hm2s).resolve_left
      hm2_ne_s
  have hnot12' : ¬ EdgePathIn K (fun z ↦ lt' z s) w₁' w₂' := fun hw12' ↦
    hnot12 (((pb_compMin_edgePath K f s w₁).trans (edgePath_lt_of_edgePath'By K hconn hinj hlt' hbnd
      hs_node hm1s hm1_lt_s ((hm1w1'.trans hw12').trans hm2w2'.symm))).trans
      (pb_compMin_edgePath K f s w₂).symm)
  have hle1' := compMinBy_le_f K hlt' s w₁' ((mem_sublevelCompBy_iff K).mpr hm1w1'.symm)
  have hle2' := compMinBy_le_f K hlt' s w₂' ((mem_sublevelCompBy_iff K).mpr hm2w2'.symm)
  exact ⟨w₁', (mem_belowLinkVerticesBy_iff K).mpr ⟨hw₁'_lk, hw₁'_lt⟩,
    w₂', (mem_belowLinkVerticesBy_iff K).mpr ⟨hw₂'_lk, hw₂'_lt⟩, hnot12', by linarith, by linarith⟩

/-- Under `IsEpsBounded K f η f'` with `η ≤ ε`, every join saddle of `M_ε(f)` remains a join
saddle of `M_ε(f')`. -/
theorem saddles_preserved_persistence_of_le [Nonempty V] (hconn : IsConnectedComplex K)
    {f f' : V → ℝ} (hinj : Function.Injective f) {η ε : ℝ} (hηε : η ≤ ε)
    (hbnd : IsEpsBounded K f η f') {s : V} (hs : IsSimplifiedJoinSaddle K f ε s) :
    IsSimplifiedJoinSaddle K f' ε s := by
  obtain ⟨w₁, hw₁, w₂, hw₂, hnot12, hpers1, hpers2⟩ := hs
  have hs_node : IsSimplifiedMergeNode K f η s := Or.inr
    (Or.inl ⟨w₁, hw₁, w₂, hw₂, hnot12, lt_of_le_of_lt hηε hpers1, lt_of_le_of_lt hηε hpers2⟩)
  have hf's : f' s = f s := (hbnd s).1 (Or.inl hs_node)
  set m₁ := compMin K f s w₁; set m₂ := compMin K f s w₂
  obtain ⟨hm1_min, hm1s⟩ := isSimplifiedMin_compMin_branch K hinj η hw₁ (lt_of_le_of_lt hηε hpers1)
  obtain ⟨hm2_min, hm2s⟩ := isSimplifiedMin_compMin_branch K hinj η hw₂ (lt_of_le_of_lt hηε hpers2)
  have hm1_lt_s : f m₁ < f s := lt_of_le_of_lt
    (compMin_le K f s w₁ (self_mem_sublevelComp K f s w₁)) ((mem_belowLinkVertices_iff K).mp hw₁).2
  have hm2_lt_s : f m₂ < f s := lt_of_le_of_lt
    (compMin_le K f s w₂ (self_mem_sublevelComp K f s w₂)) ((mem_belowLinkVertices_iff K).mp hw₂).2
  have hf'm1 : f' m₁ = f m₁ := (hbnd m₁).1 (Or.inl (Or.inl hm1_min))
  have hf'm2 : f' m₂ = f m₂ := (hbnd m₂).1 (Or.inl (Or.inl hm2_min))
  have hm1_ne_s : m₁ ≠ s := fun h ↦ absurd (h ▸ hm1_lt_s) (lt_irrefl _)
  have hm2_ne_s : m₂ ≠ s := fun h ↦ absurd (h ▸ hm2_lt_s) (lt_irrefl _)
  obtain ⟨_, w₁', hw₁'_lk, hw₁'_lt, hm1w1'⟩ :=
    (mergeTreeLe_preserved_of_isEpsBounded K hconn hinj hbnd hs_node hm1s).resolve_left hm1_ne_s
  obtain ⟨_, w₂', hw₂'_lk, hw₂'_lt, hm2w2'⟩ :=
    (mergeTreeLe_preserved_of_isEpsBounded K hconn hinj hbnd hs_node hm2s).resolve_left hm2_ne_s
  have hnot12' : ¬ EdgePathIn K (fun z ↦ f' z < f' s) w₁' w₂' := fun hw12' ↦
    hnot12 (((pb_compMin_edgePath K f s w₁).trans (edgePath_lt_of_edgePath' K hconn hinj hbnd
      hs_node hm1s hm1_lt_s ((hm1w1'.trans hw12').trans hm2w2'.symm))).trans
      (pb_compMin_edgePath K f s w₂).symm)
  have hle1' := compMin_le K f' s w₁' ((mem_sublevelComp_iff K).mpr hm1w1'.symm)
  have hle2' := compMin_le K f' s w₂' ((mem_sublevelComp_iff K).mpr hm2w2'.symm)
  exact ⟨w₁', (mem_belowLinkVertices_iff K).mpr ⟨hw₁'_lk, hw₁'_lt⟩,
    w₂', (mem_belowLinkVertices_iff K).mpr ⟨hw₂'_lk, hw₂'_lt⟩, hnot12', by linarith, by linarith⟩

/-- Under `IsEpsBounded K f η f'`, every join saddle of `M_η(f)` remains a join saddle of `M_η`
under any strict total order `lt'` extending `<` on `f'`. -/
theorem saddles_preserved_persistence_by [Nonempty V] (hconn : IsConnectedComplex K)
    {f f' : V → ℝ} (hinj : Function.Injective f) {lt' : V → V → Prop} [IsStrictTotalOrder V lt']
    (hlt' : ∀ {u v : V}, f' u < f' v → lt' u v) {η : ℝ} (hbnd : IsEpsBounded K f η f')
    {s : V} (hs : IsSimplifiedJoinSaddle K f η s) : IsSimplifiedJoinSaddleBy K f' lt' η s :=
  saddles_preserved_persistence_of_le_by K hconn hinj hlt' le_rfl hbnd hs

/-- Dual of `saddles_preserved_persistence_by` for split saddles under `lt'`. -/
theorem splitSaddles_preserved_persistence_by [Nonempty V] (hconn : IsConnectedComplex K)
    {f f' : V → ℝ} (hinj : Function.Injective f) {lt' : V → V → Prop} [IsStrictTotalOrder V lt']
    (hlt' : ∀ {u v : V}, f' u < f' v → lt' u v) {η : ℝ} (hbnd : IsEpsBounded K f η f')
    {s : V} (hs : IsSimplifiedSplitSaddle K f η s) : IsSimplifiedSplitSaddleBy K f' lt' η s :=
  saddles_preserved_persistence_by K hconn (f' := fun z ↦ -f' z) (lt' := fun u v ↦ lt' v u)
    (fun _ _ h ↦ hinj (neg_inj.mp h)) (fun h ↦ hlt' (neg_lt_neg_iff.mp h))
    (isEpsBounded_neg K hbnd) hs

/-- Under `IsEpsBounded K f η f'`, every join saddle of `M_η(f)` remains a join saddle of
`M_η(f')`. -/
theorem saddles_preserved_persistence [Nonempty V] (hconn : IsConnectedComplex K)
    {f f' : V → ℝ} (hinj : Function.Injective f) {η : ℝ} (hbnd : IsEpsBounded K f η f')
    {s : V} (hs : IsSimplifiedJoinSaddle K f η s) : IsSimplifiedJoinSaddle K f' η s :=
  saddles_preserved_persistence_of_le K hconn hinj le_rfl hbnd hs

/-- Dual of `saddles_preserved_persistence`: under `IsEpsBounded K f η f'`, every split saddle
of `M_η(-f)` remains a split saddle of `M_η(-f')`. -/
theorem splitSaddles_preserved_persistence [Nonempty V] (hconn : IsConnectedComplex K)
    {f f' : V → ℝ} (hinj : Function.Injective f) {η : ℝ} (hbnd : IsEpsBounded K f η f')
    {s : V} (hs : IsSimplifiedSplitSaddle K f η s) : IsSimplifiedSplitSaddle K f' η s :=
  saddles_preserved_persistence K hconn (fun _ _ h ↦ hinj (neg_inj.mp h))
    (isEpsBounded_neg K hbnd) hs

/-- Topological path persistence bound under strict total order `lt` extending `<` on `f`. -/
theorem minPersistenceBy_path_lower_bound [Nonempty V] {f : V → ℝ} {lt : V → V → Prop}
    [IsStrictTotalOrder V lt] (hlt : ∀ {u v : V}, f u < f v → lt u v) {m₁ m₂ : V}
    (hm₂ : lt m₂ m₁) (p : Path (vertex K m₁) (vertex K m₂)) :
    ∃ t₀ : unitInterval, (∀ t : unitInterval, plExtension K f (p t) ≤ plExtension K f (p t₀)) ∧
      minPersistenceBy K f lt m₁ ≤ plExtension K f (p t₀) - f m₁ := by
  obtain ⟨t₀, _, ht₀_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    ((continuous_plExtension K f).comp p.continuous).continuousOn
  have hmax : ∀ t : unitInterval, plExtension K f (p t) ≤ plExtension K f (p t₀) :=
    fun t ↦ ht₀_max (Set.mem_univ t)
  have hpath := edgePath_of_joinedIn_sublevel K ⟨p, fun t ↦ (mem_sublevelSet_iff K).mpr (hmax t)⟩
  have hm₁_mem : f m₁ ≤ plExtension K f (p t₀) := by simpa using hmax 0
  obtain ⟨s, hs_le, _, _, hpath_s⟩ :=
    exists_max_rel_on_edgePath K (lt := lt) (P := fun z ↦ f z ≤ plExtension K f (p t₀))
      hm₁_mem hpath
  exact ⟨t₀, hmax, le_trans (minPersistenceBy_le_of_edgePath K hlt hm₂ hpath_s) (by linarith)⟩

/-- Topological path persistence bound: along any continuous path `p` in `Realization K` from a
vertex `m₁` to a strictly lower vertex `m₂` (`f m₂ < f m₁`), the path maximum `f (p t₀)` satisfies
`minPersistence K f m₁ ≤ f (p t₀) - f m₁`. -/
theorem minPersistence_path_lower_bound [Nonempty V] {f : V → ℝ} {m₁ m₂ : V}
    (hm₂ : f m₂ < f m₁) (p : Path (vertex K m₁) (vertex K m₂)) :
    ∃ t₀ : unitInterval, (∀ t : unitInterval, plExtension K f (p t) ≤ plExtension K f (p t₀)) ∧
      minPersistence K f m₁ ≤ plExtension K f (p t₀) - f m₁ := by
  obtain ⟨t₀, _, ht₀_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    ((continuous_plExtension K f).comp p.continuous).continuousOn
  have hmax : ∀ t : unitInterval, plExtension K f (p t) ≤ plExtension K f (p t₀) :=
    fun t ↦ ht₀_max (Set.mem_univ t)
  have hpath := edgePath_of_joinedIn_sublevel K ⟨p, fun t ↦ (mem_sublevelSet_iff K).mpr (hmax t)⟩
  obtain ⟨s, _, _, _, hpath_s⟩ := exists_max_on_edgePath K f (by simpa using hmax 0) hpath
  exact ⟨t₀, hmax, by linarith [minPersistence_le_of_edgePath K hm₂ hpath_s]⟩

private lemma isSimplifiedMin_compMin_of_in_comp [Nonempty V] {f : V → ℝ}
    (hinj : Function.Injective f) {η : ℝ} {a b w : V} (ha : IsSimplifiedMergeNode K f η a)
    (hab : f a < f b) (hw : w ∈ belowLinkVertices K f b)
    (haw : JoinedIn (strictSublevelSet K f (f b)) (vertex K a) (vertex K w)) :
    IsSimplifiedMin K f η (compMin K f b w) := by
  have haw_p := edgePath_of_joinedIn_strictSublevel K haw
  have hle := compMin_le K f b w ((mem_sublevelComp_iff K).mpr haw_p.symm)
  by_cases hma : compMin K f b w = a
  · rcases ha with ha_min | ha_sad | ha_max
    · exact hma ▸ ha_min
    · obtain ⟨v, hv, _⟩ := ha_sad
      exact absurd ((mem_belowLinkVertices_iff K).mp hv).2 (not_lt_of_gt
        ((hma ▸ isLocalMin_compMin K hinj ((mem_belowLinkVertices_iff K).mp hw).2) v
          ((mem_belowLinkVertices_iff K).mp hv).1))
    · exact absurd (lt_of_lt_of_le hab (ha_max b)) (lt_irrefl _)
  · have ham_p : EdgePathIn K (fun z ↦ f z < f b) a (compMin K f b w) :=
      haw_p.trans (pb_compMin_edgePath K f b w)
    exact isSimplifiedMin_compMin_of_mergeNode K hinj ha hab hw
      (ham_p.trans (pb_compMin_edgePath K f b w).symm) fun _ ↦
        ⟨_, edgePath_mono K (fun _ hz ↦ le_of_lt hz) ham_p, lt_of_le_of_ne hle fun h ↦ hma (hinj h)⟩

private lemma false_positive_persistence_le_of_not_mergeNode_by [Nonempty V]
    (hconn : IsConnectedComplex K) {f f' : V → ℝ} (hinj : Function.Injective f)
    {lt' : V → V → Prop} [IsStrictTotalOrder V lt'] (hlt' : ∀ {u v : V}, f' u < f' v → lt' u v)
    {η ξ : ℝ} (hη_nn : 0 ≤ η) (hbnd : IsEpsBounded K f η f') (herr : ∀ x, |f' x - f x| ≤ ξ)
    (hη : η < f (globalMax f) - f (globalMin f)) {m : V}
    (hm_not : ¬ IsSimplifiedMergeNode K f η m) : minPersistenceBy K f' lt' m ≤ η + 2 * ξ := by
  classical
  have hm_lt_max := pb_plExtension_lt_globalMax_of_ne K hinj m
    fun h ↦ hm_not (h ▸ isSimplifiedMergeNode_globalMax K f η)
  obtain ⟨a, b, hm_reg⟩ := exists_inSimplifiedMergeRegion K hconn hinj hη hm_lt_max
  have hm_lt_b : f m < f b := by simpa using hm_reg.lt_upper
  have hm_bnd : (f a < f m → f a < f' m) ∧ (f m ≤ f a → f m ≤ f' m) := by
    by_cases hm_node : IsSimplifiedContourTreeNode K f η m
    · rw [(hbnd m).1 hm_node]; exact ⟨fun h ↦ h, fun _ ↦ le_rfl⟩
    · have hs := (hbnd m).2 hm_node; dsimp only at hs
      rw [simplifiedMergeEdge_eq_of_inRegion K hinj hm_reg] at hs; exact ⟨hs.2.2.1, hs.2.2.2.1⟩
  have hf'm_ge : f m - ξ ≤ f' m := by linarith [(abs_sub_le_iff.mp (herr m)).2]
  obtain ⟨hb_node, _, w_b, hw_b, hmw_b⟩ := (mem_mergeNodeAncestors_iff K).mp hm_reg.2.1
  set m₂ := compMin K f b w_b
  have hpath_mw := edgePath_of_joinedIn_strictSublevel K hmw_b
  have hm2_le_m := compMin_le K f b w_b ((mem_sublevelComp_iff K).mpr hpath_mw.symm)
  have hpath_mm2 := hpath_mw.trans (pb_compMin_edgePath K f b w_b)
  have path_bound : ∀ {s m₀ : V}, f' m₀ < f' m → f s - f m ≤ η →
      EdgePathIn K (fun z ↦ f z ≤ f s) m m₀ → minPersistenceBy K f' lt' m ≤ η + 2 * ξ := by
    intro s m₀ hm0' hsm hpath
    have hm_le_s : f m ≤ f s := by
      cases hpath using Relation.ReflTransGen.head_induction_on with
      | refl => exact absurd hm0' (lt_irrefl _)
      | @head _ _ h _ => exact h.1
    have hle : f' m ≤ f s + ξ := by linarith [(abs_sub_le_iff.mp (herr m)).1]
    obtain ⟨s', hs'_le, _, _, hpath_s'⟩ :=
      exists_max_rel_on_edgePath K (lt := lt') (P := fun z ↦ f' z ≤ f s + ξ) hle
        (edgePath_mono K (fun z hz ↦ by linarith [(abs_sub_le_iff.mp (herr z)).1]) hpath)
    have hpers := minPersistenceBy_le_of_edgePath K (f := f') (lt := lt') (fun {_ _} h ↦ hlt' h)
      (hlt' hm0') hpath_s'
    linarith
  rcases hm_reg.2.2.2 with ⟨w, hw, hmw, haw⟩ | ⟨hno, _⟩
  · have hm2_eq :=
      compMin_congr K hinj (edgePath_of_joinedIn_strictSublevel K (hmw_b.symm.trans hmw))
    have hm2_le_a : f m₂ ≤ f a := by
      change f (compMin K f b w_b) ≤ f a; rw [hm2_eq]; exact compMin_le K f b w
        ((mem_sublevelComp_iff K).mpr (edgePath_of_joinedIn_strictSublevel K haw).symm)
    have hm2_min : IsSimplifiedMin K f η m₂ := by
      change IsSimplifiedMin K f η (compMin K f b w_b); rw [hm2_eq]
      exact isSimplifiedMin_compMin_of_in_comp K hinj hm_reg.1.1 hm_reg.1.lt hw haw
    have hf'm2 : f' m₂ = f m₂ := (hbnd m₂).1 (Or.inl (Or.inl hm2_min))
    have hm2_lt_m : f m₂ < f m := lt_of_le_of_ne hm2_le_m fun h ↦ hm_not ((hinj h) ▸ Or.inl hm2_min)
    have hf'm2_lt : f' m₂ < f' m := by
      rcases lt_or_ge (f a) (f m) with ham | hma
      · exact lt_of_le_of_lt (hf'm2 ▸ hm2_le_a) (hm_bnd.1 ham)
      · exact lt_of_lt_of_le (hf'm2 ▸ hm2_lt_m) (hm_bnd.2 hma)
    obtain ⟨s, hm_le_s, _, hs_lt_b, hpath_s, hs_min⟩ :=
      exists_min_bottleneck_vertex K Finset.univ (fun _ ↦ Finset.mem_univ _) hm_lt_b hpath_mm2
    have hs_sub : f s - f m ≤ η := by
      by_cases hms_eq : m = s
      · rw [← hms_eq, sub_self]; exact hη_nn
      · have hm_lt_s : f m < f s := lt_of_le_of_ne hm_le_s fun h ↦ hms_eq (hinj h)
        obtain ⟨u₁, hu₁, u₂, hu₂, hmu1, hm2u2, hnotu12⟩ := exists_split_at_min_maxVertex K hinj
          hm_lt_s (lt_trans hm2_lt_m hm_lt_s) hs_lt_b hpath_s fun s' hms' _ hs'b hp ↦
            hs_min s' hms' (le_trans hm2_lt_m.le hms') hs'b hp
        have h1 := compMin_le K f s u₁ ((mem_sublevelComp_iff K).mpr hmu1.symm)
        have h2 := compMin_le K f s u₂ ((mem_sublevelComp_iff K).mpr hm2u2.symm)
        by_contra hgt
        exact absurd (lt_of_lt_of_le hs_lt_b (hm_reg.2.2.1 s ((mem_mergeNodeAncestors_iff K).mpr
          ⟨Or.inr (Or.inl ⟨u₁, hu₁, u₂, hu₂, hnotu12,
            by linarith [not_le.mp hgt], by linarith [not_le.mp hgt]⟩),
            by simpa using hm_lt_s, u₁, hu₁,
            joinedIn_strictSublevel_of_edgePath K hm_lt_s hmu1⟩))) (lt_irrefl _)
    exact path_bound hf'm2_lt hs_sub hpath_s
  · have hb_sub_m2 : f b - f m₂ ≤ η := by_contra fun hgt ↦ by
      obtain ⟨hm2_min, hm2_mt⟩ := isSimplifiedMin_compMin_branch K hinj η hw_b (not_le.mp hgt)
      obtain ⟨a', ha', hm2a'⟩ := exists_isSimplifiedMergeEdge_between K hinj (Or.inl hm2_min)
        hb_node hm2_mt (lt_of_le_of_lt hm2_le_m hm_lt_b)
      exact hno a' ha' ⟨w_b, hw_b, hmw_b, joinedIn_strictSublevel_of_edgePath K ha'.lt
        ((edgePath_mono K (fun _ hz ↦ lt_of_le_of_lt hz ha'.lt)
          (pb_mergeTreeLe_edgePath K hinj hm2a')).symm.trans (pb_compMin_edgePath K f b w_b).symm)⟩
    have hb_sub_m : f b - f m ≤ η := by linarith
    have hex_wit : ∃ m₀ : V, IsSimplifiedMin K f η m₀ ∧ MergeTreeLe K f m₀ b ∧ f' m₀ < f' m := by
      rcases lt_or_ge (f a) (f m) with ham | hma
      · have haf'm := hm_bnd.1 ham
        rcases hm_reg.1.1 with ha_min | ha_sad | ha_max
        · exact ⟨a, ha_min, hm_reg.1.2.2.1,
            by rw [(hbnd a).1 (Or.inl (Or.inl ha_min))]; exact haf'm⟩
        · obtain ⟨u, hu, _, _, _, hp, _⟩ := ha_sad
          obtain ⟨hm0_min, hm0_a⟩ := isSimplifiedMin_compMin_branch K hinj η hu hp
          have hm0_lt_a : f (compMin K f a u) < f a := lt_of_le_of_lt
            (compMin_le K f a u (self_mem_sublevelComp K f a u))
            ((mem_belowLinkVertices_iff K).mp hu).2
          exact ⟨_, hm0_min, mergeTreeLe_trans K hm0_a hm_reg.1.2.2.1,
            by rw [(hbnd _).1 (Or.inl (Or.inl hm0_min))]; exact lt_trans hm0_lt_a haf'm⟩
        · exact absurd (lt_of_lt_of_le hm_reg.1.lt (ha_max b)) (lt_irrefl _)
      · have hbf'm : f b - η ≤ f' m := by linarith [hm_bnd.2 hma]
        rcases hb_node with hb_min | hb_sad | hb_max
        · obtain ⟨_, w_a, hw_a_lk, hw_a_lt, _⟩ := hm_reg.1.2.2.1.resolve_left hm_reg.1.2.2.2.1
          exact absurd hw_a_lt (not_lt_of_gt (hb_min.1 w_a hw_a_lk))
        · obtain ⟨w₁, hw₁, _, _, _, hp1, _⟩ := hb_sad
          obtain ⟨hm0_min, hm0_b⟩ := isSimplifiedMin_compMin_branch K hinj η hw₁ hp1
          exact ⟨_, hm0_min, hm0_b, by rw [(hbnd _).1 (Or.inl (Or.inl hm0_min))]; linarith⟩
        · have hb_eq : b = globalMax f := ((globalMax_eq_iff hinj b).mpr hb_max).symm
          have hm0_min : IsSimplifiedMin K f η (globalMin f) :=
            ⟨isLocalMin_of_isGlobalMin K hinj (isGlobalMin_globalMin f),
              by rw [minPersistence_def, elderDeath_globalMin K hinj]; exact hη⟩
          exact ⟨_, hm0_min, mergeTreeLe_globalMax K hconn hinj hb_max (globalMin f), by
            rw [(hbnd _).1 (Or.inl (Or.inl hm0_min))]; linarith [hb_eq ▸ hbf'm]⟩
    obtain ⟨m₀, _, hm0_b, hm0'⟩ := hex_wit
    exact path_bound hm0' hb_sub_m ((pb_mergeTreeLe_edgePath K hinj hm_reg.mergeTreeLe).trans
      (pb_mergeTreeLe_edgePath K hinj hm0_b).symm)

private lemma false_positive_persistence_le_of_not_mergeNode [Nonempty V]
    (hconn : IsConnectedComplex K) {f f' : V → ℝ} (hinj : Function.Injective f)
    {η ξ : ℝ} (hη_nn : 0 ≤ η) (hbnd : IsEpsBounded K f η f') (herr : ∀ x, |f' x - f x| ≤ ξ)
    (hη : η < f (globalMax f) - f (globalMin f)) {m : V}
    (hm_not : ¬ IsSimplifiedMergeNode K f η m) : minPersistence K f' m ≤ η + 2 * ξ := by
  classical
  have hm_lt_max := pb_plExtension_lt_globalMax_of_ne K hinj m
    fun h ↦ hm_not (h ▸ isSimplifiedMergeNode_globalMax K f η)
  obtain ⟨a, b, hm_reg⟩ := exists_inSimplifiedMergeRegion K hconn hinj hη hm_lt_max
  have hm_lt_b : f m < f b := by simpa using hm_reg.lt_upper
  have hm_bnd : (f a < f m → f a < f' m) ∧ (f m ≤ f a → f m ≤ f' m) := by
    by_cases hm_node : IsSimplifiedContourTreeNode K f η m
    · rw [(hbnd m).1 hm_node]; exact ⟨fun h ↦ h, fun _ ↦ le_rfl⟩
    · have hs := (hbnd m).2 hm_node; dsimp only at hs
      rw [simplifiedMergeEdge_eq_of_inRegion K hinj hm_reg] at hs; exact ⟨hs.2.2.1, hs.2.2.2.1⟩
  have hf'm_ge : f m - ξ ≤ f' m := by linarith [(abs_sub_le_iff.mp (herr m)).2]
  obtain ⟨hb_node, _, w_b, hw_b, hmw_b⟩ := (mem_mergeNodeAncestors_iff K).mp hm_reg.2.1
  set m₂ := compMin K f b w_b
  have hpath_mw := edgePath_of_joinedIn_strictSublevel K hmw_b
  have hm2_le_m := compMin_le K f b w_b ((mem_sublevelComp_iff K).mpr hpath_mw.symm)
  have hpath_mm2 := hpath_mw.trans (pb_compMin_edgePath K f b w_b)
  have path_bound : ∀ {s m₀ : V}, f' m₀ < f' m → f s - f m ≤ η →
      EdgePathIn K (fun z ↦ f z ≤ f s) m m₀ → minPersistence K f' m ≤ η + 2 * ξ := by
    intro s m₀ hm0' hsm hpath
    have hm_le_s : f m ≤ f s := by
      cases hpath using Relation.ReflTransGen.head_induction_on with
      | refl => exact absurd hm0' (lt_irrefl _)
      | @head _ _ h _ => exact h.1
    have hle : (fun z ↦ f' z ≤ f s + ξ) m := by linarith [(abs_sub_le_iff.mp (herr m)).1]
    obtain ⟨s', hs'_le, _, _, hpath_s'⟩ :=
      @exists_max_on_edgePath V K _ f' (fun z ↦ f' z ≤ f s + ξ) m m₀ hle
        (edgePath_mono K (fun z hz ↦ by linarith [(abs_sub_le_iff.mp (herr z)).1]) hpath)
    have hpers := minPersistence_le_of_edgePath K hm0' hpath_s'; linarith
  rcases hm_reg.2.2.2 with ⟨w, hw, hmw, haw⟩ | ⟨hno, _⟩
  · have hm2_eq :=
      compMin_congr K hinj (edgePath_of_joinedIn_strictSublevel K (hmw_b.symm.trans hmw))
    have hm2_le_a : f m₂ ≤ f a := by
      change f (compMin K f b w_b) ≤ f a; rw [hm2_eq]; exact compMin_le K f b w
        ((mem_sublevelComp_iff K).mpr (edgePath_of_joinedIn_strictSublevel K haw).symm)
    have hm2_min : IsSimplifiedMin K f η m₂ := by
      change IsSimplifiedMin K f η (compMin K f b w_b); rw [hm2_eq]
      exact isSimplifiedMin_compMin_of_in_comp K hinj hm_reg.1.1 hm_reg.1.lt hw haw
    have hf'm2 : f' m₂ = f m₂ := (hbnd m₂).1 (Or.inl (Or.inl hm2_min))
    have hm2_lt_m : f m₂ < f m := lt_of_le_of_ne hm2_le_m fun h ↦ hm_not ((hinj h) ▸ Or.inl hm2_min)
    have hf'm2_lt : f' m₂ < f' m := by
      rcases lt_or_ge (f a) (f m) with ham | hma
      · exact lt_of_le_of_lt (hf'm2 ▸ hm2_le_a) (hm_bnd.1 ham)
      · exact lt_of_lt_of_le (hf'm2 ▸ hm2_lt_m) (hm_bnd.2 hma)
    obtain ⟨s, hm_le_s, _, hs_lt_b, hpath_s, hs_min⟩ :=
      exists_min_bottleneck_vertex K Finset.univ (fun _ ↦ Finset.mem_univ _) hm_lt_b hpath_mm2
    have hs_sub : f s - f m ≤ η := by
      by_cases hms_eq : m = s
      · rw [← hms_eq, sub_self]; exact hη_nn
      · have hm_lt_s : f m < f s := lt_of_le_of_ne hm_le_s fun h ↦ hms_eq (hinj h)
        obtain ⟨u₁, hu₁, u₂, hu₂, hmu1, hm2u2, hnotu12⟩ := exists_split_at_min_maxVertex K hinj
          hm_lt_s (lt_trans hm2_lt_m hm_lt_s) hs_lt_b hpath_s fun s' hms' _ hs'b hp ↦
            hs_min s' hms' (le_trans hm2_lt_m.le hms') hs'b hp
        have h1 := compMin_le K f s u₁ ((mem_sublevelComp_iff K).mpr hmu1.symm)
        have h2 := compMin_le K f s u₂ ((mem_sublevelComp_iff K).mpr hm2u2.symm)
        by_contra hgt
        exact absurd (lt_of_lt_of_le hs_lt_b (hm_reg.2.2.1 s ((mem_mergeNodeAncestors_iff K).mpr
          ⟨Or.inr (Or.inl ⟨u₁, hu₁, u₂, hu₂, hnotu12,
            by linarith [not_le.mp hgt], by linarith [not_le.mp hgt]⟩),
            by simpa using hm_lt_s, u₁, hu₁,
            joinedIn_strictSublevel_of_edgePath K hm_lt_s hmu1⟩))) (lt_irrefl _)
    exact path_bound hf'm2_lt hs_sub hpath_s
  · have hb_sub_m2 : f b - f m₂ ≤ η := by_contra fun hgt ↦ by
      obtain ⟨hm2_min, hm2_mt⟩ := isSimplifiedMin_compMin_branch K hinj η hw_b (not_le.mp hgt)
      obtain ⟨a', ha', hm2a'⟩ := exists_isSimplifiedMergeEdge_between K hinj (Or.inl hm2_min)
        hb_node hm2_mt (lt_of_le_of_lt hm2_le_m hm_lt_b)
      exact hno a' ha' ⟨w_b, hw_b, hmw_b, joinedIn_strictSublevel_of_edgePath K ha'.lt
        ((edgePath_mono K (fun _ hz ↦ lt_of_le_of_lt hz ha'.lt)
          (pb_mergeTreeLe_edgePath K hinj hm2a')).symm.trans (pb_compMin_edgePath K f b w_b).symm)⟩
    have hb_sub_m : f b - f m ≤ η := by linarith
    have hex_wit : ∃ m₀ : V, IsSimplifiedMin K f η m₀ ∧ MergeTreeLe K f m₀ b ∧ f' m₀ < f' m := by
      rcases lt_or_ge (f a) (f m) with ham | hma
      · have haf'm := hm_bnd.1 ham
        rcases hm_reg.1.1 with ha_min | ha_sad | ha_max
        · exact ⟨a, ha_min, hm_reg.1.2.2.1,
            by rw [(hbnd a).1 (Or.inl (Or.inl ha_min))]; exact haf'm⟩
        · obtain ⟨u, hu, _, _, _, hp, _⟩ := ha_sad
          obtain ⟨hm0_min, hm0_a⟩ := isSimplifiedMin_compMin_branch K hinj η hu hp
          have hm0_lt_a : f (compMin K f a u) < f a := lt_of_le_of_lt
            (compMin_le K f a u (self_mem_sublevelComp K f a u))
            ((mem_belowLinkVertices_iff K).mp hu).2
          exact ⟨_, hm0_min, mergeTreeLe_trans K hm0_a hm_reg.1.2.2.1,
            by rw [(hbnd _).1 (Or.inl (Or.inl hm0_min))]; exact lt_trans hm0_lt_a haf'm⟩
        · exact absurd (lt_of_lt_of_le hm_reg.1.lt (ha_max b)) (lt_irrefl _)
      · have hbf'm : f b - η ≤ f' m := by linarith [hm_bnd.2 hma]
        rcases hb_node with hb_min | hb_sad | hb_max
        · obtain ⟨_, w_a, hw_a_lk, hw_a_lt, _⟩ := hm_reg.1.2.2.1.resolve_left hm_reg.1.2.2.2.1
          exact absurd hw_a_lt (not_lt_of_gt (hb_min.1 w_a hw_a_lk))
        · obtain ⟨w₁, hw₁, _, _, _, hp1, _⟩ := hb_sad
          obtain ⟨hm0_min, hm0_b⟩ := isSimplifiedMin_compMin_branch K hinj η hw₁ hp1
          exact ⟨_, hm0_min, hm0_b, by rw [(hbnd _).1 (Or.inl (Or.inl hm0_min))]; linarith⟩
        · have hb_eq : b = globalMax f := ((globalMax_eq_iff hinj b).mpr hb_max).symm
          have hm0_min : IsSimplifiedMin K f η (globalMin f) :=
            ⟨isLocalMin_of_isGlobalMin K hinj (isGlobalMin_globalMin f),
              by rw [minPersistence_def, elderDeath_globalMin K hinj]; exact hη⟩
          exact ⟨_, hm0_min, mergeTreeLe_globalMax K hconn hinj hb_max (globalMin f), by
            rw [(hbnd _).1 (Or.inl (Or.inl hm0_min))]; linarith [hb_eq ▸ hbf'm]⟩
    obtain ⟨m₀, _, hm0_b, hm0'⟩ := hex_wit
    exact path_bound hm0' hb_sub_m ((pb_mergeTreeLe_edgePath K hinj hm_reg.mergeTreeLe).trans
      (pb_mergeTreeLe_edgePath K hinj hm0_b).symm)

/-- Under `IsEpsBounded K f η f'` with `0 ≤ η` and `|f' x - f x| ≤ ξ`, any vertex `m` that is not
a node of `T_η(f)` has persistence at most `η + 2ξ` under any strict total order `lt'` extending
`<` on `f'`. -/
theorem false_positive_persistence_le_by [Nonempty V] (hconn : IsConnectedComplex K)
    {f f' : V → ℝ} (hinj : Function.Injective f) {lt' : V → V → Prop} [IsStrictTotalOrder V lt']
    (hlt' : ∀ {u v : V}, f' u < f' v → lt' u v) {η ξ : ℝ} (hη_nn : 0 ≤ η)
    (hbnd : IsEpsBounded K f η f') (herr : ∀ x, |f' x - f x| ≤ ξ)
    (hη : η < f (globalMax f) - f (globalMin f)) {m : V}
    (hm_not : ¬ IsSimplifiedContourTreeNode K f η m) : minPersistenceBy K f' lt' m ≤ η + 2 * ξ :=
  false_positive_persistence_le_of_not_mergeNode_by K hconn hinj hlt' hη_nn hbnd herr hη
    fun h ↦ hm_not (Or.inl h)

/-- Under `IsEpsBounded K f η f'` with `0 ≤ η` and `|f' x - f x| ≤ ξ`, any vertex `m` that is not
a node of `T_η(f)` has persistence at most `η + 2ξ` in `f'`. -/
theorem false_positive_persistence_le [Nonempty V] (hconn : IsConnectedComplex K)
    {f f' : V → ℝ} (hinj : Function.Injective f) {η ξ : ℝ} (hη_nn : 0 ≤ η)
    (hbnd : IsEpsBounded K f η f') (herr : ∀ x, |f' x - f x| ≤ ξ)
    (hη : η < f (globalMax f) - f (globalMin f)) {m : V}
    (hm_not : ¬ IsSimplifiedContourTreeNode K f η m) : minPersistence K f' m ≤ η + 2 * ξ :=
  false_positive_persistence_le_of_not_mergeNode K hconn hinj hη_nn hbnd herr hη
    fun h ↦ hm_not (Or.inl h)

private lemma exists_linkVertex_of_ne (hconn : IsConnectedComplex K) {u v : V} (hne : u ≠ v) :
    (linkVertices K u).Nonempty := by
  have hpath := hconn u v
  induction hpath using Relation.ReflTransGen.head_induction_on with
  | refl => exact absurd rfl hne
  | @head a b hab _ ih =>
    exact if hba : b = a then hba ▸ ih (hba ▸ hne)
      else ⟨b, (mem_linkVertices_iff K).mpr ⟨hba, hab.2.2⟩⟩

/-- Strong false-positive persistence bound for `η = ε - 2ξ` under any strict total order `lt'`
extending `<` on `f'`: any local minimum `m` of `(K, lt')` that is not a surviving minimum of
`M_ε(f)` has persistence at most `ε`, without assuming injectivity of `f'`. -/
theorem minPersistenceBy_le_of_not_simplifiedMin [Nonempty V] (hconn : IsConnectedComplex K)
    {f f' : V → ℝ} (hinj : Function.Injective f) {lt' : V → V → Prop} [IsStrictTotalOrder V lt']
    (hlt' : ∀ {u v : V}, f' u < f' v → lt' u v)
    {ξ ε η : ℝ} (hξ : 0 ≤ ξ) (h2ξ : 2 * ξ ≤ ε) (hη_eq : η = ε - 2 * ξ)
    (hε : ε < f (globalMax f) - f (globalMin f)) (hbnd : IsEpsBounded K f η f')
    (herr : ∀ x, |f' x - f x| ≤ ξ) {m : V} (hm' : IsLocalMinBy K lt' m)
    (hm_not : ¬ IsSimplifiedMin K f ε m) : minPersistenceBy K f' lt' m ≤ ε := by
  have hη_nn : 0 ≤ η := by linarith
  have hη : η < f (globalMax f) - f (globalMin f) := by linarith
  by_cases hm_merge : IsSimplifiedMergeNode K f η m
  · rcases hm_merge with hm_min | hm_sad | hm_max
    · obtain ⟨_, hdeath⟩ :=
        simplifiedMin_preserved_of_isEpsBoundedBy K hconn hinj hlt' hη_nn hbnd hm_min
      have hs_node : IsSimplifiedMergeNode K f η (elderDeath K f m) :=
        if hmin : m = globalMin f then by
          rw [hmin, elderDeath_globalMin K hinj]; exact isSimplifiedMergeNode_globalMax K f η
        else (elderDeath_witness_of_ne_globalMin K hconn hinj hm_min hmin).2.1
      change f' (elderDeathBy K lt' m) - f' m ≤ ε
      rw [hdeath, (hbnd (elderDeath K f m)).1 (Or.inl hs_node),
        (hbnd m).1 (Or.inl (Or.inl hm_min))]
      exact not_lt.mp fun hlt ↦ hm_not ⟨hm_min.1, hlt⟩
    · obtain ⟨w₁, hw₁, _⟩ := saddles_preserved_persistence_by K hconn hinj hlt' hbnd hm_sad
      have hw1_lk := (mem_belowLinkVerticesBy_iff K).mp hw₁
      exact False.elim (asymm_of lt' hw1_lk.2 (hm' w₁ hw1_lk.1))
    · have hm_eq : m = globalMax f := ((globalMax_eq_iff hinj m).mpr hm_max).symm
      obtain ⟨w, hw⟩ := exists_linkVertex_of_ne K hconn fun (h : m = globalMin f) ↦
        lt_irrefl (0 : ℝ) (by rw [← hm_eq, h, sub_self] at hε; linarith)
      have hw_ne_max : w ≠ globalMaxBy lt' := by
        rw [globalMaxBy_eq_of_isEpsBounded K hconn hinj hlt' hη hbnd, ← hm_eq]
        exact ((mem_linkVertices_iff K).mp hw).1
      have hw_lt' : lt' w m := by
        rw [hm_eq, ← globalMaxBy_eq_of_isEpsBounded K hconn hinj hlt' hη hbnd]
        exact (trichotomous_of lt' w (globalMaxBy lt')).resolve_right
          (Or.rec hw_ne_max (isGlobalMaxBy_globalMaxBy lt' w))
      exact False.elim (asymm_of lt' hw_lt' (hm' w hw))
  · linarith [false_positive_persistence_le_of_not_mergeNode_by K hconn hinj hlt' hη_nn hbnd herr hη
      hm_merge]

/-- Strong false-positive persistence bound for `η = ε - 2ξ`: any local minimum `m` of `f'`
that is not a surviving minimum of `M_ε(f)` has persistence at most `ε` in `f'`. -/
theorem minPersistence_le_of_not_simplifiedMin [Nonempty V] (hconn : IsConnectedComplex K)
    {f f' : V → ℝ} (hinj : Function.Injective f) (hinj' : Function.Injective f')
    {ξ ε η : ℝ} (hξ : 0 ≤ ξ) (h2ξ : 2 * ξ ≤ ε) (hη_eq : η = ε - 2 * ξ)
    (hε : ε < f (globalMax f) - f (globalMin f)) (hbnd : IsEpsBounded K f η f')
    (herr : ∀ x, |f' x - f x| ≤ ξ) {m : V} (hm' : IsLocalMin K f' m)
    (hm_not : ¬ IsSimplifiedMin K f ε m) : minPersistence K f' m ≤ ε := by
  have := isStrictTotalOrder_lt_of_injective hinj'
  rw [← minPersistenceBy_eq_minPersistence K hinj']
  exact minPersistenceBy_le_of_not_simplifiedMin K hconn hinj (lt' := fun u v ↦ f' u < f' v)
    (fun h ↦ h) hξ h2ξ hη_eq hε hbnd herr hm' hm_not

end SupportingPersistenceLemmas

end Papers.arxiv_2610_12371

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

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.RelClasses
public import Mathlib.Topology.Connected.PathConnected
public import Papers.arxiv_2610_12371.ContourTree
public import Papers.arxiv_2610_12371.ContourTreeBounds
public import Papers.arxiv_2610_12371.MergeTree
public import Papers.arxiv_2610_12371.PersistenceBounds
public import Papers.arxiv_2610_12371.PersistenceDiagram
public import Papers.arxiv_2610_12371.Quantization
public import Papers.arxiv_2610_12371.SimplifiedMergeTree
public import Papers.arxiv_2610_12371.SimulationOfSimplicity
public import Papers.arxiv_2610_12371.StarCorrection

import Mathlib.Tactic.Linarith

/-!
# Merge Tree, Contour Tree, and 0-Dimensional Persistence Preservation

Formalizes the simplified and unsimplified merge tree, contour tree, and 0-dimensional persistence
diagram preservation theorems (Theorems 7, 8, and 9) from Section 3.2 and Appendix A.4.2–A.4.3 of
Gorski, Liang, Guo, and Wang (`arXiv:2610.12371v1`), both for injective reconstructions and
unconditionally under arbitrary strict total tie-breaking orders (`*By`) and Simulation of
Simplicity (`*SOS`) without assuming output injectivity.

## Main declarations

- `Papers.arxiv_2610_12371.simplifiedMergeTree_preservedBy`,
  `Papers.arxiv_2610_12371.simplifiedMergeTree_preserved`,
  `Papers.arxiv_2610_12371.simplifiedMergeTree_preserved_featureZ`: standalone preservation of
  `ε`-simplified merge tree nodes, ancestor order, and edges.
- `Papers.arxiv_2610_12371.simplifiedContourTreeBy_preserved`,
  `Papers.arxiv_2610_12371.simplifiedContourTree_preserved`,
  `Papers.arxiv_2610_12371.simplifiedContourTree_preserved_featureZ` (Theorem 7): preservation of
  `ε`-simplified contour trees using clamped bounds at threshold `η = ε - 2ξ`.
- `Papers.arxiv_2610_12371.extremumStarClassifier`,
  `Papers.arxiv_2610_12371.extremumStarClassifierSOS`,
  `Papers.arxiv_2610_12371.unsimplifiedMergeTree_preservedBy`,
  `Papers.arxiv_2610_12371.unsimplifiedMergeTree_preserved`,
  `Papers.arxiv_2610_12371.unsimplifiedMergeTree_preserved_featureZ`,
  `Papers.arxiv_2610_12371.unsimplifiedContourTreeBy_preserved`,
  `Papers.arxiv_2610_12371.unsimplifiedContourTree_preserved`,
  `Papers.arxiv_2610_12371.unsimplifiedContourTree_preserved_featureZ` (Theorem 8): preservation
  of unsimplified merge and contour trees using `0`-boundedness and SOS/raw local extremum
  classifiers.
- `Papers.arxiv_2610_12371.persistenceDiagram0DBy_preserved`,
  `Papers.arxiv_2610_12371.persistenceDiagram0D_preserved`,
  `Papers.arxiv_2610_12371.persistenceDiagram0D_preserved_featureZ`,
  `Papers.arxiv_2610_12371.unsimplifiedPersistenceDiagram0DBy_preserved`,
  `Papers.arxiv_2610_12371.unsimplifiedPersistenceDiagram0D_preserved`,
  `Papers.arxiv_2610_12371.unsimplifiedPersistenceDiagram0D_preserved_featureZ` (Theorem 9):
  preservation of 0-dimensional persistence diagrams in both simplified and unsimplified settings.
-/

@[expose] public section

open AbstractSimplicialComplex Set

namespace Papers.arxiv_2610_12371

section ContourTreeCongruenceBridge

variable {V : Type*} (K : AbstractSimplicialComplex V) [DecidableEq V] [Fintype V]

omit [DecidableEq V] in
private lemma ctp_neg_range_eq [Nonempty V] (f : V → ℝ) :
    (-f) (globalMax fun z ↦ -f z) - (-f) (globalMin fun z ↦ -f z) =
      f (globalMax f) - f (globalMin f) := by
  change -f (globalMax fun z ↦ -f z) - -f (globalMin fun z ↦ -f z) =
    f (globalMax f) - f (globalMin f)
  linarith [isGlobalMax_globalMax (fun z ↦ -f z) (globalMin f),
    isGlobalMin_globalMin (fun z ↦ -f z) (globalMax f),
    isGlobalMax_globalMax f (globalMin fun z ↦ -f z),
    isGlobalMin_globalMin f (globalMax fun z ↦ -f z)]

private lemma ctp_compMin_edgePath (f : V → ℝ) (s w : V) :
    EdgePathIn K (fun z ↦ f z < f s) w (compMin K f s w) :=
  (mem_sublevelComp_iff K).mp (compMin_mem K f s w)

private lemma ctp_edgePath_single_symm {P : V → Prop} {a b : V}
    (ha : P a) (hb : P b) (hab : a ∈ linkVertices K b) : EdgePathIn K P a b :=
  EdgePathIn.single K ha hb (Finset.pair_comm b a ▸ ((mem_linkVertices_iff K).mp hab).2)

omit [DecidableEq V] in
private lemma ctp_plExtension_lt_globalMax_of_ne [Nonempty V] {f : V → ℝ}
    (hinj : Function.Injective f) (x : V) (hx : x ≠ globalMax f) :
    plExtension K f (vertex K x) < f (globalMax f) := by
  rw [plExtension_vertex]; exact lt_of_le_of_ne (isGlobalMax_globalMax f x) fun h ↦ hx (hinj h)

private lemma ctp_mergeTreeLe_edgePath {f : V → ℝ} (hinj : Function.Injective f)
    {a b : V} (hab : MergeTreeLe K f a b) : EdgePathIn K (fun z ↦ f z ≤ f b) a b :=
  ((mergeTreeLe_iff_edgePath K hinj a b).mp hab).2

private lemma isSimplifiedMergeNode_mono [Nonempty V] {f : V → ℝ} {η ε : ℝ} (hηε : η ≤ ε)
    {x : V} (hx : IsSimplifiedMergeNode K f ε x) : IsSimplifiedMergeNode K f η x := by
  rcases hx with ⟨h1, h2⟩ | ⟨w₁, hw₁, w₂, hw₂, hnot, hp1, hp2⟩ | h
  · exact Or.inl ⟨h1, lt_of_le_of_lt hηε h2⟩
  · exact Or.inr (Or.inl ⟨w₁, hw₁, w₂, hw₂, hnot, lt_of_le_of_lt hηε hp1, lt_of_le_of_lt hηε hp2⟩)
  · exact Or.inr (Or.inr h)

private lemma isSimplifiedContourTreeNode_mono [Nonempty V] {f : V → ℝ} {η ε : ℝ} (hηε : η ≤ ε)
    {x : V} (hx : IsSimplifiedContourTreeNode K f ε x) : IsSimplifiedContourTreeNode K f η x :=
  hx.elim (fun h ↦ Or.inl (isSimplifiedMergeNode_mono K hηε h))
    fun h ↦ Or.inr (isSimplifiedMergeNode_mono K hηε h)

private lemma exists_min_common_mergeNode [Nonempty V] (hconn : IsConnectedComplex K)
    {f : V → ℝ} (hinj : Function.Injective f) (ε : ℝ) (a b : V) :
    ∃ c₀ : V, IsSimplifiedMergeNode K f ε c₀ ∧ MergeTreeLe K f a c₀ ∧ MergeTreeLe K f b c₀ ∧
      ∀ c : V, IsSimplifiedMergeNode K f ε c → MergeTreeLe K f a c → MergeTreeLe K f b c →
        f c₀ ≤ f c := by
  classical
  let S : Finset V := Finset.univ.filter fun c ↦
    IsSimplifiedMergeNode K f ε c ∧ MergeTreeLe K f a c ∧ MergeTreeLe K f b c
  obtain ⟨c₀, hc0_mem, hc0_min⟩ := S.exists_min_image f ⟨globalMax f, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, isSimplifiedMergeNode_globalMax K f ε,
      mergeTreeLe_globalMax K hconn hinj (isGlobalMax_globalMax f) a,
      mergeTreeLe_globalMax K hconn hinj (isGlobalMax_globalMax f) b⟩⟩
  have hmem := Finset.mem_filter.mp hc0_mem
  exact ⟨c₀, hmem.2.1, hmem.2.2.1, hmem.2.2.2, fun c h1 h2 h3 ↦
    hc0_min c (Finset.mem_filter.mpr ⟨Finset.mem_univ c, h1, h2, h3⟩)⟩

private lemma isSimplifiedJoinSaddleBy_of_isEpsBounded_of_min_nodes [Nonempty V]
    (hconn : IsConnectedComplex K) {f f' : V → ℝ} (hinj : Function.Injective f)
    {lt' : V → V → Prop} [IsStrictTotalOrder V lt'] (hlt' : ∀ {u v : V}, f' u < f' v → lt' u v)
    {η ε : ℝ} (hηε : η ≤ ε) (hbnd : IsEpsBounded K f η f')
    (hmin_of : ∀ m' : V, IsLocalMinBy K lt' m' → ε < minPersistenceBy K f' lt' m' →
      IsSimplifiedMin K f ε m')
    {s : V} (hs' : IsSimplifiedJoinSaddleBy K f' lt' ε s) : IsSimplifiedJoinSaddle K f ε s := by
  obtain ⟨w₁', hw₁', w₂', hw₂', hnot12', hpers1', hpers2'⟩ := hs'
  set m₁' := compMinBy K lt' s w₁'; set m₂' := compMinBy K lt' s w₂'
  obtain ⟨hm1'_eps, hm1's'⟩ := isSimplifiedMinBy_compMinBy_branch K hlt' ε hw₁' hpers1'
  obtain ⟨hm2'_eps, hm2's'⟩ := isSimplifiedMinBy_compMinBy_branch K hlt' ε hw₂' hpers2'
  have hm1_eps := hmin_of m₁' hm1'_eps.1 hm1'_eps.2
  have hm2_eps := hmin_of m₂' hm2'_eps.1 hm2'_eps.2
  have hm1'_ne_m2' : m₁' ≠ m₂' := fun heq ↦ hnot12'
    ((compMinBy_edgePath K s w₁').trans (by
      dsimp only [m₁', m₂'] at heq
      rw [heq]
      exact (compMinBy_edgePath K s w₂').symm))
  obtain ⟨c₀, hc0_eps, hm1c0, hm2c0, hc0_min⟩ :=
    exists_min_common_mergeNode K hconn hinj ε m₁' m₂'
  have hc0_eta := isSimplifiedMergeNode_mono K hηε hc0_eps
  have hf'c0 : f' c₀ = f c₀ := (hbnd c₀).1 (Or.inl hc0_eta)
  have hc0_ne_m1 : c₀ ≠ m₁' := fun heq ↦
    have ⟨_, w, hw_lk, hw_lt, _⟩ := (heq ▸ hm2c0).resolve_left hm1'_ne_m2'.symm
    absurd hw_lt (not_lt_of_gt (hm1_eps.1 w hw_lk))
  have hc0_ne_m2 : c₀ ≠ m₂' := fun heq ↦
    have ⟨_, w, hw_lk, hw_lt, _⟩ := (heq ▸ hm1c0).resolve_left hm1'_ne_m2'
    absurd hw_lt (not_lt_of_gt (hm2_eps.1 w hw_lk))
  have hm1_lt_c0 : f m₁' < f c₀ := mergeTreeLe_lt_of_ne K hm1c0 hc0_ne_m1.symm
  have hm2_lt_c0 : f m₂' < f c₀ := mergeTreeLe_lt_of_ne K hm2c0 hc0_ne_m2.symm
  have hnot_path_c0 : ¬ EdgePathIn K (fun z ↦ f z < f c₀) m₁' m₂' := fun hpath ↦ by
    rcases lt_trichotomy (f m₁') (f m₂') with h12 | heq | h21
    · have hnot : ¬ MergeTreeLe K f m₁' m₂' := fun h ↦
        have ⟨_, w, hw_lk, hw_lt, _⟩ := h.resolve_left hm1'_ne_m2'
        absurd hw_lt (not_lt_of_gt (hm2_eps.1 w hw_lk))
      obtain ⟨c₁, _, hc1c0, hc1_sad, hm1c1, hm2c1⟩ := exists_joinSaddle_lca_of_edgePath K hinj
        (Or.inl hm1_eps) (Or.inl hm2_eps) h12 hm2_lt_c0 hnot hpath
      exact absurd (hc0_min c₁ (Or.inr (Or.inl hc1_sad)) hm1c1 hm2c1) (not_le_of_gt hc1c0)
    · exact hm1'_ne_m2' (hinj heq)
    · have hnot : ¬ MergeTreeLe K f m₂' m₁' := fun h ↦
        have ⟨_, w, hw_lk, hw_lt, _⟩ := h.resolve_left hm1'_ne_m2'.symm
        absurd hw_lt (not_lt_of_gt (hm1_eps.1 w hw_lk))
      obtain ⟨c₁, _, hc1c0, hc1_sad, hm2c1, hm1c1⟩ := exists_joinSaddle_lca_of_edgePath K hinj
        (Or.inl hm2_eps) (Or.inl hm1_eps) h21 hm1_lt_c0 hnot hpath.symm
      exact absurd (hc0_min c₁ (Or.inr (Or.inl hc1_sad)) hm1c1 hm2c1) (not_le_of_gt hc1c0)
  have hnot_sc0 : ¬ lt' s c₀ := fun hsc0 ↦ by
    have h_mono : ∀ z, ¬ lt' s z → lt' z c₀ := fun z hz ↦ (trichotomous_of lt' z c₀).resolve_right
      (Or.rec (fun h ↦ hz (h ▸ hsc0)) fun h ↦ hz (trans_of lt' hsc0 h))
    have hp1 := edgePath_mono K h_mono ((mergeTreeLeBy_iff_edgePath K m₁' s).mp hm1's').2
    have hp2 := edgePath_mono K h_mono ((mergeTreeLeBy_iff_edgePath K m₂' s).mp hm2's').2
    exact sublevel_components_separated_by K hconn hinj hlt' hbnd hc0_eta hm1c0 hm1_lt_c0
      hnot_path_c0 (hp1.trans hp2.symm)
  have hnot_c0s : ¬ lt' c₀ s := fun hc0s ↦ by
    have h_mono : ∀ z, ¬ lt' c₀ z → lt' z s := fun z hz ↦ (trichotomous_of lt' z s).resolve_right
      (Or.rec (fun h ↦ hz (h ▸ hc0s)) fun h ↦ hz (trans_of lt' hc0s h))
    have hm1c0_p' := edgePath_mono K h_mono ((mergeTreeLeBy_iff_edgePath K m₁' c₀).mp
      (mergeTreeLeBy_preserved_of_isEpsBounded K hconn hinj hlt' hbnd hc0_eta hm1c0)).2
    have hm2c0_p' := edgePath_mono K h_mono ((mergeTreeLeBy_iff_edgePath K m₂' c₀).mp
      (mergeTreeLeBy_preserved_of_isEpsBounded K hconn hinj hlt' hbnd hc0_eta hm2c0)).2
    exact hnot12' (((compMinBy_edgePath K s w₁').trans (hm1c0_p'.trans hm2c0_p'.symm)).trans
      (compMinBy_edgePath K s w₂').symm)
  have hc0_eq_s : c₀ = s :=
    (trichotomous_of lt' c₀ s).resolve_left hnot_c0s |>.resolve_right hnot_sc0
  subst hc0_eq_s
  obtain ⟨_, u₁, hu₁_lk, hu₁_lt, hm1u1⟩ := hm1c0.resolve_left hc0_ne_m1.symm
  obtain ⟨_, u₂, hu₂_lk, hu₂_lt, hm2u2⟩ := hm2c0.resolve_left hc0_ne_m2.symm
  have hle1 := compMin_le K f c₀ u₁ ((mem_sublevelComp_iff K).mpr hm1u1.symm)
  have hle2 := compMin_le K f c₀ u₂ ((mem_sublevelComp_iff K).mpr hm2u2.symm)
  have hf'm1 : f' m₁' = f m₁' :=
    (hbnd m₁').1 (Or.inl (Or.inl ⟨hm1_eps.1, lt_of_le_of_lt hηε hm1_eps.2⟩))
  have hf'm2 : f' m₂' = f m₂' :=
    (hbnd m₂').1 (Or.inl (Or.inl ⟨hm2_eps.1, lt_of_le_of_lt hηε hm2_eps.2⟩))
  exact ⟨u₁, (mem_belowLinkVertices_iff K).mpr ⟨hu₁_lk, hu₁_lt⟩,
    u₂, (mem_belowLinkVertices_iff K).mpr ⟨hu₂_lk, hu₂_lt⟩,
    fun hu12 ↦ hnot_path_c0 ((hm1u1.trans hu12).trans hm2u2.symm), by linarith, by linarith⟩

private lemma mergeTreeLeBy_iff_of_isEpsBounded [Nonempty V] (hconn : IsConnectedComplex K)
    {f f' : V → ℝ} (hinj : Function.Injective f) {lt' : V → V → Prop}
    [IsStrictTotalOrder V lt'] (hlt' : ∀ {u v : V}, f' u < f' v → lt' u v)
    {η ε : ℝ} (hηε : η ≤ ε) (hbnd : IsEpsBounded K f η f')
    {a b : V} (ha : IsSimplifiedMergeNode K f ε a) (hb : IsSimplifiedMergeNode K f ε b) :
    MergeTreeLeBy K lt' a b ↔ MergeTreeLe K f a b := by
  have ha_eta := isSimplifiedMergeNode_mono K hηε ha
  have hb_eta := isSimplifiedMergeNode_mono K hηε hb
  refine ⟨fun hab' ↦ ?_, fun hab ↦
    mergeTreeLeBy_preserved_of_isEpsBounded K hconn hinj hlt' hbnd hb_eta hab⟩
  by_cases hab_eq : a = b
  · exact hab_eq ▸ mergeTreeLe_refl K f a
  · have hab_lt : f a < f b := by
      have hab'_le := le_of_lt_extend (f := f') (lt := lt') (fun {_ _} h ↦ hlt' h)
        (mergeTreeLeBy_lt_of_ne K hab' hab_eq)
      rw [(hbnd a).1 (Or.inl ha_eta), (hbnd b).1 (Or.inl hb_eta)] at hab'_le
      exact lt_of_le_of_ne hab'_le fun h ↦ hab_eq (hinj h)
    by_contra hnot
    obtain ⟨c₀, hc0_eps, hac0, hbc0, hc0_min⟩ :=
      exists_min_common_mergeNode K hconn hinj ε a b
    have hc0_eta := isSimplifiedMergeNode_mono K hηε hc0_eps
    have hbc0_lt : f b < f c₀ := mergeTreeLe_lt_of_ne K hbc0 fun h ↦ hnot (h ▸ hac0)
    have hnot_path : ¬ EdgePathIn K (fun z ↦ f z < f c₀) a b := fun hpath ↦ by
      obtain ⟨c₁, _, hc1c0, hc1_sad, hac1, hbc1⟩ :=
        exists_joinSaddle_lca_of_edgePath K hinj ha hb hab_lt hbc0_lt hnot hpath
      exact absurd (hc0_min c₁ (Or.inr (Or.inl hc1_sad)) hac1 hbc1) (not_le_of_gt hc1c0)
    have hbc0'_lt : lt' b c₀ := hlt' (by
      rw [(hbnd b).1 (Or.inl hb_eta), (hbnd c₀).1 (Or.inl hc0_eta)]; exact hbc0_lt)
    obtain ⟨_, w', hw'_lk, hw'_lt, haw'⟩ := hab'.resolve_left hab_eq
    exact sublevel_components_separated_by K hconn hinj hlt' hbnd hc0_eta hac0
      (lt_trans hab_lt hbc0_lt) hnot_path
      ((edgePath_mono K (fun _ hz ↦ trans_of lt' hz hbc0'_lt) haw').trans
        (ctp_edgePath_single_symm K (trans_of lt' hw'_lt hbc0'_lt) hbc0'_lt hw'_lk))

private lemma false_of_lt_of_f'_le_at_region [Nonempty V] {f f' : V → ℝ}
    (hinj : Function.Injective f) {η : ℝ} (hbnd : IsEpsBounded K f η f') {u a' b' z : V}
    (hu_eta : IsSimplifiedMergeNode K f η u)
    (hz_reg : InSimplifiedMergeRegion K f η a' b' (vertex K z)) (hu_lt_z : f u < f z)
    (hf'z_le : f' z ≤ f u)
    (hzu_b' : JoinedIn (strictSublevelSet K f (f b')) (vertex K z) (vertex K u)) : False := by
  have hz_not : ¬ IsSimplifiedContourTreeNode K f η z := fun h ↦ by
    have := (hbnd z).1 h; linarith
  have hs := (hbnd z).2 hz_not
  rw [simplifiedMergeEdge_eq_of_inRegion K hinj hz_reg] at hs; dsimp only at hs
  have ha'u : f a' < f u := by
    rcases lt_or_ge (f a') (f z) with h | h
    · exact lt_of_lt_of_le (hs.2.2.1 h) hf'z_le
    · exact absurd (hs.2.2.2.1 h) (by linarith)
  have hub'_lt : f u < f b' := lt_trans hu_lt_z (by simpa using hz_reg.lt_upper)
  obtain ⟨_, _, w_b', hw_b', hzw_b'⟩ := (mem_mergeNodeAncestors_iff K).mp hz_reg.2.1
  have huw_b' := hzu_b'.symm.trans hzw_b'
  have hw_b'_lk := (mem_belowLinkVertices_iff K).mp hw_b'
  have hub' : MergeTreeLe K f u b' := Or.inr ⟨hub'_lt, w_b', hw_b'_lk.1, hw_b'_lk.2,
    edgePath_of_joinedIn_strictSublevel K huw_b'⟩
  obtain ⟨a'', ha'', hua''⟩ :=
    exists_isSimplifiedMergeEdge_between K hinj hu_eta hz_reg.1.2.1 hub' hub'_lt
  have ha''_ne : a'' ≠ a' := fun h ↦
    absurd (lt_of_lt_of_le ha'u (mergeTreeLe_le K (h ▸ hua''))) (lt_irrefl _)
  have hua''_b' := joinedIn_strictSublevel_of_edgePath K hub'_lt
    (edgePath_mono K (fun _ hz ↦ lt_of_le_of_lt hz ha''.lt)
      (ctp_mergeTreeLe_edgePath K hinj hua''))
  rcases hz_reg.2.2.2 with ⟨w₁, _, hzw₁, ha'w₁⟩ | ⟨hno, _⟩
  · exact ha''_ne (eq_of_isSimplifiedMergeEdge_joinedIn K hinj (a₁ := a') (a₂ := a'')
      hz_reg.1 ha'' ((ha'w₁.trans hzw₁.symm).trans (hzu_b'.trans hua''_b'))).symm
  · exact hno a'' ha'' ⟨w_b', hw_b', hzw_b', (hzu_b'.trans hua''_b').symm.trans hzw_b'⟩

private lemma false_of_edgePath_f'_le_of_not_mergeTreeLe [Nonempty V]
    (hconn : IsConnectedComplex K) {f f' : V → ℝ} (hinj : Function.Injective f)
    {η : ℝ} (hη : η < f (globalMax f) - f (globalMin f)) (hbnd : IsEpsBounded K f η f')
    {c b x : V} (hc_eta : IsSimplifiedMergeNode K f η c)
    (hb_eta : IsSimplifiedMergeNode K f η b) (hcb : MergeTreeLe K f c b) (hcb_lt : f c < f b)
    (hxc_lt : f x < f c) (hnot_xc : ¬ MergeTreeLe K f x c)
    (hcx_b : EdgePathIn K (fun z ↦ f z < f b) c x)
    (hxc_le' : EdgePathIn K (fun z ↦ f' z ≤ f c) x c) : False := by
  classical
  have hlt_b : ∀ z, EdgePathIn K (fun w ↦ f' w ≤ f c) x z →
      f z < f b ∧ EdgePathIn K (fun w ↦ f w < f b) x z := by
    intro z hp
    induction hp with
    | refl => exact ⟨lt_trans hxc_lt hcb_lt, EdgePathIn.refl K _ x⟩
    | @tail y z _ hyz ih =>
      obtain ⟨hy_lt, hxy_b⟩ := ih
      have hf'z : f' z ≤ f c := hyz.2.1
      have hz_lt : f z < f b := by
        by_contra hle
        rcases eq_or_lt_of_le (not_lt.mp hle) with hzb_eq | hbz_lt
        · obtain rfl : z = b := hinj hzb_eq.symm
          have := (hbnd z).1 (Or.inl hb_eta); linarith
        · have hz_max := ctp_plExtension_lt_globalMax_of_ne K hinj z fun h ↦ by
            have := (hbnd z).1 (Or.inl (h ▸ isSimplifiedMergeNode_globalMax K f η)); linarith
          obtain ⟨a', b', hz_reg⟩ := exists_inSimplifiedMergeRegion K hconn hinj hη hz_max
          have hz_b' : f z < f b' := by simpa using hz_reg.lt_upper
          have hbz_b' : f b < f b' := lt_trans hbz_lt hz_b'
          obtain ⟨_, w_b, hw_b_lk, hw_b_lt, hcw_b⟩ :=
            hcb.resolve_left fun h ↦ absurd (h ▸ hcb_lt) (lt_irrefl _)
          have hzb_p : EdgePathIn K (fun w ↦ f w < f b') z b :=
            ((EdgePathIn.single K (P := fun w ↦ f w < f b') hz_b' (lt_trans hy_lt hbz_b')
              (Finset.pair_comm y z ▸ hyz.2.2)).trans
              (edgePath_mono K (fun _ hw ↦ lt_trans hw hbz_b')
                ((hxy_b.symm.trans hcx_b.symm).trans hcw_b))).trans
              (ctp_edgePath_single_symm K (lt_trans hw_b_lt hbz_b') hbz_b' hw_b_lk)
          exact false_of_lt_of_f'_le_at_region K hinj hbnd hb_eta hz_reg hbz_lt
            (le_trans hf'z hcb_lt.le) (joinedIn_strictSublevel_of_edgePath K hz_b' hzb_p)
      exact ⟨hz_lt, hxy_b.trans (EdgePathIn.single K hy_lt hz_lt hyz.2.2)⟩
  have hlt_c : ∀ z, EdgePathIn K (fun w ↦ f' w ≤ f c) x z →
      EdgePathIn K (fun w ↦ f w < f c) x z := by
    intro z hp
    induction hp with
    | refl => exact EdgePathIn.refl K _ x
    | @tail y z hxy' hyz ih =>
      have hy_lt_c : f y < f c := by cases ih with | refl => exact hxc_lt | tail _ h => exact h.2.1
      have hf'z : f' z ≤ f c := hyz.2.1
      obtain ⟨hz_lt_b, hxz_b⟩ := hlt_b z (hxy'.trans (EdgePathIn.single K hyz.1 hyz.2.1 hyz.2.2))
      have hz_lt_c : f z < f c := by
        by_contra hle
        rcases eq_or_lt_of_le (not_lt.mp hle) with hzc_eq | hcz_lt
        · have hzc : z = c := hinj hzc_eq.symm
          exact hnot_xc (Or.inr ⟨hxc_lt, y, (mem_linkVertices_iff K).mpr
            ⟨fun h ↦ absurd (h ▸ hy_lt_c) (lt_irrefl _), Finset.pair_comm c y ▸ (hzc ▸ hyz.2.2)⟩,
            hy_lt_c, ih⟩)
        · have hz_max : plExtension K f (vertex K z) < f (globalMax f) := by
            rw [plExtension_vertex]; exact lt_of_lt_of_le hz_lt_b (isGlobalMax_globalMax f b)
          obtain ⟨a', b', hz_reg⟩ := exists_inSimplifiedMergeRegion K hconn hinj hη hz_max
          have hz_b' : f z < f b' := by simpa using hz_reg.lt_upper
          rcases le_or_gt (f b') (f b) with hb'b | hbb'
          · by_cases hcz_b' : EdgePathIn K (fun w ↦ f w < f b') c z
            · exact false_of_lt_of_f'_le_at_region K hinj hbnd hc_eta hz_reg hcz_lt hf'z
                (joinedIn_strictSublevel_of_edgePath K hz_b' hcz_b'.symm)
            · obtain ⟨s, hc_le_s, _, hs_lt, hpath_s, hs_min⟩ :=
                exists_min_bottleneck_vertex K Finset.univ (fun _ ↦ Finset.mem_univ _)
                  (lt_trans hcz_lt hz_lt_b) (hcx_b.trans hxz_b)
              have hb's : f b' ≤ f s := by_contra fun hlt_b' ↦
                hcz_b' (edgePath_mono K (fun _ hw ↦ lt_of_le_of_lt hw (not_le.mp hlt_b')) hpath_s)
              have hz_lt_s : f z < f s := lt_of_lt_of_le hz_b' hb's
              have hc_lt_s : f c < f s := lt_trans hcz_lt hz_lt_s
              obtain ⟨u₁, hu₁, u₂, hu₂, hcu1, hzu2, hnotu12⟩ :=
                exists_split_at_min_maxVertex K hinj hc_lt_s hz_lt_s hs_lt hpath_s hs_min
              have hxz_s : EdgePathIn K (fun w ↦ f w < f s) x z :=
                (edgePath_mono K (fun _ hw ↦ lt_trans hw hc_lt_s) ih).trans
                  (EdgePathIn.single K (lt_trans hy_lt_c hc_lt_s) hz_lt_s hyz.2.2)
              have hu1_lk := (mem_belowLinkVertices_iff K).mp hu₁
              have hu2_lk := (mem_belowLinkVertices_iff K).mp hu₂
              have hpers1 := branch_pers_gt_of_mergeNode K hinj hc_eta hc_lt_s hcb_lt hu₁ hu₂
                hnotu12 hcu1 (hxz_s.trans hzu2) hxc_lt.le
              have sep_contradiction : IsSimplifiedMergeNode K f η s → False := fun hs_node ↦
                sublevel_components_separated K hconn hinj hbnd hs_node
                  (Or.inr ⟨hc_lt_s, u₁, hu1_lk.1, hu1_lk.2, hcu1⟩) hc_lt_s
                  (fun hcx_s ↦ hnotu12 ((hcu1.symm.trans hcx_s).trans (hxz_s.trans hzu2)))
                  (edgePath_mono K (fun _ hw ↦ lt_of_le_of_lt hw
                    (by rw [(hbnd s).1 (Or.inl hs_node)]; exact hc_lt_s)) hxc_le'.symm)
              by_cases hpers2 : η < f s - f (compMin K f s u₂)
              · exact sep_contradiction
                  (Or.inr (Or.inl ⟨u₁, hu₁, u₂, hu₂, hnotu12, hpers1, hpers2⟩))
              · have hpers2_le : f s - f (compMin K f s u₂) ≤ η := not_lt.mp hpers2
                rcases eq_or_lt_of_le hb's with hb's_eq | hb'_lt_s
                · exact sep_contradiction ((hinj hb's_eq.symm) ▸ hz_reg.1.2.1)
                · have ha'c : f a' < f c := by
                    have hz_not : ¬ IsSimplifiedContourTreeNode K f η z := fun h ↦ by
                      have := (hbnd z).1 h; linarith
                    have hs2 := (hbnd z).2 hz_not
                    rw [simplifiedMergeEdge_eq_of_inRegion K hinj hz_reg] at hs2; dsimp only at hs2
                    rcases lt_or_ge (f a') (f z) with h | h
                    · exact lt_of_lt_of_le (hs2.2.2.1 h) hf'z
                    · exact absurd (hs2.2.2.2.1 h) (by linarith)
                  obtain ⟨_, w₂', hw₂'_lk, hw₂'_lt, ha'w₂'⟩ :=
                    hz_reg.1.2.2.1.resolve_left hz_reg.1.2.2.2.1
                  obtain ⟨_, _, w_b', hw_b', hzw_b'⟩ := (mem_mergeNodeAncestors_iff K).mp hz_reg.2.1
                  have hw_b'_lk := (mem_belowLinkVertices_iff K).mp hw_b'
                  have hau2 : EdgePathIn K (fun w ↦ f w < f s) a' u₂ :=
                    (((edgePath_mono K (fun _ hw ↦ lt_trans hw hb'_lt_s) ha'w₂').trans
                      (ctp_edgePath_single_symm K
                        (lt_trans hw₂'_lt hb'_lt_s) hb'_lt_s hw₂'_lk)).trans
                      ((edgePath_mono K (fun _ hw ↦ lt_trans hw hb'_lt_s)
                        (edgePath_of_joinedIn_strictSublevel K hzw_b')).trans
                        (ctp_edgePath_single_symm K
                          (lt_trans hw_b'_lk.2 hb'_lt_s) hb'_lt_s hw_b'_lk.1)).symm).trans hzu2
                  have ha'_lt_s : f a' < f s := lt_trans ha'c hc_lt_s
                  rcases hz_reg.1.1 with ha'_min | ha'_sad | ha'_max
                  · have hpath_a'm1 : EdgePathIn K (fun w ↦ f w ≤ f s) a' (compMin K f s u₁) :=
                      (edgePath_mono K (fun _ hw ↦ le_of_lt hw) hau2).trans
                        (((ctp_edgePath_single_symm K (P := fun w ↦ f w ≤ f s)
                            hu2_lk.2.le le_rfl hu2_lk.1).trans
                          (EdgePathIn.single K le_rfl hu1_lk.2.le
                            ((mem_linkVertices_iff K).mp hu1_lk.1).2)).trans
                          (edgePath_mono K (fun _ hw ↦ le_of_lt hw)
                            (ctp_compMin_edgePath K f s u₁)))
                    have hle_a'2 := compMin_le K f s u₂ ((mem_sublevelComp_iff K).mpr hau2.symm)
                    have hpers := minPersistence_le_of_edgePath K (by linarith) hpath_a'm1
                    linarith [ha'_min.2]
                  · obtain ⟨v₁, hv₁, _, _, _, _, _⟩ := ha'_sad
                    have hv1_lk := (mem_belowLinkVertices_iff K).mp hv₁
                    have hv1_mem : compMin K f a' v₁ ∈ sublevelComp K f s u₂ :=
                      (mem_sublevelComp_iff K).mpr ((hau2.symm.trans
                        (EdgePathIn.single K ha'_lt_s (lt_trans hv1_lk.2 ha'_lt_s)
                          ((mem_linkVertices_iff K).mp hv1_lk.1).2)).trans
                        (edgePath_mono K (fun _ hw ↦ lt_trans hw ha'_lt_s)
                          (ctp_compMin_edgePath K f a' v₁)))
                    have := compMin_le K f s u₂ hv1_mem; linarith
                  · exact absurd (lt_of_lt_of_le hz_reg.1.lt (ha'_max b')) (lt_irrefl _)
          · exact false_of_lt_of_f'_le_at_region K hinj hbnd hc_eta hz_reg hcz_lt hf'z
              (joinedIn_strictSublevel_of_edgePath K hz_b'
                (edgePath_mono K (fun _ hw ↦ lt_trans hw hbb') (hxz_b.symm.trans hcx_b.symm)))
      exact ih.trans (EdgePathIn.single K hy_lt_c hz_lt_c hyz.2.2)
  have hxc_c := hlt_c c hxc_le'
  rcases Relation.ReflTransGen.cases_tail hxc_c with heq | ⟨y, hxy_c, hyc⟩
  · exact absurd (heq ▸ hxc_lt) (lt_irrefl _)
  · exact hnot_xc (Or.inr ⟨hxc_lt, y, (mem_linkVertices_iff K).mpr
      ⟨fun h ↦ absurd (h ▸ hyc.1) (lt_irrefl _), Finset.pair_comm c y ▸ hyc.2.2⟩, hyc.1, hxy_c⟩)

private lemma simplifiedMergeEdgeVBy_eq_of_isEpsBounded [Nonempty V] (hconn : IsConnectedComplex K)
    {f f' : V → ℝ} (hinj : Function.Injective f) {lt' : V → V → Prop} [IsStrictTotalOrder V lt']
    (hlt' : ∀ {u v : V}, f' u < f' v → lt' u v) {η ε : ℝ} (hηε : η ≤ ε)
    (hε : ε < f (globalMax f) - f (globalMin f)) (hbnd : IsEpsBounded K f η f')
    (hmerge_node : ∀ x : V, IsSimplifiedMergeNodeBy K f' lt' ε x ↔ IsSimplifiedMergeNode K f ε x)
    (hmerge_le : ∀ a b : V, IsSimplifiedMergeNode K f ε a → IsSimplifiedMergeNode K f ε b →
      (MergeTreeLeBy K lt' a b ↔ MergeTreeLe K f a b)) {x : V}
    (hx : IsSimplifiedContourTreeNode K f ε x) (hx_not : ¬ IsSimplifiedMergeNode K f ε x) :
    simplifiedMergeEdgeVBy K f' lt' ε x = simplifiedMergeEdge K f ε (vertex K x) := by
  have hx_lt_max := ctp_plExtension_lt_globalMax_of_ne K hinj x
    fun h ↦ hx_not (h ▸ isSimplifiedMergeNode_globalMax K f ε)
  obtain ⟨a, b, hx_reg⟩ := exists_inSimplifiedMergeRegion K hconn hinj hε hx_lt_max
  rw [simplifiedMergeEdge_eq_of_inRegion K hinj hx_reg]
  refine simplifiedMergeEdgeVBy_eq_of_inRegion K hlt' ?_
  have ha_eps := hx_reg.1.1; have hb_eps := hx_reg.1.2.1
  have ha_eta := isSimplifiedMergeNode_mono K hηε ha_eps
  have hb_eta := isSimplifiedMergeNode_mono K hηε hb_eps
  have hf'x : f' x = f x := (hbnd x).1 (isSimplifiedContourTreeNode_mono K hηε hx)
  have hf'a : f' a = f a := (hbnd a).1 (Or.inl ha_eta)
  have hf'b : f' b = f b := (hbnd b).1 (Or.inl hb_eta)
  have to_edge : ∀ {a' : V}, IsSimplifiedMergeEdgeBy K f' lt' ε a' b →
      IsSimplifiedMergeEdge K f ε a' b := fun {a'} ha' ↦
    ⟨(hmerge_node a').mp ha'.1, hb_eps,
      (hmerge_le a' b ((hmerge_node a').mp ha'.1) hb_eps).mp ha'.2.2.1, ha'.2.2.2.1,
      fun c hc hac hcb ↦ ha'.2.2.2.2 c ((hmerge_node c).mpr hc)
        ((hmerge_le a' c ((hmerge_node a').mp ha'.1) hc).mpr hac)
        ((hmerge_le c b hc hb_eps).mpr hcb)⟩
  have he' : IsSimplifiedMergeEdgeBy K f' lt' ε a b :=
    ⟨(hmerge_node a).mpr ha_eps, (hmerge_node b).mpr hb_eps,
      (hmerge_le a b ha_eps hb_eps).mpr hx_reg.1.2.2.1, hx_reg.1.2.2.2.1,
      fun c hc' hac' hcb' ↦ hx_reg.1.2.2.2.2 c ((hmerge_node c).mp hc')
        ((hmerge_le a c ha_eps ((hmerge_node c).mp hc')).mp hac')
        ((hmerge_le c b ((hmerge_node c).mp hc') hb_eps).mp hcb')⟩
  have hxb_lt : f x < f b := by simpa using hx_reg.lt_upper
  have hxb' := mergeTreeLeBy_preserved_of_isEpsBounded K hconn hinj hlt' hbnd hb_eta
    hx_reg.mergeTreeLe
  have hxb'_lt : lt' x b := mergeTreeLeBy_lt_of_ne K hxb' fun h ↦ absurd (h ▸ hxb_lt) (lt_irrefl _)
  obtain ⟨_, w', hw'_lk, hw'_lt, hxw'⟩ :=
    hxb'.resolve_left fun h ↦ absurd (h ▸ hxb_lt) (lt_irrefl _)
  have hb_anc' : b ∈ mergeNodeAncestorsVBy K f' lt' ε x :=
    (mem_mergeNodeAncestorsVBy_iff K).mpr ⟨(hmerge_node b).mpr hb_eps, hxb'_lt, w',
      (mem_belowLinkVerticesBy_iff K).mpr ⟨hw'_lk, hw'_lt⟩, hxw'⟩
  have hmin_anc' : ∀ c ∈ mergeNodeAncestorsVBy K f' lt' ε x, ¬ lt' c b := by
    intro c hc_anc' hcb'
    obtain ⟨hc', hxc', w_c', hw_c', hxw_c'⟩ := (mem_mergeNodeAncestorsVBy_iff K).mp hc_anc'
    have hc_eps := (hmerge_node c).mp hc'
    have hc_eta := isSimplifiedMergeNode_mono K hηε hc_eps
    have hf'c : f' c = f c := (hbnd c).1 (Or.inl hc_eta)
    have hcb_ne : c ≠ b := fun h ↦ irrefl_of lt' b (h ▸ hcb')
    have hxc_ne : x ≠ c := fun h ↦ irrefl_of lt' c (h ▸ hxc')
    have hcb_lt : f c < f b := lt_of_le_of_ne (by
      rw [← hf'c, ← hf'b]
      exact le_of_lt_extend (f := f') (lt := lt') (fun {_ _} h ↦ hlt' h) hcb')
      fun h ↦ hcb_ne (hinj h)
    have hxc_lt : f x < f c := lt_of_le_of_ne (by
      rw [← hf'x, ← hf'c]
      exact le_of_lt_extend (f := f') (lt := lt') (fun {_ _} h ↦ hlt' h) hxc')
      fun h ↦ hxc_ne (hinj h)
    have hw_c'_lk := (mem_belowLinkVerticesBy_iff K).mp hw_c'
    have hcb := (hmerge_le c b hc_eps hb_eps).mp (mergeTreeLeBy_chain_of_le K
      (Or.inr ⟨hxc', w_c', hw_c'_lk.1, hw_c'_lk.2, hxw_c'⟩) hxb' (asymm_of lt' hcb'))
    have hcx := edgePath_lt_of_edgePath'By K hconn hinj hlt' hbnd hb_eta hcb hcb_lt
      (((edgePath_mono K (fun _ hz ↦ trans_of lt' hz hcb') hxw_c').trans
        (ctp_edgePath_single_symm K (trans_of lt' hw_c'_lk.2 hcb') hcb' hw_c'_lk.1)).symm)
    have hnot_xc : ¬ MergeTreeLe K f x c := fun hxc ↦ by
      obtain ⟨_, w_c, hw_c_lk, hw_c_lt, hxw_c⟩ :=
        hxc.resolve_left fun h ↦ absurd (h ▸ hxc_lt) (lt_irrefl _)
      exact absurd (lt_of_lt_of_le hcb_lt (hx_reg.2.2.1 c ((mem_mergeNodeAncestors_iff K).mpr
        ⟨hc_eps, by simpa using hxc_lt, w_c, (mem_belowLinkVertices_iff K).mpr ⟨hw_c_lk, hw_c_lt⟩,
          joinedIn_strictSublevel_of_edgePath K hxc_lt hxw_c⟩))) (lt_irrefl _)
    have hxc_le' : EdgePathIn K (fun z ↦ f' z ≤ f c) x c :=
      (edgePath_mono K (fun _ hz ↦ by
        rw [← hf'c]
        exact le_of_lt_extend (f := f') (lt := lt') (fun {_ _} h ↦ hlt' h) hz) hxw_c').trans
        (ctp_edgePath_single_symm K (by
          rw [← hf'c]
          exact le_of_lt_extend (f := f') (lt := lt') (fun {_ _} h ↦ hlt' h) hw_c'_lk.2)
          hf'c.le hw_c'_lk.1)
    exact false_of_edgePath_f'_le_of_not_mergeTreeLe K hconn hinj (lt_of_le_of_lt hηε hε) hbnd
      hc_eta hb_eta hcb hcb_lt hxc_lt hnot_xc hcx hxc_le'
  refine ⟨he', hb_anc', hmin_anc', ?_⟩
  rcases hx_reg.2.2.2 with ⟨w, _, hxw, haw⟩ | ⟨hno, hmin⟩
  · obtain ⟨_, w₂', hw₂'_lk, hw₂'_lt, haw₂'⟩ := he'.2.2.1.resolve_left he'.2.2.2.1
    have hxa_p' := sublevel_descendant_preserved_by K hconn hinj hlt' hbnd hb_eta
      hx_reg.mergeTreeLe ((edgePath_of_joinedIn_strictSublevel K hxw).trans
        (edgePath_of_joinedIn_strictSublevel K haw).symm)
    exact Or.inl ⟨w₂', (mem_belowLinkVerticesBy_iff K).mpr ⟨hw₂'_lk, hw₂'_lt⟩,
      hxa_p'.trans haw₂', haw₂'⟩
  · refine Or.inr ⟨fun a' ha' ⟨w₁', _, hxw₁', ha'w₁'⟩ ↦ ?_, fun a' ha' ha'_lt_a ↦ ?_⟩
    · have ha'_eps := to_edge ha'
      have hnot_a'x : ¬ EdgePathIn K (fun z ↦ f z < f b) a' x := fun ha'x ↦ by
        obtain ⟨_, _, w_b, hw_b, hxw_b⟩ := (mem_mergeNodeAncestors_iff K).mp hx_reg.2.1
        exact hno a' ha'_eps ⟨w_b, hw_b, hxw_b,
          (joinedIn_strictSublevel_of_edgePath K ha'_eps.lt ha'x).trans hxw_b⟩
      exact sublevel_components_separated_by K hconn hinj hlt' hbnd hb_eta ha'_eps.2.2.1
        ha'_eps.lt hnot_a'x (ha'w₁'.trans hxw₁'.symm)
    · have ha'_eps := to_edge ha'
      by_cases heq : a' = a
      · exact irrefl_of lt' a (heq ▸ ha'_lt_a)
      · have hf_lt : f a < f a' := lt_of_le_of_ne (hmin a' ha'_eps) fun h ↦ heq (hinj h.symm)
        have hf'_lt : f' a < f' a' := by
          rw [hf'a, (hbnd a').1 (Or.inl (isSimplifiedMergeNode_mono K hηε ha'_eps.1))]
          exact hf_lt
        exact asymm_of lt' (hlt' hf'_lt) ha'_lt_a

private lemma isSimplifiedMergeEdgeBy_iff_of_merge_congr [Nonempty V]
    {f f' : V → ℝ} {lt' : V → V → Prop} [IsStrictTotalOrder V lt'] {ε : ℝ}
    (hmerge_node : ∀ x : V, IsSimplifiedMergeNodeBy K f' lt' ε x ↔ IsSimplifiedMergeNode K f ε x)
    (hmerge_le : ∀ a b : V, IsSimplifiedMergeNode K f ε a → IsSimplifiedMergeNode K f ε b →
      (MergeTreeLeBy K lt' a b ↔ MergeTreeLe K f a b)) (a b : V) :
    IsSimplifiedMergeEdgeBy K f' lt' ε a b ↔ IsSimplifiedMergeEdge K f ε a b := by
  rw [isSimplifiedMergeEdgeBy_iff, isSimplifiedMergeEdge_iff]
  refine ⟨fun ⟨ha', hb', hab', hne, hbet⟩ ↦ ?_, fun ⟨ha, hb, hab, hne, hbet⟩ ↦ ?_⟩
  · have ha := (hmerge_node a).mp ha'
    have hb := (hmerge_node b).mp hb'
    exact ⟨ha, hb, (hmerge_le a b ha hb).mp hab', hne, fun c hc hac hcb ↦ hbet c
      ((hmerge_node c).mpr hc) ((hmerge_le a c ha hc).mpr hac) ((hmerge_le c b hc hb).mpr hcb)⟩
  · have ha' := (hmerge_node a).mpr ha
    have hb' := (hmerge_node b).mpr hb
    refine ⟨ha', hb', (hmerge_le a b ha hb).mpr hab, hne, fun c hc' hac' hcb' ↦ ?_⟩
    have hc := (hmerge_node c).mp hc'
    exact hbet c hc ((hmerge_le a c ha hc).mp hac') ((hmerge_le c b hc hb).mp hcb')

private lemma all_preserved_of_extrema_equivBy [Nonempty V]
    (hconn : IsConnectedComplex K) {f f' : V → ℝ} (hinj : Function.Injective f)
    {lt' : V → V → Prop} [IsStrictTotalOrder V lt'] (hlt' : ∀ {u v : V}, f' u < f' v → lt' u v)
    {η ε : ℝ} (hηε : η ≤ ε) (hε : ε < f (globalMax f) - f (globalMin f))
    (hbnd : IsEpsBounded K f η f')
    (hmin_node : ∀ x : V, IsSimplifiedMinBy K f' lt' ε x ↔ IsSimplifiedMin K f ε x)
    (hmax_node : ∀ x : V, IsSimplifiedMaxBy K f' lt' ε x ↔ IsSimplifiedMax K f ε x) :
    ((∀ x : V, IsSimplifiedMergeNodeBy K f' lt' ε x ↔ IsSimplifiedMergeNode K f ε x) ∧
      (∀ a b : V, IsSimplifiedMergeNode K f ε a → IsSimplifiedMergeNode K f ε b →
        (MergeTreeLeBy K lt' a b ↔ MergeTreeLe K f a b)) ∧
      (∀ a b : V, IsSimplifiedMergeEdgeBy K f' lt' ε a b ↔ IsSimplifiedMergeEdge K f ε a b)) ∧
    contourTreeEdgesBy K f' lt' ε = contourTreeEdges K f ε ∧
    persistenceDiagram0DBy K f' lt' ε = persistenceDiagram0D K f ε := by
  have := isStrictTotalOrder_lt_of_injective hinj
  have hη : η < f (globalMax f) - f (globalMin f) := lt_of_le_of_lt hηε hε
  have hinj_neg : Function.Injective (fun z ↦ -f z) := fun _ _ h ↦ hinj (neg_inj.mp h)
  have hε_neg : ε < (-f) (globalMax fun z ↦ -f z) - (-f) (globalMin fun z ↦ -f z) :=
    (ctp_neg_range_eq f).symm ▸ hε
  have hlt'_neg : ∀ {u v : V}, (-f') u < (-f') v → lt' v u := fun h ↦ hlt' (neg_lt_neg_iff.mp h)
  have hglob_max : ∀ x : V, IsGlobalMaxBy lt' x ↔ IsGlobalMax f x := fun x ↦ by
    rw [← globalMaxBy_eq_iff lt', ← globalMax_eq_iff hinj,
      globalMaxBy_eq_of_isEpsBounded K hconn hinj hlt' hη hbnd]
  have hglob_min : ∀ x : V, IsGlobalMaxBy (fun u v ↦ lt' v u) x ↔ IsGlobalMax (fun z ↦ -f z) x :=
    fun x ↦ by
      rw [← globalMaxBy_eq_iff (fun u v ↦ lt' v u), ← globalMax_eq_iff hinj_neg,
        globalMaxBy_eq_of_isEpsBounded K hconn hinj_neg hlt'_neg (lt_of_le_of_lt hηε hε_neg)
          (isEpsBounded_neg K hbnd)]
  have hsad_node : ∀ x : V,
      IsSimplifiedJoinSaddleBy K f' lt' ε x ↔ IsSimplifiedJoinSaddle K f ε x := fun x ↦
    ⟨isSimplifiedJoinSaddleBy_of_isEpsBounded_of_min_nodes K hconn hinj hlt' hηε hbnd
        fun m' hm' hmp' ↦ (hmin_node m').mp ⟨hm', hmp'⟩,
      saddles_preserved_persistence_of_le_by K hconn hinj hlt' hηε hbnd⟩
  have hsplit_sad :
      ∀ x : V, IsSimplifiedSplitSaddleBy K f' lt' ε x ↔ IsSimplifiedSplitSaddle K f ε x :=
    fun x ↦
      ⟨isSimplifiedJoinSaddleBy_of_isEpsBounded_of_min_nodes K hconn hinj_neg hlt'_neg hηε
          (isEpsBounded_neg K hbnd) fun m' hm' hmp' ↦ (hmax_node m').mp ⟨hm', hmp'⟩,
        saddles_preserved_persistence_of_le_by K hconn hinj_neg hlt'_neg hηε
          (isEpsBounded_neg K hbnd)⟩
  have hmerge_node : ∀ x : V,
      IsSimplifiedMergeNodeBy K f' lt' ε x ↔ IsSimplifiedMergeNode K f ε x := fun x ↦
    or_congr (hmin_node x) (or_congr (hsad_node x) (hglob_max x))
  have hsplit_node : ∀ x : V,
      IsSimplifiedSplitNodeBy K f' lt' ε x ↔ IsSimplifiedSplitNode K f ε x := fun x ↦
    or_congr (hmax_node x) (or_congr (hsplit_sad x) (hglob_min x))
  have hmerge_le : ∀ a b : V, IsSimplifiedMergeNode K f ε a → IsSimplifiedMergeNode K f ε b →
      (MergeTreeLeBy K lt' a b ↔ MergeTreeLe K f a b) :=
    fun _ _ ha hb ↦ mergeTreeLeBy_iff_of_isEpsBounded K hconn hinj hlt' hηε hbnd ha hb
  have hsplit_le : ∀ a b : V, IsSimplifiedSplitNode K f ε a → IsSimplifiedSplitNode K f ε b →
      (MergeTreeLeBy K (fun u v ↦ lt' v u) a b ↔ MergeTreeLe K (fun z ↦ -f z) a b) :=
    fun _ _ ha hb ↦ mergeTreeLeBy_iff_of_isEpsBounded K hconn hinj_neg hlt'_neg hηε
      (isEpsBounded_neg K hbnd) ha hb
  have hmerge_edge : ∀ x : V, IsSimplifiedContourTreeNode K f ε x →
      ¬ IsSimplifiedMergeNode K f ε x →
      simplifiedMergeEdgeVBy K f' lt' ε x = simplifiedMergeEdge K f ε (vertex K x) :=
    fun _ hx hx_not ↦ simplifiedMergeEdgeVBy_eq_of_isEpsBounded K hconn hinj hlt' hηε hε hbnd
      hmerge_node hmerge_le hx hx_not
  have hsplit_edge : ∀ x : V, IsSimplifiedContourTreeNode K f ε x →
      ¬ IsSimplifiedSplitNode K f ε x →
      simplifiedSplitEdgeVBy K f' lt' ε x = simplifiedSplitEdge K f ε (vertex K x) :=
    fun x hx hx_not ↦
      have hme := simplifiedMergeEdgeVBy_eq_of_isEpsBounded K hconn hinj_neg hlt'_neg hηε hε_neg
        (isEpsBounded_neg K hbnd) hsplit_node hsplit_le
        ((isSimplifiedContourTreeNode_neg_iff K f ε x).mpr hx) hx_not
      Prod.ext (congrArg Prod.snd hme) (congrArg Prod.fst hme)
  have hval : ∀ x : V, IsSimplifiedContourTreeNodeBy K f (fun u v ↦ f u < f v) ε x →
      f' x = f x := fun x hx ↦ (hbnd x).1 (isSimplifiedContourTreeNode_mono K hηε
    ((isSimplifiedContourTreeNodeBy_eq_isSimplifiedContourTreeNode K hinj ε x).mp hx))
  have hmerge_node' : ∀ x,
      IsSimplifiedMergeNodeBy K f' lt' ε x ↔
        IsSimplifiedMergeNodeBy K f (fun u v ↦ f u < f v) ε x := fun x ↦
    (hmerge_node x).trans (isSimplifiedMergeNodeBy_eq_isSimplifiedMergeNode K hinj ε x).symm
  have hsplit_node' : ∀ x,
      IsSimplifiedSplitNodeBy K f' lt' ε x ↔
        IsSimplifiedSplitNodeBy K f (fun u v ↦ f u < f v) ε x := fun x ↦
    (hsplit_node x).trans (isSimplifiedSplitNodeBy_eq_isSimplifiedSplitNode K hinj ε x).symm
  have hmerge_le' : ∀ a b,
      IsSimplifiedMergeNodeBy K f (fun u v ↦ f u < f v) ε a →
      IsSimplifiedMergeNodeBy K f (fun u v ↦ f u < f v) ε b →
      (MergeTreeLeBy K lt' a b ↔ MergeTreeLeBy K (fun u v ↦ f u < f v) a b) := fun a b ha hb ↦
    hmerge_le a b ((isSimplifiedMergeNodeBy_eq_isSimplifiedMergeNode K hinj ε a).mp ha)
      ((isSimplifiedMergeNodeBy_eq_isSimplifiedMergeNode K hinj ε b).mp hb)
  have hsplit_le' : ∀ a b,
      IsSimplifiedSplitNodeBy K f (fun u v ↦ f u < f v) ε a →
      IsSimplifiedSplitNodeBy K f (fun u v ↦ f u < f v) ε b →
      (MergeTreeLeBy K (fun u v ↦ lt' v u) a b ↔
        MergeTreeLeBy K (fun u v ↦ f v < f u) a b) := fun a b ha hb ↦ by
    have hs := hsplit_le a b ((isSimplifiedSplitNodeBy_eq_isSimplifiedSplitNode K hinj ε a).mp ha)
      ((isSimplifiedSplitNodeBy_eq_isSimplifiedSplitNode K hinj ε b).mp hb)
    have hrel : (fun u v : V ↦ f v < f u) = (fun u v : V ↦ (-f u) < (-f v)) :=
      funext₂ fun _ _ ↦ propext neg_lt_neg_iff.symm
    change MergeTreeLeBy K (fun u v ↦ lt' v u) a b ↔
      MergeTreeLeBy K (fun u v ↦ f v < f u) a b
    rwa [hrel]
  have hε_by : ε < f (globalMaxBy (fun u v ↦ f u < f v)) -
      f (globalMinBy (fun u v ↦ f u < f v)) := by
    rwa [globalMaxBy_eq_globalMax hinj, globalMinBy_eq_globalMin hinj]
  have hct := (contourTreeEdgesBy_congr K hconn hinj (fun h ↦ h) hlt' hε_by
    hmerge_node' hsplit_node' hmerge_le' hsplit_le'
    (fun x hx hx_not ↦ by
      rw [simplifiedMergeEdgeVBy_lt_eq_simplifiedMergeEdge K hinj]
      exact hmerge_edge x
        ((isSimplifiedContourTreeNodeBy_eq_isSimplifiedContourTreeNode K hinj ε x).mp hx)
        fun h ↦ hx_not ((isSimplifiedMergeNodeBy_eq_isSimplifiedMergeNode K hinj ε x).mpr h))
    (fun x hx hx_not ↦ by
      rw [simplifiedSplitEdgeVBy_lt_eq_simplifiedSplitEdge K hinj]
      exact hsplit_edge x
        ((isSimplifiedContourTreeNodeBy_eq_isSimplifiedContourTreeNode K hinj ε x).mp hx)
        fun h ↦ hx_not ((isSimplifiedSplitNodeBy_eq_isSimplifiedSplitNode K hinj ε x).mpr h))
    hval).trans (contourTreeEdgesBy_lt_eq_contourTreeEdges K hinj ε)
  have hpd := (persistenceDiagram0DBy_congr K hconn hinj (fun h ↦ h) hlt'
    (fun x ↦ (hmin_node x).trans (isSimplifiedMinBy_eq_isSimplifiedMin K hinj ε x).symm)
    (fun x ↦ (hmax_node x).trans (isSimplifiedMaxBy_eq_isSimplifiedMax K hinj ε x).symm)
    hmerge_node' hsplit_node' hmerge_le' hsplit_le' hval).trans
    (persistenceDiagram0DBy_lt_eq_persistenceDiagram0D K hinj ε)
  exact ⟨⟨hmerge_node, hmerge_le, isSimplifiedMergeEdgeBy_iff_of_merge_congr K hmerge_node
    hmerge_le⟩, hct, hpd⟩

end ContourTreeCongruenceBridge

section MainPreservationTheorems

private lemma simplifiedMin_equiv_of_isEpsBoundedBy {V : Type*}
    (K : AbstractSimplicialComplex V) [DecidableEq V] [Fintype V] [Nonempty V]
    (hconn : IsConnectedComplex K) {f f' : V → ℝ} (hinj : Function.Injective f)
    {lt' : V → V → Prop} [IsStrictTotalOrder V lt'] (hlt' : ∀ {u v : V}, f' u < f' v → lt' u v)
    {ξ ε η : ℝ} (hξ : 0 ≤ ξ) (h2ξ : 2 * ξ ≤ ε) (hη_eq : η = ε - 2 * ξ)
    (hε : ε < f (globalMax f) - f (globalMin f)) (hbnd : IsEpsBounded K f η f')
    (herr : ∀ x, |f' x - f x| ≤ ξ) :
    ∀ x : V, IsSimplifiedMinBy K f' lt' ε x ↔ IsSimplifiedMin K f ε x := fun x ↦ by
  refine ⟨fun hx' ↦ by_contra fun hx_not ↦
    absurd hx'.2 (not_lt_of_ge (minPersistenceBy_le_of_not_simplifiedMin K hconn hinj hlt'
      hξ h2ξ hη_eq hε hbnd herr hx'.1 hx_not)), fun hx ↦ ?_⟩
  obtain ⟨hx'_loc, hdeath⟩ := simplifiedMin_preserved_of_isEpsBoundedBy K hconn hinj hlt'
    (by linarith) hbnd ⟨hx.1, lt_of_le_of_lt (by linarith) hx.2⟩
  exact ⟨hx'_loc.1, by
    have hs_node : IsSimplifiedMergeNode K f η (elderDeath K f x) := by
      by_cases hxmin : x = globalMin f
      · rw [hxmin, elderDeath_globalMin K hinj]; exact isSimplifiedMergeNode_globalMax K f η
      · exact (elderDeath_witness_of_ne_globalMin K hconn hinj
          ⟨hx.1, lt_of_le_of_lt (by linarith) hx.2⟩ hxmin).2.1
    change ε < f' (elderDeathBy K lt' x) - f' x
    rw [hdeath, (hbnd (elderDeath K f x)).1 (Or.inl hs_node),
      (hbnd x).1 (Or.inl (Or.inl ⟨hx.1, lt_of_le_of_lt (by linarith) hx.2⟩))]
    exact hx.2⟩

private lemma simplified_all_preservedBy {V : Type*}
    (K : AbstractSimplicialComplex V) [DecidableEq V] [Fintype V] [Nonempty V]
    [SimplyConnectedSpace (Realization K)] {f f' : V → ℝ} (hinj : Function.Injective f)
    {lt' : V → V → Prop} [IsStrictTotalOrder V lt'] (hlt' : ∀ {u v : V}, f' u < f' v → lt' u v)
    {ξ ε η : ℝ} (hξ : 0 ≤ ξ) (h2ξ : 2 * ξ ≤ ε) (hη_eq : η = ε - 2 * ξ)
    (hε : ε < f (globalMax f) - f (globalMin f)) (hbnd : IsEpsBounded K f η f')
    (herr : ∀ x, |f' x - f x| ≤ ξ) :
    ((∀ x : V, IsSimplifiedMergeNodeBy K f' lt' ε x ↔ IsSimplifiedMergeNode K f ε x) ∧
      (∀ a b : V, IsSimplifiedMergeNode K f ε a → IsSimplifiedMergeNode K f ε b →
        (MergeTreeLeBy K lt' a b ↔ MergeTreeLe K f a b)) ∧
      (∀ a b : V, IsSimplifiedMergeEdgeBy K f' lt' ε a b ↔ IsSimplifiedMergeEdge K f ε a b)) ∧
    contourTreeEdgesBy K f' lt' ε = contourTreeEdges K f ε ∧
    persistenceDiagram0DBy K f' lt' ε = persistenceDiagram0D K f ε := by
  have hconn := isConnectedComplex_of_simplyConnectedSpace K
  exact all_preserved_of_extrema_equivBy K hconn hinj hlt' (by linarith) hε hbnd
    (simplifiedMin_equiv_of_isEpsBoundedBy K hconn hinj hlt' hξ h2ξ hη_eq hε hbnd herr)
    (simplifiedMin_equiv_of_isEpsBoundedBy K hconn (f' := fun z ↦ -f' z)
      (lt' := fun u v ↦ lt' v u) (fun _ _ h ↦ hinj (neg_inj.mp h))
      (fun h ↦ hlt' (neg_lt_neg_iff.mp h)) hξ h2ξ hη_eq
      ((ctp_neg_range_eq f).symm ▸ hε) (isEpsBounded_neg K hbnd)
      fun x ↦ by rw [show -f' x - -f x = -(f' x - f x) by ring, abs_neg]; exact herr x)

private lemma mergeTree_congr_of_lt_eq {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] [Nonempty V] {f' : V → ℝ} (hinj' : Function.Injective f')
    {f : V → ℝ} {ε : ℝ}
    (h : let _ := isStrictTotalOrder_lt_of_injective hinj'
      (∀ x : V, IsSimplifiedMergeNodeBy K f' (fun u v ↦ f' u < f' v) ε x ↔
        IsSimplifiedMergeNode K f ε x) ∧
      (∀ a b : V, IsSimplifiedMergeNode K f ε a → IsSimplifiedMergeNode K f ε b →
        (MergeTreeLeBy K (fun u v ↦ f' u < f' v) a b ↔ MergeTreeLe K f a b)) ∧
      (∀ a b : V, IsSimplifiedMergeEdgeBy K f' (fun u v ↦ f' u < f' v) ε a b ↔
        IsSimplifiedMergeEdge K f ε a b)) :
    (∀ x : V, IsSimplifiedMergeNode K f' ε x ↔ IsSimplifiedMergeNode K f ε x) ∧
    (∀ a b : V, IsSimplifiedMergeNode K f ε a → IsSimplifiedMergeNode K f ε b →
      (MergeTreeLe K f' a b ↔ MergeTreeLe K f a b)) ∧
    (∀ a b : V, IsSimplifiedMergeEdge K f' ε a b ↔ IsSimplifiedMergeEdge K f ε a b) := by
  have := isStrictTotalOrder_lt_of_injective hinj'
  rcases h with ⟨h1, h2, h3⟩
  exact ⟨fun x ↦ (isSimplifiedMergeNodeBy_eq_isSimplifiedMergeNode K hinj' ε x).symm.trans (h1 x),
    fun a b ha hb ↦ h2 a b ha hb,
    fun a b ↦ (isSimplifiedMergeEdgeBy_eq_isSimplifiedMergeEdge K hinj' ε a b).symm.trans (h3 a b)⟩

/-- Preservation of `ε`-simplified merge trees under an arbitrary strict total tie-breaking order
`lt'` extending `<` on `f'`, without assuming injectivity of `f'`. -/
theorem simplifiedMergeTree_preservedBy {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] [Nonempty V] [SimplyConnectedSpace (Realization K)]
    {f f' : V → ℝ} (hinj : Function.Injective f) {lt' : V → V → Prop} [IsStrictTotalOrder V lt']
    (hlt' : ∀ {u v : V}, f' u < f' v → lt' u v) {ξ ε η : ℝ} (hξ : 0 ≤ ξ) (h2ξ : 2 * ξ ≤ ε)
    (hη_eq : η = ε - 2 * ξ) (hε : ε < f (globalMax f) - f (globalMin f))
    (hbnd : IsEpsBounded K f η f') (herr : ∀ x, |f' x - f x| ≤ ξ) :
    (∀ x : V, IsSimplifiedMergeNodeBy K f' lt' ε x ↔ IsSimplifiedMergeNode K f ε x) ∧
    (∀ a b : V, IsSimplifiedMergeNode K f ε a → IsSimplifiedMergeNode K f ε b →
      (MergeTreeLeBy K lt' a b ↔ MergeTreeLe K f a b)) ∧
    (∀ a b : V, IsSimplifiedMergeEdgeBy K f' lt' ε a b ↔ IsSimplifiedMergeEdge K f ε a b) :=
  (simplified_all_preservedBy K hinj hlt' hξ h2ξ hη_eq hε hbnd herr).1

/-- Preservation of `ε`-simplified merge trees for vertex-injective fields `f` and `f'` under
`IsEpsBounded K f (ε - 2ξ) f'` with `0 ≤ ξ` and `2ξ ≤ ε`. -/
theorem simplifiedMergeTree_preserved {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] [Nonempty V] [SimplyConnectedSpace (Realization K)]
    {f f' : V → ℝ} (hinj : Function.Injective f) (hinj' : Function.Injective f')
    {ξ ε η : ℝ} (hξ : 0 ≤ ξ) (h2ξ : 2 * ξ ≤ ε) (hη_eq : η = ε - 2 * ξ)
    (hε : ε < f (globalMax f) - f (globalMin f)) (hbnd : IsEpsBounded K f η f')
    (herr : ∀ x, |f' x - f x| ≤ ξ) :
    (∀ x : V, IsSimplifiedMergeNode K f' ε x ↔ IsSimplifiedMergeNode K f ε x) ∧
    (∀ a b : V, IsSimplifiedMergeNode K f ε a → IsSimplifiedMergeNode K f ε b →
      (MergeTreeLe K f' a b ↔ MergeTreeLe K f a b)) ∧
    (∀ a b : V, IsSimplifiedMergeEdge K f' ε a b ↔ IsSimplifiedMergeEdge K f ε a b) :=
  have := isStrictTotalOrder_lt_of_injective hinj'
  mergeTree_congr_of_lt_eq K hinj'
    (simplifiedMergeTree_preservedBy K hinj (lt' := fun u v ↦ f' u < f' v) (fun h ↦ h)
      hξ h2ξ hη_eq hε hbnd herr)

/-- Preservation of `ε`-simplified contour trees under any strict total tie-breaking order `lt'`
extending `<` on `f'`, without assuming injectivity of `f'`. -/
theorem simplifiedContourTreeBy_preserved {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] [Nonempty V] [SimplyConnectedSpace (Realization K)]
    {f f' : V → ℝ} (hinj : Function.Injective f) {lt' : V → V → Prop} [IsStrictTotalOrder V lt']
    (hlt' : ∀ {u v : V}, f' u < f' v → lt' u v) {ξ ε η : ℝ} (hξ : 0 ≤ ξ) (h2ξ : 2 * ξ ≤ ε)
    (hη_eq : η = ε - 2 * ξ) (hε : ε < f (globalMax f) - f (globalMin f))
    (hbnd : IsEpsBounded K f η f') (herr : ∀ x, |f' x - f x| ≤ ξ) :
    contourTreeEdgesBy K f' lt' ε = contourTreeEdges K f ε :=
  (simplified_all_preservedBy K hinj hlt' hξ h2ξ hη_eq hε hbnd herr).2.1

/-- Preservation of `ε`-simplified contour trees: if `f` and `f'` are vertex-injective fields
within pointwise error `ξ` and `f'` satisfies `IsEpsBounded K f (ε - 2ξ) f'` with `0 ≤ ξ` and
`2ξ ≤ ε`, then `f` and `f'` have identical `ε`-simplified contour tree edges. -/
theorem simplifiedContourTree_preserved {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] [Nonempty V] [SimplyConnectedSpace (Realization K)]
    {f f' : V → ℝ} (hinj : Function.Injective f) (hinj' : Function.Injective f')
    {ξ ε η : ℝ} (hξ : 0 ≤ ξ) (h2ξ : 2 * ξ ≤ ε) (hη_eq : η = ε - 2 * ξ)
    (hε : ε < f (globalMax f) - f (globalMin f)) (hbnd : IsEpsBounded K f η f')
    (herr : ∀ x, |f' x - f x| ≤ ξ) : contourTreeEdges K f' ε = contourTreeEdges K f ε := by
  have := isStrictTotalOrder_lt_of_injective hinj'
  rw [← contourTreeEdgesBy_lt_eq_contourTreeEdges K hinj' ε]
  exact simplifiedContourTreeBy_preserved K hinj (fun h ↦ h) hξ h2ξ hη_eq hε hbnd herr

private lemma featureZ_contourTree_and_diagram_auxBy {V : Type*}
    (K : AbstractSimplicialComplex V) [DecidableEq V] [Fintype V] [Nonempty V]
    [SimplyConnectedSpace (Realization K)] (clf : StarClassifier K) (e : V ≃ Fin (Fintype.card V))
    (f g : V → ℝ) {ξ ε η : ℝ} (P : ℕ) (hξ : 0 ≤ ξ)
    (hη : η < f (globalMax f) - f (globalMin f))
    (hpres : ∀ f' : V → ℝ, IsEpsBounded K f η f' → (∀ x, |f' x - f x| ≤ ξ) →
      (∀ x, clf.label f x = clf.label f' x) →
      ((∀ x : V, IsSimplifiedMergeNodeSOS K e f' ε x ↔ IsSimplifiedMergeNode K f ε x) ∧
        (∀ a b : V, IsSimplifiedMergeNode K f ε a → IsSimplifiedMergeNode K f ε b →
          (MergeTreeLeSOS K e f' a b ↔ MergeTreeLe K f a b)) ∧
        (∀ a b : V, IsSimplifiedMergeEdgeSOS K e f' ε a b ↔ IsSimplifiedMergeEdge K f ε a b)) ∧
      contourTreeEdgesSOS K e f' ε = contourTreeEdges K f ε ∧
      persistenceDiagram0DSOS K e f' ε = persistenceDiagram0D K f ε)
    (hinj : Function.Injective f) :
    let st := featureZPipeline K clf
      (clampedContourTreeLowerBound K f ξ η) (clampedContourTreeUpperBound K f ξ η) f g ξ P
    ((∀ x : V, |st.val x - f x| ≤ ξ) ∧
      (∀ p : Realization K, |plExtension K st.val p - plExtension K f p| ≤ ξ) ∧
      (∀ x : V, IsSimplifiedMergeNodeSOS K e st.val ε x ↔ IsSimplifiedMergeNode K f ε x) ∧
      (∀ a b : V, IsSimplifiedMergeNode K f ε a → IsSimplifiedMergeNode K f ε b →
        (MergeTreeLeSOS K e st.val a b ↔ MergeTreeLe K f a b)) ∧
      (∀ a b : V, IsSimplifiedMergeEdgeSOS K e st.val ε a b ↔ IsSimplifiedMergeEdge K f ε a b)) ∧
    ((∀ x : V, |st.val x - f x| ≤ ξ) ∧
      (∀ p : Realization K, |plExtension K st.val p - plExtension K f p| ≤ ξ) ∧
      contourTreeEdgesSOS K e st.val ε = contourTreeEdges K f ε) ∧
    ((∀ x : V, |st.val x - f x| ≤ ξ) ∧
      (∀ p : Realization K, |plExtension K st.val p - plExtension K f p| ≤ ξ) ∧
      persistenceDiagram0DSOS K e st.val ε = persistenceDiagram0D K f ε) := by
  obtain ⟨_, hin, hlbl, herr, hpl⟩ := featureZPipeline_spec K clf
    (L := clampedContourTreeLowerBound K f ξ η)
    (U := clampedContourTreeUpperBound K f ξ η) g P hξ
    (fun _ ↦ le_max_left _ _) (fun _ ↦ min_le_left _ _)
  obtain ⟨hmerge, htree, hdiag⟩ := hpres _
    ((isEpsBounded_of_isInBounds K (isConnectedComplex_of_simplyConnectedSpace K)
      hinj hξ hη hin (globalMin f)).1) herr hlbl
  exact ⟨⟨herr, hpl, hmerge.1, hmerge.2.1, hmerge.2.2⟩, ⟨herr, hpl, htree⟩, ⟨herr, hpl, hdiag⟩⟩

/-- Output quantization state of `featureZPipeline` for `ε`-simplified contour tree and 0D
persistence preservation under `η`-clamped bounds (`η = ε - 2ξ`) and an empty classifier family. -/
noncomputable abbrev simplifiedContourTreeState {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] [Nonempty V] (f g : V → ℝ) (ξ ε : ℝ) (P : ℕ) : QuantState V :=
  featureZPipeline K (finStarClassifier (fun i : Fin 0 ↦ i.elim0))
    (clampedContourTreeLowerBound K f ξ (ε - 2 * ξ))
    (clampedContourTreeUpperBound K f ξ (ε - 2 * ξ)) f g ξ P

private lemma simplified_all_preserved_featureZ_aux {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] [Nonempty V] [SimplyConnectedSpace (Realization K)]
    (e : V ≃ Fin (Fintype.card V)) (f g : V → ℝ) {ξ ε : ℝ} (P : ℕ) (hξ : 0 ≤ ξ)
    (h2ξ : 2 * ξ ≤ ε) (hε : ε < f (globalMax f) - f (globalMin f))
    (hinj : Function.Injective f) :
    let st := simplifiedContourTreeState K f g ξ ε P
    ((∀ x : V, |st.val x - f x| ≤ ξ) ∧
      (∀ p : Realization K, |plExtension K st.val p - plExtension K f p| ≤ ξ) ∧
      (∀ x : V, IsSimplifiedMergeNodeSOS K e st.val ε x ↔ IsSimplifiedMergeNode K f ε x) ∧
      (∀ a b : V, IsSimplifiedMergeNode K f ε a → IsSimplifiedMergeNode K f ε b →
        (MergeTreeLeSOS K e st.val a b ↔ MergeTreeLe K f a b)) ∧
      (∀ a b : V, IsSimplifiedMergeEdgeSOS K e st.val ε a b ↔ IsSimplifiedMergeEdge K f ε a b)) ∧
    ((∀ x : V, |st.val x - f x| ≤ ξ) ∧
      (∀ p : Realization K, |plExtension K st.val p - plExtension K f p| ≤ ξ) ∧
      contourTreeEdgesSOS K e st.val ε = contourTreeEdges K f ε) ∧
    ((∀ x : V, |st.val x - f x| ≤ ξ) ∧
      (∀ p : Realization K, |plExtension K st.val p - plExtension K f p| ≤ ξ) ∧
      persistenceDiagram0DSOS K e st.val ε = persistenceDiagram0D K f ε) :=
  featureZ_contourTree_and_diagram_auxBy K _ e f g P hξ (by linarith) (fun f' hbnd herr _ ↦
    simplified_all_preservedBy K hinj (fun h ↦ sosRel_of_lt e h) hξ h2ξ rfl hε hbnd herr) hinj

/-- Full-pipeline `ε`-simplified merge tree preservation using clamped bounds at `η = ε - 2ξ` and
Simulation of Simplicity tie-breaking `e` (unconditional without output injectivity). -/
theorem simplifiedMergeTree_preserved_featureZ {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] [Nonempty V] [SimplyConnectedSpace (Realization K)]
    (e : V ≃ Fin (Fintype.card V)) (f g : V → ℝ) {ξ ε : ℝ} (P : ℕ) (hξ : 0 ≤ ξ)
    (h2ξ : 2 * ξ ≤ ε) (hε : ε < f (globalMax f) - f (globalMin f))
    (hinj : Function.Injective f) :
    let st := simplifiedContourTreeState K f g ξ ε P
    (∀ x : V, |st.val x - f x| ≤ ξ) ∧
    (∀ p : Realization K, |plExtension K st.val p - plExtension K f p| ≤ ξ) ∧
    (∀ x : V, IsSimplifiedMergeNodeSOS K e st.val ε x ↔ IsSimplifiedMergeNode K f ε x) ∧
    (∀ a b : V, IsSimplifiedMergeNode K f ε a → IsSimplifiedMergeNode K f ε b →
      (MergeTreeLeSOS K e st.val a b ↔ MergeTreeLe K f a b)) ∧
    (∀ a b : V, IsSimplifiedMergeEdgeSOS K e st.val ε a b ↔
      IsSimplifiedMergeEdge K f ε a b) :=
  (simplified_all_preserved_featureZ_aux K e f g P hξ h2ξ hε hinj).1

/-- Full-pipeline `ε`-simplified contour tree preservation using clamped bounds at `η = ε - 2ξ` and
Simulation of Simplicity tie-breaking `e` (unconditional without output injectivity). -/
theorem simplifiedContourTree_preserved_featureZ {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] [Nonempty V] [SimplyConnectedSpace (Realization K)]
    (e : V ≃ Fin (Fintype.card V)) (f g : V → ℝ) {ξ ε : ℝ} (P : ℕ) (hξ : 0 ≤ ξ)
    (h2ξ : 2 * ξ ≤ ε) (hε : ε < f (globalMax f) - f (globalMin f))
    (hinj : Function.Injective f) :
    let st := simplifiedContourTreeState K f g ξ ε P
    (∀ x : V, |st.val x - f x| ≤ ξ) ∧
    (∀ p : Realization K, |plExtension K st.val p - plExtension K f p| ≤ ξ) ∧
    contourTreeEdgesSOS K e st.val ε = contourTreeEdges K f ε :=
  (simplified_all_preserved_featureZ_aux K e f g P hξ h2ξ hε hinj).2.1

/-- Nondegenerate star classifier preserving strict local minima and local maxima at every vertex.
-/
noncomputable def extremumStarClassifier {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] : StarClassifier K := by
  classical
  have hext : ∀ (f₁ f₂ : V → ℝ) (x : V), (∀ z ∈ closedStarVertices K x, f₁ z = f₂ z) →
      (IsLocalMin K f₁ x ↔ IsLocalMin K f₂ x) ∧ (IsLocalMax K f₁ x ↔ IsLocalMax K f₂ x) :=
    fun f₁ f₂ x hc ↦
      have h : ∀ w ∈ linkVertices K x, f₁ x = f₂ x ∧ f₁ w = f₂ w := fun w hw ↦
        ⟨hc x (self_mem_closedStarVertices K x),
          hc w (linkVertices_subset_closedStarVertices K x hw)⟩
      ⟨forall₂_congr fun w hw ↦ by dsimp only; rw [(h w hw).1, (h w hw).2],
        forall₂_congr fun w hw ↦ by dsimp only; rw [(h w hw).1, (h w hw).2]⟩
  exact
    { label := fun f x ↦
        (if IsLocalMin K f x then (1 : ℤ) else 0) + (if IsLocalMax K f x then 2 else 0)
      isBad := fun f f' x y ↦ y ∈ closedStarVertices K x ∧
        ¬ ((IsLocalMin K f x ↔ IsLocalMin K f' x) ∧ (IsLocalMax K f x ↔ IsLocalMax K f' x))
      correctlyClassified_iff := fun f f' x ↦ by
        refine (⟨fun h ↦ by_contra fun hnot ↦ h x (self_mem_closedStarVertices K x)
            ⟨self_mem_closedStarVertices K x, hnot⟩, fun h y _ ⟨_, hnot⟩ ↦ hnot h⟩ :
          (∀ y ∈ closedStarVertices K x, ¬ (y ∈ closedStarVertices K x ∧
            ¬ ((IsLocalMin K f x ↔ IsLocalMin K f' x) ∧
              (IsLocalMax K f x ↔ IsLocalMax K f' x)))) ↔
            ((IsLocalMin K f x ↔ IsLocalMin K f' x) ∧
              (IsLocalMax K f x ↔ IsLocalMax K f' x))).trans ?_
        by_cases h1 : IsLocalMin K f x <;> by_cases h2 : IsLocalMax K f x <;>
          by_cases h3 : IsLocalMin K f' x <;> by_cases h4 : IsLocalMax K f' x <;>
          (simp only [h1, h2, h3, h4, ite_true, ite_false]; norm_num)
      nondegenerate := fun f f' x ⟨_, _, _, hnot⟩ ↦ by
        by_cases hall : ∀ z ∈ closedStarVertices K x, f' z = f z
        · exact False.elim (hnot (hext f f' x fun z hz ↦ (hall z hz).symm))
        · push Not at hall; obtain ⟨z, hz, hne⟩ := hall; exact ⟨z, hz, ⟨hz, hnot⟩, hne⟩
      isBad_congr := fun f f₁ f₂ x hcongr y _ ↦ by
        obtain ⟨hmin, hmax⟩ := hext f₁ f₂ x hcongr; simp only [hmin, hmax] }

/-- Equality of `extremumStarClassifier` labels at `x` iff `x` has identical local-minimum and
local-maximum status under `f` and `f'`. -/
@[simp, grind =]
theorem extremumStarClassifier_label_eq_iff {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] (f f' : V → ℝ) (x : V) :
    (extremumStarClassifier K).label f x = (extremumStarClassifier K).label f' x ↔
      (IsLocalMin K f x ↔ IsLocalMin K f' x) ∧ (IsLocalMax K f x ↔ IsLocalMax K f' x) := by
  classical
  change ((if IsLocalMin K f x then (1 : ℤ) else 0) + (if IsLocalMax K f x then 2 else 0) =
    (if IsLocalMin K f' x then (1 : ℤ) else 0) + (if IsLocalMax K f' x then 2 else 0)) ↔ _
  by_cases h1 : IsLocalMin K f x <;> by_cases h2 : IsLocalMax K f x <;>
    by_cases h3 : IsLocalMin K f' x <;> by_cases h4 : IsLocalMax K f' x <;>
    (simp only [h1, h2, h3, h4, ite_true, ite_false]; norm_num)

/-- Nondegenerate star classifier preserving Simulation of Simplicity local minima and local maxima
under vertex enumeration `e` at every vertex. -/
noncomputable def extremumStarClassifierSOS {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] (e : V ≃ Fin (Fintype.card V)) : StarClassifier K := by
  classical
  have hext : ∀ (f₁ f₂ : V → ℝ) (x : V), (∀ z ∈ closedStarVertices K x, f₁ z = f₂ z) →
      (IsLocalMinBy K (sosRel e f₁) x ↔ IsLocalMinBy K (sosRel e f₂) x) ∧
        (IsLocalMaxBy K (sosRel e f₁) x ↔ IsLocalMaxBy K (sosRel e f₂) x) :=
    fun f₁ f₂ x hc ↦
      have h : ∀ w ∈ linkVertices K x, f₁ x = f₂ x ∧ f₁ w = f₂ w := fun w hw ↦
        ⟨hc x (self_mem_closedStarVertices K x),
          hc w (linkVertices_subset_closedStarVertices K x hw)⟩
      ⟨forall₂_congr fun w hw ↦ by rw [sosRel_iff, sosRel_iff, (h w hw).1, (h w hw).2],
        forall₂_congr fun w hw ↦ by rw [sosRel_iff, sosRel_iff, (h w hw).1, (h w hw).2]⟩
  exact
    { label := fun f x ↦
        (if IsLocalMinBy K (sosRel e f) x then (1 : ℤ) else 0) +
          (if IsLocalMaxBy K (sosRel e f) x then 2 else 0)
      isBad := fun f f' x y ↦ y ∈ closedStarVertices K x ∧
        ¬ ((IsLocalMinBy K (sosRel e f) x ↔ IsLocalMinBy K (sosRel e f') x) ∧
            (IsLocalMaxBy K (sosRel e f) x ↔ IsLocalMaxBy K (sosRel e f') x))
      correctlyClassified_iff := fun f f' x ↦ by
        refine (⟨fun h ↦ by_contra fun hnot ↦ h x (self_mem_closedStarVertices K x)
            ⟨self_mem_closedStarVertices K x, hnot⟩, fun h y _ ⟨_, hnot⟩ ↦ hnot h⟩ :
          (∀ y ∈ closedStarVertices K x, ¬ (y ∈ closedStarVertices K x ∧
            ¬ ((IsLocalMinBy K (sosRel e f) x ↔ IsLocalMinBy K (sosRel e f') x) ∧
              (IsLocalMaxBy K (sosRel e f) x ↔ IsLocalMaxBy K (sosRel e f') x)))) ↔
            ((IsLocalMinBy K (sosRel e f) x ↔ IsLocalMinBy K (sosRel e f') x) ∧
              (IsLocalMaxBy K (sosRel e f) x ↔ IsLocalMaxBy K (sosRel e f') x))).trans ?_
        by_cases h1 : IsLocalMinBy K (sosRel e f) x <;>
          by_cases h2 : IsLocalMaxBy K (sosRel e f) x <;>
          by_cases h3 : IsLocalMinBy K (sosRel e f') x <;>
          by_cases h4 : IsLocalMaxBy K (sosRel e f') x <;>
          (simp only [h1, h2, h3, h4, ite_true, ite_false]; norm_num)
      nondegenerate := fun f f' x ⟨_, _, _, hnot⟩ ↦ by
        by_cases hall : ∀ z ∈ closedStarVertices K x, f' z = f z
        · exact False.elim (hnot (hext f f' x fun z hz ↦ (hall z hz).symm))
        · push Not at hall; obtain ⟨z, hz, hne⟩ := hall; exact ⟨z, hz, ⟨hz, hnot⟩, hne⟩
      isBad_congr := fun f f₁ f₂ x hcongr y _ ↦ by
        obtain ⟨hmin, hmax⟩ := hext f₁ f₂ x hcongr; simp only [hmin, hmax] }

/-- Equality of `extremumStarClassifierSOS` labels at `x` iff `x` has identical SOS local-minimum
and local-maximum status under `f` and `f'`. -/
@[simp, grind =]
theorem extremumStarClassifierSOS_label_eq_iff {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] (e : V ≃ Fin (Fintype.card V)) (f f' : V → ℝ) (x : V) :
    (extremumStarClassifierSOS K e).label f x = (extremumStarClassifierSOS K e).label f' x ↔
      (IsLocalMinBy K (sosRel e f) x ↔ IsLocalMinBy K (sosRel e f') x) ∧
        (IsLocalMaxBy K (sosRel e f) x ↔ IsLocalMaxBy K (sosRel e f') x) := by
  classical
  change ((if IsLocalMinBy K (sosRel e f) x then (1 : ℤ) else 0) +
      (if IsLocalMaxBy K (sosRel e f) x then 2 else 0) =
    (if IsLocalMinBy K (sosRel e f') x then (1 : ℤ) else 0) +
      (if IsLocalMaxBy K (sosRel e f') x then 2 else 0)) ↔ _
  by_cases h1 : IsLocalMinBy K (sosRel e f) x <;>
    by_cases h2 : IsLocalMaxBy K (sosRel e f) x <;>
    by_cases h3 : IsLocalMinBy K (sosRel e f') x <;>
    by_cases h4 : IsLocalMaxBy K (sosRel e f') x <;>
    (simp only [h1, h2, h3, h4, ite_true, ite_false]; norm_num)

private lemma isLocalMinBy_sosRel_iff {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] (e : V ≃ Fin (Fintype.card V)) {f : V → ℝ}
    (hinj : Function.Injective f) (x : V) :
    IsLocalMinBy K (sosRel e f) x ↔ IsLocalMin K f x := by
  simp only [isLocalMinBy_iff, isLocalMin_iff, sosRel_iff_lt e hinj]

private lemma isLocalMaxBy_sosRel_iff {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] (e : V ≃ Fin (Fintype.card V)) {f : V → ℝ}
    (hinj : Function.Injective f) (x : V) :
    IsLocalMaxBy K (sosRel e f) x ↔ IsLocalMax K f x := by
  simp only [isLocalMaxBy_iff, isLocalMax_iff, sosRel_iff_lt e hinj]

private lemma unsimplified_all_preservedBy {V : Type*}
    (K : AbstractSimplicialComplex V) [DecidableEq V] [Fintype V] [Nonempty V]
    [SimplyConnectedSpace (Realization K)] {f f' : V → ℝ} (hinj : Function.Injective f)
    {lt' : V → V → Prop} [IsStrictTotalOrder V lt'] (hlt' : ∀ {u v : V}, f' u < f' v → lt' u v)
    (hrange : 0 < f (globalMax f) - f (globalMin f)) (hbnd : IsEpsBounded K f 0 f')
    (hext : ∀ x : V,
      (IsLocalMinBy K lt' x ↔ IsLocalMin K f x) ∧ (IsLocalMaxBy K lt' x ↔ IsLocalMax K f x)) :
    ((∀ x : V, IsSimplifiedMergeNodeBy K f' lt' 0 x ↔ IsSimplifiedMergeNode K f 0 x) ∧
      (∀ a b : V, IsSimplifiedMergeNode K f 0 a → IsSimplifiedMergeNode K f 0 b →
        (MergeTreeLeBy K lt' a b ↔ MergeTreeLe K f a b)) ∧
      (∀ a b : V, IsSimplifiedMergeEdgeBy K f' lt' 0 a b ↔ IsSimplifiedMergeEdge K f 0 a b)) ∧
    contourTreeEdgesBy K f' lt' 0 = contourTreeEdges K f 0 ∧
    persistenceDiagram0DBy K f' lt' 0 = persistenceDiagram0D K f 0 := by
  have hconn := isConnectedComplex_of_simplyConnectedSpace K
  have hmin_ne_max : globalMin f ≠ globalMax f :=
    fun h ↦ lt_irrefl (0 : ℝ) (by rw [h, sub_self] at hrange; exact hrange)
  have hex_ne : ∀ x : V, ∃ v : V, v ≠ x := fun x ↦
    if hx : x = globalMin f then ⟨globalMax f, hx ▸ hmin_ne_max.symm⟩
    else ⟨globalMin f, fun h ↦ hx h.symm⟩
  have hinj_neg : Function.Injective (fun z ↦ -f z) := fun _ _ h ↦ hinj (neg_inj.mp h)
  have hlt'_neg : ∀ {u v : V}, (-f') u < (-f') v → lt' v u := fun h ↦ hlt' (neg_lt_neg_iff.mp h)
  exact all_preserved_of_extrema_equivBy K hconn hinj hlt' le_rfl hrange hbnd
    (fun x ↦ ⟨fun hx' ↦
        (isSimplifiedMin_zero_iff K hconn hinj (hex_ne x)).mpr ((hext x).1.mp hx'.1),
      fun hx ↦ (simplifiedMin_preserved_of_isEpsBoundedBy K hconn hinj hlt' le_rfl hbnd hx).1⟩)
    (fun x ↦ ⟨fun hx' ↦ by
        rw [isSimplifiedMax_iff, isSimplifiedMin_zero_iff K hconn hinj_neg (hex_ne x),
          isLocalMin_neg_iff]
        exact (hext x).2.mp hx'.1,
      fun hx ↦ (simplifiedMax_preserved_of_isEpsBoundedBy K hconn hinj hlt' le_rfl hbnd hx).1⟩)

/-- Preservation of unsimplified merge trees under an arbitrary strict total tie-breaking order
`lt'` extending `<` on `f'`, without assuming injectivity of `f'`. -/
theorem unsimplifiedMergeTree_preservedBy {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] [Nonempty V] [SimplyConnectedSpace (Realization K)]
    {f f' : V → ℝ} (hinj : Function.Injective f) {lt' : V → V → Prop} [IsStrictTotalOrder V lt']
    (hlt' : ∀ {u v : V}, f' u < f' v → lt' u v)
    (hrange : 0 < f (globalMax f) - f (globalMin f)) (hbnd : IsEpsBounded K f 0 f')
    (hext : ∀ x : V,
      (IsLocalMinBy K lt' x ↔ IsLocalMin K f x) ∧ (IsLocalMaxBy K lt' x ↔ IsLocalMax K f x)) :
    (∀ x : V, IsSimplifiedMergeNodeBy K f' lt' 0 x ↔ IsSimplifiedMergeNode K f 0 x) ∧
    (∀ a b : V, IsSimplifiedMergeNode K f 0 a → IsSimplifiedMergeNode K f 0 b →
      (MergeTreeLeBy K lt' a b ↔ MergeTreeLe K f a b)) ∧
    (∀ a b : V, IsSimplifiedMergeEdgeBy K f' lt' 0 a b ↔ IsSimplifiedMergeEdge K f 0 a b) :=
  (unsimplified_all_preservedBy K hinj hlt' hrange hbnd hext).1

/-- Preservation of unsimplified merge trees for vertex-injective fields `f` and `f'`. -/
theorem unsimplifiedMergeTree_preserved {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] [Nonempty V] [SimplyConnectedSpace (Realization K)]
    {f f' : V → ℝ} (hinj : Function.Injective f) (hinj' : Function.Injective f')
    (hrange : 0 < f (globalMax f) - f (globalMin f)) (hbnd : IsEpsBounded K f 0 f')
    (hext : ∀ x : V,
      (IsLocalMin K f' x ↔ IsLocalMin K f x) ∧ (IsLocalMax K f' x ↔ IsLocalMax K f x)) :
    (∀ x : V, IsSimplifiedMergeNode K f' 0 x ↔ IsSimplifiedMergeNode K f 0 x) ∧
    (∀ a b : V, IsSimplifiedMergeNode K f 0 a → IsSimplifiedMergeNode K f 0 b →
      (MergeTreeLe K f' a b ↔ MergeTreeLe K f a b)) ∧
    (∀ a b : V, IsSimplifiedMergeEdge K f' 0 a b ↔ IsSimplifiedMergeEdge K f 0 a b) :=
  have := isStrictTotalOrder_lt_of_injective hinj'
  mergeTree_congr_of_lt_eq K hinj'
    (unsimplifiedMergeTree_preservedBy K hinj (lt' := fun u v ↦ f' u < f' v) (fun h ↦ h)
      hrange hbnd hext)

private lemma unsimplified_all_preserved_featureZ_aux {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] [Nonempty V] [SimplyConnectedSpace (Realization K)]
    (e : V ≃ Fin (Fintype.card V)) (f g : V → ℝ) {ξ : ℝ} (P : ℕ) (hξ : 0 ≤ ξ)
    (hrange : 0 < f (globalMax f) - f (globalMin f)) (hinj : Function.Injective f) :
    let st := featureZPipeline K (extremumStarClassifierSOS K e)
      (clampedContourTreeLowerBound K f ξ 0) (clampedContourTreeUpperBound K f ξ 0) f g ξ P
    ((∀ x : V, |st.val x - f x| ≤ ξ) ∧
      (∀ p : Realization K, |plExtension K st.val p - plExtension K f p| ≤ ξ) ∧
      (∀ x : V, IsSimplifiedMergeNodeSOS K e st.val 0 x ↔ IsSimplifiedMergeNode K f 0 x) ∧
      (∀ a b : V, IsSimplifiedMergeNode K f 0 a → IsSimplifiedMergeNode K f 0 b →
        (MergeTreeLeSOS K e st.val a b ↔ MergeTreeLe K f a b)) ∧
      (∀ a b : V, IsSimplifiedMergeEdgeSOS K e st.val 0 a b ↔ IsSimplifiedMergeEdge K f 0 a b)) ∧
    ((∀ x : V, |st.val x - f x| ≤ ξ) ∧
      (∀ p : Realization K, |plExtension K st.val p - plExtension K f p| ≤ ξ) ∧
      contourTreeEdgesSOS K e st.val 0 = contourTreeEdges K f 0) ∧
    ((∀ x : V, |st.val x - f x| ≤ ξ) ∧
      (∀ p : Realization K, |plExtension K st.val p - plExtension K f p| ≤ ξ) ∧
      persistenceDiagram0DSOS K e st.val 0 = persistenceDiagram0D K f 0) :=
  featureZ_contourTree_and_diagram_auxBy K _ e f g P hξ hrange
    (fun _ hbnd _ hlbl ↦ unsimplified_all_preservedBy K hinj (fun h ↦ sosRel_of_lt e h) hrange hbnd
      fun x ↦ ⟨((extremumStarClassifierSOS_label_eq_iff K e f _ x).mp (hlbl x)).1.symm.trans
          (isLocalMinBy_sosRel_iff K e hinj x),
        ((extremumStarClassifierSOS_label_eq_iff K e f _ x).mp (hlbl x)).2.symm.trans
          (isLocalMaxBy_sosRel_iff K e hinj x)⟩) hinj

/-- Full-pipeline unsimplified merge tree preservation using `extremumStarClassifierSOS K e` and
`0`-bounded clamped contour-tree bounds (unconditional without output injectivity). -/
theorem unsimplifiedMergeTree_preserved_featureZ {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] [Nonempty V] [SimplyConnectedSpace (Realization K)]
    (e : V ≃ Fin (Fintype.card V)) (f g : V → ℝ) {ξ : ℝ} (P : ℕ) (hξ : 0 ≤ ξ)
    (hrange : 0 < f (globalMax f) - f (globalMin f)) (hinj : Function.Injective f) :
    let st := featureZPipeline K (extremumStarClassifierSOS K e)
      (clampedContourTreeLowerBound K f ξ 0) (clampedContourTreeUpperBound K f ξ 0) f g ξ P
    (∀ x : V, |st.val x - f x| ≤ ξ) ∧
    (∀ p : Realization K, |plExtension K st.val p - plExtension K f p| ≤ ξ) ∧
    (∀ x : V, IsSimplifiedMergeNodeSOS K e st.val 0 x ↔ IsSimplifiedMergeNode K f 0 x) ∧
    (∀ a b : V, IsSimplifiedMergeNode K f 0 a → IsSimplifiedMergeNode K f 0 b →
      (MergeTreeLeSOS K e st.val a b ↔ MergeTreeLe K f a b)) ∧
    (∀ a b : V, IsSimplifiedMergeEdgeSOS K e st.val 0 a b ↔
      IsSimplifiedMergeEdge K f 0 a b) :=
  (unsimplified_all_preserved_featureZ_aux K e f g P hξ hrange hinj).1

/-- Preservation of unsimplified contour trees under an arbitrary strict total tie-breaking order
`lt'` extending `<` on `f'`, without assuming injectivity of `f'`. -/
theorem unsimplifiedContourTreeBy_preserved {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] [Nonempty V] [SimplyConnectedSpace (Realization K)]
    {f f' : V → ℝ} (hinj : Function.Injective f) {lt' : V → V → Prop} [IsStrictTotalOrder V lt']
    (hlt' : ∀ {u v : V}, f' u < f' v → lt' u v)
    (hrange : 0 < f (globalMax f) - f (globalMin f)) (hbnd : IsEpsBounded K f 0 f')
    (hext : ∀ x : V,
      (IsLocalMinBy K lt' x ↔ IsLocalMin K f x) ∧ (IsLocalMaxBy K lt' x ↔ IsLocalMax K f x)) :
    contourTreeEdgesBy K f' lt' 0 = contourTreeEdges K f 0 :=
  (unsimplified_all_preservedBy K hinj hlt' hrange hbnd hext).2.1

/-- Preservation of unsimplified contour trees: if `f` and `f'` are vertex-injective fields such
that `f'` satisfies `IsEpsBounded K f 0 f'` and preserves all local minima and local maxima, then
`f` and `f'` have identical unsimplified contour tree edges. -/
theorem unsimplifiedContourTree_preserved {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] [Nonempty V] [SimplyConnectedSpace (Realization K)]
    {f f' : V → ℝ} (hinj : Function.Injective f) (hinj' : Function.Injective f')
    (hrange : 0 < f (globalMax f) - f (globalMin f)) (hbnd : IsEpsBounded K f 0 f')
    (hext : ∀ x : V,
      (IsLocalMin K f' x ↔ IsLocalMin K f x) ∧ (IsLocalMax K f' x ↔ IsLocalMax K f x)) :
    contourTreeEdges K f' 0 = contourTreeEdges K f 0 := by
  have := isStrictTotalOrder_lt_of_injective hinj'
  rw [← contourTreeEdgesBy_lt_eq_contourTreeEdges K hinj' 0]
  exact unsimplifiedContourTreeBy_preserved K hinj (fun h ↦ h) hrange hbnd hext

/-- Full-pipeline unsimplified contour tree preservation using `extremumStarClassifierSOS K e` and
`0`-bounded clamped contour-tree bounds (unconditional without output injectivity). -/
theorem unsimplifiedContourTree_preserved_featureZ {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] [Nonempty V] [SimplyConnectedSpace (Realization K)]
    (e : V ≃ Fin (Fintype.card V)) (f g : V → ℝ) {ξ : ℝ} (P : ℕ) (hξ : 0 ≤ ξ)
    (hrange : 0 < f (globalMax f) - f (globalMin f)) (hinj : Function.Injective f) :
    let st := featureZPipeline K (extremumStarClassifierSOS K e)
      (clampedContourTreeLowerBound K f ξ 0) (clampedContourTreeUpperBound K f ξ 0) f g ξ P
    (∀ x : V, |st.val x - f x| ≤ ξ) ∧
    (∀ p : Realization K, |plExtension K st.val p - plExtension K f p| ≤ ξ) ∧
    contourTreeEdgesSOS K e st.val 0 = contourTreeEdges K f 0 :=
  (unsimplified_all_preserved_featureZ_aux K e f g P hξ hrange hinj).2.1

/-- Preservation of 0-dimensional persistence diagrams in the `ε`-simplified setting under an
arbitrary strict total tie-breaking order `lt'` extending `<` on `f'`. -/
theorem persistenceDiagram0DBy_preserved {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] [Nonempty V] [SimplyConnectedSpace (Realization K)]
    {f f' : V → ℝ} (hinj : Function.Injective f) {lt' : V → V → Prop} [IsStrictTotalOrder V lt']
    (hlt' : ∀ {u v : V}, f' u < f' v → lt' u v) {ξ ε η : ℝ} (hξ : 0 ≤ ξ) (h2ξ : 2 * ξ ≤ ε)
    (hη_eq : η = ε - 2 * ξ) (hε : ε < f (globalMax f) - f (globalMin f))
    (hbnd : IsEpsBounded K f η f') (herr : ∀ x, |f' x - f x| ≤ ξ) :
    persistenceDiagram0DBy K f' lt' ε = persistenceDiagram0D K f ε :=
  (simplified_all_preservedBy K hinj hlt' hξ h2ξ hη_eq hε hbnd herr).2.2

/-- Preservation of 0-dimensional persistence diagrams in the `ε`-simplified setting: if `f` and
`f'` are vertex-injective fields within pointwise error `ξ` and `f'` satisfies
`IsEpsBounded K f (ε - 2ξ) f'` with `0 ≤ ξ` and `2ξ ≤ ε`, then
`persistenceDiagram0D K f' ε = persistenceDiagram0D K f ε`. -/
theorem persistenceDiagram0D_preserved {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] [Nonempty V] [SimplyConnectedSpace (Realization K)]
    {f f' : V → ℝ} (hinj : Function.Injective f) (hinj' : Function.Injective f')
    {ξ ε η : ℝ} (hξ : 0 ≤ ξ) (h2ξ : 2 * ξ ≤ ε) (hη_eq : η = ε - 2 * ξ)
    (hε : ε < f (globalMax f) - f (globalMin f)) (hbnd : IsEpsBounded K f η f')
    (herr : ∀ x, |f' x - f x| ≤ ξ) : persistenceDiagram0D K f' ε = persistenceDiagram0D K f ε := by
  have := isStrictTotalOrder_lt_of_injective hinj'
  rw [← persistenceDiagram0DBy_lt_eq_persistenceDiagram0D K hinj' ε]
  exact persistenceDiagram0DBy_preserved K hinj (fun h ↦ h) hξ h2ξ hη_eq hε hbnd herr

/-- Full-pipeline 0-dimensional persistence diagram preservation in the `ε`-simplified setting under
Simulation of Simplicity tie-breaking `e` (unconditional without output injectivity). -/
theorem persistenceDiagram0D_preserved_featureZ {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] [Nonempty V] [SimplyConnectedSpace (Realization K)]
    (e : V ≃ Fin (Fintype.card V)) (f g : V → ℝ) {ξ ε : ℝ} (P : ℕ) (hξ : 0 ≤ ξ)
    (h2ξ : 2 * ξ ≤ ε) (hε : ε < f (globalMax f) - f (globalMin f))
    (hinj : Function.Injective f) :
    let st := simplifiedContourTreeState K f g ξ ε P
    (∀ x : V, |st.val x - f x| ≤ ξ) ∧
    (∀ p : Realization K, |plExtension K st.val p - plExtension K f p| ≤ ξ) ∧
    persistenceDiagram0DSOS K e st.val ε = persistenceDiagram0D K f ε :=
  (simplified_all_preserved_featureZ_aux K e f g P hξ h2ξ hε hinj).2.2

/-- Preservation of 0-dimensional persistence diagrams in the unsimplified setting (`ε = 0`) under
an arbitrary strict total tie-breaking order `lt'` extending `<` on `f'`. -/
theorem unsimplifiedPersistenceDiagram0DBy_preserved {V : Type*}
    (K : AbstractSimplicialComplex V) [DecidableEq V] [Fintype V] [Nonempty V]
    [SimplyConnectedSpace (Realization K)] {f f' : V → ℝ} (hinj : Function.Injective f)
    {lt' : V → V → Prop} [IsStrictTotalOrder V lt'] (hlt' : ∀ {u v : V}, f' u < f' v → lt' u v)
    (hrange : 0 < f (globalMax f) - f (globalMin f)) (hbnd : IsEpsBounded K f 0 f')
    (hext : ∀ x : V,
      (IsLocalMinBy K lt' x ↔ IsLocalMin K f x) ∧ (IsLocalMaxBy K lt' x ↔ IsLocalMax K f x)) :
    persistenceDiagram0DBy K f' lt' 0 = persistenceDiagram0D K f 0 :=
  (unsimplified_all_preservedBy K hinj hlt' hrange hbnd hext).2.2

/-- Preservation of 0-dimensional persistence diagrams in the unsimplified setting (`ε = 0`) using
`0`-boundedness and local extremum preservation. -/
theorem unsimplifiedPersistenceDiagram0D_preserved {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] [Nonempty V] [SimplyConnectedSpace (Realization K)]
    {f f' : V → ℝ} (hinj : Function.Injective f) (hinj' : Function.Injective f')
    (hrange : 0 < f (globalMax f) - f (globalMin f)) (hbnd : IsEpsBounded K f 0 f')
    (hext : ∀ x : V,
      (IsLocalMin K f' x ↔ IsLocalMin K f x) ∧ (IsLocalMax K f' x ↔ IsLocalMax K f x)) :
    persistenceDiagram0D K f' 0 = persistenceDiagram0D K f 0 := by
  have := isStrictTotalOrder_lt_of_injective hinj'
  rw [← persistenceDiagram0DBy_lt_eq_persistenceDiagram0D K hinj' 0]
  exact unsimplifiedPersistenceDiagram0DBy_preserved K hinj (fun h ↦ h) hrange hbnd hext

/-- Full-pipeline 0-dimensional persistence diagram preservation in the unsimplified setting
(`ε = 0`) using `extremumStarClassifierSOS K e` and `0`-bounded clamped contour-tree bounds
(unconditional without output injectivity). -/
theorem unsimplifiedPersistenceDiagram0D_preserved_featureZ {V : Type*}
    (K : AbstractSimplicialComplex V) [DecidableEq V] [Fintype V] [Nonempty V]
    [SimplyConnectedSpace (Realization K)] (e : V ≃ Fin (Fintype.card V)) (f g : V → ℝ)
    {ξ : ℝ} (P : ℕ) (hξ : 0 ≤ ξ) (hrange : 0 < f (globalMax f) - f (globalMin f))
    (hinj : Function.Injective f) :
    let st := featureZPipeline K (extremumStarClassifierSOS K e)
      (clampedContourTreeLowerBound K f ξ 0) (clampedContourTreeUpperBound K f ξ 0) f g ξ P
    (∀ x : V, |st.val x - f x| ≤ ξ) ∧
    (∀ p : Realization K, |plExtension K st.val p - plExtension K f p| ≤ ξ) ∧
    persistenceDiagram0DSOS K e st.val 0 = persistenceDiagram0D K f 0 :=
  (unsimplified_all_preserved_featureZ_aux K e f g P hξ hrange hinj).2.2

end MainPreservationTheorems

end Papers.arxiv_2610_12371

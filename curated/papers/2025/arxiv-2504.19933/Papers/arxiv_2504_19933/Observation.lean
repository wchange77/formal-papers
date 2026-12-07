module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Lo Bianco, Willem van Jaarsveld,
   Jeroen Middelhuis, Luca Begnardi, Remco Dijkman, "Automated decision-making for dynamic task
   assignment at scale", arXiv:2504.19933 (v1), https://arxiv.org/abs/2504.19933. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19933.Problem
public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# DTAP Bipartite and Heterogeneous Assignment-Graph Observations

Formalizes Section 4.2 of `arXiv:2504.19933v1` (*Observations and Actions*) under standard Lean
axioms on canonical `Mathlib` and `PaperLib` carriers (`SimpleGraph`, `Digraph`, and
`ProbabilityTheory.IsProbDist`):

- **Bipartite observation graph**: undirected `bipartiteObsGraph` on `M ⊕ L` connecting active
  resources `m ∈ M^a_τ` to eligible activity labels `l ∈ L` present in `C^a_τ` (matching both
  panels of Figure 4 and the edge-selection semantics of `04_method.tex:68`),
  edge mean-completion-time feature `bipartiteEdgeFeature`, and bipartiteness theorems
  `isBipartiteWith_bipartiteObsGraph` and `isBipartite_bipartiteObsGraph`.
- **Heterogeneous assignment-graph observation**: typed node carriers `ResourceNode M ≃ M`,
  `ActivityNode L ≃ L`, and `AssignmentNode G ≃ G`, node features (`resourceFeature`,
  `activityFeature`, `assignmentFeature`), simplex law `∑_q f(q) = 1`, self-loop arc set `Z`,
  state-dependent incoming arc set `D_t`, heterogeneous `observationDigraph` (`Z ∪ D_t`), bundled
  observation tuple `DTAPObservation` (`o_t = (H_t, Q_t, J, Z, D_t)`), equivalence of incoming-arc
  existence with feature conditions and `DTAPState.IsFeasiblePair`, and isolation of unfeasible
  assignment nodes.

## Main declarations

- `Papers.arxiv_2504_19933.bipartiteObsGraph`,
  `Papers.arxiv_2504_19933.bipartiteEdgeFeature`,
  `Papers.arxiv_2504_19933.isBipartite_bipartiteObsGraph`.
- `Papers.arxiv_2504_19933.ResourceNode`, `Papers.arxiv_2504_19933.ActivityNode`,
  `Papers.arxiv_2504_19933.AssignmentNode`, `Papers.arxiv_2504_19933.ObsVertex`.
- `Papers.arxiv_2504_19933.resourceFeature`, `Papers.arxiv_2504_19933.activityFeature`,
  `Papers.arxiv_2504_19933.sum_activityFeature_eq_one`,
  `Papers.arxiv_2504_19933.assignmentFeature`.
- `Papers.arxiv_2504_19933.selfLoopArcs`, `Papers.arxiv_2504_19933.activeIncomingArcs`,
  `Papers.arxiv_2504_19933.observationDigraph`, `Papers.arxiv_2504_19933.DTAPObservation`,
  `Papers.arxiv_2504_19933.DTAPInstance.observation`.
- `Papers.arxiv_2504_19933.incomingArcs_mem_activeIncomingArcs_iff_features`,
  `Papers.arxiv_2504_19933.incomingArcs_mem_activeIncomingArcs_iff_isFeasiblePair`,
  `Papers.arxiv_2504_19933.inNeighborSet_observationDigraph_of_not_isFeasiblePair`.

## Source correspondence

Corresponds to `04_method.tex` (`arXiv:2504.19933v1`, L53–100):
- Figure 4 (`04_method.tex:55-69`): `bipartiteObsGraph`,
  `bipartiteEdgeFeature`, `isBipartiteWith_bipartiteObsGraph`, `isBipartite_bipartiteObsGraph`.
- Definition 4.2, Figure 5 (`04_method.tex:67-99`):
  `ResourceNode`, `ActivityNode`, `AssignmentNode`, `resourceFeature`, `activityFeature`,
  `assignmentFeature`, `selfLoopArcs`, `activeIncomingArcs`, `observationDigraph`,
  `DTAPObservation`, `DTAPInstance.observation`.

## Formalization notes

`04_method.tex:67` informally omits mentioning active-case presence when introducing the bipartite
graph, whereas the right-hand panel of Figure 4 and Definition 4.2 at
`04_method.tex:96` omit edges for activities with `f(q_l) = 0`, matching `DTAPState.IsFeasiblePair`.
-/

public section
noncomputable section

namespace Papers.arxiv_2504_19933

open ProbabilityTheory
open scoped BigOperators

universe u v

/-! ### 1. Bipartite Observation Graph (`04_method.tex:55-69`, Figure 4) -/

section BipartiteObservation

variable {M : Type u} {L : Type v} [Fintype M] [Fintype L]

/-- Undirected bipartite observation graph on `M ⊕ L` connecting `Sum.inl m` and `Sum.inr l`
iff `(l, m)` is feasible in `s` (`s.IsFeasiblePair P l m`, matching Figure 4
and edge-selection semantics in `04_method.tex:68`). -/
def bipartiteObsGraph (P : DTAPInstance M L) (s : DTAPState M L) : SimpleGraph (M ⊕ L) where
  Adj u v :=
    match u, v with
    | Sum.inl m, Sum.inr l => s.IsFeasiblePair P l m
    | Sum.inr l, Sum.inl m => s.IsFeasiblePair P l m
    | _, _ => False
  symm := ⟨by rintro (m | l) (m' | l') h <;> exact h⟩
  loopless := ⟨fun u ↦ by cases u <;> simp⟩

@[simp, grind =] lemma bipartiteObsGraph_adj_inl_inr
    (P : DTAPInstance M L) (s : DTAPState M L) (m : M) (l : L) :
    (bipartiteObsGraph P s).Adj (Sum.inl m) (Sum.inr l) ↔ s.IsFeasiblePair P l m := by rfl

@[simp, grind =] lemma bipartiteObsGraph_adj_inr_inl
    (P : DTAPInstance M L) (s : DTAPState M L) (l : L) (m : M) :
    (bipartiteObsGraph P s).Adj (Sum.inr l) (Sum.inl m) ↔ s.IsFeasiblePair P l m := by rfl

@[simp] lemma not_bipartiteObsGraph_adj_inl_inl
    (P : DTAPInstance M L) (s : DTAPState M L) (m₁ m₂ : M) :
    ¬ (bipartiteObsGraph P s).Adj (Sum.inl m₁) (Sum.inl m₂) :=
  fun h : (bipartiteObsGraph P s).Adj _ _ ↦ h

@[simp] lemma not_bipartiteObsGraph_adj_inr_inr
    (P : DTAPInstance M L) (s : DTAPState M L) (l₁ l₂ : L) :
    ¬ (bipartiteObsGraph P s).Adj (Sum.inr l₁) (Sum.inr l₂) :=
  fun h : (bipartiteObsGraph P s).Adj _ _ ↦ h

/-- Edge feature `μ_{(l,m)}` on an adjacent resource-activity pair `(Sum.inl m, Sum.inr l)` of
`bipartiteObsGraph P s` (`04_method.tex:67`). -/
def bipartiteEdgeFeature (P : DTAPInstance M L) {s : DTAPState M L} {m : M} {l : L}
    (hadj : (bipartiteObsGraph P s).Adj (Sum.inl m) (Sum.inr l)) : ℝ :=
  P.compMean ⟨(l, m), ((s.isFeasiblePair_iff P l m).mp
    ((bipartiteObsGraph_adj_inl_inr P s m l).mp hadj)).1⟩

@[simp, grind =] lemma bipartiteEdgeFeature_apply (P : DTAPInstance M L) {s : DTAPState M L}
    {m : M} {l : L} (hadj : (bipartiteObsGraph P s).Adj (Sum.inl m) (Sum.inr l)) :
    bipartiteEdgeFeature P hadj =
      P.compMean ⟨(l, m), ((s.isFeasiblePair_iff P l m).mp
        ((bipartiteObsGraph_adj_inl_inr P s m l).mp hadj)).1⟩ := by rfl

/-- Adjacency between `Sum.inl m` and `Sum.inr l` in `bipartiteObsGraph P s` holds iff `m` is
active, belongs to `P.eligibleResources l`, and at least one active case has activity `l`. -/
theorem bipartiteObsGraph_adj_iff_mem_eligibleResources
    (P : DTAPInstance M L) (s : DTAPState M L) (m : M) (l : L) :
    (bipartiteObsGraph P s).Adj (Sum.inl m) (Sum.inr l) ↔
      m ∈ s.activeResources ∧ m ∈ P.eligibleResources l ∧
        ∃ c ∈ s.activeCases, c.activity = l := by
  rw [bipartiteObsGraph_adj_inl_inr, s.isFeasiblePair_iff, P.mem_eligibleResources_iff]
  tauto

/-- `bipartiteObsGraph P s` is bipartite across `Set.range Sum.inl` and `Set.range Sum.inr`. -/
theorem isBipartiteWith_bipartiteObsGraph (P : DTAPInstance M L) (s : DTAPState M L) :
    (bipartiteObsGraph P s).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := Set.disjoint_left.mpr fun _ ⟨_, hm⟩ ⟨_, hl⟩ ↦ Sum.inl_ne_inr (hm.trans hl.symm)
  mem_of_adj := by
    rintro (m | l) (m' | l') hadj
    · exact False.elim hadj
    · exact Or.inl ⟨⟨m, rfl⟩, ⟨l', rfl⟩⟩
    · exact Or.inr ⟨⟨l, rfl⟩, ⟨m', rfl⟩⟩
    · exact False.elim hadj

/-- Every DTAP bipartite observation graph `bipartiteObsGraph P s` is bipartite. -/
theorem isBipartite_bipartiteObsGraph (P : DTAPInstance M L) (s : DTAPState M L) :
    (bipartiteObsGraph P s).IsBipartite :=
  (isBipartiteWith_bipartiteObsGraph P s).isBipartite

end BipartiteObservation

/-! ### 2. Heterogeneous Assignment-Graph Observation (Definition 4.2) -/

/-- Resource node `h_m ∈ H_t` in a DTAP observation graph, in bijection with `m ∈ M`. -/
@[ext]
structure ResourceNode (M : Type u) where
  /-- Underlying resource `m ∈ M` represented by `h_m`. -/
  resource : M
  deriving DecidableEq

/-- Activity-label node `q_l ∈ Q_t` in a DTAP observation graph, in bijection with `l ∈ L`. -/
@[ext]
structure ActivityNode (L : Type v) where
  /-- Underlying activity label `l ∈ L` represented by `q_l`. -/
  label : L
  deriving DecidableEq

/-- Assignment node `j_{(l,m)} ∈ J` in a DTAP observation graph, in bijection with `(l, m) ∈ G`. -/
@[ext]
structure AssignmentNode {L : Type v} {M : Type u} (G : Set (L × M)) where
  /-- Underlying admissible `(activity, resource)` pair `(l, m) ∈ G` represented by `j_{(l,m)}`. -/
  pair : G
  deriving DecidableEq

/-- Canonical bijection `H_t ≃ M` between resource nodes and resources. -/
def resourceNodeEquiv (M : Type u) : ResourceNode M ≃ M where
  toFun h := h.resource
  invFun m := ⟨m⟩
  left_inv h := by cases h; rfl
  right_inv _ := by rfl

@[simp, grind =] lemma resourceNodeEquiv_apply {M : Type u} (h : ResourceNode M) :
    resourceNodeEquiv M h = h.resource := by rfl

@[simp, grind =] lemma resourceNodeEquiv_symm_apply {M : Type u} (m : M) :
    (resourceNodeEquiv M).symm m = ⟨m⟩ := by rfl

/-- Canonical bijection `Q_t ≃ L` between activity-label nodes and activity labels. -/
def activityNodeEquiv (L : Type v) : ActivityNode L ≃ L where
  toFun q := q.label
  invFun l := ⟨l⟩
  left_inv q := by cases q; rfl
  right_inv _ := by rfl

@[simp, grind =] lemma activityNodeEquiv_apply {L : Type v} (q : ActivityNode L) :
    activityNodeEquiv L q = q.label := by rfl

@[simp, grind =] lemma activityNodeEquiv_symm_apply {L : Type v} (l : L) :
    (activityNodeEquiv L).symm l = ⟨l⟩ := by rfl

/-- Canonical bijection `J ≃ G` between assignment nodes and admissible `(activity, resource)`
pairs. -/
def assignmentNodeEquiv {L : Type v} {M : Type u} (G : Set (L × M)) :
    AssignmentNode G ≃ G where
  toFun j := j.pair
  invFun g := ⟨g⟩
  left_inv j := by cases j; rfl
  right_inv _ := by rfl

@[simp, grind =] lemma assignmentNodeEquiv_apply {L : Type v} {M : Type u} {G : Set (L × M)}
    (j : AssignmentNode G) : assignmentNodeEquiv G j = j.pair := by rfl

@[simp, grind =] lemma assignmentNodeEquiv_symm_apply {L : Type v} {M : Type u} {G : Set (L × M)}
    (g : G) : (assignmentNodeEquiv G).symm g = ⟨g⟩ := by rfl

/-- Finite enumeration of resource nodes `H_t` inherited from `M`. -/
instance instFintypeResourceNode {M : Type u} [Fintype M] : Fintype (ResourceNode M) :=
  Fintype.ofEquiv M (resourceNodeEquiv M).symm

/-- Finite enumeration of activity-label nodes `Q_t` inherited from `L`. -/
instance instFintypeActivityNode {L : Type v} [Fintype L] : Fintype (ActivityNode L) :=
  Fintype.ofEquiv L (activityNodeEquiv L).symm

/-- Finite enumeration of assignment nodes `J` inherited from `G ⊆ L × M`. -/
instance instFintypeAssignmentNode {L : Type v} {M : Type u} [Fintype L] [Fintype M]
    (G : Set (L × M)) : Fintype (AssignmentNode G) :=
  let _ : DecidablePred (· ∈ G) := Classical.decPred _
  Fintype.ofEquiv G (assignmentNodeEquiv G).symm

/-- Disjoint-union vertex carrier `H_t ⊕ Q_t ⊕ J` of the heterogeneous DTAP observation `o_t`. -/
abbrev ObsVertex {M : Type u} {L : Type v} [Fintype M] [Fintype L] (P : DTAPInstance M L) :
    Type (max u v) :=
  ResourceNode M ⊕ ActivityNode L ⊕ AssignmentNode P.resourcePairs

section ObservationGraphAPI

variable {M : Type u} {L : Type v}

/-- Boolean availability feature `f(h_m)` of resource node `h_m ∈ H_t`: `0` when
`m ∈ s.activeResources` (available) and `1` otherwise. -/
def resourceFeature (s : DTAPState M L) (h : ResourceNode M) : ℝ := by
  classical exact if h.resource ∈ s.activeResources then 0 else 1

@[simp, grind =] theorem resourceFeature_eq_zero_iff (s : DTAPState M L) (h : ResourceNode M) :
    resourceFeature s h = 0 ↔ h.resource ∈ s.activeResources := by
  classical
  change (if h.resource ∈ s.activeResources then (0 : ℝ) else 1) = 0 ↔ _
  split_ifs with hm <;> simp [hm]

@[simp, grind =] theorem resourceFeature_eq_one_iff (s : DTAPState M L) (h : ResourceNode M) :
    resourceFeature s h = 1 ↔ h.resource ∉ s.activeResources := by
  classical
  change (if h.resource ∈ s.activeResources then (0 : ℝ) else 1) = 1 ↔ _
  split_ifs with hm <;> simp [hm]

/-- Number of active cases `c ∈ C^a_τ` whose current activity label equals `l`. -/
def activityCaseCount (s : DTAPState M L) (l : L) : ℕ := by
  classical exact Multiset.card (s.activeCases.filter (fun c ↦ c.activity = l))

@[simp] lemma activityCaseCount_eq_card_filter [DecidableEq L] (s : DTAPState M L) (l : L) :
    activityCaseCount s l = Multiset.card (s.activeCases.filter (fun c ↦ c.activity = l)) := by
  change Multiset.card (@Multiset.filter _ (fun c ↦ c.activity = l)
    (Classical.decPred _) s.activeCases) = _
  congr 1
  exact @Multiset.filter_congr _ _ _ (Classical.decPred _) _ s.activeCases (fun _ _ ↦ Iff.rfl)

/-- `activityCaseCount s l` is strictly positive iff `C^a_τ` contains a case at activity `l`. -/
theorem activityCaseCount_pos_iff (s : DTAPState M L) (l : L) :
    0 < activityCaseCount s l ↔ ∃ c ∈ s.activeCases, c.activity = l := by
  classical
  rw [activityCaseCount_eq_card_filter s l, Multiset.card_pos_iff_exists_mem]
  simp

/-- Summing `activityCaseCount s l` across all activity labels `l ∈ L` recovers `|C^a_τ|`. -/
theorem sum_activityCaseCount [Fintype L] (s : DTAPState M L) :
    ∑ l : L, activityCaseCount s l = Multiset.card s.activeCases := by
  classical
  simp_rw [activityCaseCount_eq_card_filter]
  induction s.activeCases using Multiset.induction_on with
  | empty => simp
  | cons c cs ih =>
      have hcons : ∀ l : L, Multiset.card ((c ::ₘ cs).filter (fun x ↦ x.activity = l)) =
          (if c.activity = l then 1 else 0) +
            Multiset.card (cs.filter (fun x ↦ x.activity = l)) := fun l ↦ by
        rw [Multiset.filter_cons]; split_ifs <;> simp [Nat.add_comm]
      simp_rw [hcons]
      rw [Finset.sum_add_distrib, ih, Multiset.card_cons]
      have hsingle : (∑ l : L, if c.activity = l then (1 : ℕ) else 0) = 1 := by simp
      omega

/-- Ratio feature `f(q_l) = |{c ∈ C^a_τ | f(c) = l}| / |C^a_τ|` of activity node `q_l ∈ Q_t`. -/
def activityFeature (s : DTAPState M L) (q : ActivityNode L) : ℝ :=
  (activityCaseCount s q.label : ℝ) / (Multiset.card s.activeCases : ℝ)

lemma activityFeature_def (s : DTAPState M L) :
    activityFeature s = fun q ↦
      (activityCaseCount s q.label : ℝ) / (Multiset.card s.activeCases : ℝ) := by rfl

@[simp, grind =] lemma activityFeature_apply (s : DTAPState M L) (q : ActivityNode L) :
    activityFeature s q =
      (activityCaseCount s q.label : ℝ) / (Multiset.card s.activeCases : ℝ) := by rfl

/-- Every activity-node feature `f(q_l)` is nonnegative. -/
theorem activityFeature_nonneg (s : DTAPState M L) (q : ActivityNode L) :
    0 ≤ activityFeature s q :=
  show 0 ≤ (activityCaseCount s q.label : ℝ) / (Multiset.card s.activeCases : ℝ) from
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- `f(q_l) > 0` holds iff at least one active case in `C^a_τ` currently has activity `l`. -/
theorem activityFeature_pos_iff (s : DTAPState M L) (q : ActivityNode L) :
    0 < activityFeature s q ↔ ∃ c ∈ s.activeCases, c.activity = q.label := by
  rw [activityFeature_apply, ← activityCaseCount_pos_iff]
  refine ⟨fun hpos ↦ ?_, fun hpos ↦ ?_⟩
  · by_contra hzero
    rw [Nat.eq_zero_of_not_pos hzero, Nat.cast_zero, zero_div] at hpos
    exact lt_irrefl 0 hpos
  · obtain ⟨c, hc, _⟩ := (activityCaseCount_pos_iff s q.label).mp hpos
    exact div_pos (Nat.cast_pos.mpr hpos)
      (Nat.cast_pos.mpr (Multiset.card_pos_iff_exists_mem.mpr ⟨c, hc⟩))

/-- Whenever `C^a_τ` is nonempty, `∑_{q ∈ Q_t} f(q) = 1`. -/
theorem sum_activityFeature_eq_one [Fintype L] {s : DTAPState M L} (hs : s.activeCases ≠ 0) :
    ∑ q : ActivityNode L, activityFeature s q = 1 := by
  have hcard_pos : (0 : ℝ) < (Multiset.card s.activeCases : ℝ) := by
    exact_mod_cast Multiset.card_pos.mpr hs
  have heq : (∑ q : ActivityNode L, activityFeature s q) =
      ∑ l : L, (activityCaseCount s l : ℝ) / (Multiset.card s.activeCases : ℝ) :=
    Equiv.sum_comp (activityNodeEquiv L)
      (fun l ↦ (activityCaseCount s l : ℝ) / (Multiset.card s.activeCases : ℝ))
  rw [heq, ← Finset.sum_div, ← Nat.cast_sum, sum_activityCaseCount]
  exact div_self hcard_pos.ne'

/-- Whenever `C^a_τ` is nonempty, `activityFeature s` is a probability distribution on
`ActivityNode L`. -/
theorem isProbDist_activityFeature [Fintype L] {s : DTAPState M L} (hs : s.activeCases ≠ 0) :
    IsProbDist (activityFeature s) :=
  isProbDist_iff.mpr ⟨activityFeature_nonneg s, sum_activityFeature_eq_one hs⟩

/-- Whenever `s.HasFeasibleAssignment P`, `∑_{q ∈ Q_t} f(q) = 1`. -/
theorem sum_activityFeature_eq_one_of_hasFeasibleAssignment [Fintype M] [Fintype L]
    {P : DTAPInstance M L} {s : DTAPState M L} (hs : s.HasFeasibleAssignment P) :
    ∑ q : ActivityNode L, activityFeature s q = 1 :=
  sum_activityFeature_eq_one hs.activeCases_ne_zero

/-- Whenever `s.HasFeasibleAssignment P`, `activityFeature s` is a probability distribution. -/
theorem isProbDist_activityFeature_of_hasFeasibleAssignment [Fintype M] [Fintype L]
    {P : DTAPInstance M L} {s : DTAPState M L} (hs : s.HasFeasibleAssignment P) :
    IsProbDist (activityFeature s) :=
  isProbDist_activityFeature hs.activeCases_ne_zero

/-- Mean completion-time feature `f(j_{(l,m)}) = μ_{(l,m)}` of assignment node `j ∈ J`. -/
def assignmentFeature [Fintype M] [Fintype L]
    (P : DTAPInstance M L) (j : AssignmentNode P.resourcePairs) : ℝ :=
  P.compMean j.pair

lemma assignmentFeature_def [Fintype M] [Fintype L] (P : DTAPInstance M L) :
    assignmentFeature P = fun j ↦ P.compMean j.pair := by rfl

@[simp, grind =] lemma assignmentFeature_apply [Fintype M] [Fintype L]
    (P : DTAPInstance M L) (j : AssignmentNode P.resourcePairs) :
    assignmentFeature P j = P.compMean j.pair := by rfl

/-- Strict positivity `f(j_{(l,m)}) = μ_{(l,m)} > 0` of every assignment-node feature. -/
theorem assignmentFeature_pos [Fintype M] [Fintype L]
    (P : DTAPInstance M L) (j : AssignmentNode P.resourcePairs) :
    0 < assignmentFeature P j :=
  P.compMean_pos j.pair

/-- Fixed set `Z = {(j, j) | j ∈ J}` of self-connecting directed arcs on assignment nodes. -/
def selfLoopArcs [Fintype M] [Fintype L] (P : DTAPInstance M L) :
    Set (ObsVertex P × ObsVertex P) :=
  { e | ∃ j : AssignmentNode P.resourcePairs,
      e = (Sum.inr (Sum.inr j), Sum.inr (Sum.inr j)) }

@[grind =] lemma mem_selfLoopArcs_iff [Fintype M] [Fintype L]
    (P : DTAPInstance M L) (e : ObsVertex P × ObsVertex P) :
    e ∈ selfLoopArcs P ↔ ∃ j : AssignmentNode P.resourcePairs,
      e = (Sum.inr (Sum.inr j), Sum.inr (Sum.inr j)) := by rfl

lemma assignment_selfLoop_mem_selfLoopArcs [Fintype M] [Fintype L]
    (P : DTAPInstance M L) (j : AssignmentNode P.resourcePairs) :
    (Sum.inr (Sum.inr j), Sum.inr (Sum.inr j)) ∈ selfLoopArcs P := ⟨j, rfl⟩

/-- State-dependent set `D_t` of incoming arcs `(h_m, j_{(l,m)})` and `(q_l, j_{(l,m)})` into
feasible assignment nodes where `f(h_m) = 0` and `f(q_l) > 0`. -/
def activeIncomingArcs [Fintype M] [Fintype L]
    (P : DTAPInstance M L) (s : DTAPState M L) : Set (ObsVertex P × ObsVertex P) :=
  { e | ∃ j : AssignmentNode P.resourcePairs,
      resourceFeature s ⟨j.pair.1.2⟩ = 0 ∧ 0 < activityFeature s ⟨j.pair.1.1⟩ ∧
        (e = (Sum.inl ⟨j.pair.1.2⟩, Sum.inr (Sum.inr j)) ∨
          e = (Sum.inr (Sum.inl ⟨j.pair.1.1⟩), Sum.inr (Sum.inr j))) }

lemma mem_activeIncomingArcs_iff [Fintype M] [Fintype L]
    (P : DTAPInstance M L) (s : DTAPState M L) (e : ObsVertex P × ObsVertex P) :
    e ∈ activeIncomingArcs P s ↔
      ∃ j : AssignmentNode P.resourcePairs,
        resourceFeature s ⟨j.pair.1.2⟩ = 0 ∧ 0 < activityFeature s ⟨j.pair.1.1⟩ ∧
          (e = (Sum.inl ⟨j.pair.1.2⟩, Sum.inr (Sum.inr j)) ∨
            e = (Sum.inr (Sum.inl ⟨j.pair.1.1⟩), Sum.inr (Sum.inr j))) := by rfl

/-- Heterogeneous assignment-graph observation `o_t = (H_t, Q_t, J, Z, D_t)` as a `Digraph`
whose directed arc set is `Z ∪ D_t`. -/
def observationDigraph [Fintype M] [Fintype L]
    (P : DTAPInstance M L) (s : DTAPState M L) : Digraph (ObsVertex P) where
  Adj u v := (u, v) ∈ selfLoopArcs P ∪ activeIncomingArcs P s

@[simp, grind =] lemma observationDigraph_adj [Fintype M] [Fintype L]
    (P : DTAPInstance M L) (s : DTAPState M L) (u v : ObsVertex P) :
    (observationDigraph P s).Adj u v ↔
      (u, v) ∈ selfLoopArcs P ∪ activeIncomingArcs P s := by rfl

@[simp, grind =] theorem arcSet_observationDigraph [Fintype M] [Fintype L]
    (P : DTAPInstance M L) (s : DTAPState M L) :
    (observationDigraph P s).arcSet = selfLoopArcs P ∪ activeIncomingArcs P s := by rfl

/-- Bundled heterogeneous observation tuple `o_t = (H_t, Q_t, J, Z, D_t)` together with its node
feature maps (Definition 4.2). -/
@[ext]
structure DTAPObservation [Fintype M] [Fintype L] (P : DTAPInstance M L) where
  /-- Set `H_t` of resource nodes. -/
  resourceNodes : Set (ResourceNode M)
  /-- Set `Q_t` of activity-label nodes. -/
  activityNodes : Set (ActivityNode L)
  /-- Fixed set `J` of assignment nodes. -/
  assignmentNodes : Set (AssignmentNode P.resourcePairs)
  /-- Fixed set `Z` of assignment self-loop arcs. -/
  selfLoops : Set (ObsVertex P × ObsVertex P)
  /-- State-dependent set `D_t` of incoming resource-to-assignment and activity-to-assignment arcs.
  -/
  incomingArcs : Set (ObsVertex P × ObsVertex P)
  /-- Boolean availability feature `f(h_m)` on `H_t`. -/
  resFeat : ResourceNode M → ℝ
  /-- Active-case ratio feature `f(q_l)` on `Q_t`. -/
  actFeat : ActivityNode L → ℝ
  /-- Mean completion-time feature `f(j_{(l,m)})` on `J`. -/
  assignFeat : AssignmentNode P.resourcePairs → ℝ

/-- Underlying `Digraph` on `ObsVertex P` with arc set `Z ∪ D_t` of a `DTAPObservation`. -/
def DTAPObservation.toDigraph [Fintype M] [Fintype L] {P : DTAPInstance M L}
    (o : DTAPObservation P) : Digraph (ObsVertex P) where
  Adj u v := (u, v) ∈ o.selfLoops ∪ o.incomingArcs

@[simp, grind =] lemma DTAPObservation.toDigraph_adj [Fintype M] [Fintype L]
    {P : DTAPInstance M L} (o : DTAPObservation P) (u v : ObsVertex P) :
    o.toDigraph.Adj u v ↔ (u, v) ∈ o.selfLoops ∪ o.incomingArcs := by rfl

/-- Observation mapping (Definition 4.2) sending a DTAP state `s_τ` to the attributed
heterogeneous assignment-graph tuple `o_t = (H_t, Q_t, J, Z, D_t)`. -/
def DTAPInstance.observation [Fintype M] [Fintype L]
    (P : DTAPInstance M L) (s : DTAPState M L) : DTAPObservation P where
  resourceNodes := Set.univ
  activityNodes := Set.univ
  assignmentNodes := Set.univ
  selfLoops := selfLoopArcs P
  incomingArcs := activeIncomingArcs P s
  resFeat := resourceFeature s
  actFeat := activityFeature s
  assignFeat := assignmentFeature P

@[simp, grind =] lemma DTAPInstance.observation_resourceNodes [Fintype M] [Fintype L]
    (P : DTAPInstance M L) (s : DTAPState M L) :
    (P.observation s).resourceNodes = Set.univ := by rfl

@[simp, grind =] lemma DTAPInstance.observation_activityNodes [Fintype M] [Fintype L]
    (P : DTAPInstance M L) (s : DTAPState M L) :
    (P.observation s).activityNodes = Set.univ := by rfl

@[simp, grind =] lemma DTAPInstance.observation_assignmentNodes [Fintype M] [Fintype L]
    (P : DTAPInstance M L) (s : DTAPState M L) :
    (P.observation s).assignmentNodes = Set.univ := by rfl

@[simp, grind =] lemma DTAPInstance.observation_selfLoops [Fintype M] [Fintype L]
    (P : DTAPInstance M L) (s : DTAPState M L) :
    (P.observation s).selfLoops = selfLoopArcs P := by rfl

@[simp, grind =] lemma DTAPInstance.observation_incomingArcs [Fintype M] [Fintype L]
    (P : DTAPInstance M L) (s : DTAPState M L) :
    (P.observation s).incomingArcs = activeIncomingArcs P s := by rfl

@[simp, grind =] lemma DTAPInstance.observation_resFeat [Fintype M] [Fintype L]
    (P : DTAPInstance M L) (s : DTAPState M L) :
    (P.observation s).resFeat = resourceFeature s := by rfl

@[simp, grind =] lemma DTAPInstance.observation_actFeat [Fintype M] [Fintype L]
    (P : DTAPInstance M L) (s : DTAPState M L) :
    (P.observation s).actFeat = activityFeature s := by rfl

@[simp, grind =] lemma DTAPInstance.observation_assignFeat [Fintype M] [Fintype L]
    (P : DTAPInstance M L) (s : DTAPState M L) :
    (P.observation s).assignFeat = assignmentFeature P := by rfl

@[simp, grind =] theorem DTAPInstance.toDigraph_observation [Fintype M] [Fintype L]
    (P : DTAPInstance M L) (s : DTAPState M L) :
    (P.observation s).toDigraph = observationDigraph P s := by rfl

theorem resource_arc_mem_activeIncomingArcs_iff [Fintype M] [Fintype L]
    (P : DTAPInstance M L) (s : DTAPState M L) (m' : M)
    (j : AssignmentNode P.resourcePairs) :
    (Sum.inl (ResourceNode.mk m'), Sum.inr (Sum.inr j)) ∈ activeIncomingArcs P s ↔
      m' = j.pair.1.2 ∧
        resourceFeature s (ResourceNode.mk j.pair.1.2) = 0 ∧
          0 < activityFeature s (ActivityNode.mk j.pair.1.1) := by
  rw [mem_activeIncomingArcs_iff]
  refine ⟨?_, fun ⟨hm, hr, ha⟩ ↦ ⟨j, hr, ha, Or.inl (by rw [hm])⟩⟩
  rintro ⟨k, hr, ha, h1 | h2⟩
  · simp only [Prod.mk.injEq, Sum.inl.injEq, ResourceNode.mk.injEq, Sum.inr.injEq] at h1
    rcases h1 with ⟨hm, rfl⟩
    exact ⟨hm, hr, ha⟩
  · simp only [Prod.mk.injEq, reduceCtorEq, false_and] at h2

theorem activity_arc_mem_activeIncomingArcs_iff [Fintype M] [Fintype L]
    (P : DTAPInstance M L) (s : DTAPState M L) (l' : L)
    (j : AssignmentNode P.resourcePairs) :
    (Sum.inr (Sum.inl (ActivityNode.mk l')), Sum.inr (Sum.inr j)) ∈ activeIncomingArcs P s ↔
      l' = j.pair.1.1 ∧
        resourceFeature s (ResourceNode.mk j.pair.1.2) = 0 ∧
          0 < activityFeature s (ActivityNode.mk j.pair.1.1) := by
  rw [mem_activeIncomingArcs_iff]
  refine ⟨?_, fun ⟨hl, hr, ha⟩ ↦ ⟨j, hr, ha, Or.inr (by rw [hl])⟩⟩
  rintro ⟨k, hr, ha, h1 | h2⟩
  · simp only [Prod.mk.injEq, reduceCtorEq, false_and] at h1
  · simp only [Prod.mk.injEq, Sum.inr.injEq, Sum.inl.injEq, ActivityNode.mk.injEq] at h2
    rcases h2 with ⟨hl, rfl⟩
    exact ⟨hl, hr, ha⟩

/-- Exact equivalence for incoming edges of `j_{(l,m)} ∈ J`: both `(h_m, j_{(l,m)}) ∈ D_t` and
`(q_l, j_{(l,m)}) ∈ D_t` hold iff `f(h_m) = 0 ∧ f(q_l) > 0`. -/
theorem incomingArcs_mem_activeIncomingArcs_iff_features [Fintype M] [Fintype L]
    (P : DTAPInstance M L) (s : DTAPState M L) {l : L} {m : M}
    (j : AssignmentNode P.resourcePairs) (hl : j.pair.1.1 = l) (hm : j.pair.1.2 = m) :
    ((Sum.inl (ResourceNode.mk m), Sum.inr (Sum.inr j)) ∈ activeIncomingArcs P s ∧
      (Sum.inr (Sum.inl (ActivityNode.mk l)), Sum.inr (Sum.inr j)) ∈ activeIncomingArcs P s) ↔
      resourceFeature s (ResourceNode.mk m) = 0 ∧ 0 < activityFeature s (ActivityNode.mk l) := by
  subst hl; subst hm
  simp [resource_arc_mem_activeIncomingArcs_iff P s, activity_arc_mem_activeIncomingArcs_iff P s]

/-- Feature condition `f(h_m) = 0 ∧ f(q_l) > 0` for `(l, m) ∈ G` is equivalent to semantic pair
feasibility `s.IsFeasiblePair P l m`. -/
theorem features_iff_isFeasiblePair [Fintype M] [Fintype L]
    (P : DTAPInstance M L) (s : DTAPState M L) {l : L} {m : M}
    (hlm : (l, m) ∈ P.resourcePairs) :
    (resourceFeature s (ResourceNode.mk m) = 0 ∧ 0 < activityFeature s (ActivityNode.mk l)) ↔
      s.IsFeasiblePair P l m := by
  rw [resourceFeature_eq_zero_iff, activityFeature_pos_iff, s.isFeasiblePair_iff]
  exact ⟨fun ⟨hm, hc⟩ ↦ ⟨hlm, hm, hc⟩, fun ⟨_, hm, hc⟩ ↦ ⟨hm, hc⟩⟩

/-- Undirected edge `(m, l)` belongs to `bipartiteObsGraph P s` iff `(l, m) ∈ G` satisfies the
node-feature condition `f(h_m) = 0 ∧ f(q_l) > 0`. -/
theorem bipartiteObsGraph_adj_iff_features [Fintype M] [Fintype L]
    (P : DTAPInstance M L) (s : DTAPState M L) {l : L} {m : M} (hlm : (l, m) ∈ P.resourcePairs) :
    (bipartiteObsGraph P s).Adj (Sum.inl m) (Sum.inr l) ↔
      resourceFeature s (ResourceNode.mk m) = 0 ∧ 0 < activityFeature s (ActivityNode.mk l) :=
  (bipartiteObsGraph_adj_inl_inr P s m l).trans (features_iff_isFeasiblePair P s hlm).symm

/-- Incoming arcs `(h_m, j_{(l,m)})` and `(q_l, j_{(l,m)})` belong to `D_t` iff
`s.IsFeasiblePair P l m`. -/
theorem incomingArcs_mem_activeIncomingArcs_iff_isFeasiblePair [Fintype M] [Fintype L]
    (P : DTAPInstance M L) (s : DTAPState M L) {l : L} {m : M}
    (j : AssignmentNode P.resourcePairs) (hl : j.pair.1.1 = l) (hm : j.pair.1.2 = m) :
    ((Sum.inl (ResourceNode.mk m), Sum.inr (Sum.inr j)) ∈ activeIncomingArcs P s ∧
      (Sum.inr (Sum.inl (ActivityNode.mk l)), Sum.inr (Sum.inr j)) ∈ activeIncomingArcs P s) ↔
      s.IsFeasiblePair P l m := by
  have hpair : (l, m) ∈ P.resourcePairs := by
    rw [← hl, ← hm]
    exact j.pair.2
  exact (incomingArcs_mem_activeIncomingArcs_iff_features P s j hl hm).trans
    (features_iff_isFeasiblePair P s hpair)

/-- Any unfeasible assignment node `j ∈ J` receives zero incoming arcs in `D_t`. -/
theorem not_mem_activeIncomingArcs_of_not_isFeasiblePair [Fintype M] [Fintype L]
    (P : DTAPInstance M L) (s : DTAPState M L) (j : AssignmentNode P.resourcePairs)
    (hunf : ¬ s.IsFeasiblePair P j.pair.1.1 j.pair.1.2) (u : ObsVertex P) :
    (u, Sum.inr (Sum.inr j)) ∉ activeIncomingArcs P s := by
  rw [mem_activeIncomingArcs_iff]
  rintro ⟨k, hr, ha, h1 | h2⟩
  · simp only [Prod.mk.injEq, Sum.inr.injEq] at h1
    rcases h1 with ⟨_, rfl⟩
    exact hunf ((features_iff_isFeasiblePair P s j.pair.2).mp ⟨hr, ha⟩)
  · simp only [Prod.mk.injEq, Sum.inr.injEq] at h2
    rcases h2 with ⟨_, rfl⟩
    exact hunf ((features_iff_isFeasiblePair P s j.pair.2).mp ⟨hr, ha⟩)

/-- An unfeasible assignment node `j ∈ J` is isolated from all resource and activity nodes in
`observationDigraph P s`, having only its own self-loop as an incoming arc. -/
theorem inNeighborSet_observationDigraph_of_not_isFeasiblePair [Fintype M] [Fintype L]
    (P : DTAPInstance M L) (s : DTAPState M L) (j : AssignmentNode P.resourcePairs)
    (hunf : ¬ s.IsFeasiblePair P j.pair.1.1 j.pair.1.2) :
    (observationDigraph P s).inNeighborSet (Sum.inr (Sum.inr j)) = {Sum.inr (Sum.inr j)} := by
  ext u
  rw [Digraph.mem_inNeighborSet_iff, observationDigraph_adj, Set.mem_union,
    Set.mem_singleton_iff]
  refine ⟨?_, fun h ↦ by rw [h]; exact Or.inl (assignment_selfLoop_mem_selfLoopArcs P j)⟩
  rintro (⟨k, hk⟩ | hin)
  · simp only [Prod.mk.injEq, Sum.inr.injEq] at hk
    exact hk.2 ▸ hk.1
  · exact False.elim (not_mem_activeIncomingArcs_of_not_isFeasiblePair P s j hunf u hin)

end ObservationGraphAPI

end Papers.arxiv_2504_19933

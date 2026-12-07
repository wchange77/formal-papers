module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filipe Miguel Gonçalves de Almeida, CJ
   Carey, Hendrik Fichtenberger, Jonathan Halcrow, Silvio Lattanzi, André Linhares, Tao Meng,
   Ashkan Norouzi-Fard, Nikos Parotsidis, Bryan Perozzi, David Simcha, "Large-Scale Graph
   Building in Dynamic Environments: Low Latency and High Quality", arXiv:2507.10139,
   https://arxiv.org/abs/2507.10139. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.StateTransition
public import Papers.arxiv_2507_10139.MainResults

/-!
# Dynamic GUS State-Transition Model & Offline Equivalence (`arXiv:2507.10139`)

This module formalizes Section 3 (*Dynamic Grale Using ScaNN*, `main.tex:312–370`) and the dynamic
versus offline equivalence noted in Section 5 (`main.tex:504`) as a deterministic
`Cslib.DataStructure.StateTransitionSpec`:

- `DynamicGUSState`: active point IDs, stored point features, and ScaNN sparse embeddings.
- `DynamicGUSOp`: the Mutation RPCs (`insertOrUpdate`, `delete`, `main.tex:337–352`) and Query RPCs
  (`neighborhood`, `thresholdNeighborhood`, `main.tex:354–361`).
- `dynamicGUSSpec`: deterministic `Cslib.DataStructure.StateTransitionSpec` built via
  `StateTransitionSpec.ofFn`.
- `isCoherent_dynamicGUS_run` and `dynamicGUS_eq_offline_after_run`: after any sequence of dynamic
  RPCs, the maintained index is identically equal to building GUS offline from scratch on the final
  active dataset (`main.tex:504`).
- `dynamicGUS_neighborhood_eq_grale`: combining Section 3.3, Lemma 4.1 (`main.tex:458–467`), and
  Section 5 (`main.tex:504`), querying Dynamic GUS after arbitrary insertions, updates, and
  deletions returns the exact same candidate neighborhood and similarity scores as Grale.
-/

public section

namespace Papers.arxiv_2507_10139

section DynamicModel

universe u v w

/-- State of the Dynamic GUS service (`main.tex:337–360`): currently active points, their stored
features, and the sparse embeddings indexed in ScaNN. -/
@[ext]
structure DynamicGUSState (α : Type u) (F : Type v) (β : Type w) where
  /-- Currently indexed point identifiers. -/
  active : Finset α
  /-- Stored features for each active point (`none` if absent). -/
  features : α → Option F
  /-- Sparse embedding indexed in ScaNN for each active point (`none` if absent). -/
  index : α → Option (β →₀ ℝ)

/-- Empty Dynamic GUS state before any points are inserted. -/
def DynamicGUSState.empty (α : Type u) (F : Type v) (β : Type w) : DynamicGUSState α F β where
  active := ∅
  features := fun _ ↦ none
  index := fun _ ↦ none

/-- The active set of `DynamicGUSState.empty` is empty. -/
@[simp]
theorem DynamicGUSState.empty_active (α : Type u) (F : Type v) (β : Type w) :
    (DynamicGUSState.empty α F β).active = ∅ := by
  rfl

/-- `DynamicGUSState.empty` stores no features. -/
@[simp]
theorem DynamicGUSState.empty_features (α : Type u) (F : Type v) (β : Type w) (p : α) :
    (DynamicGUSState.empty α F β).features p = none := by
  rfl

/-- `DynamicGUSState.empty` stores no embeddings. -/
@[simp]
theorem DynamicGUSState.empty_index (α : Type u) (F : Type v) (β : Type w) (p : α) :
    (DynamicGUSState.empty α F β).index p = none := by
  rfl

/-- Coherence invariant linking `active`, `features`, and ScaNN's `index` under an embedding
generator `embed : F → β →₀ ℝ` depending solely on a point's features (`main.tex:406`). -/
def DynamicGUSState.IsCoherent {α : Type u} {F : Type v} {β : Type w} (embed : F → β →₀ ℝ)
    (s : DynamicGUSState α F β) : Prop :=
  (∀ p, p ∈ s.active ↔ (s.features p).isSome) ∧ ∀ p, s.index p = (s.features p).map embed

/-- Characterization of `DynamicGUSState.IsCoherent`. -/
theorem DynamicGUSState.isCoherent_iff {α : Type u} {F : Type v} {β : Type w}
    (embed : F → β →₀ ℝ) (s : DynamicGUSState α F β) :
    s.IsCoherent embed ↔
      (∀ p, p ∈ s.active ↔ (s.features p).isSome) ∧ ∀ p, s.index p = (s.features p).map embed := by
  rfl

/-- The empty state is coherent. -/
theorem DynamicGUSState.isCoherent_empty {α : Type u} {F : Type v} {β : Type w}
    (embed : F → β →₀ ℝ) :
    (DynamicGUSState.empty α F β).IsCoherent embed := by
  rw [DynamicGUSState.isCoherent_iff]
  refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
  simp [DynamicGUSState.empty]

/-- Offline GUS construction from a dataset `(active, feat)` (`main.tex:496, 504`): computes the
sparse embedding for every present point from scratch. -/
def offlineGUSState {α : Type u} {F : Type v} {β : Type w} (embed : F → β →₀ ℝ)
    (active : Finset α) (feat : α → Option F) : DynamicGUSState α F β where
  active := active
  features := feat
  index := fun q ↦ (feat q).map embed

/-- The active set of `offlineGUSState` is `active`. -/
@[simp]
theorem offlineGUSState_active {α : Type u} {F : Type v} {β : Type w} (embed : F → β →₀ ℝ)
    (active : Finset α) (feat : α → Option F) :
    (offlineGUSState embed active feat).active = active := by
  rfl

/-- The stored feature map of `offlineGUSState` is `feat`. -/
@[simp]
theorem offlineGUSState_features {α : Type u} {F : Type v} {β : Type w} (embed : F → β →₀ ℝ)
    (active : Finset α) (feat : α → Option F) :
    (offlineGUSState embed active feat).features = feat := by
  rfl

/-- The ScaNN index of `offlineGUSState` maps each stored feature via `embed`. -/
@[simp]
theorem offlineGUSState_index {α : Type u} {F : Type v} {β : Type w} (embed : F → β →₀ ℝ)
    (active : Finset α) (feat : α → Option F) (q : α) :
    (offlineGUSState embed active feat).index q = (feat q).map embed := by
  rfl

/-- Any coherent Dynamic GUS state is identically equal to the offline GUS state built from scratch
on its active dataset (`main.tex:504`). -/
theorem DynamicGUSState.eq_offlineGUSState {α : Type u} {F : Type v} {β : Type w}
    {embed : F → β →₀ ℝ} {s : DynamicGUSState α F β} (hs : s.IsCoherent embed) :
    s = offlineGUSState embed s.active s.features := by
  rw [DynamicGUSState.isCoherent_iff] at hs
  exact DynamicGUSState.ext rfl rfl (funext hs.2)

/-- Offline GUS state is coherent whenever `active` matches the domain of `feat`. -/
theorem isCoherent_offlineGUSState {α : Type u} {F : Type v} {β : Type w} (embed : F → β →₀ ℝ)
    (active : Finset α) (feat : α → Option F) (hdom : ∀ p, p ∈ active ↔ (feat p).isSome) :
    (offlineGUSState embed active feat).IsCoherent embed := by
  rw [DynamicGUSState.isCoherent_iff]
  exact ⟨hdom, fun _ ↦ rfl⟩

/-- RPC operations supported by Dynamic GUS (`main.tex:316–361`). -/
inductive DynamicGUSOp (α : Type u) (F : Type v) : Type (max u v)
  /-- Insert a new point or update an existing point's features (`main.tex:337–343`). -/
  | insertOrUpdate (p : α) (f : F)
  /-- Delete an existing point from ScaNN (`main.tex:352`). -/
  | delete (p : α)
  /-- Query negative-distance neighbors and their similarity scores (`main.tex:354–360, 459`). -/
  | neighborhood (p : α) (f : F)
  /-- Query threshold-`τ₀` neighbors and their similarity scores (`main.tex:303–308, 354–360`). -/
  | thresholdNeighborhood (p : α) (f : F) (τ₀ : ℝ)

/-- Response type of each Dynamic GUS RPC: an acknowledgment `PUnit` for mutations, and a
`(neighbors, similarityScores)` pair for neighborhood queries (`main.tex:317–318, 360`). -/
@[expose]
def DynamicGUSOp.Result {α : Type u} {F : Type v} : DynamicGUSOp α F → Type u
  | .insertOrUpdate _ _ => PUnit.{u + 1}
  | .delete _ => PUnit.{u + 1}
  | .neighborhood _ _ => Set α × (α → ℝ)
  | .thresholdNeighborhood _ _ _ => Set α × (α → ℝ)

/-- Distance in ScaNN between a stored point `q` and a query embedding `v`, defaulting to `0` if `q`
is not indexed. -/
noncomputable def DynamicGUSState.queryDist {α : Type u} {F : Type v} {β : Type w}
    (s : DynamicGUSState α F β) (v : β →₀ ℝ) (q : α) : ℝ :=
  match s.index q with
  | some u => -sparseDot u v
  | none => 0

/-- Similarity score between query features `f` and stored point `q`, defaulting to `0` if `q` is
not indexed (`main.tex:359`). -/
def DynamicGUSState.querySim {α : Type u} {F : Type v} {β : Type w}
    (sim : F → F → ℝ) (s : DynamicGUSState α F β) (f : F) (q : α) : ℝ :=
  match s.features q with
  | some fq => sim f fq
  | none => 0

/-- Negative-distance candidate set retrieved from ScaNN for query embedding `v`
(`main.tex:358, 459`). -/
def DynamicGUSState.negDistCandidates {α : Type u} {F : Type v} {β : Type w}
    (s : DynamicGUSState α F β) (v : β →₀ ℝ) : Set α :=
  {q ∈ (s.active : Set α) | s.queryDist v q < 0}

/-- Threshold-`τ₀` candidate set retrieved from ScaNN for query embedding `v`
(`main.tex:307, 358`). -/
def DynamicGUSState.thresholdCandidates {α : Type u} {F : Type v} {β : Type w}
    (s : DynamicGUSState α F β) (v : β →₀ ℝ) (τ₀ : ℝ) : Set α :=
  {q ∈ (s.active : Set α) | s.queryDist v q ≤ τ₀}

/-- Single-step execution of a Dynamic GUS RPC (`main.tex:337–360`). -/
noncomputable def dynamicGUSStep {α : Type u} {F : Type v} {β : Type w} [DecidableEq α]
    (embed : F → β →₀ ℝ) (sim : F → F → ℝ) (s : DynamicGUSState α F β) :
    (o : DynamicGUSOp α F) → DynamicGUSState α F β × o.Result
  | .insertOrUpdate p f =>
    (⟨insert p s.active, Function.update s.features p (some f),
        Function.update s.index p (some (embed f))⟩, PUnit.unit)
  | .delete p =>
    (⟨s.active.erase p, Function.update s.features p none,
        Function.update s.index p none⟩, PUnit.unit)
  | .neighborhood _ f =>
    (s, (s.negDistCandidates (embed f), s.querySim sim f))
  | .thresholdNeighborhood _ f τ₀ =>
    (s, (s.thresholdCandidates (embed f) τ₀, s.querySim sim f))

/-- Dynamic GUS modeled as a deterministic `Cslib.DataStructure.StateTransitionSpec`
(`CslibFrontier.DataStructure.StateTransition`). -/
noncomputable abbrev dynamicGUSSpec (α : Type u) {F : Type v} {β : Type w} [DecidableEq α]
    (embed : F → β →₀ ℝ) (sim : F → F → ℝ) :
    Cslib.DataStructure.StateTransitionSpec :=
  Cslib.DataStructure.StateTransitionSpec.ofFn (dynamicGUSStep (α := α) embed sim)

/-- Every single Dynamic GUS RPC preserves index coherence. -/
theorem isCoherent_dynamicGUSStep {α : Type u} {F : Type v} {β : Type w} [DecidableEq α]
    (embed : F → β →₀ ℝ) (sim : F → F → ℝ) {s : DynamicGUSState α F β}
    (hs : s.IsCoherent embed) (o : DynamicGUSOp α F) :
    (dynamicGUSStep embed sim s o).1.IsCoherent embed := by
  rw [DynamicGUSState.isCoherent_iff] at hs ⊢
  cases o with
  | insertOrUpdate p f =>
    refine ⟨fun q ↦ ?_, fun q ↦ ?_⟩
    · by_cases hqp : q = p
      · subst hqp
        simp [dynamicGUSStep]
      · simp [dynamicGUSStep, hqp, hs.1 q]
    · by_cases hqp : q = p
      · subst hqp
        simp [dynamicGUSStep]
      · simp [dynamicGUSStep, hqp, hs.2 q]
  | delete p =>
    refine ⟨fun q ↦ ?_, fun q ↦ ?_⟩
    · by_cases hqp : q = p
      · subst hqp
        simp [dynamicGUSStep]
      · simp [dynamicGUSStep, hqp, hs.1 q]
    · by_cases hqp : q = p
      · subst hqp
        simp [dynamicGUSStep]
      · simp [dynamicGUSStep, hqp, hs.2 q]
  | neighborhood _ _ =>
    exact hs
  | thresholdNeighborhood _ _ _ =>
    exact hs

/-- Any finite sequence of Dynamic GUS RPCs preserves index coherence (`main.tex:337–360`). -/
theorem isCoherent_dynamicGUS_run {α : Type u} {F : Type v} {β : Type w} [DecidableEq α]
    (embed : F → β →₀ ℝ) (sim : F → F → ℝ) {s : DynamicGUSState α F β}
    (hs : s.IsCoherent embed) (ops : List (DynamicGUSOp α F)) :
    ((dynamicGUSSpec α embed sim).run s ops).1.IsCoherent embed := by
  induction ops generalizing s with
  | nil =>
    rw [Cslib.DataStructure.StateTransitionSpec.run_nil]
    exact hs
  | cons o os ih =>
    rw [Cslib.DataStructure.StateTransitionSpec.run_cons]
    exact ih (isCoherent_dynamicGUSStep embed sim hs o)

/-- **Dynamic vs. Offline State Equivalence (`main.tex:504`)**: Starting from any coherent state
(including empty or offline-initialized states), executing any sequence of dynamic insertions,
updates, deletions, and queries yields the exact same state as constructing GUS offline from
scratch on the final active dataset. -/
theorem dynamicGUS_eq_offline_after_run {α : Type u} {F : Type v} {β : Type w} [DecidableEq α]
    (embed : F → β →₀ ℝ) (sim : F → F → ℝ) {s : DynamicGUSState α F β}
    (hs : s.IsCoherent embed) (ops : List (DynamicGUSOp α F)) :
    let s' := ((dynamicGUSSpec α embed sim).run s ops).1
    s' = offlineGUSState embed s'.active s'.features :=
  DynamicGUSState.eq_offlineGUSState (isCoherent_dynamicGUS_run embed sim hs ops)

/-- **Dynamic vs. Offline Query Equivalence (`main.tex:504`)**: At any state reached after
arbitrary dynamic RPCs, querying Dynamic GUS returns the identical `(neighbors, scores)` output as
querying offline GUS built from scratch on the final active dataset. -/
theorem dynamicGUS_query_eq_offline_after_run {α : Type u} {F : Type v} {β : Type w} [DecidableEq α]
    (embed : F → β →₀ ℝ) (sim : F → F → ℝ) {s : DynamicGUSState α F β}
    (hs : s.IsCoherent embed) (ops : List (DynamicGUSOp α F)) (o : DynamicGUSOp α F) :
    let s' := ((dynamicGUSSpec α embed sim).run s ops).1
    (dynamicGUSStep embed sim s' o).2 =
      (dynamicGUSStep embed sim (offlineGUSState embed s'.active s'.features) o).2 := by
  intro s'
  have heq : s' = offlineGUSState embed s'.active s'.features :=
    dynamicGUS_eq_offline_after_run embed sim hs ops
  conv_lhs => rw [heq]

/-- In a coherent Dynamic GUS state, the negative-distance candidates for a query `(p, f)` are
precisely the active points `q` whose stored feature `fq` satisfies
`embeddingDist embed fq f < 0`. -/
theorem negDistCandidates_eq_of_isCoherent {α : Type u} {F : Type v} {β : Type w}
    {embed : F → β →₀ ℝ} {s : DynamicGUSState α F β} (hs : s.IsCoherent embed) (f : F) :
    s.negDistCandidates (embed f) =
      {q : α | ∃ fq, s.features q = some fq ∧ embeddingDist embed fq f < 0} := by
  rw [DynamicGUSState.isCoherent_iff] at hs
  ext q
  simp only [DynamicGUSState.negDistCandidates, DynamicGUSState.queryDist, Set.mem_ofPred_eq,
    Finset.mem_coe, hs.1 q, hs.2 q]
  cases hfq : s.features q with
  | none =>
    simp
  | some fq =>
    simp [embeddingDist_eq_neg_sparseDot]

/-- **End-to-End Dynamic GUS = Grale Equivalence (`main.tex:337–360, 458–467, 504`)**: For any
feature-local embedding generator `embed : F → β →₀ ℝ` with strictly positive bucket support
(`HasPositiveBucketSupport buckets embed`, including binary indicator embeddings and strictly
positive weighted embeddings), after any sequence of dynamic insertions, updates, and deletions
starting from a coherent state, the `neighborhood` RPC for any query `(p, f)` returns:
1. The exact same neighbor set as running Grale from scratch on the final active dataset; and
2. The exact similarity score `sim f fq` for every active point `q` with stored features `fq`. -/
theorem dynamicGUS_neighborhood_eq_grale {α : Type u} {F : Type v} {β : Type w} [DecidableEq α]
    (buckets : F → Finset β) {embed : F → β →₀ ℝ} (hembed : HasPositiveBucketSupport buckets embed)
    (sim : F → F → ℝ) {s : DynamicGUSState α F β} (hs : s.IsCoherent embed)
    (ops : List (DynamicGUSOp α F)) (p : α) (f : F) :
    let s' := ((dynamicGUSSpec α embed sim).run s ops).1
    let resp := (dynamicGUSStep embed sim s' (.neighborhood p f)).2
    resp.1 = {q : α | ∃ fq, s'.features q = some fq ∧ IsGraleScoringPair buckets fq f} ∧
      ∀ q fq, s'.features q = some fq → resp.2 q = sim f fq := by
  intro s' resp
  have hs' : s'.IsCoherent embed := isCoherent_dynamicGUS_run embed sim hs ops
  refine ⟨?_, ?_⟩
  · change s'.negDistCandidates (embed f) = _
    rw [negDistCandidates_eq_of_isCoherent hs' f]
    ext q
    simp only [Set.mem_ofPred_eq, embeddingDist_lt_zero_iff_of_positiveBucketSupport hembed]
  · intro q fq hfq
    change s'.querySim sim f q = sim f fq
    simp [DynamicGUSState.querySim, hfq]

/-- Unconditional concrete dynamic execution witness on `Fin 3` (`main.tex:337–360, 458–464`):
inserting three points, updating point `1`, and deleting point `2` produces a coherent index whose
neighborhood query for point `0` matches Grale identically. -/
theorem dynamicGUS_trace_witness :
    let embed := indicatorEmbedding (fun s : Finset (Fin 3) ↦ s)
    let sim : Finset (Fin 3) → Finset (Fin 3) → ℝ := fun _ _ ↦ 1
    let ops : List (DynamicGUSOp (Fin 3) (Finset (Fin 3))) :=
      [ .insertOrUpdate 0 {0, 1},
        .insertOrUpdate 1 {2},
        .insertOrUpdate 2 {1, 2},
        .insertOrUpdate 1 {0},
        .delete 2 ]
    let sFinal :=
      ((dynamicGUSSpec (Fin 3) embed sim).run
        (DynamicGUSState.empty (Fin 3) (Finset (Fin 3)) (Fin 3)) ops).1
    sFinal.IsCoherent embed ∧
      sFinal.active = {0, 1} ∧
      (dynamicGUSStep embed sim sFinal (.neighborhood 0 {0, 1})).2.1 = {(0 : Fin 3), 1} := by
  intro embed sim ops sFinal
  have hcoh : sFinal.IsCoherent embed :=
    isCoherent_dynamicGUS_run embed sim (DynamicGUSState.isCoherent_empty embed) ops
  have hstep : sFinal.active = {0, 1} ∧
      sFinal.features 0 = some {0, 1} ∧
      sFinal.features 1 = some {0} ∧
      sFinal.features 2 = none := by
    simp only [sFinal, ops, Cslib.DataStructure.StateTransitionSpec.run_cons,
      Cslib.DataStructure.StateTransitionSpec.run_nil,
      Cslib.DataStructure.StateTransitionSpec.stepFn, dynamicGUSStep, DynamicGUSState.empty]
    refine ⟨by decide, ?_, ?_, ?_⟩
    · simp
    · simp
    · simp
  have hneigh :
      (dynamicGUSStep embed sim sFinal (.neighborhood 0 {0, 1})).2.1 = {(0 : Fin 3), 1} := by
    have hgrale := (dynamicGUS_neighborhood_eq_grale (fun x : Finset (Fin 3) ↦ x)
      (hasPositiveBucketSupport_indicatorEmbedding (fun x : Finset (Fin 3) ↦ x))
      sim (DynamicGUSState.isCoherent_empty embed) ops 0 {0, 1}).1
    rw [hgrale]
    ext q
    match q with
    | 0 =>
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, true_or, iff_true]
      exact ⟨{0, 1}, hstep.2.1, (isGraleScoringPair_iff _).mpr ⟨0, by decide, by decide⟩⟩
    | 1 =>
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, or_true, iff_true]
      exact ⟨{0}, hstep.2.2.1, (isGraleScoringPair_iff _).mpr ⟨0, by decide, by decide⟩⟩
    | 2 =>
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, h, _⟩
        rw [hstep.2.2.2] at h
        cases h
      · rintro (h | h) <;> exact absurd h (by decide)
  exact ⟨hcoh, hstep.1, hneigh⟩

end DynamicModel

end Papers.arxiv_2507_10139

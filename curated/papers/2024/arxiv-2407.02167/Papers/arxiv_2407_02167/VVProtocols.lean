module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathalie Bertrand, Pranav Ghorpade, Sasha
   Rubin, Bernhard Scholz, Pavle Subotic, "Reusable Formal Verification of DAG-based Consensus
   Protocols", arXiv:2407.02167, https://arxiv.org/abs/2407.02167. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_02167.StructuredDAG
public import Papers.arxiv_2407_02167.UnstructuredDAG
public import Papers.arxiv_2407_02167.VVOrdering

/-!
# Virtual-Voting Protocol Refinements: Aleph Variant and Hashgraph

Complete protocol specifications and safety proofs by TLA+ interface refinement (`Section 3.3`,
`Figure 3`, `Listing 5`, `Listing 6`) for the two Virtual Voting (VV) protocols in Bertrand,
Ghorpade, Rubin, Scholz, and Subotić, *Reusable Formal Verification of DAG-based Consensus
Protocols* (`arXiv:2407.02167`):

1. **Aleph Variant**: Reliable Structured DAG + Uniform Virtual Voting Ordering (`alephView` maps
   `Vertex P B` with `frame v = v.round - 1`, `source v = v.creator`, `refs v = v.references`).
2. **Hashgraph**: Unreliable Unstructured DAG (with derived structured `Witness` DAG) + Uniform
   Virtual Voting Ordering (`hashgraphView f` maps `Witness P B` with `frame w = w.frame`,
   `source w = w.source`, `refs w = w.stronglysees f`).

Each protocol proves `StutteringRefinementOn` into both its DAG construction block and `vvLTS`,
inheriting `ReferenceConsistency` / `StronglyseenConsistency` and `FameConsistency` with zero
duplicated Virtual Voting proofs, then deriving Property 2 (`AnchorAgreement`) and Byzantine
Atomic Broadcast Safety (`BABIntegrity`, `BABTotalOrder`, `BABCausalOrder`).

## Main definitions

* `Papers.arxiv_2407_02167.alephView`, `Papers.arxiv_2407_02167.AlephState`,
  `Papers.arxiv_2407_02167.alephLTS`: Aleph variant protocol specification refining
  `relStructLTS` and `vvLTS`.
* `Papers.arxiv_2407_02167.hashgraphView`, `Papers.arxiv_2407_02167.HashgraphState`,
  `Papers.arxiv_2407_02167.hashgraphLTS`, `Papers.arxiv_2407_02167.hashgraphAnchor`:
  Hashgraph protocol specification refining `unrelUnstructLTS` and `vvLTS`.

## Main results

* `Papers.arxiv_2407_02167.aleph_refines_relStruct`,
  `Papers.arxiv_2407_02167.aleph_refines_vv`,
  `Papers.arxiv_2407_02167.aleph_bab_safety`: dual interface refinements and end-to-end BAB
  safety for the Aleph variant.
* `Papers.arxiv_2407_02167.hashgraph_refines_unrelUnstruct`,
  `Papers.arxiv_2407_02167.hashgraph_refines_vv`,
  `Papers.arxiv_2407_02167.hashgraph_bab_safety`: dual interface refinements and end-to-end BAB
  safety for Hashgraph.
-/

public section

namespace Papers.arxiv_2407_02167

open Cslib

/-! ### Protocol 4: Aleph Variant (Reliable Structured DAG + VV Ordering) -/

/-- Uniform Virtual Voting node view for the Aleph variant (`main.tex:412-415`):
rounds `r ≥ 1` map to zero-based frames `r - 1`, creators to sources, and direct vertex references
to referenced nodes. -/
def alephView (P B : Type*) [DecidableEq P] [DecidableEq B] : VVNodeView P (Vertex P B) where
  frame v := v.round - 1
  source v := v.creator
  refs v := v.references.toFinset

@[simp] theorem alephView_frame {P B : Type*} [DecidableEq P] [DecidableEq B] (v : Vertex P B) :
    (alephView P B).frame v = v.round - 1 := by rfl

@[simp] theorem alephView_source {P B : Type*} [DecidableEq P] [DecidableEq B] (v : Vertex P B) :
    (alephView P B).source v = v.creator := by rfl

@[simp] theorem alephView_refs {P B : Type*} [DecidableEq P] [DecidableEq B] (v : Vertex P B) :
    (alephView P B).refs v = v.references.toFinset := by rfl

/-- Coupled state of the Aleph variant: Reliable Structured DAG state paired with Virtual Voting
ordering state over `Vertex P B`. -/
@[ext]
structure AlephState (P B : Type*) where
  /-- Underlying reliable structured DAG construction state. -/
  dagState : RelStructState P B
  /-- Coupled Virtual Voting ordering state. -/
  ordState : VVState P (Vertex P B)

/-- Initial state of the Aleph variant with faulty process set `F`. -/
def alephInit {P B : Type*} (F : Finset P) : AlephState P B where
  dagState := relStructInit
  ordState := vvInit F

/-- Field characterization of `alephInit`. -/
theorem alephInit_eq {P B : Type*} (F : Finset P) :
    alephInit (P := P) (B := B) F = ⟨relStructInit, vvInit F⟩ := by rfl

/-- Actions of the Aleph variant (`RelStructAction` synchronized with `VVAction`). -/
inductive AlephAction (P B : Type*) : Type _
  /-- Honest broadcast of a new round-`r` vertex (stutters VV state). -/
  | honestBroadcast (p : P) (r : ℕ) (b : B) (refs : List (Vertex P B))
  /-- Faulty broadcast of a vertex (stutters VV state). -/
  | faultyBroadcast (p : P) (r : ℕ) (v : Vertex P B)
  /-- Deliver vertex `v` into `dag p` and simultaneously add `v` to `ordState.nodeDAG p`. -/
  | deliver (p : P) (v : Vertex P B)
  /-- Faulty local modification of `dag p` (stutters VV state). -/
  | faultyLocalSet (p : P) (r : ℕ) (o : P) (v : Option (Vertex P B))
  /-- Decide fame for frame `r` at process `p` via Virtual Voting (stutters DAG state). -/
  | decideFrame (p : P) (r : ℕ) (famous : Finset (Vertex P B))

/-- Single-step transition relation of the Aleph variant. -/
def alephStep {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    (F : Finset P) (f : ℕ) (isCoinRound : ℕ → Bool) (coin : ℕ → Bool)
    (s : AlephState P B) (a : AlephAction P B) (s' : AlephState P B) : Prop :=
  match a with
  | .honestBroadcast p r b refs =>
      relStructStep F f s.dagState (.honestBroadcast p r b refs) s'.dagState ∧
      s'.ordState = s.ordState
  | .faultyBroadcast p r v =>
      relStructStep F f s.dagState (.faultyBroadcast p r v) s'.dagState ∧
      s'.ordState = s.ordState
  | .deliver p v =>
      relStructStep F f s.dagState (.deliver p v) s'.dagState ∧
      s'.ordState = {
        nodeDAG := fun q ↦ if q = p then insert v (s.ordState.nodeDAG q) else s.ordState.nodeDAG q
        decidedFrames := s.ordState.decidedFrames
        famousWitnesses := s.ordState.famousWitnesses
        faulty := s.ordState.faulty
      }
  | .faultyLocalSet p r o v =>
      relStructStep F f s.dagState (.faultyLocalSet p r o v) s'.dagState ∧
      s'.ordState = s.ordState
  | .decideFrame p r famous =>
      s'.dagState = s.dagState ∧
      (vvLTS (alephView P B) f isCoinRound coin).Tr s.ordState (.decideFrame p r famous) s'.ordState

/-- **Protocol 4: Aleph Variant LTS** (`main.tex:116`, `main.tex:216`, `main.tex:412-415`):
Reliable Structured DAG coupled with Uniform Virtual Voting Ordering. -/
def alephLTS {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    (F : Finset P) (f : ℕ) (isCoinRound : ℕ → Bool) (coin : ℕ → Bool) :
    LTS (AlephState P B) (AlephAction P B) where
  Tr := alephStep F f isCoinRound coin

/-- Transition introduction for `AlephAction.honestBroadcast`. -/
theorem alephLTS_tr_honestBroadcast {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    {F : Finset P} {f : ℕ} {isCoinRound coin : ℕ → Bool}
    {s s' : AlephState P B} {p : P} {r : ℕ} {b : B} {refs : List (Vertex P B)}
    (hdag : (relStructLTS F f).Tr s.dagState (.honestBroadcast p r b refs) s'.dagState)
    (hord : s'.ordState = s.ordState) :
    (alephLTS F f isCoinRound coin).Tr s (.honestBroadcast p r b refs) s' :=
  ⟨relStructLTS_tr_iff.1 hdag, hord⟩

/-- Transition introduction for `AlephAction.faultyBroadcast`. -/
theorem alephLTS_tr_faultyBroadcast {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    {F : Finset P} {f : ℕ} {isCoinRound coin : ℕ → Bool}
    {s s' : AlephState P B} {p : P} {r : ℕ} {v : Vertex P B}
    (hdag : (relStructLTS F f).Tr s.dagState (.faultyBroadcast p r v) s'.dagState)
    (hord : s'.ordState = s.ordState) :
    (alephLTS F f isCoinRound coin).Tr s (.faultyBroadcast p r v) s' :=
  ⟨relStructLTS_tr_iff.1 hdag, hord⟩

/-- Transition introduction for `AlephAction.deliver`. -/
theorem alephLTS_tr_deliver {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    {F : Finset P} {f : ℕ} {isCoinRound coin : ℕ → Bool}
    {s s' : AlephState P B} {p : P} {v : Vertex P B}
    (hdag : (relStructLTS F f).Tr s.dagState (.deliver p v) s'.dagState)
    (hord : s'.ordState = {
      nodeDAG := fun q ↦ if q = p then insert v (s.ordState.nodeDAG q) else s.ordState.nodeDAG q
      decidedFrames := s.ordState.decidedFrames
      famousWitnesses := s.ordState.famousWitnesses
      faulty := s.ordState.faulty
    }) :
    (alephLTS F f isCoinRound coin).Tr s (.deliver p v) s' :=
  ⟨relStructLTS_tr_iff.1 hdag, hord⟩

/-- Transition introduction for `AlephAction.faultyLocalSet`. -/
theorem alephLTS_tr_faultyLocalSet {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    {F : Finset P} {f : ℕ} {isCoinRound coin : ℕ → Bool}
    {s s' : AlephState P B} {p : P} {r : ℕ} {o : P} {v : Option (Vertex P B)}
    (hdag : (relStructLTS F f).Tr s.dagState (.faultyLocalSet p r o v) s'.dagState)
    (hord : s'.ordState = s.ordState) :
    (alephLTS F f isCoinRound coin).Tr s (.faultyLocalSet p r o v) s' :=
  ⟨relStructLTS_tr_iff.1 hdag, hord⟩

/-- Transition introduction for `AlephAction.decideFrame`. -/
theorem alephLTS_tr_decideFrame {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    {F : Finset P} {f : ℕ} {isCoinRound coin : ℕ → Bool}
    {s s' : AlephState P B} {p : P} {r : ℕ} {famous : Finset (Vertex P B)}
    (hdag : s'.dagState = s.dagState)
    (hord : (vvLTS (alephView P B) f isCoinRound coin).Tr
      s.ordState (.decideFrame p r famous) s'.ordState) :
    (alephLTS F f isCoinRound coin).Tr s (.decideFrame p r famous) s' :=
  ⟨hdag, hord⟩

/-- Coupling invariant for the Aleph variant relating `dagState` and `ordState`. -/
structure AlephInv {P B : Type*} [Fintype P] [DecidableEq P]
    (F : Finset P) (f : ℕ) (s : AlephState P B) : Prop where
  /-- The underlying reliable structured DAG invariant holds. -/
  dag_inv : RelStructInv F f s.dagState
  /-- The faulty set matches `F`. -/
  faulty_eq : s.ordState.faulty = F
  /-- For every correct process `p ∉ F`, `ordState.nodeDAG p` equals the delivered vertex set of
  `dagState.dag p`. -/
  nodeDAG_eq : ∀ p, p ∉ F → s.ordState.nodeDAG p = relStructVertexSet s.dagState.dag p

/-- The initial Aleph state satisfies `AlephInv`. -/
theorem alephInv_init {P B : Type*} [Fintype P] [DecidableEq P]
    (F : Finset P) (f : ℕ) : AlephInv F f (alephInit (P := P) (B := B) F) where
  dag_inv := relStructInv_init F f
  faulty_eq := vvInit_faulty F
  nodeDAG_eq p _ := by
    ext v
    simp [alephInit, mem_relStructVertexSet_iff]

/-- `AlephInv` is a single-step transition invariant of `alephLTS`. -/
theorem alephInv_trInv {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    (F : Finset P) (f : ℕ) (isCoinRound : ℕ → Bool) (coin : ℕ → Bool) :
    (alephLTS (B := B) F f isCoinRound coin).TrInv (AlephInv F f) := by
  intro s a s' htr hinv
  cases a with
  | honestBroadcast p r b refs =>
    rcases htr with ⟨hdag, hord⟩
    have hdag_inv' :=
      relStructInv_trInv F f s.dagState _ s'.dagState (relStructLTS_tr_iff.2 hdag) hinv.dag_inv
    rcases (relStructStep_honestBroadcast_iff.1 hdag) with ⟨_, _, _, _, _, hdag_eq⟩
    refine ⟨hdag_inv', by rw [hord]; exact hinv.faulty_eq, fun q hq ↦ ?_⟩
    rw [hord, hdag_eq]
    exact hinv.nodeDAG_eq q hq
  | faultyBroadcast p r v =>
    rcases htr with ⟨hdag, hord⟩
    have hdag_inv' :=
      relStructInv_trInv F f s.dagState _ s'.dagState (relStructLTS_tr_iff.2 hdag) hinv.dag_inv
    rcases (relStructStep_faultyBroadcast_iff.1 hdag) with ⟨_, _, _, _, _, hdag_eq⟩
    refine ⟨hdag_inv', by rw [hord]; exact hinv.faulty_eq, fun q hq ↦ ?_⟩
    rw [hord, hdag_eq]
    exact hinv.nodeDAG_eq q hq
  | deliver p v =>
    rcases htr with ⟨hdag, hord⟩
    have hdag_inv' :=
      relStructInv_trInv F f s.dagState _ s'.dagState (relStructLTS_tr_iff.2 hdag) hinv.dag_inv
    rcases (relStructStep_deliver_iff.1 hdag) with ⟨_, _, hnone, _, hdag_eq⟩
    refine ⟨hdag_inv', by rw [hord]; exact hinv.faulty_eq, fun q hq ↦ ?_⟩
    rw [hord, hdag_eq]
    dsimp only
    by_cases hqp : q = p
    · subst hqp
      simp only [↓reduceIte]
      ext w
      rw [Set.mem_insert_iff, hinv.nodeDAG_eq q hq,
        mem_relStructVertexSet_iff, mem_relStructVertexSet_iff]
      constructor
      · rintro (rfl | hw_old)
        · simp
        · by_cases hpos : w.round = v.round ∧ w.creator = v.creator
          · rcases hpos with ⟨hr, hc⟩
            rw [hr, hc, hnone] at hw_old
            cases hw_old
          · simp only [true_and, hpos, ↓reduceIte]
            exact hw_old
      · intro hw
        by_cases hpos : w.round = v.round ∧ w.creator = v.creator
        · simp only [true_and, hpos, ↓reduceIte, Option.some.injEq] at hw
          exact Or.inl hw.symm
        · simp only [true_and, hpos, ↓reduceIte] at hw
          exact Or.inr hw
    · simp only [hqp, ↓reduceIte]
      ext w
      rw [hinv.nodeDAG_eq q hq, mem_relStructVertexSet_iff, mem_relStructVertexSet_iff]
      simp [hqp]
  | faultyLocalSet p r o v =>
    rcases htr with ⟨hdag, hord⟩
    have hdag_inv' :=
      relStructInv_trInv F f s.dagState _ s'.dagState (relStructLTS_tr_iff.2 hdag) hinv.dag_inv
    rcases (relStructStep_faultyLocalSet_iff.1 hdag) with ⟨hpF, hdag_eq⟩
    refine ⟨hdag_inv', by rw [hord]; exact hinv.faulty_eq, fun q hq ↦ ?_⟩
    have hqp : q ≠ p := fun h ↦ hq (h ▸ hpF)
    rw [hord, hdag_eq]
    ext w
    rw [hinv.nodeDAG_eq q hq, mem_relStructVertexSet_iff, mem_relStructVertexSet_iff]
    simp [hqp]
  | decideFrame p r famous =>
    rcases htr with ⟨hdag, hord_tr⟩
    rcases (vvLTS_tr_decideFrame_iff.1 hord_tr) with ⟨_, _, hord⟩
    refine ⟨hdag ▸ hinv.dag_inv, by rw [hord]; exact hinv.faulty_eq, fun q hq ↦ ?_⟩
    rw [hord, hdag]
    exact hinv.nodeDAG_eq q hq

/-- **Aleph Refinement 1**: `alephLTS` refines `relStructLTS` via projection `dagState`. -/
theorem aleph_refines_relStruct {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    (F : Finset P) (f : ℕ) (isCoinRound : ℕ → Bool) (coin : ℕ → Bool) :
    StutteringRefinementOn
      (alephLTS (B := B) F f isCoinRound coin) (relStructLTS F f)
      (· = alephInit F) (· = relStructInit) (fun _ ↦ True) AlephState.dagState where
  inv_init _ _ := trivial
  inv_step _ _ _ _ _ := trivial
  init_ref _ h := by subst h; rfl
  step_ref _ a _ _ htr := by
    cases a with
    | honestBroadcast p r b refs =>
      exact Or.inr ⟨.honestBroadcast p r b refs, relStructLTS_tr_iff.2 htr.1⟩
    | faultyBroadcast p r v =>
      exact Or.inr ⟨.faultyBroadcast p r v, relStructLTS_tr_iff.2 htr.1⟩
    | deliver p v =>
      exact Or.inr ⟨.deliver p v, relStructLTS_tr_iff.2 htr.1⟩
    | faultyLocalSet p r o v =>
      exact Or.inr ⟨.faultyLocalSet p r o v, relStructLTS_tr_iff.2 htr.1⟩
    | decideFrame _ _ _ => exact Or.inl htr.1

/-- **Aleph Refinement 2**: `alephLTS` refines `vvLTS (alephView P B)` via projection `ordState`.
-/
theorem aleph_refines_vv {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    (F : Finset P) (f : ℕ) (isCoinRound : ℕ → Bool) (coin : ℕ → Bool) :
    StutteringRefinementOn
      (alephLTS (B := B) F f isCoinRound coin)
      (vvLTS (alephView P B) f isCoinRound coin)
      (· = alephInit F) (· = vvInit F) (AlephInv F f) AlephState.ordState where
  inv_init _ h := h ▸ alephInv_init F f
  inv_step := alephInv_trInv F f isCoinRound coin
  init_ref _ h := by subst h; rfl
  step_ref s a s' hinv htr := by
    cases a with
    | honestBroadcast _ _ _ _ => exact Or.inl htr.2
    | faultyBroadcast _ _ _ => exact Or.inl htr.2
    | faultyLocalSet _ _ _ _ => exact Or.inl htr.2
    | decideFrame p r famous => exact Or.inr ⟨.decideFrame p r famous, htr.2⟩
    | deliver p v =>
      have hinv' := alephInv_trInv F f isCoinRound coin s (.deliver p v) s' htr hinv
      rcases htr with ⟨hdag, hord⟩
      have hRC' : ReferenceConsistency F s'.dagState.dag := hinv'.dag_inv.referenceConsistency
      rcases (relStructStep_deliver_iff.1 hdag) with ⟨_, _, _, hhon_dag, _⟩
      right
      refine ⟨VVAction.addNode p v, vvLTS_tr_addNode (fun hpF ↦ ?_) hord⟩
      rw [hinv.faulty_eq] at hpF
      obtain ⟨hvalid, hclosed⟩ := hhon_dag hpF
      refine ⟨?_, ?_, ?_⟩
      · intro u hu _
        rw [hinv.nodeDAG_eq p hpF, mem_relStructVertexSet_iff]
        exact hclosed u (List.mem_toFinset.1 hu)
      · intro k hkf
        simp only [alephView_frame] at hkf
        have hge2 : 2 ≤ v.round := by omega
        have hcard := hvalid.card_creators hge2
        refine le_trans hcard (Finset.card_le_card fun w hw ↦ ?_)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases List.mem_map.1 (List.mem_toFinset.1 hw) with ⟨u, hu_ref, huc⟩
        have hur : u.round = v.round - 1 := hvalid.round_of_mem hu_ref
        exact ⟨u, List.mem_toFinset.2 hu_ref, by simp [alephView_frame]; omega, huc⟩
      · intro q hqF w hw a_r ha e_r he hfeq hseq
        rw [hinv.faulty_eq] at hqF
        have hv_mem' : s'.dagState.dag p v.round v.creator = some v := by
          have hv_in : v ∈ s'.ordState.nodeDAG p := by
            rw [hord]; simp
          rw [hinv'.nodeDAG_eq p hpF, mem_relStructVertexSet_iff] at hv_in
          exact hv_in
        have hw_mem' : s'.dagState.dag q w.round w.creator = some w := by
          have hw_in : w ∈ s'.ordState.nodeDAG q := by
            rw [hord]; exact hw
          rw [hinv'.nodeDAG_eq q hqF, mem_relStructVertexSet_iff] at hw_in
          exact hw_in
        have ha_ref : a_r ∈ v.references := List.mem_toFinset.1 ha
        have he_ref : e_r ∈ w.references := List.mem_toFinset.1 he
        have ha_dag : s'.dagState.dag p a_r.round a_r.creator = some a_r :=
          (hinv'.dag_inv.honest_dag_valid p hpF _ _ v hv_mem').2.2.2.2 a_r ha_ref
        have he_dag : s'.dagState.dag q e_r.round e_r.creator = some e_r :=
          (hinv'.dag_inv.honest_dag_valid q hqF _ _ w hw_mem').2.2.2.2 e_r he_ref
        have ha_pos : 1 ≤ a_r.round :=
          hinv'.dag_inv.history_round_pos a_r
            (hinv'.dag_inv.honest_dag_valid p hpF _ _ a_r ha_dag).1
        have he_pos : 1 ≤ e_r.round :=
          hinv'.dag_inv.history_round_pos e_r
            (hinv'.dag_inv.honest_dag_valid q hqF _ _ e_r he_dag).1
        simp only [alephView_frame, alephView_source] at hfeq hseq
        have hreq : a_r.round = e_r.round := by omega
        exact hRC'.eq_of_refs hqF hpF hv_mem' hw_mem' ha_ref he_ref hreq hseq

/-- **Aleph Variant End-to-End Safety Theorem**:
every reachable state of `alephLTS` under `3 * f < n` satisfies `ReferenceConsistency`,
`FameConsistency`, `AnchorAgreement` (Property 2), and Byzantine Atomic Broadcast Safety
(`BABIntegrity`, `BABTotalOrder`, `BABCausalOrder`) for any prefix `k : P → ℕ` of decided frames. -/
theorem aleph_bab_safety
    {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B] [LinearOrder (Vertex P B)]
    {F : Finset P} {f : ℕ} {isCoinRound coin : ℕ → Bool}
    (hthresh : 3 * f < Fintype.card P)
    {s : AlephState P B}
    (hr : ReachableFrom (alephLTS (B := B) F f isCoinRound coin) (· = alephInit F) s)
    {k : P → ℕ} (hdec : ∀ p, p ∉ F → ∀ r < k p, s.ordState.decidedFrames p r = true) :
    ReferenceConsistency F s.dagState.dag ∧
      FameConsistency s.ordState ∧
      AnchorAgreement F (vvAnchor s.ordState) ∧
      BABIntegrity F (fun _ ↦ Vertex.causalHistory) (vvAnchor s.ordState)
        (fun p ↦ deliverUpTo Vertex.causalHistory (fun u v ↦ u ∈ v.references)
          (vvAnchor s.ordState p) (k p)) ∧
      BABTotalOrder F
        (fun p ↦ deliverUpTo Vertex.causalHistory (fun u v ↦ u ∈ v.references)
          (vvAnchor s.ordState p) (k p)) ∧
      BABCausalOrder F (fun _ u v ↦ u ∈ v.references)
        (fun p ↦ deliverUpTo Vertex.causalHistory (fun u v ↦ u ∈ v.references)
          (vvAnchor s.ordState p) (k p)) := by
  have hr_dag := (aleph_refines_relStruct (B := B) F f isCoinRound coin).maps_reachable hr
  have hr_vv := (aleph_refines_vv (B := B) F f isCoinRound coin).maps_reachable hr
  have hRC := relStruct_referenceConsistency F f hr_dag
  have hFC := vv_fameConsistency hthresh F hr_vv
  have hinv := hr.invariant (fun _ h ↦ h ▸ alephInv_init F f)
    (alephInv_trInv F f isCoinRound coin)
  have hvv_inv := vv_reachable_inv hthresh F hr_vv
  have hAA : AnchorAgreement F (vvAnchor s.ordState) := by
    have hAA' := anchorAgreement_of_fameConsistency hFC
    rwa [hinv.faulty_eq] at hAA'
  have hclosed : ∀ p, p ∉ F → Vertex.DownwardClosed (relStructVertexSet s.dagState.dag p) :=
    fun p hp ↦ Vertex.DownwardClosed.mk fun v hv u hu ↦
      mem_relStructVertexSet_iff.2
        ((hinv.dag_inv.honest_dag_valid p hp v.round v.creator v
          (mem_relStructVertexSet_iff.1 hv)).2.2.2.2 u hu)
  have hanchor_in : ∀ p, p ∉ F → ∀ r T,
      vvAnchor s.ordState p r = some T → ∀ v ∈ T, v ∈ relStructVertexSet s.dagState.dag p := by
    intro p hp r T hT v hv
    obtain ⟨hdec_r, rfl⟩ := vvAnchor_eq_some_iff.1 hT
    have hp' : p ∉ s.ordState.faulty := hinv.faulty_eq.symm ▸ hp
    obtain ⟨u, hu, _, hvu, _, _, _, _⟩ := ((hvv_inv.decided_spec p hp' r hdec_r).2 v).1 hv
    rw [hinv.nodeDAG_eq p hp] at hu
    exact (hclosed p hp).mem_of_mem_references hu (List.mem_toFinset.1 hvu)
  have hready : ∀ p, p ∉ F → ∀ r < k p, (vvAnchor s.ordState p r).isSome := by
    intro p hp r hrk
    exact isSome_vvAnchor_iff.2 (hdec p hp r hrk)
  obtain ⟨hInt, hTO, hCO⟩ :=
    bab_safety_vertex_of_anchorAgreement hclosed hAA hanchor_in hready
  exact ⟨hRC, hFC, hAA, hInt, hTO, hCO⟩

/-! ### Protocol 5: Hashgraph (Unreliable Unstructured DAG + VV Ordering) -/

/-- Uniform Virtual Voting node view for Hashgraph (`main.tex:417-428`, Listing 5):
witnesses have structural `frame`, `source`, and strongly-seen witness set `stronglysees f`. -/
def hashgraphView (P B : Type*) [Fintype P] [DecidableEq P] [DecidableEq B] (f : ℕ) :
    VVNodeView P (Witness P B) where
  frame w := w.frame
  source w := w.source
  refs w := w.stronglysees f

@[simp] theorem hashgraphView_frame {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    (f : ℕ) (w : Witness P B) : (hashgraphView P B f).frame w = w.frame := by rfl

@[simp] theorem hashgraphView_source {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    (f : ℕ) (w : Witness P B) : (hashgraphView P B f).source w = w.source := by rfl

@[simp] theorem hashgraphView_refs {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    (f : ℕ) (w : Witness P B) : (hashgraphView P B f).refs w = w.stronglysees f := by rfl

/-- Update a VV ordering state over `Witness P B` upon inserting vertex `v` into `dag p`:
adds `Witness.ofVertex f v` to `nodeDAG p` when `IsWitness f v`, otherwise stutters. -/
def vvUpdateForVertex {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    (f : ℕ) (p : P) (v : Vertex P B) (s : VVState P (Witness P B)) : VVState P (Witness P B) :=
  if IsWitness f v then
    { nodeDAG := fun q ↦ if q = p then insert (Witness.ofVertex f v) (s.nodeDAG q) else s.nodeDAG q
      decidedFrames := s.decidedFrames
      famousWitnesses := s.famousWitnesses
      faulty := s.faulty }
  else s

/-- `vvUpdateForVertex` preserves `decidedFrames`, `famousWitnesses`, and `faulty`. -/
theorem vvUpdateForVertex_preserves {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    (f : ℕ) (p : P) (v : Vertex P B) (s : VVState P (Witness P B)) :
    (vvUpdateForVertex f p v s).decidedFrames = s.decidedFrames ∧
    (vvUpdateForVertex f p v s).famousWitnesses = s.famousWitnesses ∧
    (vvUpdateForVertex f p v s).faulty = s.faulty := by
  unfold vvUpdateForVertex
  split_ifs <;> exact ⟨rfl, rfl, rfl⟩

/-- Coupled state of Hashgraph: Unreliable Unstructured DAG state paired with Virtual Voting
ordering state over derived `Witness P B` nodes. -/
@[ext]
structure HashgraphState (P B : Type*) where
  /-- Underlying unreliable unstructured DAG construction state. -/
  dagState : UnrelUnstructState P B
  /-- Coupled Virtual Voting ordering state over witnesses. -/
  ordState : VVState P (Witness P B)

/-- Initial state of Hashgraph with faulty process set `F`. -/
def hashgraphInit {P B : Type*} (F : Finset P) : HashgraphState P B where
  dagState := unrelUnstructInit
  ordState := vvInit F

/-- Field characterization of `hashgraphInit`. -/
theorem hashgraphInit_eq {P B : Type*} (F : Finset P) :
    hashgraphInit (P := P) (B := B) F = ⟨unrelUnstructInit, vvInit F⟩ := by rfl

/-- Actions of Hashgraph (`UnrelUnstructAction` synchronized with witness-DAG `VVAction`). -/
inductive HashgraphAction (P B : Type*) : Type _
  /-- Honest process `p` creates its genesis event vertex (and corresponding frame-0 witness). -/
  | honestCreateGenesis (p : P) (b : B)
  /-- Honest process `p` creates a new event vertex (updating the witness DAG if witness). -/
  | honestCreateEvent (p : P) (b : B) (other : Vertex P B)
  /-- Process `p` receives vertex `v` from `q` (updating the witness DAG if witness). -/
  | receive (p : P) (v : Vertex P B) (q : P)
  /-- Faulty process `p ∈ F` adds a faulty-signed vertex `v` (updating witness DAG if witness). -/
  | faultyAdd (p : P) (v : Vertex P B)
  /-- Process `p` decides fame for frame `r` via Virtual Voting (stutters DAG state). -/
  | decideFrame (p : P) (r : ℕ) (famous : Finset (Witness P B))

/-- Single-step transition relation of Hashgraph. -/
def hashgraphStep {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    (F : Finset P) (f : ℕ) (isCoinRound : ℕ → Bool) (coin : ℕ → Bool)
    (s : HashgraphState P B) (a : HashgraphAction P B) (s' : HashgraphState P B) : Prop :=
  match a with
  | .honestCreateGenesis p b =>
      unrelUnstructStep F s.dagState (.honestCreateGenesis p b) s'.dagState ∧
      s'.ordState = vvUpdateForVertex f p (Vertex.mk 0 p b []) s.ordState
  | .honestCreateEvent p b other =>
      p ∉ F ∧ other ∈ s.dagState.dag p ∧
      ∃ selfParent, s.dagState.lastCreated p = some selfParent ∧
        selfParent ∈ s.dagState.dag p ∧
        let v : Vertex P B := Vertex.mk 0 p b [selfParent, other]
        s'.dagState = {
          dag := fun q ↦ if q = p then insert v (s.dagState.dag q) else s.dagState.dag q
          lastCreated := fun q ↦ if q = p then some v else s.dagState.lastCreated q
        } ∧
        s'.ordState = vvUpdateForVertex f p v s.ordState
  | .receive p v q =>
      unrelUnstructStep F s.dagState (.receive p v q) s'.dagState ∧
      s'.ordState = vvUpdateForVertex f p v s.ordState
  | .faultyAdd p v =>
      unrelUnstructStep F s.dagState (.faultyAdd p v) s'.dagState ∧
      s'.ordState = vvUpdateForVertex f p v s.ordState
  | .decideFrame p r famous =>
      s'.dagState = s.dagState ∧
      (vvLTS (hashgraphView P B f) f isCoinRound coin).Tr
        s.ordState (.decideFrame p r famous) s'.ordState

/-- **Protocol 5: Hashgraph LTS** (`main.tex:116`, `main.tex:216`, `main.tex:417-428`):
Unreliable Unstructured DAG + derived Witness DAG coupled with Uniform Virtual Voting Ordering. -/
def hashgraphLTS {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    (F : Finset P) (f : ℕ) (isCoinRound : ℕ → Bool) (coin : ℕ → Bool) :
    LTS (HashgraphState P B) (HashgraphAction P B) where
  Tr := hashgraphStep F f isCoinRound coin

/-- Transition introduction for `HashgraphAction.honestCreateGenesis`. -/
theorem hashgraphLTS_tr_honestCreateGenesis
    {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    {F : Finset P} {f : ℕ} {isCoinRound coin : ℕ → Bool}
    {s s' : HashgraphState P B} {p : P} {b : B}
    (hdag : (unrelUnstructLTS F).Tr s.dagState (.honestCreateGenesis p b) s'.dagState)
    (hord : s'.ordState = vvUpdateForVertex f p (Vertex.mk 0 p b []) s.ordState) :
    (hashgraphLTS F f isCoinRound coin).Tr s (.honestCreateGenesis p b) s' :=
  ⟨unrelUnstructLTS_tr_iff.1 hdag, hord⟩

/-- Transition introduction for `HashgraphAction.honestCreateEvent`. -/
theorem hashgraphLTS_tr_honestCreateEvent
    {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    {F : Finset P} {f : ℕ} {isCoinRound coin : ℕ → Bool}
    {s s' : HashgraphState P B} {p : P} {b : B} {other selfParent : Vertex P B}
    (hpF : p ∉ F) (hoth : other ∈ s.dagState.dag p)
    (hlast : s.dagState.lastCreated p = some selfParent) (hsp : selfParent ∈ s.dagState.dag p)
    (hdag : s'.dagState = {
      dag := fun q ↦
        if q = p then insert (Vertex.mk 0 p b [selfParent, other]) (s.dagState.dag q)
        else s.dagState.dag q
      lastCreated := fun q ↦
        if q = p then some (Vertex.mk 0 p b [selfParent, other]) else s.dagState.lastCreated q
    })
    (hord : s'.ordState = vvUpdateForVertex f p (Vertex.mk 0 p b [selfParent, other]) s.ordState) :
    (hashgraphLTS F f isCoinRound coin).Tr s (.honestCreateEvent p b other) s' :=
  ⟨hpF, hoth, selfParent, hlast, hsp, hdag, hord⟩

/-- Transition introduction for `HashgraphAction.receive`. -/
theorem hashgraphLTS_tr_receive
    {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    {F : Finset P} {f : ℕ} {isCoinRound coin : ℕ → Bool}
    {s s' : HashgraphState P B} {p : P} {v : Vertex P B} {q : P}
    (hdag : (unrelUnstructLTS F).Tr s.dagState (.receive p v q) s'.dagState)
    (hord : s'.ordState = vvUpdateForVertex f p v s.ordState) :
    (hashgraphLTS F f isCoinRound coin).Tr s (.receive p v q) s' :=
  ⟨unrelUnstructLTS_tr_iff.1 hdag, hord⟩

/-- Transition introduction for `HashgraphAction.faultyAdd`. -/
theorem hashgraphLTS_tr_faultyAdd
    {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    {F : Finset P} {f : ℕ} {isCoinRound coin : ℕ → Bool}
    {s s' : HashgraphState P B} {p : P} {v : Vertex P B}
    (hdag : (unrelUnstructLTS F).Tr s.dagState (.faultyAdd p v) s'.dagState)
    (hord : s'.ordState = vvUpdateForVertex f p v s.ordState) :
    (hashgraphLTS F f isCoinRound coin).Tr s (.faultyAdd p v) s' :=
  ⟨unrelUnstructLTS_tr_iff.1 hdag, hord⟩

/-- Transition introduction for `HashgraphAction.decideFrame`. -/
theorem hashgraphLTS_tr_decideFrame
    {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    {F : Finset P} {f : ℕ} {isCoinRound coin : ℕ → Bool}
    {s s' : HashgraphState P B} {p : P} {r : ℕ} {famous : Finset (Witness P B)}
    (hdag : s'.dagState = s.dagState)
    (hord : (vvLTS (hashgraphView P B f) f isCoinRound coin).Tr
      s.ordState (.decideFrame p r famous) s'.ordState) :
    (hashgraphLTS F f isCoinRound coin).Tr s (.decideFrame p r famous) s' :=
  ⟨hdag, hord⟩

/-- Coupling invariant for Hashgraph relating `dagState` and the witness-DAG `ordState`. -/
structure HashgraphInv {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    (F : Finset P) (f : ℕ) (s : HashgraphState P B) : Prop where
  /-- The underlying unreliable unstructured DAG invariant holds. -/
  dag_inv : UnrelUnstructInv F s.dagState
  /-- The faulty set matches `F`. -/
  faulty_eq : s.ordState.faulty = F
  /-- Every process's VV `nodeDAG` equals the derived witnesses from `dagState.dag`. -/
  nodeDAG_iff : ∀ p w, w ∈ s.ordState.nodeDAG p ↔
    w.vertex ∈ s.dagState.dag p ∧ IsWitness f w.vertex ∧ w = Witness.ofVertex f w.vertex

/-- The initial Hashgraph state satisfies `HashgraphInv`. -/
theorem hashgraphInv_init {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    (F : Finset P) (f : ℕ) : HashgraphInv F f (hashgraphInit (P := P) (B := B) F) where
  dag_inv := unrelUnstructInv_init F
  faulty_eq := vvInit_faulty F
  nodeDAG_iff p w := by
    simp [hashgraphInit]

private theorem hashgraph_dag_insert_preserves_inv
    {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    {F : Finset P} {f : ℕ} {s s' : HashgraphState P B} {p : P} {v : Vertex P B}
    (hinv : HashgraphInv F f s)
    (hdag_inv' : UnrelUnstructInv F s'.dagState)
    (hdag_eq : s'.dagState.dag =
      fun q ↦ if q = p then insert v (s.dagState.dag q) else s.dagState.dag q)
    (hord_eq : s'.ordState = vvUpdateForVertex f p v s.ordState) :
    HashgraphInv F f s' := by
  have hfaulty' : s'.ordState.faulty = F := by
    rw [hord_eq]
    unfold vvUpdateForVertex
    split_ifs <;> exact hinv.faulty_eq
  refine ⟨hdag_inv', hfaulty', fun q w ↦ ?_⟩
  rw [hord_eq, hdag_eq]
  unfold vvUpdateForVertex
  by_cases hwit : IsWitness f v
  · simp only [hwit, ↓reduceIte]
    by_cases hqp : q = p
    · subst hqp
      simp only [↓reduceIte, Set.mem_insert_iff]
      rw [hinv.nodeDAG_iff q w]
      constructor
      · rintro (rfl | ⟨hmem, hw, hof⟩)
        · simp only [Witness.ofVertex_vertex, true_or, true_and, and_true]
          exact hwit
        · exact ⟨Or.inr hmem, hw, hof⟩
      · rintro ⟨rfl | hmem, hw, hof⟩
        · exact Or.inl hof
        · exact Or.inr ⟨hmem, hw, hof⟩
    · simp only [hqp, ↓reduceIte]
      exact hinv.nodeDAG_iff q w
  · simp only [hwit, ↓reduceIte]
    rw [hinv.nodeDAG_iff q w]
    by_cases hqp : q = p
    · subst hqp
      simp only [↓reduceIte, Set.mem_insert_iff]
      constructor
      · rintro ⟨hmem, hw, hof⟩; exact ⟨Or.inr hmem, hw, hof⟩
      · rintro ⟨rfl | hmem, hw, hof⟩
        · exact absurd hw hwit
        · exact ⟨hmem, hw, hof⟩
    · simp only [hqp, ↓reduceIte]

/-- `HashgraphInv` is a single-step transition invariant of `hashgraphLTS`. -/
theorem hashgraphInv_trInv {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    (F : Finset P) (f : ℕ) (isCoinRound : ℕ → Bool) (coin : ℕ → Bool) :
    (hashgraphLTS (B := B) F f isCoinRound coin).TrInv (HashgraphInv F f) := by
  intro s a s' htr hinv
  cases a with
  | honestCreateGenesis p b =>
    rcases htr with ⟨hdag, hord⟩
    have hdag_inv' :=
      unrelUnstructInv_trInv F s.dagState _ s'.dagState
        (unrelUnstructLTS_tr_iff.2 hdag) hinv.dag_inv
    rcases (unrelUnstructStep_honestCreateGenesis_iff.1 hdag) with ⟨_, _, hdag_eq⟩
    exact hashgraph_dag_insert_preserves_inv hinv hdag_inv' (by rw [hdag_eq]) hord
  | honestCreateEvent p b other =>
    rcases htr with ⟨hpF, hother, sp, hlast, hsp_mem, hdag_eq, hord⟩
    have hdag_step : unrelUnstructStep F s.dagState (.honestCreateEvent p b other) s'.dagState :=
      unrelUnstructStep_honestCreateEvent_iff.2 ⟨hpF, hother, sp, hlast, hsp_mem, hdag_eq⟩
    have hdag_inv' :=
      unrelUnstructInv_trInv F s.dagState _ s'.dagState
        (unrelUnstructLTS_tr_iff.2 hdag_step) hinv.dag_inv
    exact hashgraph_dag_insert_preserves_inv hinv hdag_inv' (by rw [hdag_eq]) hord
  | receive p v q =>
    rcases htr with ⟨hdag, hord⟩
    have hdag_inv' :=
      unrelUnstructInv_trInv F s.dagState _ s'.dagState
        (unrelUnstructLTS_tr_iff.2 hdag) hinv.dag_inv
    rcases (unrelUnstructStep_receive_iff.1 hdag) with ⟨_, _, _, hdag_eq⟩
    exact hashgraph_dag_insert_preserves_inv hinv hdag_inv' (by rw [hdag_eq]) hord
  | faultyAdd p v =>
    rcases htr with ⟨hdag, hord⟩
    have hdag_inv' :=
      unrelUnstructInv_trInv F s.dagState _ s'.dagState
        (unrelUnstructLTS_tr_iff.2 hdag) hinv.dag_inv
    rcases (unrelUnstructStep_faultyAdd_iff.1 hdag) with ⟨_, _, _, hdag_eq⟩
    exact hashgraph_dag_insert_preserves_inv hinv hdag_inv' (by rw [hdag_eq]) hord
  | decideFrame p r famous =>
    rcases htr with ⟨hdag, hord_tr⟩
    rcases (vvLTS_tr_decideFrame_iff.1 hord_tr) with ⟨_, _, hord⟩
    refine ⟨hdag ▸ hinv.dag_inv, by rw [hord]; exact hinv.faulty_eq, fun q w ↦ ?_⟩
    rw [hord, hdag]
    exact hinv.nodeDAG_iff q w

/-- **Hashgraph Refinement 1**: `hashgraphLTS` refines `unrelUnstructLTS` via `dagState`. -/
theorem hashgraph_refines_unrelUnstruct {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    (F : Finset P) (f : ℕ) (isCoinRound : ℕ → Bool) (coin : ℕ → Bool) :
    StutteringRefinementOn
      (hashgraphLTS (B := B) F f isCoinRound coin) (unrelUnstructLTS F)
      (· = hashgraphInit F) (· = unrelUnstructInit) (fun _ ↦ True) HashgraphState.dagState where
  inv_init _ _ := trivial
  inv_step _ _ _ _ _ := trivial
  init_ref _ h := by subst h; rfl
  step_ref _ a _ _ htr := by
    cases a with
    | honestCreateGenesis p b =>
      exact Or.inr ⟨.honestCreateGenesis p b, unrelUnstructLTS_tr_iff.2 htr.1⟩
    | honestCreateEvent p b other =>
      rcases htr with ⟨hpF, hother, sp, hlast, hsp_mem, hdag_eq, _⟩
      exact Or.inr ⟨.honestCreateEvent p b other,
        unrelUnstructLTS_tr_iff.2
          (unrelUnstructStep_honestCreateEvent_iff.2 ⟨hpF, hother, sp, hlast, hsp_mem, hdag_eq⟩)⟩
    | receive p v q =>
      exact Or.inr ⟨.receive p v q, unrelUnstructLTS_tr_iff.2 htr.1⟩
    | faultyAdd p v =>
      exact Or.inr ⟨.faultyAdd p v, unrelUnstructLTS_tr_iff.2 htr.1⟩
    | decideFrame _ _ _ => exact Or.inl htr.1

private theorem hashgraph_dag_insert_refines_vv
    {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    {F : Finset P} {f : ℕ} {isCoinRound coin : ℕ → Bool}
    (hthresh : 3 * f < Fintype.card P) (hF : F.card ≤ f)
    {s s' : HashgraphState P B} {p : P} {v : Vertex P B}
    (hinv : HashgraphInv F f s) (hinv' : HashgraphInv F f s')
    (hrefs : ∀ u ∈ v.references, u ∈ s.dagState.dag p)
    (hord_eq : s'.ordState = vvUpdateForVertex f p v s.ordState) :
    s'.ordState = s.ordState ∨
      ∃ b, (vvLTS (hashgraphView P B f) f isCoinRound coin).Tr s.ordState b s'.ordState := by
  by_cases hwit : IsWitness f v
  · right
    have hord_wit : s'.ordState = {
        nodeDAG := fun q ↦
          if q = p then insert (Witness.ofVertex f v) (s.ordState.nodeDAG q)
          else s.ordState.nodeDAG q
        decidedFrames := s.ordState.decidedFrames
        famousWitnesses := s.ordState.famousWitnesses
        faulty := s.ordState.faulty } := by
      rw [hord_eq]; unfold vvUpdateForVertex; simp [hwit]
    refine ⟨VVAction.addNode p (Witness.ofVertex f v),
      vvLTS_tr_addNode (fun hpF ↦ ?_) hord_wit⟩
    rw [hinv.faulty_eq] at hpF
    refine ⟨?_, ?_, ?_⟩
    · intro u hu huf
      simp only [hashgraphView_refs, hashgraphView_frame, Witness.ofVertex_frame] at hu huf
      obtain ⟨hu_ch, hu_wit, _, hu_of⟩ := Witness.mem_stronglysees_iff.1 hu
      simp only [Witness.ofVertex_vertex] at hu_ch
      have huf' : witnessFrame f u.vertex = u.frame := by
        rw [hu_of, Witness.ofVertex_vertex, Witness.ofVertex_frame]
      have hne : u.vertex ≠ v := by intro heq; rw [heq] at huf'; omega
      rcases Vertex.mem_causalHistory_cases hu_ch with h | ⟨u₀, hu₀_ref, hu_in_u₀⟩
      · exact absurd h hne
      · have hu_dag : u.vertex ∈ s.dagState.dag p :=
          (hinv.dag_inv.closed p).mem_of_reaches (hrefs u₀ hu₀_ref)
            (Vertex.mem_causalHistory_iff_reaches.1 hu_in_u₀)
        exact (hinv.nodeDAG_iff p u).2 ⟨hu_dag, hu_wit, hu_of⟩
    · intro k hkf
      simp only [hashgraphView_frame, Witness.ofVertex_frame] at hkf
      have hq := stronglySees_prev_frame_quorum_of_witnessFrame_pos f v k hkf
      refine le_trans hq (Finset.card_le_card fun src hsrc ↦ ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hsrc ⊢
      rcases hsrc with ⟨u, hu_ch, huc, huf, hu_wit, hu_ss⟩
      refine ⟨Witness.ofVertex f u, ?_, ?_, ?_⟩
      · simp only [hashgraphView_refs]
        exact Witness.mem_stronglysees_iff.2
          ⟨by simpa only [Witness.ofVertex_vertex] using hu_ch,
           by simpa only [Witness.ofVertex_vertex] using hu_wit,
           by simpa only [Witness.ofVertex_vertex] using hu_ss,
           by simp only [Witness.ofVertex_vertex]⟩
      · simp only [hashgraphView_frame, Witness.ofVertex_frame]; exact huf
      · simp only [hashgraphView_source, Witness.ofVertex_source]; exact huc
    · intro q hqF w hw a_r ha e_r he hfeq hseq
      rw [hinv.faulty_eq] at hqF
      have hSC' := hinv'.dag_inv.stronglyseenConsistency hthresh hF
      have hv_in : Witness.ofVertex f v ∈ s'.ordState.nodeDAG p := by
        rw [hord_wit]; simp
      have hw_in : w ∈ s'.ordState.nodeDAG q := by
        rw [hord_wit]; exact hw
      obtain ⟨hv_dag, hv_w, hv_of⟩ := (hinv'.nodeDAG_iff p _).1 hv_in
      obtain ⟨hw_dag, hw_w, hw_of⟩ := (hinv'.nodeDAG_iff q w).1 hw_in
      have hws : Witness.ofVertex f v ∈ witnessDAG s'.dagState.dag f p
          (Witness.ofVertex f v).frame (Witness.ofVertex f v).source :=
        mem_witnessDAG_iff.2 ⟨hv_dag, hv_w, hv_of, rfl, rfl⟩
      have hwl : w ∈ witnessDAG s'.dagState.dag f q w.frame w.source :=
        mem_witnessDAG_iff.2 ⟨hw_dag, hw_w, hw_of, rfl, rfl⟩
      exact hSC'.eq_of_mem hqF hpF hws hwl ha he hfeq hseq
  · left
    rw [hord_eq]
    unfold vvUpdateForVertex
    simp [hwit]

/-- **Hashgraph Refinement 2**: `hashgraphLTS` refines `vvLTS (hashgraphView P B f)` via projection
`ordState` under `3 * f < n` and `F.card ≤ f`. -/
theorem hashgraph_refines_vv {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    {F : Finset P} {f : ℕ} (isCoinRound : ℕ → Bool) (coin : ℕ → Bool)
    (hthresh : 3 * f < Fintype.card P) (hF : F.card ≤ f) :
    StutteringRefinementOn
      (hashgraphLTS (B := B) F f isCoinRound coin)
      (vvLTS (hashgraphView P B f) f isCoinRound coin)
      (· = hashgraphInit F) (· = vvInit F) (HashgraphInv F f) HashgraphState.ordState where
  inv_init _ h := h ▸ hashgraphInv_init F f
  inv_step := hashgraphInv_trInv F f isCoinRound coin
  init_ref _ h := by subst h; rfl
  step_ref s a s' hinv htr := by
    have hinv' := hashgraphInv_trInv F f isCoinRound coin s a s' htr hinv
    cases a with
    | honestCreateGenesis p b =>
      exact hashgraph_dag_insert_refines_vv hthresh hF hinv hinv'
        (fun _ hu ↦ by cases hu) htr.2
    | honestCreateEvent p b other =>
      rcases htr with ⟨_, hother, sp, _, hsp_mem, _, hord⟩
      refine hashgraph_dag_insert_refines_vv hthresh hF hinv hinv' ?_ hord
      intro u hu
      simp only [Vertex.references_mk, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact hsp_mem
      · exact hother
    | receive p v q =>
      rcases (unrelUnstructStep_receive_iff.1 htr.1) with ⟨_, _, hrefs, _⟩
      exact hashgraph_dag_insert_refines_vv hthresh hF hinv hinv' hrefs htr.2
    | faultyAdd p v =>
      rcases (unrelUnstructStep_faultyAdd_iff.1 htr.1) with ⟨_, _, hrefs, _⟩
      exact hashgraph_dag_insert_refines_vv hthresh hF hinv hinv' hrefs htr.2
    | decideFrame p r famous =>
      exact Or.inr ⟨.decideFrame p r famous, htr.2⟩

/-- Vertex-level anchor map of Hashgraph obtained by projecting the VV famous-witness set for
frame `r` to its underlying vertices in the unstructured DAG. -/
def hashgraphAnchor {P B : Type*} [DecidableEq P] [DecidableEq B]
    (s : HashgraphState P B) (p : P) (r : ℕ) : Option (Finset (Vertex P B)) :=
  (vvAnchor s.ordState p r).map (fun W ↦ W.image Witness.vertex)

/-- Evaluation of `hashgraphAnchor` when `vvAnchor s.ordState p r = some W`. -/
theorem hashgraphAnchor_eq_some_of_vvAnchor {P B : Type*} [DecidableEq P] [DecidableEq B]
    {s : HashgraphState P B} {p : P} {r : ℕ} {W : Finset (Witness P B)}
    (h : vvAnchor s.ordState p r = some W) :
    hashgraphAnchor s p r = some (W.image Witness.vertex) := by
  unfold hashgraphAnchor
  rw [h]
  rfl

/-- **Hashgraph End-to-End Safety Theorem**:
every reachable state of `hashgraphLTS` under `3 * f < n` and `F.card ≤ f` satisfies
`StronglyseenConsistency`, `FameConsistency`, `AnchorAgreement` (Property 2) at both the witness
and vertex levels, and Byzantine Atomic Broadcast Safety (`BABIntegrity`, `BABTotalOrder`,
`BABCausalOrder`) for any prefix `k : P → ℕ` of decided frames. -/
theorem hashgraph_bab_safety
    {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B] [LinearOrder (Vertex P B)]
    {F : Finset P} {f : ℕ} {isCoinRound coin : ℕ → Bool}
    (hthresh : 3 * f < Fintype.card P) (hF : F.card ≤ f)
    {s : HashgraphState P B}
    (hr : ReachableFrom (hashgraphLTS (B := B) F f isCoinRound coin) (· = hashgraphInit F) s)
    {k : P → ℕ} (hdec : ∀ p, p ∉ F → ∀ r < k p, s.ordState.decidedFrames p r = true) :
    StronglyseenConsistency F f s.dagState.dag ∧
      FameConsistency s.ordState ∧
      AnchorAgreement F (vvAnchor s.ordState) ∧
      AnchorAgreement F (hashgraphAnchor s) ∧
      BABIntegrity F (fun _ ↦ Vertex.causalHistory) (hashgraphAnchor s)
        (fun p ↦ deliverUpTo Vertex.causalHistory (fun u v ↦ u ∈ v.references)
          (hashgraphAnchor s p) (k p)) ∧
      BABTotalOrder F
        (fun p ↦ deliverUpTo Vertex.causalHistory (fun u v ↦ u ∈ v.references)
          (hashgraphAnchor s p) (k p)) ∧
      BABCausalOrder F (fun _ u v ↦ u ∈ v.references)
        (fun p ↦ deliverUpTo Vertex.causalHistory (fun u v ↦ u ∈ v.references)
          (hashgraphAnchor s p) (k p)) := by
  have hr_dag := (hashgraph_refines_unrelUnstruct (B := B) F f isCoinRound coin).maps_reachable hr
  have hr_vv := (hashgraph_refines_vv (B := B) isCoinRound coin hthresh hF).maps_reachable hr
  have hSC := unrelUnstruct_stronglyseenConsistency hthresh hF hr_dag
  have hFC := vv_fameConsistency hthresh F hr_vv
  have hinv := hr.invariant (fun _ h ↦ h ▸ hashgraphInv_init F f)
    (hashgraphInv_trInv F f isCoinRound coin)
  have hvv_inv := vv_reachable_inv hthresh F hr_vv
  have hAA_wit : AnchorAgreement F (vvAnchor s.ordState) := by
    have hAA' := anchorAgreement_of_fameConsistency hFC
    rwa [hinv.faulty_eq] at hAA'
  have hAA_vtx : AnchorAgreement F (hashgraphAnchor s) := by
    refine AnchorAgreement.mk fun p q hp hq r T₁ T₂ hT₁ hT₂ ↦ ?_
    unfold hashgraphAnchor at hT₁ hT₂
    rw [Option.map_eq_some_iff] at hT₁ hT₂
    rcases hT₁ with ⟨W₁, hW₁, rfl⟩
    rcases hT₂ with ⟨W₂, hW₂, rfl⟩
    rw [anchorAgreement_iff.1 hAA_wit p q hp hq r W₁ W₂ hW₁ hW₂]
  have hclosed : ∀ p, p ∉ F → Vertex.DownwardClosed (s.dagState.dag p) :=
    fun p _ ↦ hinv.dag_inv.closed p
  have hanchor_in : ∀ p, p ∉ F → ∀ r T,
      hashgraphAnchor s p r = some T → ∀ v ∈ T, v ∈ s.dagState.dag p := by
    intro p hp r T hT v hv
    unfold hashgraphAnchor at hT
    rw [Option.map_eq_some_iff] at hT
    rcases hT with ⟨W, hW, rfl⟩
    obtain ⟨hdec_r, rfl⟩ := vvAnchor_eq_some_iff.1 hW
    rcases Finset.mem_image.1 hv with ⟨w, hw_fam, rfl⟩
    have hp' : p ∉ s.ordState.faulty := hinv.faulty_eq.symm ▸ hp
    obtain ⟨u, hu, _, hwu, _, _, _, _⟩ := ((hvv_inv.decided_spec p hp' r hdec_r).2 w).1 hw_fam
    have hu_dag : u.vertex ∈ s.dagState.dag p := ((hinv.nodeDAG_iff p u).1 hu).1
    have hw_ch : w.vertex ∈ u.vertex.causalHistory := (Witness.mem_stronglysees_iff.1 hwu).1
    exact (hclosed p hp).mem_of_reaches hu_dag (Vertex.mem_causalHistory_iff_reaches.1 hw_ch)
  have hready : ∀ p, p ∉ F → ∀ r < k p, (hashgraphAnchor s p r).isSome := by
    intro p hp r hrk
    unfold hashgraphAnchor
    rw [Option.isSome_map]
    exact isSome_vvAnchor_iff.2 (hdec p hp r hrk)
  obtain ⟨hInt, hTO, hCO⟩ :=
    bab_safety_vertex_of_anchorAgreement hclosed hAA_vtx hanchor_in hready
  exact ⟨hSC, hFC, hAA_wit, hAA_vtx, hInt, hTO, hCO⟩

end Papers.arxiv_2407_02167

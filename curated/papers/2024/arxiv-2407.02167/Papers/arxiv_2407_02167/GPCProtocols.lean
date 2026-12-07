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
public import Papers.arxiv_2407_02167.GPCOrdering
public import Mathlib.Order.Interval.Finset.Nat

/-!
# GPC-Based Protocol Refinements: DAG-Rider, ES BullShark, and Cordial Miners

Complete protocol specifications and safety proofs by TLA+ interface refinement (`Section 3.3`,
`Figure 3`, `Listing 7`) for the three Global Perfect Coin (GPC) protocols in Bertrand, Ghorpade,
Rubin, Scholz, and Subotić, *Reusable Formal Verification of DAG-based Consensus Protocols*
(`arXiv:2407.02167`):

1. **DAG-Rider**: Reliable Structured DAG + GPC Ordering (`waveSize = 4`,
   `commitThreshold = 2f + 1`, arbitrary shared `chooseLeader : ℕ → P`).
2. **Eventually Synchronous BullShark (`ESBullShark`)**: Reliable Structured DAG + GPC Ordering
   (`waveSize = 2`, `commitThreshold = f + 1`, deterministic round-robin leader).
3. **Cordial Miners**: Unreliable Structured DAG + GPC Ordering (`waveSize = 5`, ratification-path
   edges via `RatifiesIn`, `commitThreshold = n - f`).

Each protocol proves `StutteringRefinementOn` into both its DAG construction block and `gpcLTS`,
inheriting `DagConsistency` / `RatificationConsistency` and `LeaderConsistency` with zero
duplicated ordering proofs, then combining Vertex Agreement + Position Agreement into Property 2
(`AnchorAgreement`) and Byzantine Atomic Broadcast Safety (`BABIntegrity`, `BABTotalOrder`,
`BABCausalOrder`).

## Main definitions

* `Papers.arxiv_2407_02167.RelStructGPCState`, `Papers.arxiv_2407_02167.relStructGPCLTS`:
  unified refinement of Reliable Structured DAG + GPC Ordering parameterized by `waveSize`,
  `commitThreshold`, and `chooseLeader`.
* `Papers.arxiv_2407_02167.dagRiderLTS`, `Papers.arxiv_2407_02167.esBullSharkLTS`:
  concrete protocol LTS instantiations for DAG-Rider and ES BullShark.
* `Papers.arxiv_2407_02167.CordialMinersState`, `Papers.arxiv_2407_02167.cordialMinersLTS`:
  refinement of Unreliable Structured DAG + GPC Ordering for Cordial Miners (`waveSize = 5`).

## Main results

* `Papers.arxiv_2407_02167.relStructGPC_refines_relStruct`,
  `Papers.arxiv_2407_02167.relStructGPC_refines_gpc`: dual interface refinements.
* `Papers.arxiv_2407_02167.dagRider_bab_safety`,
  `Papers.arxiv_2407_02167.esBullShark_bab_safety`: end-to-end BAB safety for DAG-Rider and
  ES BullShark.
* `Papers.arxiv_2407_02167.cordialMiners_refines_unrelStruct`,
  `Papers.arxiv_2407_02167.cordialMiners_refines_gpc`,
  `Papers.arxiv_2407_02167.cordialMiners_bab_safety`: dual interface refinements and end-to-end
  BAB safety for Cordial Miners.
-/

public section

namespace Papers.arxiv_2407_02167

open Cslib

/-! ### Unified Reliable-Structured + GPC Protocol Family (DAG-Rider & ES BullShark) -/

/-- Leader creation round for wave `w ≥ 1` in a wave-based protocol of size `waveSize`:
`waveSize * (w - 1) + 1`. -/
@[expose] def waveLeaderRound (waveSize w : ℕ) : ℕ :=
  waveSize * (w - 1) + 1

/-- Commit (final) round of wave `w ≥ 1` in a wave-based protocol of size `waveSize`:
`waveSize * w`. -/
@[expose] def waveCommitRound (waveSize w : ℕ) : ℕ :=
  waveSize * w

/-- The wave leader round is always at least `1`. -/
theorem one_le_waveLeaderRound (waveSize w : ℕ) : 1 ≤ waveLeaderRound waveSize w :=
  Nat.le_add_left 1 _

/-- For wave `1`, the wave leader round is `1`. -/
@[simp] theorem waveLeaderRound_one (waveSize : ℕ) : waveLeaderRound waveSize 1 = 1 := by
  simp [waveLeaderRound]

/-- For `waveSize ≥ 2` and `w ≥ 1`, the wave leader round strictly precedes the commit round. -/
theorem waveLeaderRound_lt_waveCommitRound {waveSize w : ℕ} (hs : 2 ≤ waveSize) (hw : 1 ≤ w) :
    waveLeaderRound waveSize w < waveCommitRound waveSize w := by
  simp only [waveLeaderRound, waveCommitRound]
  have hmul : waveSize * (w - 1) + waveSize = waveSize * w := by
    rw [← Nat.mul_succ]; congr 1; omega
  omega

/-- For `waveSize ≥ 1` and `w ≥ 1`, the wave commit round is at least `1`. -/
theorem one_le_waveCommitRound {waveSize w : ℕ} (hs : 1 ≤ waveSize) (hw : 1 ≤ w) :
    1 ≤ waveCommitRound waveSize w := by
  simpa only [waveCommitRound] using Nat.succ_le_of_lt (Nat.mul_pos hs hw)

/-- For `waveSize ≥ 2` and `w ≥ 1`, the wave leader round is at most `waveSize * w`. -/
theorem waveLeaderRound_le_mul {waveSize w : ℕ} (hs : 2 ≤ waveSize) (hw : 1 ≤ w) :
    waveLeaderRound waveSize w ≤ waveSize * w :=
  le_of_lt (waveLeaderRound_lt_waveCommitRound hs hw)

/-- The commit round of wave `w` is at most `waveSize * w`. -/
theorem waveCommitRound_le_mul (waveSize w : ℕ) :
    waveCommitRound waveSize w ≤ waveSize * w :=
  le_rfl

/-- Set of earlier wave IDs `u ∈ [1, w)` whose leader vertex (at `(waveLeaderRound waveSize u,
chooseLeader u)`) lies in `v.causalHistory`. -/
def relWaveEdges {P B : Type*} [DecidableEq P] [DecidableEq B]
    (waveSize : ℕ) (chooseLeader : ℕ → P) (w : ℕ) (v : Vertex P B) : Finset ℕ :=
  (Finset.Ico 1 w).filter fun u ↦
    ∃ x ∈ v.causalHistory, x.round = waveLeaderRound waveSize u ∧ x.creator = chooseLeader u

/-- Membership characterization for `relWaveEdges`. -/
theorem mem_relWaveEdges_iff {P B : Type*} [DecidableEq P] [DecidableEq B]
    {waveSize : ℕ} {chooseLeader : ℕ → P} {w u : ℕ} {v : Vertex P B} :
    u ∈ relWaveEdges waveSize chooseLeader w v ↔
      1 ≤ u ∧ u < w ∧
      ∃ x ∈ v.causalHistory, x.round = waveLeaderRound waveSize u ∧ x.creator = chooseLeader u := by
  unfold relWaveEdges
  simp only [Finset.mem_filter, Finset.mem_Ico, and_assoc]

/-- Direct-commit predicate in a reliable structured DAG: process `p` holds wave `w`'s leader
vertex `v_w` and at least `commitThreshold` distinct creators have round-`(waveSize * w)` vertices
in `dag p` whose causal histories contain `v_w`. -/
def RelDirectCommit {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    (dag : P → ℕ → P → Option (Vertex P B))
    (waveSize commitThreshold : ℕ) (chooseLeader : ℕ → P) (p : P) (w : ℕ) : Prop :=
  1 ≤ w ∧
    ∃ v_w, dag p (waveLeaderRound waveSize w) (chooseLeader w) = some v_w ∧
      commitThreshold ≤
        (Finset.univ.filter fun c : P ↦
          ∃ x, dag p (waveCommitRound waveSize w) c = some x ∧ v_w ∈ x.causalHistory).card

/-- Introduction lemma for `RelDirectCommit`. -/
theorem RelDirectCommit.mk {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    {dag : P → ℕ → P → Option (Vertex P B)}
    {waveSize commitThreshold : ℕ} {chooseLeader : ℕ → P} {p : P} {w : ℕ}
    (hw : 1 ≤ w) {v_w : Vertex P B}
    (hv : dag p (waveLeaderRound waveSize w) (chooseLeader w) = some v_w)
    (hcard : commitThreshold ≤
      (Finset.univ.filter fun c : P ↦
        ∃ x, dag p (waveCommitRound waveSize w) c = some x ∧ v_w ∈ x.causalHistory).card) :
    RelDirectCommit dag waveSize commitThreshold chooseLeader p w :=
  ⟨hw, v_w, hv, hcard⟩

/-- Core Quorum Commit Lemma for Reliable Structured DAGs (unifying DAG-Rider and ES BullShark):
whenever `commitThreshold ≥ f + 1`, `3 * f < n`, and `RelStructInv F f s` holds, if a correct
process `p` directly commits wave `w` (with leader `v_w`), then EVERY vertex `u` in ANY correct
process `q`'s DAG at any round `r' ≥ waveSize * w + 1` has `v_w ∈ u.causalHistory`. -/
theorem relStruct_commit_implies_future_path
    {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    {F : Finset P} {f waveSize commitThreshold : ℕ}
    (hthresh : 3 * f < Fintype.card P)
    (hwsize : 2 ≤ waveSize)
    (hcth : f + 1 ≤ commitThreshold)
    {s : RelStructState P B} (hinv : RelStructInv F f s)
    {p q : P} (hp : p ∉ F) (hq : q ∉ F) {w : ℕ} {v_w : Vertex P B}
    (hw : 1 ≤ w)
    (hcom : commitThreshold ≤
      (Finset.univ.filter fun c : P ↦
        ∃ x, s.dag p (waveCommitRound waveSize w) c = some x ∧ v_w ∈ x.causalHistory).card) :
    ∀ d o u, s.dag q (waveCommitRound waveSize w + 1 + d) o = some u →
      v_w ∈ u.causalHistory := by
  have hDC : DagConsistency F s.dag := hinv.dagConsistency
  intro d
  induction d with
  | zero =>
    intro o u hu
    obtain ⟨_, _, _, hvalid, hclosed⟩ := hinv.honest_dag_valid q hq _ o u hu
    set Ru := (u.references.map Vertex.creator).toFinset
    have hge2 : 2 ≤ waveCommitRound waveSize w + 1 + 0 := by
      have : waveSize ≤ waveSize * w := Nat.le_mul_of_pos_right waveSize (by omega)
      simp only [waveCommitRound]; omega
    have hRu_card : Fintype.card P - f ≤ Ru.card := hvalid.card_creators hge2
    set Qc := Finset.univ.filter fun c : P ↦
      ∃ x, s.dag p (waveCommitRound waveSize w) c = some x ∧ v_w ∈ x.causalHistory
    have hQc_card : f + 1 ≤ Qc.card := le_trans hcth hcom
    obtain ⟨c, hc_inter⟩ := quorum_inter_nonempty hRu_card hQc_card
    rw [Finset.mem_inter] at hc_inter
    have hc_Ru : c ∈ u.references.map Vertex.creator := List.mem_toFinset.1 hc_inter.1
    rcases List.mem_map.1 hc_Ru with ⟨x₁, hx₁_ref, hx₁_c⟩
    have hx₁_r : x₁.round = waveCommitRound waveSize w := by
      have := hvalid.round_of_mem hx₁_ref; omega
    have hx₁_dag : s.dag q (waveCommitRound waveSize w) c = some x₁ := by
      rw [← hx₁_r, ← hx₁_c]; exact hclosed x₁ hx₁_ref
    obtain ⟨x₂, hx₂_dag, hv_in_x₂⟩ := (Finset.mem_filter.1 hc_inter.2).2
    have hrc_ne : waveCommitRound waveSize w ≠ 0 := by
      have : waveSize ≤ waveSize * w := Nat.le_mul_of_pos_right waveSize (by omega)
      simp only [waveCommitRound]; omega
    have hx_eq : x₁ = x₂ := hDC.eq_of_some hq hp hrc_ne hx₁_dag hx₂_dag
    subst hx_eq
    exact Vertex.mem_causalHistory_trans
      (Vertex.mem_causalHistory_of_mem_references hx₁_ref) hv_in_x₂
  | succ d ih =>
    intro o u hu
    obtain ⟨_, _, _, hvalid, hclosed⟩ := hinv.honest_dag_valid q hq _ o u hu
    have hge2 : 2 ≤ waveCommitRound waveSize w + 1 + (d + 1) := by
      have : waveSize ≤ waveSize * w := Nat.le_mul_of_pos_right waveSize (by omega)
      simp only [waveCommitRound]; omega
    have hRu_card : Fintype.card P - f ≤ (u.references.map Vertex.creator).toFinset.card :=
      hvalid.card_creators hge2
    have hne : (u.references.map Vertex.creator).toFinset.Nonempty :=
      Finset.card_pos.1 (by omega)
    obtain ⟨c, hc⟩ := hne
    rcases List.mem_map.1 (List.mem_toFinset.1 hc) with ⟨x, hx_ref, hx_c⟩
    have hx_r : x.round = waveCommitRound waveSize w + 1 + d := by
      have := hvalid.round_of_mem hx_ref; omega
    have hx_dag : s.dag q (waveCommitRound waveSize w + 1 + d) c = some x := by
      rw [← hx_r, ← hx_c]; exact hclosed x hx_ref
    exact Vertex.mem_causalHistory_trans (Vertex.mem_causalHistory_of_mem_references hx_ref)
      (ih c x hx_dag)

/-- Coupled state of a Reliable-Structured + GPC protocol (Listing 7: `dagState` paired with
GPC ordering variables `ordState`). -/
@[ext]
structure RelStructGPCState (P B : Type*) where
  /-- Reliable structured DAG construction state. -/
  dagState : RelStructState P B
  /-- GPC ordering specification state (`commitWithRef`, `decidedWave`, `leaderRelation`,
  `leaderSeq`, `faulty`). -/
  ordState : GPCState P

/-- Initial state of a Reliable-Structured + GPC protocol with faulty set `F`. -/
def relStructGPCInit {P B : Type*} (F : Finset P) : RelStructGPCState P B where
  dagState := relStructInit
  ordState := gpcInit F

/-- Field characterization of `relStructGPCInit`. -/
theorem relStructGPCInit_eq {P B : Type*} (F : Finset P) :
    relStructGPCInit (P := P) (B := B) F = ⟨relStructInit, gpcInit F⟩ := by rfl

/-- Actions of a Reliable-Structured + GPC protocol (`main.tex:476`: DAG actions stutter ordering
variables; `recordWaveLeader` refines `CreateNewWave`; `commitWave` refines `DecideWave`). -/
inductive RelStructGPCAction (P B : Type*) : Type _
  /-- A DAG construction transition (`ordState` stutters). -/
  | dagAction (a : RelStructAction P B)
  /-- Process `p` records wave `w`'s leader vertex in `leaderRelation` (`CreateNewWave`). -/
  | recordWaveLeader (p : P) (w : ℕ)
  /-- Process `p` directly commits wave `w` upon reaching `commitThreshold` (`DecideWave`). -/
  | commitWave (p : P) (w : ℕ)

/-- Single-step transition relation of a Reliable-Structured + GPC protocol. -/
def relStructGPCStep {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    (F : Finset P) (f waveSize commitThreshold : ℕ) (chooseLeader : ℕ → P)
    (s : RelStructGPCState P B) (a : RelStructGPCAction P B)
    (s' : RelStructGPCState P B) : Prop :=
  match a with
  | .dagAction da =>
      relStructStep F f s.dagState da s'.dagState ∧ s'.ordState = s.ordState
  | .recordWaveLeader p w =>
      1 ≤ w ∧ (s.ordState.leaderRelation p w).present = false ∧
      ∃ v_w, s.dagState.dag p (waveLeaderRound waveSize w) (chooseLeader w) = some v_w ∧
      let edges := relWaveEdges waveSize chooseLeader w v_w
      (∀ u ∈ edges, (s.ordState.leaderRelation p u).present = true) ∧
      s'.dagState = s.dagState ∧
      s'.ordState = {
        commitWithRef := s.ordState.commitWithRef
        decidedWave := s.ordState.decidedWave
        leaderRelation := fun q w' ↦
          if q = p ∧ w' = w then ⟨true, edges⟩ else s.ordState.leaderRelation q w'
        leaderSeq := s.ordState.leaderSeq
        faulty := s.ordState.faulty
      }
  | .commitWave p w =>
      s.ordState.decidedWave p < w ∧ (s.ordState.leaderRelation p w).present = true ∧
      RelDirectCommit s.dagState.dag waveSize commitThreshold chooseLeader p w ∧
      s'.dagState = s.dagState ∧
      s'.ordState = {
        commitWithRef := fun q w' ↦
          if q = p ∧ w' = w then true else s.ordState.commitWithRef q w'
        decidedWave := fun q ↦ if q = p then w else s.ordState.decidedWave q
        leaderRelation := s.ordState.leaderRelation
        leaderSeq := fun q ↦
          if q = p then
            s.ordState.leaderSeq p ++
              leaderChain (s.ordState.leaderRelation p) (s.ordState.decidedWave p) w
          else s.ordState.leaderSeq q
        faulty := s.ordState.faulty
      }

/-- Labeled transition system (`Cslib.LTS`) for a Reliable-Structured + GPC protocol. -/
def relStructGPCLTS {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    (F : Finset P) (f waveSize commitThreshold : ℕ) (chooseLeader : ℕ → P) :
    LTS (RelStructGPCState P B) (RelStructGPCAction P B) where
  Tr := relStructGPCStep F f waveSize commitThreshold chooseLeader

/-- Transition introduction for `RelStructGPCAction.dagAction`. -/
theorem relStructGPCLTS_tr_dagAction {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    {F : Finset P} {f waveSize commitThreshold : ℕ} {chooseLeader : ℕ → P}
    {s s' : RelStructGPCState P B} {da : RelStructAction P B}
    (hdag : (relStructLTS F f).Tr s.dagState da s'.dagState) (hord : s'.ordState = s.ordState) :
    (relStructGPCLTS F f waveSize commitThreshold chooseLeader).Tr s (.dagAction da) s' :=
  ⟨relStructLTS_tr_iff.1 hdag, hord⟩

/-- Transition introduction for `RelStructGPCAction.recordWaveLeader`. -/
theorem relStructGPCLTS_tr_recordWaveLeader
    {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    {F : Finset P} {f waveSize commitThreshold : ℕ} {chooseLeader : ℕ → P}
    {s s' : RelStructGPCState P B} {p : P} {w : ℕ} {v_w : Vertex P B}
    (hw : 1 ≤ w) (habs : (s.ordState.leaderRelation p w).present = false)
    (hv : s.dagState.dag p (waveLeaderRound waveSize w) (chooseLeader w) = some v_w)
    (hdown : ∀ u ∈ relWaveEdges waveSize chooseLeader w v_w,
      (s.ordState.leaderRelation p u).present = true)
    (hdag : s'.dagState = s.dagState)
    (hord : s'.ordState = {
      commitWithRef := s.ordState.commitWithRef
      decidedWave := s.ordState.decidedWave
      leaderRelation := fun q w' ↦
        if q = p ∧ w' = w then ⟨true, relWaveEdges waveSize chooseLeader w v_w⟩
        else s.ordState.leaderRelation q w'
      leaderSeq := s.ordState.leaderSeq
      faulty := s.ordState.faulty
    }) :
    (relStructGPCLTS F f waveSize commitThreshold chooseLeader).Tr s (.recordWaveLeader p w) s' :=
  ⟨hw, habs, v_w, hv, hdown, hdag, hord⟩

/-- Transition introduction for `RelStructGPCAction.commitWave`. -/
theorem relStructGPCLTS_tr_commitWave
    {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    {F : Finset P} {f waveSize commitThreshold : ℕ} {chooseLeader : ℕ → P}
    {s s' : RelStructGPCState P B} {p : P} {w : ℕ}
    (hlt : s.ordState.decidedWave p < w)
    (hpres : (s.ordState.leaderRelation p w).present = true)
    (hcom : RelDirectCommit s.dagState.dag waveSize commitThreshold chooseLeader p w)
    (hdag : s'.dagState = s.dagState)
    (hord : s'.ordState = {
      commitWithRef := fun q w' ↦
        if q = p ∧ w' = w then true else s.ordState.commitWithRef q w'
      decidedWave := fun q ↦ if q = p then w else s.ordState.decidedWave q
      leaderRelation := s.ordState.leaderRelation
      leaderSeq := fun q ↦
        if q = p then
          s.ordState.leaderSeq p ++
            leaderChain (s.ordState.leaderRelation p) (s.ordState.decidedWave p) w
        else s.ordState.leaderSeq q
      faulty := s.ordState.faulty
    }) :
    (relStructGPCLTS F f waveSize commitThreshold chooseLeader).Tr s (.commitWave p w) s' :=
  ⟨hlt, hpres, hcom, hdag, hord⟩

/-- Coupling invariant tying `RelStructState` and `GPCState` together for interface refinement. -/
structure RelStructGPCInv {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    (F : Finset P) (f waveSize commitThreshold : ℕ) (chooseLeader : ℕ → P)
    (s : RelStructGPCState P B) : Prop where
  /-- The underlying reliable structured DAG invariant holds. -/
  dag_inv : RelStructInv F f s.dagState
  /-- `ordState.faulty` matches `F`. -/
  faulty_eq : s.ordState.faulty = F
  /-- Every recorded wave in a correct process's `leaderRelation` has its leader vertex in `dag p`,
  and its `edges` equal `relWaveEdges waveSize chooseLeader w v_w`. -/
  wave_coupled : ∀ p, p ∉ F → ∀ w, (s.ordState.leaderRelation p w).present = true →
    1 ≤ w ∧ ∃ v_w, s.dagState.dag p (waveLeaderRound waveSize w) (chooseLeader w) = some v_w ∧
      (s.ordState.leaderRelation p w).edges = relWaveEdges waveSize chooseLeader w v_w
  /-- Every directly committed wave in `ordState.commitWithRef` satisfies `RelDirectCommit` in
  `dagState.dag`. -/
  commit_coupled : ∀ p, p ∉ F → ∀ w, s.ordState.commitWithRef p w = true →
    RelDirectCommit s.dagState.dag waveSize commitThreshold chooseLeader p w

/-- The initial state satisfies `RelStructGPCInv`. -/
theorem relStructGPCInv_init {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    (F : Finset P) (f waveSize commitThreshold : ℕ) (chooseLeader : ℕ → P) :
    RelStructGPCInv F f waveSize commitThreshold chooseLeader
      (relStructGPCInit (P := P) (B := B) F) where
  dag_inv := relStructInv_init F f
  faulty_eq := gpcInit_faulty F
  wave_coupled _ _ _ h := by simp [relStructGPCInit] at h
  commit_coupled _ _ _ h := by simp [relStructGPCInit] at h

/-- `RelStructGPCInv` is a single-step transition invariant of `relStructGPCLTS`. -/
theorem relStructGPCInv_trInv {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    (F : Finset P) (f waveSize commitThreshold : ℕ) (chooseLeader : ℕ → P) :
    (relStructGPCLTS (B := B) F f waveSize commitThreshold chooseLeader).TrInv
      (RelStructGPCInv F f waveSize commitThreshold chooseLeader) := by
  intro s a s' htr hinv
  cases a with
  | dagAction da =>
    rcases htr with ⟨hdag, hord⟩
    have htr_dag : (relStructLTS F f).Tr s.dagState da s'.dagState :=
      relStructLTS_tr_iff.2 hdag
    refine ⟨relStructInv_trInv F f s.dagState da s'.dagState htr_dag hinv.dag_inv,
      hord.symm ▸ hinv.faulty_eq, ?_, ?_⟩
    · intro p hp w hw
      rw [hord] at hw ⊢
      obtain ⟨hw1, v_w, hv_w, hedges⟩ := hinv.wave_coupled p hp w hw
      exact ⟨hw1, v_w, relStructStep_dag_mono hdag hp hv_w, hedges⟩
    · intro p hp w hcom
      rw [hord] at hcom
      obtain ⟨hw1, v_w, hv_w, hcard⟩ := hinv.commit_coupled p hp w hcom
      refine ⟨hw1, v_w, relStructStep_dag_mono hdag hp hv_w,
        le_trans hcard (Finset.card_le_card ?_)⟩
      intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      rcases hc with ⟨x, hx, hch⟩
      exact ⟨x, relStructStep_dag_mono hdag hp hx, hch⟩
  | recordWaveLeader p w =>
    rcases htr with ⟨hw1, _, v_w, hv_w, _, hdag_eq, hord_eq⟩
    refine ⟨hdag_eq.symm ▸ hinv.dag_inv, by rw [hord_eq]; exact hinv.faulty_eq, ?_, ?_⟩
    · intro q hq w' hw'
      rw [hord_eq] at hw' ⊢
      rw [hdag_eq]
      by_cases heq : q = p ∧ w' = w
      · rcases heq with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte]
        exact ⟨hw1, v_w, hv_w, rfl⟩
      · simp only [heq, ↓reduceIte] at hw' ⊢
        exact hinv.wave_coupled q hq w' hw'
    · intro q hq w' hcom
      rw [hord_eq] at hcom
      rw [hdag_eq]
      exact hinv.commit_coupled q hq w' hcom
  | commitWave p w =>
    rcases htr with ⟨_, _, hcom_w, hdag_eq, hord_eq⟩
    refine ⟨hdag_eq.symm ▸ hinv.dag_inv, by rw [hord_eq]; exact hinv.faulty_eq, ?_, ?_⟩
    · intro q hq w' hw'
      rw [hord_eq] at hw' ⊢
      rw [hdag_eq]
      exact hinv.wave_coupled q hq w' hw'
    · intro q hq w' hcom'
      rw [hord_eq] at hcom'
      rw [hdag_eq]
      by_cases heq : q = p ∧ w' = w
      · rcases heq with ⟨rfl, rfl⟩
        exact hcom_w
      · simp only [heq, ↓reduceIte] at hcom'
        exact hinv.commit_coupled q hq w' hcom'

/-- **Interface Refinement 1**: `relStructGPCLTS` refines `relStructLTS` via `.dagState`. -/
theorem relStructGPC_refines_relStruct {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    (F : Finset P) (f waveSize commitThreshold : ℕ) (chooseLeader : ℕ → P) :
    StutteringRefinementOn
      (relStructGPCLTS (B := B) F f waveSize commitThreshold chooseLeader)
      (relStructLTS (B := B) F f)
      (· = relStructGPCInit F) (· = relStructInit)
      (fun _ ↦ True) RelStructGPCState.dagState where
  inv_init _ _ := trivial
  inv_step _ _ _ _ _ := trivial
  init_ref _ h := by subst h; rfl
  step_ref s a s' _ htr := by
    cases a with
    | dagAction da => exact Or.inr ⟨da, relStructLTS_tr_iff.2 htr.1⟩
    | recordWaveLeader _ _ =>
      rcases htr with ⟨_, _, _, _, _, hdag, _⟩; exact Or.inl hdag
    | commitWave _ _ =>
      rcases htr with ⟨_, _, _, hdag, _⟩; exact Or.inl hdag

/-- **Interface Refinement 2**: `relStructGPCLTS` refines `gpcLTS` via `.ordState` whenever
`3 * f < n`, `2 ≤ waveSize`, and `f + 1 ≤ commitThreshold` (`main.tex:465-493`, Listing 7). -/
theorem relStructGPC_refines_gpc {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    {F : Finset P} {f waveSize commitThreshold : ℕ} {chooseLeader : ℕ → P}
    (hthresh : 3 * f < Fintype.card P)
    (hwsize : 2 ≤ waveSize)
    (hcth : f + 1 ≤ commitThreshold) :
    StutteringRefinementOn
      (relStructGPCLTS (B := B) F f waveSize commitThreshold chooseLeader)
      (gpcLTS (P := P))
      (· = relStructGPCInit F) (· = gpcInit F)
      (RelStructGPCInv F f waveSize commitThreshold chooseLeader)
      RelStructGPCState.ordState where
  inv_init _ h := h ▸ relStructGPCInv_init F f waveSize commitThreshold chooseLeader
  inv_step := relStructGPCInv_trInv F f waveSize commitThreshold chooseLeader
  init_ref _ h := by subst h; rfl
  step_ref s a s' hinv htr := by
    have hDC : DagConsistency F s.dagState.dag := hinv.dag_inv.dagConsistency
    cases a with
    | dagAction _ => exact Or.inl htr.2
    | recordWaveLeader p w =>
      rcases htr with ⟨hw1, habs, v_w, hv_w, hdown, _, hord_eq⟩
      right
      refine ⟨GPCAction.createNewWave p w (relWaveEdges waveSize chooseLeader w v_w),
        gpcLTS_tr_createNewWave hw1 habs (fun hpF ↦ ?_) hord_eq⟩
      rw [hinv.faulty_eq] at hpF
      refine ⟨?_, ?_, ?_⟩
      · intro u hu
        have hu_mem : u ∈ Finset.Ico 1 w := by
          unfold relWaveEdges at hu
          exact (Finset.mem_filter.1 hu).1
        rw [Finset.mem_Ico] at hu_mem
        exact ⟨hu_mem.1, hu_mem.2, hdown u hu⟩
      · intro q hqF hpres_q
        rw [hinv.faulty_eq] at hqF
        obtain ⟨_, v_q, hv_q, hedges_q⟩ := hinv.wave_coupled q hqF w hpres_q
        have hr_ne : waveLeaderRound waveSize w ≠ 0 := by simp [waveLeaderRound]
        have hv_eq : v_w = v_q := hDC.eq_of_some hpF hqF hr_ne hv_w hv_q
        rw [hedges_q, hv_eq]
      · intro q hqF w₀ hcom₀ hlt
        rw [hinv.faulty_eq] at hqF
        obtain ⟨hw₀1, v₀, hv₀, hcard₀⟩ := hinv.commit_coupled q hqF w₀ hcom₀
        have hdiff : waveCommitRound waveSize w₀ + 1 ≤ waveLeaderRound waveSize w := by
          simp only [waveCommitRound, waveLeaderRound]
          have h1 : w₀ ≤ w - 1 := by omega
          have h2 : waveSize * w₀ ≤ waveSize * (w - 1) := Nat.mul_le_mul_left waveSize h1
          omega
        set d := waveLeaderRound waveSize w - (waveCommitRound waveSize w₀ + 1)
        have hround : waveLeaderRound waveSize w = waveCommitRound waveSize w₀ + 1 + d := by omega
        have hv_w' : s.dagState.dag p (waveCommitRound waveSize w₀ + 1 + d) (chooseLeader w) =
            some v_w := hround ▸ hv_w
        have hv₀_in := relStruct_commit_implies_future_path hthresh hwsize hcth hinv.dag_inv
          hqF hpF hw₀1 hcard₀ d (chooseLeader w) v_w hv_w'
        obtain ⟨_, hr₀, hc₀, _, _⟩ := hinv.dag_inv.honest_dag_valid q hqF _ _ v₀ hv₀
        exact Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨hw₀1, hlt⟩, v₀, hv₀_in, hr₀, hc₀⟩
    | commitWave p w =>
      rcases htr with ⟨hlt, hpres, hcom_w, _, hord_eq⟩
      right
      refine ⟨GPCAction.decideWave p w,
        gpcLTS_tr_decideWave hlt hpres (fun hpF ↦ ?_) hord_eq⟩
      rw [hinv.faulty_eq] at hpF
      intro q hqF w' hw_lt hpres_q
      rw [hinv.faulty_eq] at hqF
      obtain ⟨hw1, v_w, hv_w, hcard⟩ := hcom_w
      obtain ⟨_, v_q, hv_q, hedges_q⟩ := hinv.wave_coupled q hqF w' hpres_q
      have hdiff : waveCommitRound waveSize w + 1 ≤ waveLeaderRound waveSize w' := by
        simp only [waveCommitRound, waveLeaderRound]
        have h1 : w ≤ w' - 1 := by omega
        have h2 : waveSize * w ≤ waveSize * (w' - 1) := Nat.mul_le_mul_left waveSize h1
        omega
      set d := waveLeaderRound waveSize w' - (waveCommitRound waveSize w + 1)
      have hround : waveLeaderRound waveSize w' = waveCommitRound waveSize w + 1 + d := by omega
      have hv_q' : s.dagState.dag q (waveCommitRound waveSize w + 1 + d) (chooseLeader w') =
          some v_q := hround ▸ hv_q
      have hv_in := relStruct_commit_implies_future_path hthresh hwsize hcth hinv.dag_inv
        hpF hqF hw1 hcard d (chooseLeader w') v_q hv_q'
      obtain ⟨_, hr_w, hc_w, _, _⟩ := hinv.dag_inv.honest_dag_valid p hpF _ _ v_w hv_w
      rw [hedges_q]
      exact Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨hw1, hw_lt⟩, v_w, hv_in, hr_w, hc_w⟩

/-- Unified safety theorem for any Reliable-Structured + GPC protocol: inherits `DagConsistency`,
`LeaderConsistency`, Property 1 (`ConsistentCausalHistory`), Property 2 (`AnchorAgreement`), and
full BAB Safety (`BABIntegrity`, `BABTotalOrder`, `BABCausalOrder`). -/
theorem relStructGPC_bab_safety
    {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B] [LinearOrder (Vertex P B)]
    {F : Finset P} {f waveSize commitThreshold : ℕ} {chooseLeader : ℕ → P}
    (hthresh : 3 * f < Fintype.card P)
    (hwsize : 2 ≤ waveSize)
    (hcth : f + 1 ≤ commitThreshold)
    {s : RelStructGPCState P B}
    (hr : ReachableFrom
      (relStructGPCLTS (B := B) F f waveSize commitThreshold chooseLeader)
      (· = relStructGPCInit F) s) :
    DagConsistency F s.dagState.dag ∧
      LeaderConsistency s.ordState ∧
      AnchorAgreement F
        (gpcAnchor s.ordState.leaderSeq chooseLeader (waveLeaderRound waveSize) s.dagState.dag) ∧
      BABIntegrity F (fun _ ↦ Vertex.causalHistory)
        (gpcAnchor s.ordState.leaderSeq chooseLeader (waveLeaderRound waveSize) s.dagState.dag)
        (fun p ↦ deliverUpTo Vertex.causalHistory (fun u v ↦ u ∈ v.references)
          (gpcAnchor s.ordState.leaderSeq chooseLeader (waveLeaderRound waveSize) s.dagState.dag p)
          (s.ordState.leaderSeq p).length) ∧
      BABTotalOrder F
        (fun p ↦ deliverUpTo Vertex.causalHistory (fun u v ↦ u ∈ v.references)
          (gpcAnchor s.ordState.leaderSeq chooseLeader (waveLeaderRound waveSize) s.dagState.dag p)
          (s.ordState.leaderSeq p).length) ∧
      BABCausalOrder F (fun _ u v ↦ u ∈ v.references)
        (fun p ↦ deliverUpTo Vertex.causalHistory (fun u v ↦ u ∈ v.references)
          (gpcAnchor s.ordState.leaderSeq chooseLeader (waveLeaderRound waveSize) s.dagState.dag p)
          (s.ordState.leaderSeq p).length) := by
  have href_dag := relStructGPC_refines_relStruct (B := B) F f waveSize commitThreshold chooseLeader
  have href_gpc := relStructGPC_refines_gpc (B := B) (F := F) (chooseLeader := chooseLeader)
    hthresh hwsize hcth
  have hr_dag := href_dag.maps_reachable hr
  have hr_gpc := href_gpc.maps_reachable hr
  have hDC : DagConsistency F s.dagState.dag := relStruct_dagConsistency F f hr_dag
  have hLC : LeaderConsistency s.ordState := gpc_leaderConsistency F hr_gpc
  have hinv := hr.invariant
    (fun _ h ↦ h ▸ relStructGPCInv_init F f waveSize commitThreshold chooseLeader)
    (relStructGPCInv_trInv F f waveSize commitThreshold chooseLeader)
  have hgpc_inv := gpc_reachable_inv F hr_gpc
  have hAA : AnchorAgreement F
      (gpcAnchor s.ordState.leaderSeq chooseLeader (waveLeaderRound waveSize) s.dagState.dag) := by
    have hAA' := anchorAgreement_of_vertexAgreement_and_leaderConsistency
      chooseLeader (waveLeaderRound waveSize) s.dagState.dag hLC
      (fun p q hp hq w v₁ v₂ h1 h2 ↦
        hDC.eq_of_some (hinv.faulty_eq ▸ hp) (hinv.faulty_eq ▸ hq)
          (by simp [waveLeaderRound]) h1 h2)
    rwa [hinv.faulty_eq] at hAA'
  have hclosed : ∀ p, p ∉ F → Vertex.DownwardClosed (relStructVertexSet s.dagState.dag p) :=
    fun p hp ↦ Vertex.DownwardClosed.mk fun v hv u hu ↦
      mem_relStructVertexSet_iff.2
        ((hinv.dag_inv.honest_dag_valid p hp v.round v.creator v
          (mem_relStructVertexSet_iff.1 hv)).2.2.2.2 u hu)
  have hanchor_in : ∀ p, p ∉ F → ∀ x T,
      gpcAnchor s.ordState.leaderSeq chooseLeader (waveLeaderRound waveSize) s.dagState.dag p x =
        some T → ∀ v ∈ T, v ∈ relStructVertexSet s.dagState.dag p := by
    intro p hp x T hT v hv
    obtain ⟨w, vw, _, hdag, rfl⟩ := gpcAnchor_eq_some_iff.1 hT
    rw [Finset.mem_singleton] at hv
    subst hv
    obtain ⟨_, hvr, hvc, _, _⟩ := hinv.dag_inv.honest_dag_valid p hp _ _ v hdag
    rw [mem_relStructVertexSet_iff, hvr, hvc]
    exact hdag
  have hready : ∀ p, p ∉ F → ∀ x < (s.ordState.leaderSeq p).length,
      (gpcAnchor s.ordState.leaderSeq chooseLeader (waveLeaderRound waveSize)
        s.dagState.dag p x).isSome := by
    intro p hp x hx
    set w := (s.ordState.leaderSeq p)[x]
    have hw_mem : w ∈ s.ordState.leaderSeq p := List.getElem_mem hx
    have hp' : p ∉ s.ordState.faulty := hinv.faulty_eq.symm ▸ hp
    rw [hgpc_inv.seq_eq_chain p hp'] at hw_mem
    have hpres := (mem_leaderChain_spec
      (fun w hw u hu ↦ ⟨(hgpc_inv.downward_closed p hp' w hw u hu).2.1,
        (hgpc_inv.downward_closed p hp' w hw u hu).2.2⟩)
      (fun hpos ↦ (hgpc_inv.decided_committed p hp' hpos).2) hw_mem).2.2
    obtain ⟨_, vw, hvw, _⟩ := hinv.wave_coupled p hp w hpres
    exact isSome_gpcAnchor_of_getVertex hx hvw
  obtain ⟨hInt, hTO, hCO⟩ :=
    bab_safety_vertex_of_anchorAgreement hclosed hAA hanchor_in hready
  exact ⟨hDC, hLC, hAA, hInt, hTO, hCO⟩

/-! ### Protocol 1: DAG-Rider (`waveSize = 4`, `commitThreshold = 2f + 1`) -/

/-- **Protocol 1: DAG-Rider** (`main.tex:111`, `main.tex:216`, `main.tex:271`, `main.tex:474-493`):
Reliable Structured DAG + GPC Ordering with wave size `4` and direct-commit threshold `2f + 1`. -/
def dagRiderLTS {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    (F : Finset P) (f : ℕ) (chooseLeader : ℕ → P) :
    LTS (RelStructGPCState P B) (RelStructGPCAction P B) :=
  relStructGPCLTS F f 4 (2 * f + 1) chooseLeader

/-- Unfolding equality for `dagRiderLTS`. -/
theorem dagRiderLTS_eq {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    (F : Finset P) (f : ℕ) (chooseLeader : ℕ → P) :
    dagRiderLTS (B := B) F f chooseLeader =
      relStructGPCLTS F f 4 (2 * f + 1) chooseLeader := by rfl

/-- **DAG-Rider End-to-End Safety Theorem**:
every reachable state of `dagRiderLTS` under `3 * f < n` satisfies `DagConsistency`,
`LeaderConsistency`, `AnchorAgreement` (Property 2), and Byzantine Atomic Broadcast Safety
(`BABIntegrity`, `BABTotalOrder`, `BABCausalOrder`). -/
theorem dagRider_bab_safety
    {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B] [LinearOrder (Vertex P B)]
    {F : Finset P} {f : ℕ} {chooseLeader : ℕ → P}
    (hthresh : 3 * f < Fintype.card P)
    {s : RelStructGPCState P B}
    (hr : ReachableFrom (dagRiderLTS (B := B) F f chooseLeader) (· = relStructGPCInit F) s) :
    DagConsistency F s.dagState.dag ∧
      LeaderConsistency s.ordState ∧
      AnchorAgreement F
        (gpcAnchor s.ordState.leaderSeq chooseLeader (waveLeaderRound 4) s.dagState.dag) ∧
      BABIntegrity F (fun _ ↦ Vertex.causalHistory)
        (gpcAnchor s.ordState.leaderSeq chooseLeader (waveLeaderRound 4) s.dagState.dag)
        (fun p ↦ deliverUpTo Vertex.causalHistory (fun u v ↦ u ∈ v.references)
          (gpcAnchor s.ordState.leaderSeq chooseLeader (waveLeaderRound 4) s.dagState.dag p)
          (s.ordState.leaderSeq p).length) ∧
      BABTotalOrder F
        (fun p ↦ deliverUpTo Vertex.causalHistory (fun u v ↦ u ∈ v.references)
          (gpcAnchor s.ordState.leaderSeq chooseLeader (waveLeaderRound 4) s.dagState.dag p)
          (s.ordState.leaderSeq p).length) ∧
      BABCausalOrder F (fun _ u v ↦ u ∈ v.references)
        (fun p ↦ deliverUpTo Vertex.causalHistory (fun u v ↦ u ∈ v.references)
          (gpcAnchor s.ordState.leaderSeq chooseLeader (waveLeaderRound 4) s.dagState.dag p)
          (s.ordState.leaderSeq p).length) :=
  relStructGPC_bab_safety hthresh (by omega) (by omega) hr

/-! ### Protocol 2: Eventually Synchronous BullShark (`waveSize = 2`, `commitThreshold = f + 1`) -/

/-- Deterministic round-robin wave leader selection for Eventually Synchronous BullShark
(`main.tex:217` footnote). -/
noncomputable def roundRobinLeader {P : Type*} [Fintype P] [Nonempty P] (w : ℕ) : P :=
  (Fintype.equivFin P).symm ⟨w % Fintype.card P, Nat.mod_lt w Fintype.card_pos⟩

/-- Distinct wave indices modulo `Fintype.card P` yield distinct `roundRobinLeader` processes. -/
theorem roundRobinLeader_ne_of_mod_ne {P : Type*} [Fintype P] [Nonempty P] {w₁ w₂ : ℕ}
    (hne : w₁ % Fintype.card P ≠ w₂ % Fintype.card P) :
    roundRobinLeader (P := P) w₁ ≠ roundRobinLeader (P := P) w₂ := by
  intro heq
  unfold roundRobinLeader at heq
  have hfin := (Fintype.equivFin P).symm.injective heq
  exact hne (congrArg Fin.val hfin)

/-- **Protocol 2: Eventually Synchronous BullShark** (`main.tex:111`, `main.tex:216-217`,
`main.tex:271`): Reliable Structured DAG + GPC Ordering with wave size `2`, direct-commit threshold
`f + 1`, and deterministic round-robin leader `roundRobinLeader`. -/
noncomputable def esBullSharkLTS {P B : Type*} [Fintype P] [Nonempty P]
    [DecidableEq P] [DecidableEq B] (F : Finset P) (f : ℕ) :
    LTS (RelStructGPCState P B) (RelStructGPCAction P B) :=
  relStructGPCLTS F f 2 (f + 1) roundRobinLeader

/-- Unfolding equality for `esBullSharkLTS`. -/
theorem esBullSharkLTS_eq {P B : Type*} [Fintype P] [Nonempty P]
    [DecidableEq P] [DecidableEq B] (F : Finset P) (f : ℕ) :
    esBullSharkLTS (B := B) F f = relStructGPCLTS F f 2 (f + 1) roundRobinLeader := by rfl

/-- **Eventually Synchronous BullShark End-to-End Safety Theorem**:
every reachable state of `esBullSharkLTS` under `3 * f < n` satisfies `DagConsistency`,
`LeaderConsistency`, `AnchorAgreement` (Property 2), and Byzantine Atomic Broadcast Safety
(`BABIntegrity`, `BABTotalOrder`, `BABCausalOrder`). -/
theorem esBullShark_bab_safety
    {P B : Type*} [Fintype P] [Nonempty P] [DecidableEq P] [DecidableEq B]
    [LinearOrder (Vertex P B)] {F : Finset P} {f : ℕ}
    (hthresh : 3 * f < Fintype.card P)
    {s : RelStructGPCState P B}
    (hr : ReachableFrom (esBullSharkLTS (B := B) F f) (· = relStructGPCInit F) s) :
    DagConsistency F s.dagState.dag ∧
      LeaderConsistency s.ordState ∧
      AnchorAgreement F
        (gpcAnchor s.ordState.leaderSeq roundRobinLeader (waveLeaderRound 2) s.dagState.dag) ∧
      BABIntegrity F (fun _ ↦ Vertex.causalHistory)
        (gpcAnchor s.ordState.leaderSeq roundRobinLeader (waveLeaderRound 2) s.dagState.dag)
        (fun p ↦ deliverUpTo Vertex.causalHistory (fun u v ↦ u ∈ v.references)
          (gpcAnchor s.ordState.leaderSeq roundRobinLeader (waveLeaderRound 2) s.dagState.dag p)
          (s.ordState.leaderSeq p).length) ∧
      BABTotalOrder F
        (fun p ↦ deliverUpTo Vertex.causalHistory (fun u v ↦ u ∈ v.references)
          (gpcAnchor s.ordState.leaderSeq roundRobinLeader (waveLeaderRound 2) s.dagState.dag p)
          (s.ordState.leaderSeq p).length) ∧
      BABCausalOrder F (fun _ u v ↦ u ∈ v.references)
        (fun p ↦ deliverUpTo Vertex.causalHistory (fun u v ↦ u ∈ v.references)
          (gpcAnchor s.ordState.leaderSeq roundRobinLeader (waveLeaderRound 2) s.dagState.dag p)
          (s.ordState.leaderSeq p).length) :=
  relStructGPC_bab_safety hthresh le_rfl le_rfl hr

/-! ### Protocol 3: Cordial Miners (Unreliable Structured DAG + GPC Ordering, `waveSize = 5`) -/

/-- Set of earlier wave IDs `u ∈ [1, w)` whose leader vertex is intrinsically ratified inside
`v.causalHistory` (`RatifiesIn`, Cordial Miners wave-DAG relation, `main.tex:384`). -/
noncomputable def cmWaveEdges {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    (f : ℕ) (chooseLeader : ℕ → P) (w : ℕ) (v : Vertex P B) : Finset ℕ := by
  classical
  exact (Finset.Ico 1 w).filter fun u ↦
    ∃ v_u ∈ v.causalHistory, v_u.round = waveLeaderRound 5 u ∧
      v_u.creator = chooseLeader u ∧ RatifiesIn f v v_u

/-- `cmWaveEdges` is empty at wave `1`. -/
theorem cmWaveEdges_one {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    (f : ℕ) (chooseLeader : ℕ → P) (v : Vertex P B) :
    cmWaveEdges f chooseLeader 1 v = ∅ := by
  classical
  unfold cmWaveEdges
  simp

/-- Cordial Miners direct-commit predicate: process `p` has ratified wave `w`'s leader `v_w` and
observes at least `n - f` distinct creators in commit round `5 * w` with vertices in `dag p`
intrinsically ratifying `v_w`. -/
def CMDirectCommit {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    (dag : P → ℕ → P → Set (Vertex P B)) (f : ℕ) (chooseLeader : ℕ → P) (p : P) (w : ℕ) : Prop :=
  1 ≤ w ∧
    ∃ v_w, ratifiedVertex dag f p (waveLeaderRound 5 w) (chooseLeader w) = some v_w ∧
      ∃ Q : Finset P, Fintype.card P - f ≤ Q.card ∧
        ∀ c ∈ Q, ∃ x ∈ dag p (waveCommitRound 5 w) c, RatifiesIn f x v_w

/-- Introduction lemma for `CMDirectCommit`. -/
theorem CMDirectCommit.mk {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    {dag : P → ℕ → P → Set (Vertex P B)} {f : ℕ} {chooseLeader : ℕ → P} {p : P} {w : ℕ}
    (hw : 1 ≤ w) {v_w : Vertex P B}
    (hv : ratifiedVertex dag f p (waveLeaderRound 5 w) (chooseLeader w) = some v_w)
    {Q : Finset P} (hQc : Fintype.card P - f ≤ Q.card)
    (hQ : ∀ c ∈ Q, ∃ x ∈ dag p (waveCommitRound 5 w) c, RatifiesIn f x v_w) :
    CMDirectCommit dag f chooseLeader p w :=
  ⟨hw, v_w, hv, Q, hQc, hQ⟩

/-- Core Quorum Commit Lemma for Cordial Miners (Unreliable Structured DAG):
under `3 * f < n` and `F.card ≤ f`, if correct process `p` directly commits wave `w` (with
ratified leader `v_w`), then EVERY vertex `u` in ANY correct process `q`'s DAG at any round
`r' ≥ 5 * w + 1` intrinsically ratifies `v_w` (`RatifiesIn f u v_w`) and contains `v_w` in its
causal history. -/
theorem cordialMiners_commit_implies_future_ratifies
    {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    {F : Finset P} {f : ℕ}
    (hthresh : 3 * f < Fintype.card P) (hF : F.card ≤ f)
    {s : UnrelStructState P B} (hinv : UnrelStructInv F f s)
    {p q : P} (hq : q ∉ F) {w : ℕ} {v_w : Vertex P B}
    (hw : 1 ≤ w)
    (hQ : ∃ Q : Finset P, Fintype.card P - f ≤ Q.card ∧
      ∀ c ∈ Q, ∃ x ∈ s.dag p (waveCommitRound 5 w) c, RatifiesIn f x v_w) :
    ∀ d o u, u ∈ s.dag q (waveCommitRound 5 w + 1 + d) o →
      RatifiesIn f u v_w ∧ v_w ∈ u.causalHistory := by
  suffices h : ∀ d o u, u ∈ s.dag q (waveCommitRound 5 w + 1 + d) o → RatifiesIn f u v_w from
    fun d o u hu ↦ ⟨h d o u hu, (h d o u hu).mem_causalHistory (by omega)⟩
  intro d
  induction d with
  | zero =>
    intro o u hu
    rcases hQ with ⟨Qc, hQc_card, hQc⟩
    obtain ⟨hvalid, hclosed⟩ := hinv.honest_closed q hq _ o u hu
    have hge2 : 2 ≤ waveCommitRound 5 w + 1 + 0 := by simp only [waveCommitRound]; omega
    set Ru := (u.references.map Vertex.creator).toFinset
    have hRu_card : Fintype.card P - f ≤ Ru.card := hvalid.card_creators hge2
    obtain ⟨c, hc_inter, hcF⟩ := quorum_inter_honest hthresh hF hRu_card hQc_card
    rw [Finset.mem_inter] at hc_inter
    rcases List.mem_map.1 (List.mem_toFinset.1 hc_inter.1) with ⟨x₁, hx₁_ref, hx₁_c⟩
    have hx₁_r : x₁.round = waveCommitRound 5 w := by
      have := hvalid.round_of_mem hx₁_ref; omega
    have hx₁_dag : x₁ ∈ s.dag q (waveCommitRound 5 w) c := by
      rw [← hx₁_r, ← hx₁_c]; exact hclosed x₁ hx₁_ref
    rcases hQc c hc_inter.2 with ⟨x₂, hx₂_dag, hx₂_rat⟩
    obtain ⟨hx₁r', hx₁c', _, hx₁_ch⟩ := hinv.dag_valid q (waveCommitRound 5 w) c x₁ hx₁_dag
    obtain ⟨hx₂r', hx₂c', _, hx₂_ch⟩ := hinv.dag_valid p (waveCommitRound 5 w) c x₂ hx₂_dag
    have h1 := hx₁_ch x₁ (Vertex.self_mem_causalHistory x₁) (hx₁c'.symm ▸ hcF)
    have h2 := hx₂_ch x₂ (Vertex.self_mem_causalHistory x₂) (hx₂c'.symm ▸ hcF)
    rw [hx₁c', hx₁r'] at h1
    rw [hx₂c', hx₂r'] at h2
    have hx_eq : x₁ = x₂ := Option.some.inj (h1.symm.trans h2)
    subst hx_eq
    exact hx₂_rat.mono (Vertex.mem_causalHistory_of_mem_references hx₁_ref)
  | succ d ih =>
    intro o u hu
    obtain ⟨hvalid, hclosed⟩ := hinv.honest_closed q hq _ o u hu
    have hge2 : 2 ≤ waveCommitRound 5 w + 1 + (d + 1) := by simp only [waveCommitRound]; omega
    have hRu_card : Fintype.card P - f ≤ (u.references.map Vertex.creator).toFinset.card :=
      hvalid.card_creators hge2
    obtain ⟨c, hc⟩ :=
      Finset.card_pos.1 (by omega : 0 < (u.references.map Vertex.creator).toFinset.card)
    rcases List.mem_map.1 (List.mem_toFinset.1 hc) with ⟨x, hx_ref, hx_c⟩
    have hx_r : x.round = waveCommitRound 5 w + 1 + d := by
      have := hvalid.round_of_mem hx_ref; omega
    have hx_dag : x ∈ s.dag q (waveCommitRound 5 w + 1 + d) c := by
      rw [← hx_r, ← hx_c]; exact hclosed x hx_ref
    exact (ih c x hx_dag).mono (Vertex.mem_causalHistory_of_mem_references hx_ref)

/-- Coupled state of **Protocol 3: Cordial Miners** (Unreliable Structured DAG + GPC Ordering). -/
@[ext]
structure CordialMinersState (P B : Type*) where
  /-- Unreliable structured DAG construction state. -/
  dagState : UnrelStructState P B
  /-- GPC ordering specification state. -/
  ordState : GPCState P

/-- Initial state of Cordial Miners with faulty set `F`. -/
def cordialMinersInit {P B : Type*} (F : Finset P) : CordialMinersState P B where
  dagState := unrelStructInit
  ordState := gpcInit F

/-- Field characterization of `cordialMinersInit`. -/
theorem cordialMinersInit_eq {P B : Type*} (F : Finset P) :
    cordialMinersInit (P := P) (B := B) F = ⟨unrelStructInit, gpcInit F⟩ := by rfl

/-- Actions of Cordial Miners. -/
inductive CordialMinersAction (P B : Type*) : Type _
  /-- An unreliable structured DAG construction transition (`ordState` stutters). -/
  | dagAction (a : UnrelStructAction P B)
  /-- Process `p` records ratified wave `w`'s leader vertex in `leaderRelation` (`CreateNewWave`).
  -/
  | recordWaveLeader (p : P) (w : ℕ)
  /-- Process `p` directly commits wave `w` upon reaching ratification quorum (`DecideWave`). -/
  | commitWave (p : P) (w : ℕ)

/-- Single-step transition relation of Cordial Miners. -/
def cordialMinersStep {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    (F : Finset P) (f : ℕ) (chooseLeader : ℕ → P)
    (s : CordialMinersState P B) (a : CordialMinersAction P B)
    (s' : CordialMinersState P B) : Prop :=
  match a with
  | .dagAction da =>
      unrelStructStep F f s.dagState da s'.dagState ∧ s'.ordState = s.ordState
  | .recordWaveLeader p w =>
      1 ≤ w ∧ (s.ordState.leaderRelation p w).present = false ∧
      ∃ v_w, ratifiedVertex s.dagState.dag f p (waveLeaderRound 5 w) (chooseLeader w) = some v_w ∧
      let edges := cmWaveEdges f chooseLeader w v_w
      (∀ u ∈ edges, (s.ordState.leaderRelation p u).present = true) ∧
      s'.dagState = s.dagState ∧
      s'.ordState = {
        commitWithRef := s.ordState.commitWithRef
        decidedWave := s.ordState.decidedWave
        leaderRelation := fun q w' ↦
          if q = p ∧ w' = w then ⟨true, edges⟩ else s.ordState.leaderRelation q w'
        leaderSeq := s.ordState.leaderSeq
        faulty := s.ordState.faulty
      }
  | .commitWave p w =>
      s.ordState.decidedWave p < w ∧ (s.ordState.leaderRelation p w).present = true ∧
      CMDirectCommit s.dagState.dag f chooseLeader p w ∧
      s'.dagState = s.dagState ∧
      s'.ordState = {
        commitWithRef := fun q w' ↦
          if q = p ∧ w' = w then true else s.ordState.commitWithRef q w'
        decidedWave := fun q ↦ if q = p then w else s.ordState.decidedWave q
        leaderRelation := s.ordState.leaderRelation
        leaderSeq := fun q ↦
          if q = p then
            s.ordState.leaderSeq p ++
              leaderChain (s.ordState.leaderRelation p) (s.ordState.decidedWave p) w
          else s.ordState.leaderSeq q
        faulty := s.ordState.faulty
      }

/-- **Protocol 3: Cordial Miners** LTS (`main.tex:111`, `main.tex:216`, `main.tex:384`). -/
def cordialMinersLTS {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    (F : Finset P) (f : ℕ) (chooseLeader : ℕ → P) :
    LTS (CordialMinersState P B) (CordialMinersAction P B) where
  Tr := cordialMinersStep F f chooseLeader

/-- Transition introduction for `CordialMinersAction.dagAction`. -/
theorem cordialMinersLTS_tr_dagAction {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    {F : Finset P} {f : ℕ} {chooseLeader : ℕ → P}
    {s s' : CordialMinersState P B} {da : UnrelStructAction P B}
    (hdag : (unrelStructLTS F f).Tr s.dagState da s'.dagState) (hord : s'.ordState = s.ordState) :
    (cordialMinersLTS F f chooseLeader).Tr s (.dagAction da) s' :=
  ⟨unrelStructLTS_tr_iff.1 hdag, hord⟩

/-- Transition introduction for `CordialMinersAction.recordWaveLeader`. -/
theorem cordialMinersLTS_tr_recordWaveLeader
    {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    {F : Finset P} {f : ℕ} {chooseLeader : ℕ → P}
    {s s' : CordialMinersState P B} {p : P} {w : ℕ} {v_w : Vertex P B}
    (hw : 1 ≤ w) (habs : (s.ordState.leaderRelation p w).present = false)
    (hv : ratifiedVertex s.dagState.dag f p (waveLeaderRound 5 w) (chooseLeader w) = some v_w)
    (hdown : ∀ u ∈ cmWaveEdges f chooseLeader w v_w,
      (s.ordState.leaderRelation p u).present = true)
    (hdag : s'.dagState = s.dagState)
    (hord : s'.ordState = {
      commitWithRef := s.ordState.commitWithRef
      decidedWave := s.ordState.decidedWave
      leaderRelation := fun q w' ↦
        if q = p ∧ w' = w then ⟨true, cmWaveEdges f chooseLeader w v_w⟩
        else s.ordState.leaderRelation q w'
      leaderSeq := s.ordState.leaderSeq
      faulty := s.ordState.faulty
    }) :
    (cordialMinersLTS F f chooseLeader).Tr s (.recordWaveLeader p w) s' :=
  ⟨hw, habs, v_w, hv, hdown, hdag, hord⟩

/-- Transition introduction for `CordialMinersAction.commitWave`. -/
theorem cordialMinersLTS_tr_commitWave
    {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    {F : Finset P} {f : ℕ} {chooseLeader : ℕ → P}
    {s s' : CordialMinersState P B} {p : P} {w : ℕ}
    (hlt : s.ordState.decidedWave p < w)
    (hpres : (s.ordState.leaderRelation p w).present = true)
    (hcom : CMDirectCommit s.dagState.dag f chooseLeader p w)
    (hdag : s'.dagState = s.dagState)
    (hord : s'.ordState = {
      commitWithRef := fun q w' ↦
        if q = p ∧ w' = w then true else s.ordState.commitWithRef q w'
      decidedWave := fun q ↦ if q = p then w else s.ordState.decidedWave q
      leaderRelation := s.ordState.leaderRelation
      leaderSeq := fun q ↦
        if q = p then
          s.ordState.leaderSeq p ++
            leaderChain (s.ordState.leaderRelation p) (s.ordState.decidedWave p) w
        else s.ordState.leaderSeq q
      faulty := s.ordState.faulty
    }) :
    (cordialMinersLTS F f chooseLeader).Tr s (.commitWave p w) s' :=
  ⟨hlt, hpres, hcom, hdag, hord⟩

/-- Coupling invariant for Cordial Miners interface refinement. -/
structure CordialMinersInv {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    (F : Finset P) (f : ℕ) (chooseLeader : ℕ → P) (s : CordialMinersState P B) : Prop where
  /-- The underlying unreliable structured DAG invariant holds. -/
  dag_inv : UnrelStructInv F f s.dagState
  /-- `ordState.faulty` matches `F`. -/
  faulty_eq : s.ordState.faulty = F
  /-- Every recorded wave at a correct process has its ratified leader vertex in `dag p`, and its
  `edges` equal `cmWaveEdges f chooseLeader w v_w`. -/
  wave_coupled : ∀ p, p ∉ F → ∀ w, (s.ordState.leaderRelation p w).present = true →
    1 ≤ w ∧ ∃ v_w,
      ratifiedVertex s.dagState.dag f p (waveLeaderRound 5 w) (chooseLeader w) = some v_w ∧
      (s.ordState.leaderRelation p w).edges = cmWaveEdges f chooseLeader w v_w
  /-- Every directly committed wave in `ordState.commitWithRef` satisfies `CMDirectCommit`. -/
  commit_coupled : ∀ p, p ∉ F → ∀ w, s.ordState.commitWithRef p w = true →
    CMDirectCommit s.dagState.dag f chooseLeader p w

/-- The initial Cordial Miners state satisfies `CordialMinersInv`. -/
theorem cordialMinersInv_init {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    (F : Finset P) (f : ℕ) (chooseLeader : ℕ → P) :
    CordialMinersInv F f chooseLeader (cordialMinersInit (P := P) (B := B) F) where
  dag_inv := unrelStructInv_init F f
  faulty_eq := gpcInit_faulty F
  wave_coupled _ _ _ h := by simp [cordialMinersInit] at h
  commit_coupled _ _ _ h := by simp [cordialMinersInit] at h

/-- `CordialMinersInv` is a single-step transition invariant of `cordialMinersLTS`. -/
theorem cordialMinersInv_trInv {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    {F : Finset P} {f : ℕ} (hthresh : 3 * f < Fintype.card P) (hF : F.card ≤ f)
    (chooseLeader : ℕ → P) :
    (cordialMinersLTS (B := B) F f chooseLeader).TrInv (CordialMinersInv F f chooseLeader) := by
  intro s a s' htr hinv
  cases a with
  | dagAction da =>
    rcases htr with ⟨hdag, hord⟩
    have htr_dag : (unrelStructLTS F f).Tr s.dagState da s'.dagState :=
      unrelStructLTS_tr_iff.2 hdag
    have hinv' := unrelStructInv_trInv F f s.dagState da s'.dagState htr_dag hinv.dag_inv
    refine ⟨hinv', hord.symm ▸ hinv.faulty_eq, ?_, ?_⟩
    · intro p hp w hw
      rw [hord] at hw ⊢
      obtain ⟨hw1, v_w, hv_w, hedges⟩ := hinv.wave_coupled p hp w hw
      exact ⟨hw1, v_w, unrelStructStep_ratifiedVertex_mono hthresh hF hdag hinv' hv_w, hedges⟩
    · intro p hp w hcom
      rw [hord] at hcom
      obtain ⟨hw1, v_w, hv_w, Q, hQcard, hQ⟩ := hinv.commit_coupled p hp w hcom
      refine ⟨hw1, v_w, unrelStructStep_ratifiedVertex_mono hthresh hF hdag hinv' hv_w, Q, hQcard,
        fun c hc ↦ ?_⟩
      rcases hQ c hc with ⟨x, hx, hrat⟩
      exact ⟨x, unrelStructStep_dag_mono hdag hx, hrat⟩
  | recordWaveLeader p w =>
    rcases htr with ⟨hw1, _, v_w, hv_w, _, hdag_eq, hord_eq⟩
    refine ⟨hdag_eq.symm ▸ hinv.dag_inv, by rw [hord_eq]; exact hinv.faulty_eq, ?_, ?_⟩
    · intro q hq w' hw'
      rw [hord_eq] at hw' ⊢
      rw [hdag_eq]
      by_cases heq : q = p ∧ w' = w
      · rcases heq with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte]
        exact ⟨hw1, v_w, hv_w, rfl⟩
      · simp only [heq, ↓reduceIte] at hw' ⊢
        exact hinv.wave_coupled q hq w' hw'
    · intro q hq w' hcom
      rw [hord_eq] at hcom
      rw [hdag_eq]
      exact hinv.commit_coupled q hq w' hcom
  | commitWave p w =>
    rcases htr with ⟨_, _, hcom_w, hdag_eq, hord_eq⟩
    refine ⟨hdag_eq.symm ▸ hinv.dag_inv, by rw [hord_eq]; exact hinv.faulty_eq, ?_, ?_⟩
    · intro q hq w' hw'
      rw [hord_eq] at hw' ⊢
      rw [hdag_eq]
      exact hinv.wave_coupled q hq w' hw'
    · intro q hq w' hcom'
      rw [hord_eq] at hcom'
      rw [hdag_eq]
      by_cases heq : q = p ∧ w' = w
      · rcases heq with ⟨rfl, rfl⟩
        exact hcom_w
      · simp only [heq, ↓reduceIte] at hcom'
        exact hinv.commit_coupled q hq w' hcom'

/-- **Cordial Miners Interface Refinement 1**: refines `unrelStructLTS` via `.dagState`. -/
theorem cordialMiners_refines_unrelStruct
    {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    (F : Finset P) (f : ℕ) (chooseLeader : ℕ → P) :
    StutteringRefinementOn
      (cordialMinersLTS (B := B) F f chooseLeader)
      (unrelStructLTS (B := B) F f)
      (· = cordialMinersInit F) (· = unrelStructInit)
      (fun _ ↦ True) CordialMinersState.dagState where
  inv_init _ _ := trivial
  inv_step _ _ _ _ _ := trivial
  init_ref _ h := by subst h; rfl
  step_ref s a s' _ htr := by
    cases a with
    | dagAction da => exact Or.inr ⟨da, unrelStructLTS_tr_iff.2 htr.1⟩
    | recordWaveLeader _ _ => rcases htr with ⟨_, _, _, _, _, hdag, _⟩; exact Or.inl hdag
    | commitWave _ _ => rcases htr with ⟨_, _, _, hdag, _⟩; exact Or.inl hdag

/-- **Cordial Miners Interface Refinement 2**: refines `gpcLTS` via `.ordState` under
`3 * f < Fintype.card P` and `F.card ≤ f`. -/
theorem cordialMiners_refines_gpc
    {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    {F : Finset P} {f : ℕ} {chooseLeader : ℕ → P}
    (hthresh : 3 * f < Fintype.card P) (hF : F.card ≤ f) :
    StutteringRefinementOn
      (cordialMinersLTS (B := B) F f chooseLeader)
      (gpcLTS (P := P))
      (· = cordialMinersInit F) (· = gpcInit F)
      (CordialMinersInv F f chooseLeader)
      CordialMinersState.ordState where
  inv_init _ h := h ▸ cordialMinersInv_init F f chooseLeader
  inv_step := cordialMinersInv_trInv hthresh hF chooseLeader
  init_ref _ h := by subst h; rfl
  step_ref s a s' hinv htr := by
    cases a with
    | dagAction _ => exact Or.inl htr.2
    | recordWaveLeader p w =>
      rcases htr with ⟨hw1, habs, v_w, hv_w, hdown, _, hord_eq⟩
      right
      refine ⟨GPCAction.createNewWave p w (cmWaveEdges f chooseLeader w v_w),
        gpcLTS_tr_createNewWave hw1 habs (fun hpF ↦ ?_) hord_eq⟩
      rw [hinv.faulty_eq] at hpF
      refine ⟨?_, ?_, ?_⟩
      · intro u hu
        have hu_mem : u ∈ Finset.Ico 1 w := by
          classical
          unfold cmWaveEdges at hu
          exact (Finset.mem_filter.1 hu).1
        rw [Finset.mem_Ico] at hu_mem
        exact ⟨hu_mem.1, hu_mem.2, hdown u hu⟩
      · intro q hqF hpres_q
        rw [hinv.faulty_eq] at hqF
        obtain ⟨_, v_q, hv_q, hedges_q⟩ := hinv.wave_coupled q hqF w hpres_q
        have hv_eq : v_w = v_q := unrelStruct_isRatified_unique hthresh hF hinv.dag_inv
          (isRatified_of_ratifiedVertex_eq_some hv_w)
          (isRatified_of_ratifiedVertex_eq_some hv_q)
        rw [hedges_q, hv_eq]
      · intro q hqF w₀ hcom₀ hlt
        rw [hinv.faulty_eq] at hqF
        obtain ⟨hw₀1, v₀, hv₀, hQ₀⟩ := hinv.commit_coupled q hqF w₀ hcom₀
        have hv_w_mem := (isRatified_of_ratifiedVertex_eq_some hv_w).mem_dag
        have hdiff : waveCommitRound 5 w₀ + 1 ≤ waveLeaderRound 5 w := by
          simp only [waveCommitRound, waveLeaderRound]; omega
        set d := waveLeaderRound 5 w - (waveCommitRound 5 w₀ + 1)
        have hround : waveLeaderRound 5 w = waveCommitRound 5 w₀ + 1 + d := by omega
        have hv_w' : v_w ∈ s.dagState.dag p (waveCommitRound 5 w₀ + 1 + d) (chooseLeader w) :=
          hround ▸ hv_w_mem
        obtain ⟨hrat_in, hv₀_in⟩ := cordialMiners_commit_implies_future_ratifies hthresh hF
          hinv.dag_inv hpF hw₀1 hQ₀ d (chooseLeader w) v_w hv_w'
        have hr₀ := (isRatified_of_ratifiedVertex_eq_some hv₀).round_eq
        have hc₀ := (isRatified_of_ratifiedVertex_eq_some hv₀).creator_eq
        classical
        unfold cmWaveEdges
        exact Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨hw₀1, hlt⟩, v₀, hv₀_in, hr₀, hc₀, hrat_in⟩
    | commitWave p w =>
      rcases htr with ⟨hlt, hpres, hcom_w, _, hord_eq⟩
      right
      refine ⟨GPCAction.decideWave p w,
        gpcLTS_tr_decideWave hlt hpres (fun hpF ↦ ?_) hord_eq⟩
      rw [hinv.faulty_eq] at hpF
      intro q hqF w' hw_lt hpres_q
      rw [hinv.faulty_eq] at hqF
      obtain ⟨hw1, v_w, hv_w, hQ⟩ := hcom_w
      obtain ⟨_, v_q, hv_q, hedges_q⟩ := hinv.wave_coupled q hqF w' hpres_q
      have hv_q_mem := (isRatified_of_ratifiedVertex_eq_some hv_q).mem_dag
      have hdiff : waveCommitRound 5 w + 1 ≤ waveLeaderRound 5 w' := by
        simp only [waveCommitRound, waveLeaderRound]; omega
      set d := waveLeaderRound 5 w' - (waveCommitRound 5 w + 1)
      have hround : waveLeaderRound 5 w' = waveCommitRound 5 w + 1 + d := by omega
      have hv_q' : v_q ∈ s.dagState.dag q (waveCommitRound 5 w + 1 + d) (chooseLeader w') :=
        hround ▸ hv_q_mem
      obtain ⟨hrat_in, hv_in⟩ := cordialMiners_commit_implies_future_ratifies hthresh hF
        hinv.dag_inv hqF hw1 hQ d (chooseLeader w') v_q hv_q'
      have hr_w := (isRatified_of_ratifiedVertex_eq_some hv_w).round_eq
      have hc_w := (isRatified_of_ratifiedVertex_eq_some hv_w).creator_eq
      rw [hedges_q]
      classical
      unfold cmWaveEdges
      exact Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨hw1, hw_lt⟩, v_w, hv_in, hr_w, hc_w, hrat_in⟩

/-- **Cordial Miners End-to-End Safety Theorem**:
every reachable state of `cordialMinersLTS` under `3 * f < n` and `F.card ≤ f` satisfies
`RatificationConsistency`, `LeaderConsistency`, `AnchorAgreement` (Property 2), and Byzantine
Atomic Broadcast Safety (`BABIntegrity`, `BABTotalOrder`, `BABCausalOrder`). -/
theorem cordialMiners_bab_safety
    {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B] [LinearOrder (Vertex P B)]
    {F : Finset P} {f : ℕ} {chooseLeader : ℕ → P}
    (hthresh : 3 * f < Fintype.card P) (hF : F.card ≤ f)
    {s : CordialMinersState P B}
    (hr : ReachableFrom (cordialMinersLTS (B := B) F f chooseLeader)
      (· = cordialMinersInit F) s) :
    RatificationConsistency F f s.dagState.dag ∧
      LeaderConsistency s.ordState ∧
      AnchorAgreement F
        (gpcAnchor s.ordState.leaderSeq chooseLeader (waveLeaderRound 5)
          (ratifiedVertex s.dagState.dag f)) ∧
      BABIntegrity F (fun _ ↦ Vertex.causalHistory)
        (gpcAnchor s.ordState.leaderSeq chooseLeader (waveLeaderRound 5)
          (ratifiedVertex s.dagState.dag f))
        (fun p ↦ deliverUpTo Vertex.causalHistory (fun u v ↦ u ∈ v.references)
          (gpcAnchor s.ordState.leaderSeq chooseLeader (waveLeaderRound 5)
            (ratifiedVertex s.dagState.dag f) p)
          (s.ordState.leaderSeq p).length) ∧
      BABTotalOrder F
        (fun p ↦ deliverUpTo Vertex.causalHistory (fun u v ↦ u ∈ v.references)
          (gpcAnchor s.ordState.leaderSeq chooseLeader (waveLeaderRound 5)
            (ratifiedVertex s.dagState.dag f) p)
          (s.ordState.leaderSeq p).length) ∧
      BABCausalOrder F (fun _ u v ↦ u ∈ v.references)
        (fun p ↦ deliverUpTo Vertex.causalHistory (fun u v ↦ u ∈ v.references)
          (gpcAnchor s.ordState.leaderSeq chooseLeader (waveLeaderRound 5)
            (ratifiedVertex s.dagState.dag f) p)
          (s.ordState.leaderSeq p).length) := by
  have href_dag := cordialMiners_refines_unrelStruct (B := B) F f chooseLeader
  have href_gpc := cordialMiners_refines_gpc (B := B) (F := F) (chooseLeader := chooseLeader)
    hthresh hF
  have hr_dag := href_dag.maps_reachable hr
  have hr_gpc := href_gpc.maps_reachable hr
  have hRC := unrelStruct_ratificationConsistency hthresh hF hr_dag
  have hLC := gpc_leaderConsistency F hr_gpc
  have hinv := hr.invariant
    (fun _ h ↦ h ▸ cordialMinersInv_init F f chooseLeader)
    (cordialMinersInv_trInv hthresh hF chooseLeader)
  have hgpc_inv := gpc_reachable_inv F hr_gpc
  have hAA : AnchorAgreement F
      (gpcAnchor s.ordState.leaderSeq chooseLeader (waveLeaderRound 5)
        (ratifiedVertex s.dagState.dag f)) := by
    have hAA' := anchorAgreement_of_vertexAgreement_and_leaderConsistency
      chooseLeader (waveLeaderRound 5) (ratifiedVertex s.dagState.dag f) hLC
      (fun p q hp hq w v₁ v₂ h1 h2 ↦
        hRC.eq_of_some (hinv.faulty_eq ▸ hp) (hinv.faulty_eq ▸ hq)
          (by simp [waveLeaderRound]) h1 h2)
    rwa [hinv.faulty_eq] at hAA'
  have hclosed : ∀ p, p ∉ F → Vertex.DownwardClosed (unrelStructVertexSet s.dagState.dag p) :=
    fun p hp ↦ Vertex.DownwardClosed.mk fun v hv u hu ↦
      mem_unrelStructVertexSet_iff.2
        ((hinv.dag_inv.honest_closed p hp v.round v.creator v
          (mem_unrelStructVertexSet_iff.1 hv)).2 u hu)
  have hanchor_in : ∀ p, p ∉ F → ∀ x T,
      gpcAnchor s.ordState.leaderSeq chooseLeader (waveLeaderRound 5)
        (ratifiedVertex s.dagState.dag f) p x = some T →
      ∀ v ∈ T, v ∈ unrelStructVertexSet s.dagState.dag p := by
    intro p hp x T hT v hv
    obtain ⟨w, vw, _, hrat, rfl⟩ := gpcAnchor_eq_some_iff.1 hT
    rw [Finset.mem_singleton] at hv
    subst hv
    have hvr := (isRatified_of_ratifiedVertex_eq_some hrat).round_eq
    have hvc := (isRatified_of_ratifiedVertex_eq_some hrat).creator_eq
    have hmem := (isRatified_of_ratifiedVertex_eq_some hrat).mem_dag
    rw [mem_unrelStructVertexSet_iff, hvr, hvc]
    exact hmem
  have hready : ∀ p, p ∉ F → ∀ x < (s.ordState.leaderSeq p).length,
      (gpcAnchor s.ordState.leaderSeq chooseLeader (waveLeaderRound 5)
        (ratifiedVertex s.dagState.dag f) p x).isSome := by
    intro p hp x hx
    set w := (s.ordState.leaderSeq p)[x]
    have hw_mem : w ∈ s.ordState.leaderSeq p := List.getElem_mem hx
    have hp' : p ∉ s.ordState.faulty := hinv.faulty_eq.symm ▸ hp
    rw [hgpc_inv.seq_eq_chain p hp'] at hw_mem
    have hpres := (mem_leaderChain_spec
      (fun w hw u hu ↦ ⟨(hgpc_inv.downward_closed p hp' w hw u hu).2.1,
        (hgpc_inv.downward_closed p hp' w hw u hu).2.2⟩)
      (fun hpos ↦ (hgpc_inv.decided_committed p hp' hpos).2) hw_mem).2.2
    obtain ⟨_, vw, hvw, _⟩ := hinv.wave_coupled p hp w hpres
    exact isSome_gpcAnchor_of_getVertex hx hvw
  obtain ⟨hInt, hTO, hCO⟩ :=
    bab_safety_vertex_of_anchorAgreement hclosed hAA hanchor_in hready
  exact ⟨hRC, hLC, hAA, hInt, hTO, hCO⟩

end Papers.arxiv_2407_02167

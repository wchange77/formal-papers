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

public import Papers.arxiv_2407_02167.Defs

/-!
# Global Perfect Coin (GPC) Ordering Specification

Formalization of the reusable Global Perfect Coin (GPC) ordering building block from Sections 2.2,
3.2, and 3.3 (Listings 3, 4, and 7) of Bertrand, Ghorpade, Rubin, Scholz, and Subotić,
*Reusable Formal Verification of DAG-based Consensus Protocols* (`arXiv:2407.02167`).

The GPC ordering specification abstracts local DAGs into wave-DAGs (`leaderRelation`) over wave
leaders nominated by a shared function `chooseLeader : ℕ → P`, with five state variables
(`commitWithRef`, `decidedWave`, `leaderRelation`, `leaderSeq`, `faulty`) and two actions
(`CreateNewWave`, `DecideWave`, `main.tex:475`). It is instantiated via interface refinement by
DAG-Rider, Eventually Synchronous BullShark, and Cordial Miners.

## Main definitions

* `Papers.arxiv_2407_02167.WaveNode`: wave-DAG snapshot entry (`present`, `edges`, Listing 4).
* `Papers.arxiv_2407_02167.GPCState`: the five GPC ordering state variables (`main.tex:475`).
* `Papers.arxiv_2407_02167.leaderChain`: deterministic backward-greedy chain computation
  corresponding to `wave_ready` (`main.tex:463`).
* `Papers.arxiv_2407_02167.GPCAction`, `Papers.arxiv_2407_02167.gpcLTS`: GPC ordering LTS
  with `createNewWave` and `decideWave`.
* `Papers.arxiv_2407_02167.LeaderConsistency`: Listing 3 safety invariant (`main.tex:375-380`).
* `Papers.arxiv_2407_02167.gpcAnchor`: frame-indexed anchor set obtained by pairing a wave
  leader sequence (`leaderSeq`) with a leader-vertex lookup (`chooseLeader`).

## Main results

* `Papers.arxiv_2407_02167.leaderChain_agree`: wave-DAG agreement yields identical leader chains.
* `Papers.arxiv_2407_02167.leaderChain_split`: any intermediate directly-committed wave splits
  `leaderChain rel lo hi = leaderChain rel lo mid ++ leaderChain rel mid hi`.
* `Papers.arxiv_2407_02167.gpc_leaderConsistency`: every reachable state of `gpcLTS` satisfies
  `LeaderConsistency` (Listing 3).
* `Papers.arxiv_2407_02167.anchorAgreement_of_vertexAgreement_and_leaderConsistency`: separation
  of concerns combining Vertex Agreement and Position Agreement into Property 2
  (`AnchorAgreement`, `main.tex:344-348`).
-/

public section

namespace Papers.arxiv_2407_02167

open Cslib

/-! ### Wave-DAG Data Structures and GPC Ordering State (Listing 4, Section 3.3) -/

/-- Snapshot of a single wave in a process's wave-DAG (Listing 4 `leaderRelation`,
`main.tex:392`): records whether the wave's leader vertex is present (`present`, corresponding to
`exists: BOOLEAN`) and the set of earlier waves reachable from it (`edges`). -/
@[ext]
structure WaveNode where
  /-- Whether the leader vertex of this wave is present in the local wave-DAG. -/
  present : Bool
  /-- Earlier wave IDs to which this wave's leader has a wave-DAG edge. -/
  edges : Finset ℕ
  deriving DecidableEq

/-- State of the GPC ordering specification (`main.tex:475`: the five variables
`commitWithRef`, `decidedWave`, `leaderRelation`, `leaderSeq`, `faulty`). -/
@[ext]
structure GPCState (P : Type*) where
  /-- Whether process `p` has directly committed wave `w` (`commitWithRef`). -/
  commitWithRef : P → ℕ → Bool
  /-- Highest wave decided so far by process `p`, initialized to `0` (`decidedWave`). -/
  decidedWave : P → ℕ
  /-- Local wave-DAG snapshot per process and wave (`leaderRelation`, Listing 4). -/
  leaderRelation : P → ℕ → WaveNode
  /-- Sequence of committed wave IDs decided so far by process `p` (`leaderSeq`). -/
  leaderSeq : P → List ℕ
  /-- Set of Byzantine-faulty processes (`faulty`). -/
  faulty : Finset P

/-- Initial state of the GPC ordering specification with faulty set `F`. -/
def gpcInit {P : Type*} (F : Finset P) : GPCState P where
  commitWithRef := fun _ _ ↦ false
  decidedWave := fun _ ↦ 0
  leaderRelation := fun _ _ ↦ ⟨false, ∅⟩
  leaderSeq := fun _ ↦ []
  faulty := F

@[simp] theorem gpcInit_commitWithRef {P : Type*} (F : Finset P) (p : P) (w : ℕ) :
    (gpcInit F).commitWithRef p w = false := by rfl

@[simp] theorem gpcInit_decidedWave {P : Type*} (F : Finset P) (p : P) :
    (gpcInit F).decidedWave p = 0 := by rfl

@[simp] theorem gpcInit_leaderRelation {P : Type*} (F : Finset P) (p : P) (w : ℕ) :
    (gpcInit F).leaderRelation p w = ⟨false, ∅⟩ := by rfl

@[simp] theorem gpcInit_leaderSeq {P : Type*} (F : Finset P) (p : P) :
    (gpcInit F).leaderSeq p = [] := by rfl

@[simp] theorem gpcInit_faulty {P : Type*} (F : Finset P) :
    (gpcInit F).faulty = F := by rfl

/-! ### Deterministic Leader-Chain Computation (`wave_ready`, Section 3.2) -/

/-- Deterministic backward-greedy leader chain between waves `lo` (exclusive) and `hi` (inclusive)
in a wave-DAG `rel` (corresponding to `wave_ready` in DAG-Rider Algorithm 3, `main.tex:463`):
if `hi ≤ lo`, returns `[]`; otherwise walks from `hi` to the largest predecessor `u` in
`(rel hi).edges` with `lo < u < hi`, recursively collecting `leaderChain rel lo u ++ [hi]`. -/
def leaderChain (rel : ℕ → WaveNode) (lo hi : ℕ) : List ℕ :=
  if lo < hi then
    let cands := (rel hi).edges.filter fun u ↦ lo < u ∧ u < hi
    if hne : cands.Nonempty then
      let u := cands.max' hne
      leaderChain rel lo u ++ [hi]
    else
      [hi]
  else
    []
termination_by hi
decreasing_by
  exact (Finset.mem_filter.1 (Finset.max'_mem cands hne)).2.2

/-- `leaderChain` is empty whenever `hi ≤ lo`. -/
theorem leaderChain_of_le (rel : ℕ → WaveNode) {lo hi : ℕ} (hle : hi ≤ lo) :
    leaderChain rel lo hi = [] := by
  unfold leaderChain
  have hnot : ¬ lo < hi := by omega
  simp only [hnot, ↓reduceIte]

/-- Unfolding equation for `leaderChain` when `lo < hi` and a predecessor candidate exists. -/
theorem leaderChain_of_lt_nonempty (rel : ℕ → WaveNode) {lo hi : ℕ} (hlt : lo < hi)
    (hne : ((rel hi).edges.filter fun u ↦ lo < u ∧ u < hi).Nonempty) :
    leaderChain rel lo hi =
      leaderChain rel lo (((rel hi).edges.filter fun u ↦ lo < u ∧ u < hi).max' hne) ++ [hi] := by
  conv_lhs => unfold leaderChain
  simp only [hlt, ↓reduceIte, hne, ↓reduceDIte]

/-- Unfolding equation for `leaderChain` when `lo < hi` and no predecessor candidate exists. -/
theorem leaderChain_of_lt_empty (rel : ℕ → WaveNode) {lo hi : ℕ} (hlt : lo < hi)
    (hempty : ¬ ((rel hi).edges.filter fun u ↦ lo < u ∧ u < hi).Nonempty) :
    leaderChain rel lo hi = [hi] := by
  conv_lhs => unfold leaderChain
  simp only [hlt, ↓reduceIte, hempty, ↓reduceDIte]

/-- Every wave appearing in `leaderChain rel lo hi` lies in `(lo, hi]` and is present in `rel`
when `hi` is present and `rel` is downward-closed. -/
theorem mem_leaderChain_spec {rel : ℕ → WaveNode} {lo hi : ℕ}
    (hdown : ∀ w, (rel w).present = true → ∀ u ∈ (rel w).edges, u < w ∧ (rel u).present = true)
    (hhi : lo < hi → (rel hi).present = true)
    {x : ℕ} (hx : x ∈ leaderChain rel lo hi) :
    lo < x ∧ x ≤ hi ∧ (rel x).present = true := by
  induction hi using Nat.strong_induction_on with
  | ind hi ih =>
    by_cases hlt : lo < hi
    · set cands := (rel hi).edges.filter fun u ↦ lo < u ∧ u < hi
      by_cases hne : cands.Nonempty
      · rw [leaderChain_of_lt_nonempty rel hlt hne, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx_prev | rfl
        · set u := cands.max' hne
          have hu_mem : u ∈ cands := Finset.max'_mem cands hne
          have hu_edge : u ∈ (rel hi).edges := (Finset.mem_filter.1 hu_mem).1
          have hu_bounds : lo < u ∧ u < hi := (Finset.mem_filter.1 hu_mem).2
          have hu_pres : (rel u).present = true := (hdown hi (hhi hlt) u hu_edge).2
          obtain ⟨h1, h2, h3⟩ := ih u hu_bounds.2 (fun _ ↦ hu_pres) hx_prev
          exact ⟨h1, le_of_lt (lt_of_le_of_lt h2 hu_bounds.2), h3⟩
        · exact ⟨hlt, le_rfl, hhi hlt⟩
      · rw [leaderChain_of_lt_empty rel hlt hne, List.mem_singleton] at hx
        subst hx
        exact ⟨hlt, le_rfl, hhi hlt⟩
    · rw [leaderChain_of_le rel (by omega)] at hx
      cases hx

/-- **Wave-DAG Agreement implies identical leader chains**: if two downward-closed wave-DAGs
`rel₁` and `rel₂` agree on edges of all mutually present waves `≤ hi`, and `hi` is present in
both, then `leaderChain rel₁ lo hi = leaderChain rel₂ lo hi`. -/
theorem leaderChain_agree {rel₁ rel₂ : ℕ → WaveNode} {lo hi : ℕ}
    (hdown₁ : ∀ w, (rel₁ w).present = true → ∀ u ∈ (rel₁ w).edges,
      u < w ∧ (rel₁ u).present = true)
    (hdown₂ : ∀ w, (rel₂ w).present = true → ∀ u ∈ (rel₂ w).edges,
      u < w ∧ (rel₂ u).present = true)
    (hagree : ∀ w ≤ hi, (rel₁ w).present = true → (rel₂ w).present = true →
      (rel₁ w).edges = (rel₂ w).edges)
    (hhi₁ : lo < hi → (rel₁ hi).present = true)
    (hhi₂ : lo < hi → (rel₂ hi).present = true) :
    leaderChain rel₁ lo hi = leaderChain rel₂ lo hi := by
  induction hi using Nat.strong_induction_on with
  | ind hi ih =>
    by_cases hlt : lo < hi
    · have hedges : (rel₁ hi).edges = (rel₂ hi).edges := hagree hi le_rfl (hhi₁ hlt) (hhi₂ hlt)
      set cands₁ := (rel₁ hi).edges.filter fun u ↦ lo < u ∧ u < hi
      set cands₂ := (rel₂ hi).edges.filter fun u ↦ lo < u ∧ u < hi
      have hcands_eq : cands₁ = cands₂ := by simp only [cands₁, cands₂, hedges]
      by_cases hne₂ : cands₂.Nonempty
      · have hne₁ : cands₁.Nonempty := hcands_eq ▸ hne₂
        rw [leaderChain_of_lt_nonempty rel₁ hlt hne₁, leaderChain_of_lt_nonempty rel₂ hlt hne₂]
        have hmax_eq : cands₁.max' hne₁ = cands₂.max' hne₂ := by
          congr 1
        rw [hmax_eq]
        congr 1
        set u := cands₂.max' hne₂
        have hu_mem : u ∈ cands₂ := Finset.max'_mem cands₂ hne₂
        have hu_edge₂ : u ∈ (rel₂ hi).edges := (Finset.mem_filter.1 hu_mem).1
        have hu_edge₁ : u ∈ (rel₁ hi).edges := hedges ▸ hu_edge₂
        have hu_lt : u < hi := (Finset.mem_filter.1 hu_mem).2.2
        have hu₁ : (rel₁ u).present = true := (hdown₁ hi (hhi₁ hlt) u hu_edge₁).2
        have hu₂ : (rel₂ u).present = true := (hdown₂ hi (hhi₂ hlt) u hu_edge₂).2
        exact ih u hu_lt (fun w hw ↦ hagree w (le_trans hw (le_of_lt hu_lt)))
          (fun _ ↦ hu₁) (fun _ ↦ hu₂)
      · have hne₁ : ¬ cands₁.Nonempty := hcands_eq ▸ hne₂
        rw [leaderChain_of_lt_empty rel₁ hlt hne₁, leaderChain_of_lt_empty rel₂ hlt hne₂]
    · rw [leaderChain_of_le rel₁ (by omega), leaderChain_of_le rel₂ (by omega)]

/-- **Chain-Suffix Splitting Lemma**: if an intermediate wave `mid` (`lo < mid < hi`) is
referenced by every present wave `c ∈ (mid, hi]` (the Quorum Commit Property), then
`leaderChain rel lo hi = leaderChain rel lo mid ++ leaderChain rel mid hi`. -/
theorem leaderChain_split {rel : ℕ → WaveNode} {lo mid hi : ℕ}
    (hlo : lo < mid) (hmid : mid < hi)
    (hdown : ∀ w, (rel w).present = true → ∀ u ∈ (rel w).edges, u < w ∧ (rel u).present = true)
    (hhi : (rel hi).present = true)
    (hcommit : ∀ c, mid < c → c ≤ hi → (rel c).present = true → mid ∈ (rel c).edges) :
    leaderChain rel lo hi = leaderChain rel lo mid ++ leaderChain rel mid hi := by
  induction hi using Nat.strong_induction_on with
  | ind hi ih =>
    have hlt_lo : lo < hi := lt_trans hlo hmid
    have hmid_edge : mid ∈ (rel hi).edges := hcommit hi hmid le_rfl hhi
    set candsLo := (rel hi).edges.filter fun u ↦ lo < u ∧ u < hi
    set candsMid := (rel hi).edges.filter fun u ↦ mid < u ∧ u < hi
    have hmid_mem : mid ∈ candsLo := Finset.mem_filter.2 ⟨hmid_edge, hlo, hmid⟩
    have hneLo : candsLo.Nonempty := ⟨mid, hmid_mem⟩
    set u := candsLo.max' hneLo
    have hu_mem : u ∈ candsLo := Finset.max'_mem candsLo hneLo
    have hu_edge : u ∈ (rel hi).edges := (Finset.mem_filter.1 hu_mem).1
    have hu_lt : u < hi := (Finset.mem_filter.1 hu_mem).2.2
    have hmid_le_u : mid ≤ u := Finset.le_max' candsLo mid hmid_mem
    have hu_pres : (rel u).present = true := (hdown hi hhi u hu_edge).2
    have hlhs : leaderChain rel lo hi = leaderChain rel lo u ++ [hi] :=
      leaderChain_of_lt_nonempty rel hlt_lo hneLo
    rcases eq_or_lt_of_le hmid_le_u with hEq | hLt
    · have hnotMid : ¬ candsMid.Nonempty := by
        rintro ⟨x, hx⟩
        have hx_edge : x ∈ (rel hi).edges := (Finset.mem_filter.1 hx).1
        have hx_bounds : mid < x ∧ x < hi := (Finset.mem_filter.1 hx).2
        have hx_in_lo : x ∈ candsLo :=
          Finset.mem_filter.2 ⟨hx_edge, lt_trans hlo hx_bounds.1, hx_bounds.2⟩
        have hx_le : x ≤ u := Finset.le_max' candsLo x hx_in_lo
        omega
      have hrhs : leaderChain rel mid hi = [hi] :=
        leaderChain_of_lt_empty rel hmid hnotMid
      rw [hlhs, hrhs, ← hEq]
    · have hu_in_mid : u ∈ candsMid := Finset.mem_filter.2 ⟨hu_edge, hLt, hu_lt⟩
      have hneMid : candsMid.Nonempty := ⟨u, hu_in_mid⟩
      have hmaxMid : candsMid.max' hneMid = u := by
        refine le_antisymm ?_ (Finset.le_max' candsMid u hu_in_mid)
        refine Finset.max'_le candsMid hneMid u fun x hx ↦ ?_
        have hx_edge : x ∈ (rel hi).edges := (Finset.mem_filter.1 hx).1
        have hx_bounds : mid < x ∧ x < hi := (Finset.mem_filter.1 hx).2
        exact Finset.le_max' candsLo x
          (Finset.mem_filter.2 ⟨hx_edge, lt_trans hlo hx_bounds.1, hx_bounds.2⟩)
      have hrhs : leaderChain rel mid hi = leaderChain rel mid u ++ [hi] := by
        rw [leaderChain_of_lt_nonempty rel hmid hneMid, hmaxMid]
      have hrec := ih u hu_lt hLt hu_pres
        (fun c hc1 hc2 ↦ hcommit c hc1 (le_trans hc2 (le_of_lt hu_lt)))
      rw [hlhs, hrhs, hrec, List.append_assoc]

/-! ### GPC Ordering LTS (`CreateNewWave`, `DecideWave`) and `LeaderConsistency` -/

/-- The two actions of the GPC ordering specification (`main.tex:475`). -/
inductive GPCAction (P : Type*) : Type _
  /-- Process `p` records wave `w`'s leader node with wave-DAG `edges` (`CreateNewWave`). -/
  | createNewWave (p : P) (w : ℕ) (edges : Finset ℕ)
  /-- Process `p` directly commits wave `w` and updates `decidedWave` and `leaderSeq`
  (`DecideWave`). -/
  | decideWave (p : P) (w : ℕ)

/-- Single-step transition relation of the GPC ordering specification. -/
def gpcStep {P : Type*} [DecidableEq P]
    (s : GPCState P) (a : GPCAction P) (s' : GPCState P) : Prop :=
  match a with
  | .createNewWave p w edges =>
      1 ≤ w ∧ (s.leaderRelation p w).present = false ∧
      (p ∉ s.faulty →
        (∀ u ∈ edges, 1 ≤ u ∧ u < w ∧ (s.leaderRelation p u).present = true) ∧
        (∀ q, q ∉ s.faulty → (s.leaderRelation q w).present = true →
          edges = (s.leaderRelation q w).edges) ∧
        (∀ q, q ∉ s.faulty → ∀ w₀, s.commitWithRef q w₀ = true → w₀ < w → w₀ ∈ edges)) ∧
      s' = {
        commitWithRef := s.commitWithRef
        decidedWave := s.decidedWave
        leaderRelation := fun q w' ↦
          if q = p ∧ w' = w then ⟨true, edges⟩ else s.leaderRelation q w'
        leaderSeq := s.leaderSeq
        faulty := s.faulty
      }
  | .decideWave p w =>
      s.decidedWave p < w ∧ (s.leaderRelation p w).present = true ∧
      (p ∉ s.faulty →
        ∀ q, q ∉ s.faulty → ∀ w', w < w' → (s.leaderRelation q w').present = true →
          w ∈ (s.leaderRelation q w').edges) ∧
      s' = {
        commitWithRef := fun q w' ↦ if q = p ∧ w' = w then true else s.commitWithRef q w'
        decidedWave := fun q ↦ if q = p then w else s.decidedWave q
        leaderRelation := s.leaderRelation
        leaderSeq := fun q ↦
          if q = p then s.leaderSeq p ++ leaderChain (s.leaderRelation p) (s.decidedWave p) w
          else s.leaderSeq q
        faulty := s.faulty
      }

/-- Labeled transition system (`Cslib.LTS`) for GPC ordering. -/
def gpcLTS {P : Type*} [DecidableEq P] : LTS (GPCState P) (GPCAction P) where
  Tr := gpcStep

/-- Transition introduction for `GPCAction.createNewWave`. -/
theorem gpcLTS_tr_createNewWave {P : Type*} [DecidableEq P]
    {s s' : GPCState P} {p : P} {w : ℕ} {edges : Finset ℕ}
    (hw : 1 ≤ w) (habs : (s.leaderRelation p w).present = false)
    (hhon : p ∉ s.faulty →
      (∀ u ∈ edges, 1 ≤ u ∧ u < w ∧ (s.leaderRelation p u).present = true) ∧
      (∀ q, q ∉ s.faulty → (s.leaderRelation q w).present = true →
        edges = (s.leaderRelation q w).edges) ∧
      (∀ q, q ∉ s.faulty → ∀ w₀, s.commitWithRef q w₀ = true → w₀ < w → w₀ ∈ edges))
    (hs' : s' = {
      commitWithRef := s.commitWithRef
      decidedWave := s.decidedWave
      leaderRelation := fun q w' ↦
        if q = p ∧ w' = w then ⟨true, edges⟩ else s.leaderRelation q w'
      leaderSeq := s.leaderSeq
      faulty := s.faulty
    }) :
    (gpcLTS (P := P)).Tr s (GPCAction.createNewWave p w edges) s' :=
  ⟨hw, habs, hhon, hs'⟩

/-- Transition introduction for `GPCAction.decideWave`. -/
theorem gpcLTS_tr_decideWave {P : Type*} [DecidableEq P]
    {s s' : GPCState P} {p : P} {w : ℕ}
    (hlt : s.decidedWave p < w) (hpres : (s.leaderRelation p w).present = true)
    (hhon : p ∉ s.faulty →
      ∀ q, q ∉ s.faulty → ∀ w', w < w' → (s.leaderRelation q w').present = true →
        w ∈ (s.leaderRelation q w').edges)
    (hs' : s' = {
      commitWithRef := fun q w' ↦ if q = p ∧ w' = w then true else s.commitWithRef q w'
      decidedWave := fun q ↦ if q = p then w else s.decidedWave q
      leaderRelation := s.leaderRelation
      leaderSeq := fun q ↦
        if q = p then s.leaderSeq p ++ leaderChain (s.leaderRelation p) (s.decidedWave p) w
        else s.leaderSeq q
      faulty := s.faulty
    }) :
    (gpcLTS (P := P)).Tr s (GPCAction.decideWave p w) s' :=
  ⟨hlt, hpres, hhon, hs'⟩

/-- **Listing 3 `LeaderConsistency`** (`main.tex:375-380`):
for any two correct processes `p, q ∉ s.faulty`, if `s.decidedWave p ≤ s.decidedWave q`, then
`s.leaderSeq p` is a prefix of `s.leaderSeq q`. -/
def LeaderConsistency {P : Type*} (s : GPCState P) : Prop :=
  ∀ p q, p ∉ s.faulty → q ∉ s.faulty →
    s.decidedWave p ≤ s.decidedWave q → s.leaderSeq p <+: s.leaderSeq q

/-- Inductive safety invariant for GPC ordering. -/
structure GPCInv {P : Type*} (s : GPCState P) : Prop where
  /-- Correct wave-DAGs are downward-closed and only reference strictly smaller positive waves. -/
  downward_closed : ∀ p, p ∉ s.faulty → ∀ w, (s.leaderRelation p w).present = true →
    ∀ u ∈ (s.leaderRelation p w).edges, 1 ≤ u ∧ u < w ∧ (s.leaderRelation p u).present = true
  /-- Wave-DAG agreement: mutually present waves at correct processes have identical edge sets. -/
  wave_agree : ∀ p q, p ∉ s.faulty → q ∉ s.faulty → ∀ w,
    (s.leaderRelation p w).present = true → (s.leaderRelation q w).present = true →
    (s.leaderRelation p w).edges = (s.leaderRelation q w).edges
  /-- Quorum Commit Property: every wave directly committed by a correct process is referenced by
  every later present wave of every correct process. -/
  quorum_commit : ∀ p q, p ∉ s.faulty → q ∉ s.faulty → ∀ w w',
    s.commitWithRef p w = true → w < w' → (s.leaderRelation q w').present = true →
    w ∈ (s.leaderRelation q w').edges
  /-- Every directly committed wave of a correct process is positive and present in its wave-DAG.
  -/
  commit_present : ∀ p, p ∉ s.faulty → ∀ w, s.commitWithRef p w = true →
    1 ≤ w ∧ (s.leaderRelation p w).present = true
  /-- If `decidedWave p > 0` for a correct process `p`, then `decidedWave p` is directly committed
  and present in `p`'s wave-DAG. -/
  decided_committed : ∀ p, p ∉ s.faulty → 0 < s.decidedWave p →
    s.commitWithRef p (s.decidedWave p) = true ∧
      (s.leaderRelation p (s.decidedWave p)).present = true
  /-- Exact characterization of `leaderSeq p` as `leaderChain (s.leaderRelation p) 0`. -/
  seq_eq_chain : ∀ p, p ∉ s.faulty →
    s.leaderSeq p = leaderChain (s.leaderRelation p) 0 (s.decidedWave p)

/-- The initial GPC state satisfies `GPCInv`. -/
theorem gpcInv_init {P : Type*} (F : Finset P) : GPCInv (gpcInit F) where
  downward_closed _ _ _ h := by simp [gpcInit] at h
  wave_agree _ _ _ _ _ h := by simp [gpcInit] at h
  quorum_commit _ _ _ _ _ _ h := by simp [gpcInit] at h
  commit_present _ _ _ h := by simp [gpcInit] at h
  decided_committed _ _ h := by simp [gpcInit] at h
  seq_eq_chain _ _ := by
    change [] = leaderChain _ 0 0
    rw [leaderChain_of_le _ le_rfl]

private theorem leaderChain_stable_update {rel : ℕ → WaveNode} {w₀ : ℕ} {node : WaveNode}
    (habs : (rel w₀).present = false)
    (hdown : ∀ w, (rel w).present = true → ∀ u ∈ (rel w).edges, u < w ∧ (rel u).present = true)
    {lo hi : ℕ} (hhi : lo < hi → (rel hi).present = true) :
    leaderChain (fun w ↦ if w = w₀ then node else rel w) lo hi = leaderChain rel lo hi := by
  induction hi using Nat.strong_induction_on with
  | ind hi ih =>
    by_cases hlt : lo < hi
    · have hne_hi : hi ≠ w₀ := by
        intro h
        have h1 := hhi hlt
        rw [h, habs] at h1
        cases h1
      have hrel_hi : (if hi = w₀ then node else rel hi) = rel hi := by simp [hne_hi]
      set rel' := fun w ↦ if w = w₀ then node else rel w
      have hedg : (rel' hi).edges = (rel hi).edges := by simp only [rel', hrel_hi]
      set cands' := (rel' hi).edges.filter fun u ↦ lo < u ∧ u < hi
      set cands := (rel hi).edges.filter fun u ↦ lo < u ∧ u < hi
      have hcands_eq : cands' = cands := by simp only [cands', cands, hedg]
      by_cases hne : cands.Nonempty
      · have hne' : cands'.Nonempty := hcands_eq ▸ hne
        rw [leaderChain_of_lt_nonempty rel' hlt hne', leaderChain_of_lt_nonempty rel hlt hne]
        have hmax_eq : cands'.max' hne' = cands.max' hne := by congr 1
        rw [hmax_eq]
        congr 1
        set u := cands.max' hne
        have hu_mem : u ∈ cands := Finset.max'_mem cands hne
        have hu_edge : u ∈ (rel hi).edges := (Finset.mem_filter.1 hu_mem).1
        have hu_lt : u < hi := (Finset.mem_filter.1 hu_mem).2.2
        have hu_pres : (rel u).present = true := (hdown hi (hhi hlt) u hu_edge).2
        exact ih u hu_lt (fun _ ↦ hu_pres)
      · have hne' : ¬ cands'.Nonempty := hcands_eq ▸ hne
        rw [leaderChain_of_lt_empty rel' hlt hne', leaderChain_of_lt_empty rel hlt hne]
    · rw [leaderChain_of_le _ (by omega), leaderChain_of_le _ (by omega)]

/-- `GPCInv` is a single-step transition invariant of `gpcLTS`. -/
theorem gpcInv_trInv {P : Type*} [DecidableEq P] : (gpcLTS (P := P)).TrInv GPCInv := by
  intro s a s' htr hinv
  cases a with
  | createNewWave p w edges =>
    rcases htr with ⟨hw, habs, hhon, rfl⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro q hq w' hw' u hu
      by_cases heq : q = p ∧ w' = w
      · rcases heq with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte] at hu
        obtain ⟨h1, h2, h3⟩ := (hhon hq).1 u hu
        have hne : u ≠ w' := by omega
        exact ⟨h1, h2, by simp only [hne, and_false, ↓reduceIte]; exact h3⟩
      · simp only [heq, ↓reduceIte] at hw' hu
        obtain ⟨h1, h2, h3⟩ := hinv.downward_closed q hq w' hw' u hu
        have hne : ¬ (q = p ∧ u = w) := by
          intro hbad
          rcases hbad with ⟨rfl, rfl⟩
          rw [habs] at h3
          cases h3
        exact ⟨h1, h2, by simp only [hne, ↓reduceIte]; exact h3⟩
    · intro q₁ q₂ hq₁ hq₂ w' hw₁ hw₂
      by_cases h1 : q₁ = p ∧ w' = w <;> by_cases h2 : q₂ = p ∧ w' = w
      · rcases h1 with ⟨rfl, rfl⟩
        rcases h2 with ⟨rfl, _⟩
        rfl
      · rcases h1 with ⟨rfl, rfl⟩
        have hq2ne : q₂ ≠ q₁ := fun h ↦ h2 ⟨h, rfl⟩
        simp only [hq2ne, false_and, ↓reduceIte, and_self] at hw₂ ⊢
        exact (hhon hq₁).2.1 q₂ hq₂ hw₂
      · rcases h2 with ⟨rfl, rfl⟩
        have hq1ne : q₁ ≠ q₂ := fun h ↦ h1 ⟨h, rfl⟩
        simp only [hq1ne, false_and, ↓reduceIte, and_self] at hw₁ ⊢
        exact ((hhon hq₂).2.1 q₁ hq₁ hw₁).symm
      · simp only [h1, h2, ↓reduceIte] at hw₁ hw₂ ⊢
        exact hinv.wave_agree q₁ q₂ hq₁ hq₂ w' hw₁ hw₂
    · intro q₁ q₂ hq₁ hq₂ w₀ w' hcom hlt hw'
      by_cases h2 : q₂ = p ∧ w' = w
      · rcases h2 with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte]
        exact (hhon hq₂).2.2 q₁ hq₁ w₀ hcom hlt
      · simp only [h2, ↓reduceIte] at hw' ⊢
        exact hinv.quorum_commit q₁ q₂ hq₁ hq₂ w₀ w' hcom hlt hw'
    · intro q hq w' hcom
      obtain ⟨h1, h2⟩ := hinv.commit_present q hq w' hcom
      have hne : ¬ (q = p ∧ w' = w) := by
        intro hbad; rcases hbad with ⟨rfl, rfl⟩; rw [habs] at h2; cases h2
      exact ⟨h1, by simp only [hne, ↓reduceIte]; exact h2⟩
    · intro q hq hpos
      obtain ⟨h1, h2⟩ := hinv.decided_committed q hq hpos
      have hne : ¬ (q = p ∧ s.decidedWave q = w) := by
        intro hbad
        rcases hbad with ⟨rfl, hdw⟩
        rw [hdw, habs] at h2
        cases h2
      exact ⟨h1, by simp only [hne, ↓reduceIte]; exact h2⟩
    · intro q hq
      by_cases hqp : q = p
      · subst hqp
        simp only [true_and]
        rw [hinv.seq_eq_chain q hq]
        exact (leaderChain_stable_update habs
          (fun w' hw' u hu ↦ by
            obtain ⟨_, h2, h3⟩ := hinv.downward_closed q hq w' hw' u hu
            exact ⟨h2, h3⟩)
          (fun hpos ↦ (hinv.decided_committed q hq hpos).2)).symm
      · simp only [hqp, false_and, ↓reduceIte]
        exact hinv.seq_eq_chain q hq
  | decideWave p w =>
    rcases htr with ⟨hdec_lt, hpres_w, hqcom, rfl⟩
    refine ⟨hinv.downward_closed, hinv.wave_agree, ?_, ?_, ?_, ?_⟩
    · intro q₁ q₂ hq₁ hq₂ w₀ w' hcom hlt hw'
      by_cases h1 : q₁ = p ∧ w₀ = w
      · rcases h1 with ⟨rfl, rfl⟩
        exact hqcom hq₁ q₂ hq₂ w' hlt hw'
      · simp only [h1, ↓reduceIte] at hcom
        exact hinv.quorum_commit q₁ q₂ hq₁ hq₂ w₀ w' hcom hlt hw'
    · intro q hq w' hcom
      by_cases h1 : q = p ∧ w' = w
      · rcases h1 with ⟨rfl, rfl⟩
        exact ⟨by omega, hpres_w⟩
      · simp only [h1, ↓reduceIte] at hcom
        exact hinv.commit_present q hq w' hcom
    · intro q hq hpos
      by_cases hqp : q = p
      · subst hqp
        simp [hpres_w]
      · simp only [hqp, ↓reduceIte, false_and] at hpos ⊢
        exact hinv.decided_committed q hq hpos
    · intro q hq
      by_cases hqp : q = p
      · subst hqp
        simp only [↓reduceIte]
        rw [hinv.seq_eq_chain q hq]
        cases hdw : s.decidedWave q with
        | zero =>
          rw [leaderChain_of_le _ le_rfl, List.nil_append]
        | succ m =>
          have hpos : 0 < s.decidedWave q := by omega
          have hcom_dw : s.commitWithRef q (s.decidedWave q) = true :=
            (hinv.decided_committed q hq hpos).1
          have hdw_lt : m + 1 < w := hdw ▸ hdec_lt
          have hsplit := leaderChain_split (rel := s.leaderRelation q) (lo := 0)
            (mid := m + 1) (hi := w) (Nat.succ_pos m) hdw_lt
            (fun w' hw' u hu ↦ by
              obtain ⟨_, h2, h3⟩ := hinv.downward_closed q hq w' hw' u hu
              exact ⟨h2, h3⟩)
            hpres_w
            (fun c hc1 _ hc_pres ↦
              hinv.quorum_commit q q hq hq (m + 1) c (hdw ▸ hcom_dw) hc1 hc_pres)
          exact hsplit.symm
      · simp only [hqp, ↓reduceIte]
        exact hinv.seq_eq_chain q hq

/-- Every reachable state of `gpcLTS` satisfies `GPCInv`. -/
theorem gpc_reachable_inv {P : Type*} [DecidableEq P] (F : Finset P) {s : GPCState P}
    (hr : ReachableFrom (gpcLTS (P := P)) (· = gpcInit F) s) :
    GPCInv s :=
  hr.invariant (fun _ h ↦ h ▸ gpcInv_init F) gpcInv_trInv

/-- **Safety of GPC Ordering: `LeaderConsistency`** (Listing 3, `main.tex:375-380`):
in every reachable state of `gpcLTS`, if correct processes `p, q ∉ F` satisfy
`s.decidedWave p ≤ s.decidedWave q`, then `s.leaderSeq p <+: s.leaderSeq q`. -/
theorem gpc_leaderConsistency {P : Type*} [DecidableEq P] (F : Finset P) {s : GPCState P}
    (hr : ReachableFrom (gpcLTS (P := P)) (· = gpcInit F) s) :
    LeaderConsistency s := by
  have hinv := gpc_reachable_inv F hr
  intro p q hp hq hle
  rw [hinv.seq_eq_chain p hp, hinv.seq_eq_chain q hq]
  by_cases hp0 : s.decidedWave p = 0
  · rw [hp0, leaderChain_of_le _ le_rfl]
    exact List.nil_prefix
  · have hpos_p : 0 < s.decidedWave p := Nat.pos_of_ne_zero hp0
    have hpos_q : 0 < s.decidedWave q := lt_of_lt_of_le hpos_p hle
    obtain ⟨hcom_p, hpres_p⟩ := hinv.decided_committed p hp hpos_p
    obtain ⟨_, hpres_q⟩ := hinv.decided_committed q hq hpos_q
    have hdown_p : ∀ w, (s.leaderRelation p w).present = true →
        ∀ u ∈ (s.leaderRelation p w).edges, u < w ∧ (s.leaderRelation p u).present = true :=
      fun w hw u hu ↦ ⟨(hinv.downward_closed p hp w hw u hu).2.1,
        (hinv.downward_closed p hp w hw u hu).2.2⟩
    have hdown_q : ∀ w, (s.leaderRelation q w).present = true →
        ∀ u ∈ (s.leaderRelation q w).edges, u < w ∧ (s.leaderRelation q u).present = true :=
      fun w hw u hu ↦ ⟨(hinv.downward_closed q hq w hw u hu).2.1,
        (hinv.downward_closed q hq w hw u hu).2.2⟩
    rcases eq_or_lt_of_le hle with hEq | hLt
    · have hagree_chain := leaderChain_agree (lo := 0) hdown_p hdown_q
        (fun w _ hw₁ hw₂ ↦ hinv.wave_agree p q hp hq w hw₁ hw₂)
        (fun _ ↦ hpres_p) (fun _ ↦ hEq ▸ hpres_q)
      rw [hEq] at hagree_chain ⊢
      exact hagree_chain ▸ List.prefix_refl _
    · have hp_in_q_edge : s.decidedWave p ∈ (s.leaderRelation q (s.decidedWave q)).edges :=
        hinv.quorum_commit p q hp hq (s.decidedWave p) (s.decidedWave q) hcom_p hLt hpres_q
      have hpres_p_in_q : (s.leaderRelation q (s.decidedWave p)).present = true :=
        (hinv.downward_closed q hq (s.decidedWave q) hpres_q _ hp_in_q_edge).2.2
      have hagree_chain := leaderChain_agree (lo := 0) hdown_p hdown_q
        (fun w _ hw₁ hw₂ ↦ hinv.wave_agree p q hp hq w hw₁ hw₂)
        (fun _ ↦ hpres_p) (fun _ ↦ hpres_p_in_q)
      have hsplit := leaderChain_split hpos_p hLt hdown_q hpres_q
        (fun c hc1 _ hc_pres ↦ hinv.quorum_commit p q hp hq (s.decidedWave p) c hcom_p hc1 hc_pres)
      rw [hagree_chain, hsplit]
      exact List.prefix_append _ _

/-! ### Separation of Concerns: Vertex Agreement + Position Agreement ⇒ Anchor Agreement -/

/-- Anchor set selected by process `p` for delivery frame `idx` from a GPC leader sequence
`leaderSeq`, GPC function `chooseLeader`, leader-round mapping `leaderRound`, and local vertex
lookup `getVertex` (either `dag p r o` for reliable structured DAGs or `ratifiedVertex` for
unreliable structured DAGs). -/
def gpcAnchor {P V : Type*}
    (leaderSeq : P → List ℕ) (chooseLeader : ℕ → P) (leaderRound : ℕ → ℕ)
    (getVertex : P → ℕ → P → Option V) (p : P) (idx : ℕ) : Option (Finset V) :=
  match (leaderSeq p)[idx]? with
  | none => none
  | some w => (getVertex p (leaderRound w) (chooseLeader w)).map fun v ↦ {v}

/-- Elimination lemma for `gpcAnchor ... = some T`. -/
theorem gpcAnchor_eq_some_iff {P V : Type*}
    {leaderSeq : P → List ℕ} {chooseLeader : ℕ → P} {leaderRound : ℕ → ℕ}
    {getVertex : P → ℕ → P → Option V} {p : P} {idx : ℕ} {T : Finset V} :
    gpcAnchor leaderSeq chooseLeader leaderRound getVertex p idx = some T ↔
      ∃ w v, (leaderSeq p)[idx]? = some w ∧
        getVertex p (leaderRound w) (chooseLeader w) = some v ∧ T = {v} := by
  unfold gpcAnchor
  cases hidx : (leaderSeq p)[idx]? with
  | none => simp
  | some w =>
    cases hv : getVertex p (leaderRound w) (chooseLeader w) with
    | none => simp [hv]
    | some v => simp [hv, eq_comm]

/-- Readiness criterion for `gpcAnchor`: if `idx < (leaderSeq p).length` and the corresponding
leader vertex is present in `getVertex`, then `gpcAnchor ... p idx` is `some`. -/
theorem isSome_gpcAnchor_of_getVertex {P V : Type*}
    {leaderSeq : P → List ℕ} {chooseLeader : ℕ → P} {leaderRound : ℕ → ℕ}
    {getVertex : P → ℕ → P → Option V} {p : P} {idx : ℕ} (hidx : idx < (leaderSeq p).length)
    {v : V} (hv : getVertex p (leaderRound (leaderSeq p)[idx]) (chooseLeader (leaderSeq p)[idx]) =
      some v) :
    (gpcAnchor leaderSeq chooseLeader leaderRound getVertex p idx).isSome = true := by
  rw [Option.isSome_iff_exists]
  exact ⟨{v}, gpcAnchor_eq_some_iff.2
    ⟨(leaderSeq p)[idx], v, List.getElem?_eq_getElem hidx, hv, rfl⟩⟩

/-- **Separation of Concerns for Uniform GPC Ordering** (`main.tex:344-348`):
combining **Vertex Agreement** (`DagConsistency` or `RatificationConsistency`) from the DAG
construction phase with **Position Agreement** (`LeaderConsistency`) from the GPC ordering phase
yields **Property 2 (`AnchorAgreement`)**. -/
theorem anchorAgreement_of_vertexAgreement_and_leaderConsistency {P V : Type*}
    {s : GPCState P} (chooseLeader : ℕ → P) (leaderRound : ℕ → ℕ)
    (getVertex : P → ℕ → P → Option V)
    (hLC : LeaderConsistency s)
    (hVA : ∀ p q, p ∉ s.faulty → q ∉ s.faulty → ∀ w v₁ v₂,
      getVertex p (leaderRound w) (chooseLeader w) = some v₁ →
      getVertex q (leaderRound w) (chooseLeader w) = some v₂ →
      v₁ = v₂) :
    AnchorAgreement s.faulty (gpcAnchor s.leaderSeq chooseLeader leaderRound getVertex) := by
  refine AnchorAgreement.mk fun p q hp hq idx S₁ S₂ hS₁ hS₂ ↦ ?_
  unfold gpcAnchor at hS₁ hS₂
  have hprefix : s.leaderSeq p <+: s.leaderSeq q ∨ s.leaderSeq q <+: s.leaderSeq p := by
    rcases le_total (s.decidedWave p) (s.decidedWave q) with hle | hle
    · exact Or.inl (hLC p q hp hq hle)
    · exact Or.inr (hLC q p hq hp hle)
  cases hp_idx : (s.leaderSeq p)[idx]? with
  | none => simp [hp_idx] at hS₁
  | some wp =>
    cases hq_idx : (s.leaderSeq q)[idx]? with
    | none => simp [hq_idx] at hS₂
    | some wq =>
      have hw_eq : wp = wq := by
        rcases hprefix with ⟨t, ht⟩ | ⟨t, ht⟩
        · have h1 : (s.leaderSeq p ++ t)[idx]? = some wp := by
            rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hp_idx).1, hp_idx]
          rw [ht, hq_idx, Option.some.injEq] at h1
          exact h1.symm
        · have h1 : (s.leaderSeq q ++ t)[idx]? = some wq := by
            rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hq_idx).1, hq_idx]
          rw [ht, hp_idx, Option.some.injEq] at h1
          exact h1
      subst hw_eq
      rw [hp_idx] at hS₁
      rw [hq_idx] at hS₂
      dsimp only at hS₁ hS₂
      cases hgp : getVertex p (leaderRound wp) (chooseLeader wp) with
      | none => simp [hgp] at hS₁
      | some vp =>
        cases hgq : getVertex q (leaderRound wp) (chooseLeader wp) with
        | none => simp [hgq] at hS₂
        | some vq =>
          rw [hgp, Option.map_some, Option.some.injEq] at hS₁
          rw [hgq, Option.map_some, Option.some.injEq] at hS₂
          have hveq := hVA p q hp hq wp vp vq hgp hgq
          rw [← hS₁, ← hS₂, hveq]

end Papers.arxiv_2407_02167

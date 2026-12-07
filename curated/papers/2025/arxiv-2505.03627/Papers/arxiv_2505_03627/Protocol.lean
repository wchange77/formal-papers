module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor Ryabinin, Alexey Gotsman, Pierre
   Sutra, "Revisiting Lower Bounds for Two-Step Consensus", arXiv:2505.03627,
   https://arxiv.org/abs/2505.03627. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Union
public import Papers.arxiv_2505_03627.Model

/-!
# Optimal Two-Step Consensus Protocol (Figure 1 & Section C.1)

Formalizes the unified consensus protocol of Ryabinin, Gotsman, and Sutra (`main.tex:304-438`,
`725-764`) in both variants:
- **Consensus task** (`isObj = false`): matches `n ≥ max {2e + f, 2f + 1}` (Theorem 1, "if").
- **Consensus object** (`isObj = true`): includes the red lines of Figure 1 and matches
  `n ≥ max {2e + f - 1, 2f + 1}` (Theorem 2, "if").

The protocol integrates a timestamped-heartbeat implementation of the eventual leader election
service `Ω` (`Cslib.Distributed.FailureDetectors.IsEventuallyLeader`) and the Section C.1
`5Δ` slow-path ballot timer.

## Main definitions

* `FastMsg`, `OneBEntry`, `FastLocalState`: message alphabet and per-process state of Figure 1.
* `nextOwnedBallot`, `omegaAlive`, `omegaLeader`: deterministic ballot ownership and `Ω` leader
  election from timestamped heartbeats.
* `chooseProposal`: lines 385–413 of Figure 1 computing the slow-ballot proposal `lval`.
* `fastTaskProtocol`, `fastObjectProtocol`: concrete `TaskProtocol` and `ObjectProtocol` instances.
* `taskLeaderHistory`, `objectLeaderHistory`: `Cslib` leader histories extracted from runs.
-/

public section

namespace Papers.arxiv_2505_03627

open Cslib.Distributed.FailureDetectors

/-! ### Message Alphabet & Local State -/

/-- Message alphabet of the Figure 1 / Section C.1 consensus protocol.
`wakeup` carries a proposed value purely as a slow-path fallback for consensus objects when the
leader has not itself invoked `propose`, and never interacts with fast-ballot (`bal = 0`) voting. -/
inductive FastMsg (P V : Type*) where
  /-- Fast-ballot proposal `Propose(v)` (`main.tex:312`). -/
  | propose (v : V)
  /-- Phase-1a ballot request `1A(b)` (`main.tex:376`, `748`). -/
  | oneA (b : ℕ)
  /-- Phase-1b state reply `1B(b, vbal, val, proposer, decided)` (`main.tex:356`). -/
  | oneB (b : ℕ) (vbal : ℕ) (val : Option V) (proposer : Option P) (decided : Option V)
  /-- Phase-2a slow-ballot proposal `2A(b, v)` (`main.tex:414`). -/
  | twoA (b : ℕ) (v : V)
  /-- Phase-2b vote `2B(b, v)` (`main.tex:325`, `425`). -/
  | twoB (b : ℕ) (v : V)
  /-- Decision notification `Decide(v)` (`main.tex:337`, `343`). -/
  | decide (v : V)
  /-- Timestamped heartbeat for internal `Ω` leader election (`main.tex:728-731`). -/
  | heartbeat (ts : ℕ)
  /-- Object-only slow-path fallback dissemination carrying an invoked proposal value. -/
  | wakeup (v : V)
  deriving DecidableEq

/-- Recorded Phase-1b reply from a process for a slow ballot (`main.tex:382`). -/
structure OneBEntry (P V : Type*) where
  /-- Highest ballot in which the sender cast a vote (`vbal`). -/
  vbal : ℕ
  /-- Value last voted for (`val`). -/
  val : Option V
  /-- Fast-ballot proposer (`proposer`). -/
  proposer : Option P
  /-- Decided value if already decided (`decided`). -/
  decided : Option V
  deriving DecidableEq

/-- Per-process local state of the Figure 1 / Section C.1 protocol. -/
structure FastLocalState (P V : Type*) where
  /-- Current ballot `bal` (initially `0`). -/
  bal : ℕ := 0
  /-- Highest ballot in which this process cast a vote `vbal` (initially `0`). -/
  vbal : ℕ := 0
  /-- Current voted/decided value `val` (initially `none`). -/
  val : Option V := none
  /-- Sender of the fast-ballot `Propose` accepted at `bal = 0` (`proposer`). -/
  proposer : Option P := none
  /-- Initial/invoked value `initial`. -/
  initial : Option V := none
  /-- Decided value `decided` (write-once once `some`). -/
  decided : Option V := none
  /-- Slow-path fallback value known to have been proposed (object liveness). -/
  knownVal : Option V := none
  /-- Whether the task startup `Propose` has been broadcast. -/
  started : Bool := false
  /-- First `1B(b, ...)` received from each process `q` for ballot `b`. -/
  oneBs : ℕ → P → Option (OneBEntry P V) := fun _ _ => none
  /-- Guard ensuring at most one `2A(b, _)` is ever sent per slow ballot `b`. -/
  sent2A : ℕ → Bool := fun _ => false
  /-- Set of processes from which `2B(b, v)` has been received. -/
  twoBs : ℕ → V → P → Bool := fun _ _ _ => false
  /-- Maximum heartbeat timestamp received from each process (for `Ω`). -/
  lastHeard : P → Option ℕ := fun _ => none

/-! ### Process Enumeration, Broadcasts & Ballot Ownership -/

/-- Deterministic enumeration of all processes `Π` induced by `ord : P ≃ Fin |Π|`. -/
@[expose] def allProcs {P : Type*} [Fintype P] (ord : P ≃ Fin (Fintype.card P)) : List P :=
  (List.finRange (Fintype.card P)).map ord.symm

/-- Deterministic enumeration of `Π \ {p}` induced by `ord`. -/
@[expose] def otherProcs {P : Type*} [Fintype P] [DecidableEq P]
    (ord : P ≃ Fin (Fintype.card P)) (p : P) : List P :=
  (allProcs ord).filter fun q => decide (q ≠ p)

/-- Broadcast `msg` to all processes in `Π`. -/
@[expose] def broadcastAll {P V : Type*} [Fintype P]
    (ord : P ≃ Fin (Fintype.card P)) (msg : FastMsg P V) : List (P × FastMsg P V) :=
  (allProcs ord).map fun q => (q, msg)

/-- Broadcast `msg` to all processes in `Π \ {p}`. -/
@[expose] def broadcastOthers {P V : Type*} [Fintype P] [DecidableEq P]
    (ord : P ≃ Fin (Fintype.card P)) (p : P) (msg : FastMsg P V) : List (P × FastMsg P V) :=
  (otherProcs ord p).map fun q => (q, msg)

theorem mem_allProcs {P : Type*} [Fintype P] (ord : P ≃ Fin (Fintype.card P)) (q : P) :
    q ∈ allProcs ord :=
  List.mem_map.mpr ⟨ord q, List.mem_finRange _, ord.symm_apply_apply q⟩

theorem mem_otherProcs_iff {P : Type*} [Fintype P] [DecidableEq P]
    (ord : P ≃ Fin (Fintype.card P)) (p q : P) :
    q ∈ otherProcs ord p ↔ q ≠ p := by
  simp [otherProcs, mem_allProcs]

theorem mem_broadcastAll_iff {P V : Type*} [Fintype P]
    (ord : P ≃ Fin (Fintype.card P)) (msg : FastMsg P V) (pair : P × FastMsg P V) :
    pair ∈ broadcastAll ord msg ↔ pair.2 = msg := by
  constructor
  · intro h; obtain ⟨q, _, hq⟩ := List.mem_map.mp h; rw [← hq]
  · intro h
    exact List.mem_map.mpr ⟨pair.1, mem_allProcs ord pair.1, by cases pair; exact congrArg _ h.symm⟩

theorem mem_broadcastOthers_iff {P V : Type*} [Fintype P] [DecidableEq P]
    (ord : P ≃ Fin (Fintype.card P)) (p : P) (msg : FastMsg P V) (pair : P × FastMsg P V) :
    pair ∈ broadcastOthers ord p msg ↔ pair.1 ≠ p ∧ pair.2 = msg := by
  constructor
  · intro h
    obtain ⟨q, hq, heq⟩ := List.mem_map.mp h
    rw [← heq]; exact ⟨(mem_otherProcs_iff ord p q).mp hq, rfl⟩
  · rintro ⟨hne, hmsg⟩
    exact List.mem_map.mpr ⟨pair.1, (mem_otherProcs_iff ord p pair.1).mpr hne,
      by cases pair; exact congrArg _ hmsg.symm⟩

/-- Next slow ballot strictly greater than `curBal` owned by process `p` (`b ≡ ord p (mod n)`,
`main.tex:374`, `747`). -/
@[expose] def nextOwnedBallot {P : Type*} [Fintype P]
    (ord : P ≃ Fin (Fintype.card P)) (p : P) (curBal : ℕ) : ℕ :=
  (curBal / Fintype.card P + 1) * Fintype.card P + (ord p).1

theorem lt_nextOwnedBallot {P : Type*} [Fintype P]
    (ord : P ≃ Fin (Fintype.card P)) (p : P) (curBal : ℕ) :
    curBal < nextOwnedBallot ord p curBal := by
  unfold nextOwnedBallot
  have hn : 0 < Fintype.card P := Fintype.card_pos_iff.mpr ⟨p⟩
  have hmod : curBal % Fintype.card P < Fintype.card P := Nat.mod_lt curBal hn
  have hdm : Fintype.card P * (curBal / Fintype.card P) + curBal % Fintype.card P = curBal :=
    Nat.div_add_mod curBal (Fintype.card P)
  have hmul : (curBal / Fintype.card P + 1) * Fintype.card P =
      Fintype.card P * (curBal / Fintype.card P) + Fintype.card P := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
  omega

theorem nextOwnedBallot_pos {P : Type*} [Fintype P]
    (ord : P ≃ Fin (Fintype.card P)) (p : P) (curBal : ℕ) :
    0 < nextOwnedBallot ord p curBal :=
  Nat.lt_of_le_of_lt (Nat.zero_le curBal) (lt_nextOwnedBallot ord p curBal)

theorem nextOwnedBallot_mod {P : Type*} [Fintype P]
    (ord : P ≃ Fin (Fintype.card P)) (p : P) (curBal : ℕ) :
    nextOwnedBallot ord p curBal % Fintype.card P = (ord p).1 := by
  unfold nextOwnedBallot
  rw [Nat.mul_add_mod_of_lt (ord p).2]

theorem ballotOwner_unique {P : Type*} [Fintype P]
    (ord : P ≃ Fin (Fintype.card P)) {b : ℕ} {p q : P}
    (hp : b % Fintype.card P = (ord p).1) (hq : b % Fintype.card P = (ord q).1) : p = q :=
  ord.injective (Fin.ext (hp.symm.trans hq))

/-! ### Internal Heartbeat `Ω` Leader Election -/

/-- Set of processes considered alive by `p` at time `t`: always includes `p` itself and every `q`
from which a heartbeat with timestamp `t₀` satisfying `t ≤ t₀ + 2 * Δ` has been received. -/
@[expose] def omegaAlive {P : Type*} [Fintype P] [DecidableEq P]
    (Δ : ℕ) (p : P) (t : ℕ) (lastHeard : P → Option ℕ) : Finset P :=
  Finset.univ.filter fun q =>
    (decide (q = p) ||
      match lastHeard q with
      | some t0 => decide (t ≤ t0 + 2 * Δ)
      | none => false) = true

theorem mem_omegaAlive_iff {P : Type*} [Fintype P] [DecidableEq P]
    {Δ t : ℕ} {p q : P} {lastHeard : P → Option ℕ} :
    q ∈ omegaAlive Δ p t lastHeard ↔
      q = p ∨ ∃ t0, lastHeard q = some t0 ∧ t ≤ t0 + 2 * Δ := by
  simp only [omegaAlive, Finset.mem_filter, Finset.mem_univ, true_and, Bool.or_eq_true,
    decide_eq_true_eq]
  cases lh : lastHeard q with
  | none => simp
  | some t0 => simp

/-- Local `Ω` leader output at process `p` at time `t`: the process in `omegaAlive` with minimum
index under `ord` (`main.tex:728-731`). -/
@[expose] def omegaLeader {P : Type*} [Fintype P] [DecidableEq P]
    (ord : P ≃ Fin (Fintype.card P)) (Δ : ℕ) (p : P) (t : ℕ) (lastHeard : P → Option ℕ) : P :=
  let alive := omegaAlive Δ p t lastHeard
  have hne : (alive.image ord).Nonempty :=
    ⟨ord p, Finset.mem_image.mpr ⟨p, by simp [alive, omegaAlive], rfl⟩⟩
  ord.symm ((alive.image ord).min' hne)

theorem omegaLeader_eq_of_alive_eq {P : Type*} [Fintype P] [DecidableEq P]
    (ord : P ≃ Fin (Fintype.card P)) {Δ t : ℕ} {p : P} {lh : P → Option ℕ}
    {S : Finset P} (hS : S.Nonempty) (heq : omegaAlive Δ p t lh = S) :
    omegaLeader ord Δ p t lh = ord.symm ((S.image ord).min' (hS.image ord)) := by
  unfold omegaLeader
  simp only [heq]

/-! ### Slow-Ballot Proposal Selection (`chooseProposal`, Figure 1 lines 385–413) -/

/-- Set of processes `Q` from which `st` has recorded a `1B(b, ...)` reply. -/
@[expose] def oneBQuorum {P V : Type*} [Fintype P]
    (st : FastLocalState P V) (b : ℕ) : Finset P :=
  Finset.univ.filter fun q => (st.oneBs b q).isSome

@[simp]
theorem mem_oneBQuorum_iff {P V : Type*} [Fintype P]
    {st : FastLocalState P V} {b : ℕ} {q : P} :
    q ∈ oneBQuorum st b ↔ (st.oneBs b q).isSome = true := by
  simp [oneBQuorum]

/-- Set of processes `P` from which `st` has recorded a `2B(b, v)` vote. -/
@[expose] def twoBVoters {P V : Type*} [Fintype P]
    (st : FastLocalState P V) (b : ℕ) (v : V) : Finset P :=
  Finset.univ.filter fun q => st.twoBs b v q

@[simp]
theorem mem_twoBVoters_iff {P V : Type*} [Fintype P]
    {st : FastLocalState P V} {b : ℕ} {v : V} {q : P} :
    q ∈ twoBVoters st b v ↔ st.twoBs b v q = true := by
  simp [twoBVoters]

/-- Set of values appearing in `decided` fields across `Q` (line 390). -/
@[expose] def decidedValsIn {P V : Type*} [DecidableEq V]
    (Q : Finset P) (entry : P → Option (OneBEntry P V)) : Finset V :=
  Q.biUnion fun q =>
    match entry q with
    | some r => match r.decided with | some v => {v} | none => ∅
    | none => ∅

/-- Maximum `vbal` across `Q` (`bmax`, line 386). -/
@[expose] def maxVBalIn {P V : Type*} (Q : Finset P) (entry : P → Option (OneBEntry P V)) : ℕ :=
  Q.sup fun q => match entry q with | some r => r.vbal | none => 0

theorem maxVBalIn_eq_sup {P V : Type*} (Q : Finset P) (entry : P → Option (OneBEntry P V)) :
    maxVBalIn Q entry = Q.sup (fun q => match entry q with | some r => r.vbal | none => 0) := rfl

/-- Set of values in `Q` with `vbal = bmax` (line 397). -/
@[expose] def maxVBalValsIn {P V : Type*} [DecidableEq V]
    (Q : Finset P) (entry : P → Option (OneBEntry P V)) (bmax : ℕ) : Finset V :=
  Q.biUnion fun q =>
    match entry q with
    | some r => if r.vbal = bmax then match r.val with | some v => {v} | none => ∅ else ∅
    | none => ∅

/-- Filtered fast-ballot voter set `R = {q ∈ Q | proposer_q ∉ Q}` (line 388). -/
@[expose] def filteredFastSet {P V : Type*} [DecidableEq P]
    (Q : Finset P) (entry : P → Option (OneBEntry P V)) : Finset P :=
  Q.filter fun q =>
    (match entry q with
    | some r => match r.proposer with | some pr => decide (pr ∉ Q) | none => false
    | none => false) = true

/-- Number of voters in `R` voting for `v`. -/
@[expose] def fastVoteCount {P V : Type*} [DecidableEq P] [DecidableEq V]
    (Q : Finset P) (entry : P → Option (OneBEntry P V)) (v : V) : ℕ :=
  ((filteredFastSet Q entry).filter fun q =>
    (match entry q with | some r => decide (r.val = some v) | none => false) = true).card

/-- Distinct values voted for by processes in `R`. -/
@[expose] def fastValsIn {P V : Type*} [DecidableEq P] [DecidableEq V]
    (Q : Finset P) (entry : P → Option (OneBEntry P V)) : Finset V :=
  (filteredFastSet Q entry).biUnion fun q =>
    match entry q with
    | some r => match r.val with | some v => {v} | none => ∅
    | none => ∅

/-- **Proposal Selection (`main.tex:385-413`)**: Given a `1B` quorum `Q`, recorded replies `entry`,
and local `initial`/`knownVal`, computes the slow-ballot proposal `lval` according to Figure 1
lines 390–413. -/
@[expose] def chooseProposal {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (isObj : Bool) (f e : ℕ) (Q : Finset P) (entry : P → Option (OneBEntry P V))
    (initial knownVal : Option V) : Option V :=
  let n := Fintype.card P
  let decVals := decidedValsIn Q entry
  if hdec : decVals.Nonempty then
    some (decVals.max' hdec)
  else
    let bmax := maxVBalIn Q entry
    if 0 < bmax then
      let maxVals := maxVBalValsIn Q entry bmax
      if hmv : maxVals.Nonempty then some (maxVals.max' hmv)
      else if isObj then initial.or knownVal else initial
    else
      let rVals := fastValsIn Q entry
      let gtVals := rVals.filter fun v => n - f - e < fastVoteCount Q entry v
      if hgt : gtVals.Nonempty then
        some (gtVals.max' hgt)
      else
        let eqVals := rVals.filter fun v => fastVoteCount Q entry v = n - f - e
        if heq : eqVals.Nonempty then
          some (eqVals.max' heq)
        else if isObj then
          initial.or knownVal
        else
          initial

/-! ### Specification Helpers for `chooseProposal` -/

theorem mem_decidedValsIn_iff {P V : Type*} [DecidableEq V]
    {Q : Finset P} {entry : P → Option (OneBEntry P V)} {v : V} :
    v ∈ decidedValsIn Q entry ↔ ∃ q ∈ Q, ∃ r, entry q = some r ∧ r.decided = some v := by
  simp only [decidedValsIn, Finset.mem_biUnion]
  constructor
  · rintro ⟨q, hq, hv⟩
    cases he : entry q with
    | none => simp [he] at hv
    | some r =>
      simp only [he] at hv
      cases hd : r.decided with
      | none => simp [hd] at hv
      | some w =>
        simp only [hd, Finset.mem_singleton] at hv
        exact ⟨q, hq, r, he, hv ▸ hd⟩
  · rintro ⟨q, hq, r, he, hd⟩
    exact ⟨q, hq, by simp [he, hd]⟩

theorem mem_maxVBalValsIn_iff {P V : Type*} [DecidableEq V]
    {Q : Finset P} {entry : P → Option (OneBEntry P V)} {bmax : ℕ} {v : V} :
    v ∈ maxVBalValsIn Q entry bmax ↔
      ∃ q ∈ Q, ∃ r, entry q = some r ∧ r.vbal = bmax ∧ r.val = some v := by
  simp only [maxVBalValsIn, Finset.mem_biUnion]
  constructor
  · rintro ⟨q, hq, hv⟩
    cases he : entry q with
    | none => simp [he] at hv
    | some r =>
      simp only [he] at hv
      by_cases hb : r.vbal = bmax
      · simp only [hb, ↓reduceIte] at hv
        cases hval : r.val with
        | none => simp [hval] at hv
        | some w =>
          simp only [hval, Finset.mem_singleton] at hv
          exact ⟨q, hq, r, he, hb, hv ▸ hval⟩
      · simp [hb] at hv
  · rintro ⟨q, hq, r, he, hb, hval⟩
    exact ⟨q, hq, by simp [he, hb, hval]⟩

theorem mem_filteredFastSet_iff {P V : Type*} [DecidableEq P]
    {Q : Finset P} {entry : P → Option (OneBEntry P V)} {q : P} :
    q ∈ filteredFastSet Q entry ↔
      q ∈ Q ∧ ∃ r pr, entry q = some r ∧ r.proposer = some pr ∧ pr ∉ Q := by
  simp only [filteredFastSet, Finset.mem_filter]
  constructor
  · rintro ⟨hq, h⟩
    cases he : entry q with
    | none => simp [he] at h
    | some r =>
      simp only [he] at h
      cases hp : r.proposer with
      | none => simp [hp] at h
      | some pr => simp only [hp] at h; exact ⟨hq, r, pr, rfl, hp, of_decide_eq_true h⟩
  · rintro ⟨hq, r, pr, he, hp, hnot⟩
    exact ⟨hq, by simp [he, hp, hnot]⟩

theorem mem_fastValsIn_iff {P V : Type*} [DecidableEq P] [DecidableEq V]
    {Q : Finset P} {entry : P → Option (OneBEntry P V)} {v : V} :
    v ∈ fastValsIn Q entry ↔
      ∃ q ∈ filteredFastSet Q entry, ∃ r, entry q = some r ∧ r.val = some v := by
  simp only [fastValsIn, Finset.mem_biUnion]
  constructor
  · rintro ⟨q, hq, hv⟩
    cases he : entry q with
    | none => simp [he] at hv
    | some r =>
      simp only [he] at hv
      cases hval : r.val with
      | none => simp [hval] at hv
      | some w =>
        simp only [hval, Finset.mem_singleton] at hv
        exact ⟨q, hq, r, he, hv ▸ hval⟩
  · rintro ⟨q, hq, r, he, hval⟩
    exact ⟨q, hq, by simp [he, hval]⟩

theorem chooseProposal_isSome_of_fallback {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (isObj : Bool) (f e : ℕ) (Q : Finset P) (entry : P → Option (OneBEntry P V))
    (initial knownVal : Option V)
    (hfb : (if isObj then initial.or knownVal else initial).isSome) :
    (chooseProposal isObj f e Q entry initial knownVal).isSome := by
  unfold chooseProposal
  by_cases hdec : (decidedValsIn Q entry).Nonempty
  · simp [hdec]
  · simp only [hdec, ↓reduceDIte]
    by_cases hb : 0 < maxVBalIn Q entry
    · simp only [hb, ↓reduceIte]
      by_cases hmv : (maxVBalValsIn Q entry (maxVBalIn Q entry)).Nonempty
      · simp [hmv]
      · simp only [hmv, ↓reduceDIte]; exact hfb
    · simp only [hb, ↓reduceIte]
      by_cases hgt : ((fastValsIn Q entry).filter
          fun v => Fintype.card P - f - e < fastVoteCount Q entry v).Nonempty
      · simp [hgt]
      · simp only [hgt, ↓reduceDIte]
        by_cases heq : ((fastValsIn Q entry).filter
            fun v => fastVoteCount Q entry v = Fintype.card P - f - e).Nonempty
        · simp [heq]
        · simp only [heq, ↓reduceDIte]; exact hfb

theorem chooseProposal_of_decided_nonempty {P V : Type*} [Fintype P] [DecidableEq P]
    [LinearOrder V] (isObj : Bool) (f e : ℕ) (Q : Finset P)
    (entry : P → Option (OneBEntry P V)) (initial knownVal : Option V)
    (hdec : (decidedValsIn Q entry).Nonempty) :
    chooseProposal isObj f e Q entry initial knownVal =
      some ((decidedValsIn Q entry).max' hdec) := by
  simp [chooseProposal, hdec]

theorem chooseProposal_of_maxVBal_pos {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (isObj : Bool) (f e : ℕ) (Q : Finset P) (entry : P → Option (OneBEntry P V))
    (initial knownVal : Option V) (hdec : ¬ (decidedValsIn Q entry).Nonempty)
    (hb : 0 < maxVBalIn Q entry) :
    chooseProposal isObj f e Q entry initial knownVal =
      if hmv : (maxVBalValsIn Q entry (maxVBalIn Q entry)).Nonempty then
        some ((maxVBalValsIn Q entry (maxVBalIn Q entry)).max' hmv)
      else if isObj then initial.or knownVal else initial := by
  simp [chooseProposal, hdec, hb]

theorem chooseProposal_of_maxVBal_zero {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (isObj : Bool) (f e : ℕ) (Q : Finset P) (entry : P → Option (OneBEntry P V))
    (initial knownVal : Option V) (hdec : ¬ (decidedValsIn Q entry).Nonempty)
    (hb : ¬ (0 < maxVBalIn Q entry)) :
    chooseProposal isObj f e Q entry initial knownVal =
      let n := Fintype.card P
      let rVals := fastValsIn Q entry
      let gtVals := rVals.filter fun v => n - f - e < fastVoteCount Q entry v
      if hgt : gtVals.Nonempty then some (gtVals.max' hgt)
      else
        let eqVals := rVals.filter fun v => fastVoteCount Q entry v = n - f - e
        if heq : eqVals.Nonempty then some (eqVals.max' heq)
        else if isObj then initial.or knownVal else initial := by
  simp [chooseProposal, hdec, hb]

/-! ### Unified Event Handlers (`fastOnRecv`, `fastOnTick`, `fastOnPropose`) -/

/-- Unified message-receive handler of Figure 1 (`main.tex:321-428`). -/
@[expose] def fastOnRecv {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (isObj : Bool) (ord : P ≃ Fin (Fintype.card P)) (f e : ℕ)
    (p : P) (_t : ℕ) (src : P) (msg : FastMsg P V) (st : FastLocalState P V) :
    StepOut P (FastLocalState P V) (FastMsg P V) V :=
  let n := Fintype.card P
  match msg with
  | .propose v =>
    -- Figure 1 lines 321–326: accept fast-ballot proposal if `bal = 0`, `val = ⊥`, and value guard
    let valOk : Bool :=
      match st.initial with
      | none => true
      | some v0 => if isObj then decide (v = v0) else decide (v0 ≤ v)
    if st.bal = 0 ∧ st.val.isNone ∧ valOk then
      { nextState := { st with val := some v, proposer := some src }
        outgoing := [(src, .twoB 0 v)]
        decideVal := none }
    else
      { nextState := st, outgoing := [], decideVal := none }
  | .twoB b v =>
    -- Figure 1 lines 330–339: collect `2B(b, v)` votes and decide when quorum threshold met
    let twoBs' : ℕ → V → P → Bool := fun b' v' q =>
      if b' = b ∧ v' = v ∧ q = src then true else st.twoBs b' v' q
    let st1 : FastLocalState P V := { st with twoBs := twoBs' }
    let voters := twoBVoters st1 b v
    let fastCond : Prop :=
      b = 0 ∧ st.bal = 0 ∧ st.initial = some v ∧ n - e ≤ (insert p voters).card ∧
        (st.val = none ∨ st.val = some v)
    let slowCond : Prop := 0 < b ∧ n - f ≤ voters.card
    if st.decided.isNone ∧ (fastCond ∨ slowCond) then
      { nextState := { st1 with val := some v, decided := some v }
        outgoing := broadcastOthers ord p (.decide v)
        decideVal := some v }
    else
      { nextState := st1, outgoing := [], decideVal := none }
  | .decide v =>
    -- Figure 1 lines 343–347 (with one-time relay on first receipt for termination)
    if st.decided.isNone then
      { nextState := { st with val := some v, decided := some v }
        outgoing := broadcastOthers ord p (.decide v)
        decideVal := some v }
    else
      { nextState := st, outgoing := [], decideVal := none }
  | .oneA b =>
    -- Figure 1 lines 351–358: join strictly higher ballot and reply with `1B`
    if st.bal < b then
      { nextState := { st with bal := b }
        outgoing := [(src, .oneB b st.vbal st.val st.proposer st.decided)]
        decideVal := none }
    else
      { nextState := st, outgoing := [], decideVal := none }
  | .oneB b vbal_q val_q prop_q dec_q =>
    -- Figure 1 lines 382–416: record first `1B(b)` per sender; at `|Q| = n - f`, send `2A`
    let oneBs' : ℕ → P → Option (OneBEntry P V) :=
      if (st.oneBs b src).isNone then
        fun b' q => if b' = b ∧ q = src then some ⟨vbal_q, val_q, prop_q, dec_q⟩ else st.oneBs b' q
      else
        st.oneBs
    let st1 : FastLocalState P V := { st with oneBs := oneBs' }
    let Q := oneBQuorum st1 b
    if 0 < b ∧ b % n = (ord p).1 ∧ !st.sent2A b ∧ Q.card = n - f then
      match chooseProposal isObj f e Q (oneBs' b) st.initial st.knownVal with
      | some v =>
        let sent2A' : ℕ → Bool := fun b' => if b' = b then true else st.sent2A b'
        { nextState := { st1 with sent2A := sent2A' }
          outgoing := broadcastAll ord (.twoA b v)
          decideVal := none }
      | none =>
        { nextState := st1, outgoing := [], decideVal := none }
    else
      { nextState := st1, outgoing := [], decideVal := none }
  | .twoA b v =>
    -- Figure 1 lines 420–427: vote for `2A(b, v)` when `bal ≤ b`
    if st.bal ≤ b ∧ 0 < b then
      { nextState := { st with val := some v, bal := b, vbal := b }
        outgoing := [(src, .twoB b v)]
        decideVal := none }
    else
      { nextState := st, outgoing := [], decideVal := none }
  | .heartbeat ts =>
    -- Timestamped heartbeat update for internal `Ω`
    let prev := (st.lastHeard src).getD 0
    let lh' : P → Option ℕ := Function.update st.lastHeard src (some (max prev ts))
    { nextState := { st with lastHeard := lh' }, outgoing := [], decideVal := none }
  | .wakeup v =>
    -- Object slow-path fallback value dissemination (never modifies `bal`/`val`/`initial`)
    { nextState := { st with knownVal := st.knownVal.or (some v) }
      outgoing := []
      decideVal := none }

theorem fastOnRecv_propose {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (isObj : Bool) (ord : P ≃ Fin (Fintype.card P)) (f e : ℕ)
    (p : P) (t : ℕ) (src : P) (v : V) (st : FastLocalState P V) :
    fastOnRecv isObj ord f e p t src (.propose v) st =
      let valOk : Bool :=
        match st.initial with
        | none => true
        | some v0 => if isObj then decide (v = v0) else decide (v0 ≤ v)
      if st.bal = 0 ∧ st.val.isNone ∧ valOk then
        { nextState := { st with val := some v, proposer := some src }
          outgoing := [(src, .twoB 0 v)]
          decideVal := none }
      else
        { nextState := st, outgoing := [], decideVal := none } := rfl

theorem fastOnRecv_twoB {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (isObj : Bool) (ord : P ≃ Fin (Fintype.card P)) (f e : ℕ)
    (p : P) (t : ℕ) (src : P) (b : ℕ) (v : V) (st : FastLocalState P V) :
    fastOnRecv isObj ord f e p t src (.twoB b v) st =
      let n := Fintype.card P
      let twoBs' : ℕ → V → P → Bool := fun b' v' q =>
        if b' = b ∧ v' = v ∧ q = src then true else st.twoBs b' v' q
      let st1 : FastLocalState P V := { st with twoBs := twoBs' }
      let voters := twoBVoters st1 b v
      let fastCond : Prop :=
        b = 0 ∧ st.bal = 0 ∧ st.initial = some v ∧ n - e ≤ (insert p voters).card ∧
          (st.val = none ∨ st.val = some v)
      let slowCond : Prop := 0 < b ∧ n - f ≤ voters.card
      if st.decided.isNone ∧ (fastCond ∨ slowCond) then
        { nextState := { st1 with val := some v, decided := some v }
          outgoing := broadcastOthers ord p (.decide v)
          decideVal := some v }
      else
        { nextState := st1, outgoing := [], decideVal := none } := rfl

theorem fastOnRecv_decide {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (isObj : Bool) (ord : P ≃ Fin (Fintype.card P)) (f e : ℕ)
    (p : P) (t : ℕ) (src : P) (v : V) (st : FastLocalState P V) :
    fastOnRecv isObj ord f e p t src (.decide v) st =
      if st.decided.isNone then
        { nextState := { st with val := some v, decided := some v }
          outgoing := broadcastOthers ord p (.decide v)
          decideVal := some v }
      else
        { nextState := st, outgoing := [], decideVal := none } := rfl

theorem fastOnRecv_oneA {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (isObj : Bool) (ord : P ≃ Fin (Fintype.card P)) (f e : ℕ)
    (p : P) (t : ℕ) (src : P) (b : ℕ) (st : FastLocalState P V) :
    fastOnRecv isObj ord f e p t src (.oneA b) st =
      if st.bal < b then
        { nextState := { st with bal := b }
          outgoing := [(src, .oneB b st.vbal st.val st.proposer st.decided)]
          decideVal := none }
      else
        { nextState := st, outgoing := [], decideVal := none } := rfl

theorem fastOnRecv_oneB {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (isObj : Bool) (ord : P ≃ Fin (Fintype.card P)) (f e : ℕ)
    (p : P) (t : ℕ) (src : P) (b vbal_q : ℕ) (val_q : Option V) (prop_q : Option P)
    (dec_q : Option V) (st : FastLocalState P V) :
    fastOnRecv isObj ord f e p t src (.oneB b vbal_q val_q prop_q dec_q) st =
      let n := Fintype.card P
      let oneBs' : ℕ → P → Option (OneBEntry P V) :=
        if (st.oneBs b src).isNone then
          fun b' q =>
            if b' = b ∧ q = src then some ⟨vbal_q, val_q, prop_q, dec_q⟩ else st.oneBs b' q
        else
          st.oneBs
      let st1 : FastLocalState P V := { st with oneBs := oneBs' }
      let Q := oneBQuorum st1 b
      if 0 < b ∧ b % n = (ord p).1 ∧ !st.sent2A b ∧ Q.card = n - f then
        match chooseProposal isObj f e Q (oneBs' b) st.initial st.knownVal with
        | some v =>
          let sent2A' : ℕ → Bool := fun b' => if b' = b then true else st.sent2A b'
          { nextState := { st1 with sent2A := sent2A' }
            outgoing := broadcastAll ord (.twoA b v)
            decideVal := none }
        | none =>
          { nextState := st1, outgoing := [], decideVal := none }
      else
        { nextState := st1, outgoing := [], decideVal := none } := rfl

theorem fastOnRecv_twoA {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (isObj : Bool) (ord : P ≃ Fin (Fintype.card P)) (f e : ℕ)
    (p : P) (t : ℕ) (src : P) (b : ℕ) (v : V) (st : FastLocalState P V) :
    fastOnRecv isObj ord f e p t src (.twoA b v) st =
      if st.bal ≤ b ∧ 0 < b then
        { nextState := { st with val := some v, bal := b, vbal := b }
          outgoing := [(src, .twoB b v)]
          decideVal := none }
      else
        { nextState := st, outgoing := [], decideVal := none } := rfl

theorem fastOnRecv_heartbeat {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (isObj : Bool) (ord : P ≃ Fin (Fintype.card P)) (f e : ℕ)
    (p : P) (t : ℕ) (src : P) (ts : ℕ) (st : FastLocalState P V) :
    fastOnRecv isObj ord f e p t src (.heartbeat ts) st =
      let prev := (st.lastHeard src).getD 0
      let lh' : P → Option ℕ := Function.update st.lastHeard src (some (max prev ts))
      { nextState := { st with lastHeard := lh' }, outgoing := [], decideVal := none } := rfl

theorem fastOnRecv_wakeup {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (isObj : Bool) (ord : P ≃ Fin (Fintype.card P)) (f e : ℕ)
    (p : P) (t : ℕ) (src : P) (v : V) (st : FastLocalState P V) :
    fastOnRecv isObj ord f e p t src (.wakeup v) st =
      { nextState := { st with knownVal := st.knownVal.or (some v) }
        outgoing := []
        decideVal := none } := rfl

/-- Unified clock-tick handler: task startup broadcast (`t = 0`), internal `Ω` heartbeats
(`t ≥ 2 * Δ`), and Section C.1 slow-path ballot timer (`t = 2 * Δ + 5 * k * Δ`). -/
@[expose] def fastOnTick {P V : Type*} [Fintype P] [DecidableEq P]
    (isObj : Bool) (ord : P ≃ Fin (Fintype.card P)) (Δ e : ℕ)
    (p : P) (t : ℕ) (st : FastLocalState P V) :
    StepOut P (FastLocalState P V) (FastMsg P V) V :=
  let n := Fintype.card P
  if !isObj ∧ !st.started then
    let st1 : FastLocalState P V := { st with started := true }
    match st.initial with
    | some v =>
      let propMsgs := broadcastOthers ord p (.propose v)
      if st.bal = 0 ∧ st.val.isNone ∧ st.decided.isNone ∧ n - e ≤ 1 then
        { nextState := { st1 with val := some v, decided := some v }
          outgoing := propMsgs ++ broadcastOthers ord p (.decide v)
          decideVal := some v }
      else
        { nextState := st1, outgoing := propMsgs, decideVal := none }
    | none =>
      { nextState := st1, outgoing := [], decideVal := none }
  else if 2 * Δ ≤ t then
    let hbMsgs := broadcastOthers ord p (.heartbeat t)
    if st.decided.isNone ∧ (t - 2 * Δ) % (5 * Δ) = 0 ∧
        omegaLeader ord Δ p t st.lastHeard = p then
      let b := nextOwnedBallot ord p st.bal
      { nextState := st
        outgoing := hbMsgs ++ broadcastAll ord (.oneA b)
        decideVal := none }
    else
      { nextState := st, outgoing := hbMsgs, decideVal := none }
  else
    { nextState := st, outgoing := [], decideVal := none }

theorem fastOnTick_task_not_started {P V : Type*} [Fintype P] [DecidableEq P]
    (ord : P ≃ Fin (Fintype.card P)) (Δ e : ℕ) (p : P) (t : ℕ) (st : FastLocalState P V)
    (hst : st.started = false) :
    fastOnTick false ord Δ e p t st =
      let st1 : FastLocalState P V := { st with started := true }
      match st.initial with
      | some v =>
        let propMsgs := broadcastOthers ord p (.propose v)
        if st.bal = 0 ∧ st.val.isNone ∧ st.decided.isNone ∧ Fintype.card P - e ≤ 1 then
          { nextState := { st1 with val := some v, decided := some v }
            outgoing := propMsgs ++ broadcastOthers ord p (.decide v)
            decideVal := some v }
        else
          { nextState := st1, outgoing := propMsgs, decideVal := none }
      | none =>
        { nextState := st1, outgoing := [], decideVal := none } := by
  simp [fastOnTick, hst]

theorem fastOnTick_of_not_start {P V : Type*} [Fintype P] [DecidableEq P]
    (isObj : Bool) (ord : P ≃ Fin (Fintype.card P)) (Δ e : ℕ) (p : P) (t : ℕ)
    (st : FastLocalState P V) (hns : ¬ (!isObj ∧ !st.started)) :
    fastOnTick isObj ord Δ e p t st =
      if 2 * Δ ≤ t then
        let hbMsgs := broadcastOthers ord p (.heartbeat t)
        if st.decided.isNone ∧ (t - 2 * Δ) % (5 * Δ) = 0 ∧
            omegaLeader ord Δ p t st.lastHeard = p then
          let b := nextOwnedBallot ord p st.bal
          { nextState := st
            outgoing := hbMsgs ++ broadcastAll ord (.oneA b)
            decideVal := none }
        else
          { nextState := st, outgoing := hbMsgs, decideVal := none }
      else
        { nextState := st, outgoing := [], decideVal := none } := by
  simp only [fastOnTick, hns, ↓reduceIte]

theorem fastOnTick_true {P V : Type*} [Fintype P] [DecidableEq P]
    (ord : P ≃ Fin (Fintype.card P)) (Δ e : ℕ) (p : P) (t : ℕ) (st : FastLocalState P V) :
    fastOnTick true ord Δ e p t st =
      if 2 * Δ ≤ t then
        let hbMsgs := broadcastOthers ord p (.heartbeat t)
        if st.decided.isNone ∧ (t - 2 * Δ) % (5 * Δ) = 0 ∧
            omegaLeader ord Δ p t st.lastHeard = p then
          let b := nextOwnedBallot ord p st.bal
          { nextState := st
            outgoing := hbMsgs ++ broadcastAll ord (.oneA b)
            decideVal := none }
        else
          { nextState := st, outgoing := hbMsgs, decideVal := none }
      else
        { nextState := st, outgoing := [], decideVal := none } := rfl

theorem fastOnTick_lt_two_mul {P V : Type*} [Fintype P] [DecidableEq P]
    (isObj : Bool) (ord : P ≃ Fin (Fintype.card P)) (Δ e : ℕ) (p : P) (t : ℕ)
    (st : FastLocalState P V) (hns : ¬ (!isObj ∧ !st.started)) (hlt : t < 2 * Δ) :
    fastOnTick isObj ord Δ e p t st =
      { nextState := st, outgoing := [], decideVal := none } := by
  rw [fastOnTick_of_not_start isObj ord Δ e p t st hns, ite_eq_right_iff]
  intro hge; exact False.elim (Nat.not_le.mpr hlt hge)

/-- Consensus-object `propose(v)` invocation handler (Figure 1 lines 304–317 plus slow-path
fallback `wakeup(v)`). -/
@[expose] def fastOnPropose {P V : Type*} [Fintype P] [DecidableEq P]
    (ord : P ≃ Fin (Fintype.card P)) (e : ℕ)
    (p : P) (_t : ℕ) (v : V) (st : FastLocalState P V) :
    StepOut P (FastLocalState P V) (FastMsg P V) V :=
  let n := Fintype.card P
  let stK : FastLocalState P V := { st with knownVal := st.knownVal.or (some v) }
  let wakeMsgs := broadcastOthers ord p (.wakeup v)
  if st.val.isNone then
    let stI : FastLocalState P V := { stK with initial := some v }
    let propMsgs := broadcastOthers ord p (.propose v)
    if st.bal = 0 ∧ st.decided.isNone ∧ n - e ≤ 1 then
      { nextState := { stI with val := some v, decided := some v }
        outgoing := propMsgs ++ wakeMsgs ++ broadcastOthers ord p (.decide v)
        decideVal := some v }
    else
      { nextState := stI, outgoing := propMsgs ++ wakeMsgs, decideVal := none }
  else
    { nextState := stK, outgoing := wakeMsgs, decideVal := st.decided }

theorem fastOnPropose_of_val_none {P V : Type*} [Fintype P] [DecidableEq P]
    (ord : P ≃ Fin (Fintype.card P)) (e : ℕ) (p : P) (t : ℕ) (v : V) (st : FastLocalState P V)
    (hv : st.val = none) :
    fastOnPropose ord e p t v st =
      let stI : FastLocalState P V :=
        { st with knownVal := st.knownVal.or (some v), initial := some v }
      let propMsgs := broadcastOthers ord p (.propose v)
      let wakeMsgs := broadcastOthers ord p (.wakeup v)
      if st.bal = 0 ∧ st.decided.isNone ∧ Fintype.card P - e ≤ 1 then
        { nextState := { stI with val := some v, decided := some v }
          outgoing := propMsgs ++ wakeMsgs ++ broadcastOthers ord p (.decide v)
          decideVal := some v }
      else
        { nextState := stI, outgoing := propMsgs ++ wakeMsgs, decideVal := none } := by
  simp [fastOnPropose, hv]

theorem fastOnPropose_of_val_some {P V : Type*} [Fintype P] [DecidableEq P]
    (ord : P ≃ Fin (Fintype.card P)) (e : ℕ) (p : P) (t : ℕ) (v w : V) (st : FastLocalState P V)
    (hv : st.val = some w) :
    fastOnPropose ord e p t v st =
      { nextState := { st with knownVal := st.knownVal.or (some v) }
        outgoing := broadcastOthers ord p (.wakeup v)
        decideVal := st.decided } := by
  simp [fastOnPropose, hv]

/-! ### Concrete Protocol Instances & Leader Histories -/

/-- **Figure 1 Consensus Task Protocol** (`main.tex:304-438`, black lines only): implements an
`f`-resilient `e`-two-step consensus task whenever `max (2 * e + f) (2 * f + 1) ≤ |Π|`. -/
@[expose, simps] def fastTaskProtocol {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (ord : P ≃ Fin (Fintype.card P)) (Δ f e : ℕ) :
    TaskProtocol P V (FastLocalState P V) (FastMsg P V) where
  init _p v := { initial := some v, knownVal := some v }
  onRecv := fastOnRecv false ord f e
  onTick := fastOnTick false ord Δ e

/-- **Figure 1 Consensus Object Protocol** (`main.tex:304-438`, including red lines): implements an
`f`-resilient `e`-two-step consensus object whenever `max (2 * e + f - 1) (2 * f + 1) ≤ |Π|`. -/
@[expose, simps] def fastObjectProtocol {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (ord : P ≃ Fin (Fintype.card P)) (Δ f e : ℕ) :
    ObjectProtocol P V (FastLocalState P V) (FastMsg P V) where
  init _p := {}
  onPropose := fastOnPropose ord e
  onRecv := fastOnRecv true ord f e
  onTick := fastOnTick true ord Δ e

/-- `Ω` leader history (`Cslib.Distributed.FailureDetectors.LeaderHistory`) observed at each
process `p` and tick `t` in a run of `fastTaskProtocol`. -/
@[expose] def taskLeaderHistory {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (ord : P ≃ Fin (Fintype.card P)) (Δ f e : ℕ) (r : TaskRun P V) : LeaderHistory P :=
  fun p t => omegaLeader ord Δ p t ((r.stateBefore (fastTaskProtocol ord Δ f e) t).proc p).lastHeard

theorem taskLeaderHistory_eq {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (ord : P ≃ Fin (Fintype.card P)) (Δ f e : ℕ) (r : TaskRun P V) (p : P) (t : ℕ) :
    taskLeaderHistory ord Δ f e r p t =
      omegaLeader ord Δ p t ((r.stateBefore (fastTaskProtocol ord Δ f e) t).proc p).lastHeard :=
  rfl

/-- `Ω` leader history (`Cslib.Distributed.FailureDetectors.LeaderHistory`) observed at each
process `p` and tick `t` in a run of `fastObjectProtocol`. -/
@[expose] def objectLeaderHistory {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (ord : P ≃ Fin (Fintype.card P)) (Δ f e : ℕ) (r : ObjectRun P V) : LeaderHistory P :=
  fun p t =>
    omegaLeader ord Δ p t ((r.stateBefore (fastObjectProtocol ord Δ f e) t).proc p).lastHeard

theorem objectLeaderHistory_eq {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (ord : P ≃ Fin (Fintype.card P)) (Δ f e : ℕ) (r : ObjectRun P V) (p : P) (t : ℕ) :
    objectLeaderHistory ord Δ f e r p t =
      omegaLeader ord Δ p t ((r.stateBefore (fastObjectProtocol ord Δ f e) t).proc p).lastHeard :=
  rfl

end Papers.arxiv_2505_03627

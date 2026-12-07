module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boudhayan Gupta, "A replay-attack resistant
   message authentication scheme using time-based keying hash functions and unique message
   identifiers", arXiv:1602.02148v1, https://arxiv.org/abs/1602.02148v1. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1602_02148.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.SDiff

/-!
# Unique Message Identifiers, Replay-Attack Prevention, and DoS Analysis

This module formalizes Section 5 of Boudhayan Gupta, *A replay-attack resistant message
authentication scheme using time-based keying hash functions and unique message identifiers*
(`arXiv:1602.02148v1`, `main.tex:115-154`):

* **Section 5.2 (`main.tex:121-136`)**: The two-step signature scheme
  `I = HMAC(s, m)`, `S = TMAC(K, I)`, transmitted 3-tuples `(m_i, a_i, s_i)` (`SignedPacket`),
  stateful recipient retention of seen identifiers (`RecipientState`), automatic flushing upon
  time-counter increments (`RecipientState.syncWindow`), identifier reuse across windows, and
  rate limiting by an assigned finite identifier pool (`main.tex:135`).
* **Section 5.3 (`main.tex:137-143`)**: Deterministic same-window replay rejection, cross-window
  replay rejection under distinct derived TMAC tags, and reduction of identifier-swapping replay
  to fresh-message TMAC forgery under Section 5.1 collision resistance of the intermediate HMAC
  (`main.tex:118-120`).
* **Section 5.4 (`main.tex:144-154`)**: Proof that authenticating *before* retaining identifiers
  (`receive`) eliminates both denial-of-service pre-pollution attacks and parallel arrival-order
  race conditions, together with a constructive proof that the naive retain-before-authenticate
  recipient (`naiveReceive`) suffers a concrete DoS attack whenever `Nontrivial Tag`.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `Papers.arxiv_1602_02148.SignedPacket`: transmitted 3-tuple `(m_i, a_i, s_i)` (`main.tex:129`).
* `Papers.arxiv_1602_02148.intermediateMac`, `schemeTag`, `signPacket`: two-step signing
  (`main.tex:125-129`).
* `Papers.arxiv_1602_02148.RecipientState`, `receive`, `receiveTrace`: compliant recipient state
  machine (`main.tex:131, 133, 147`).
* `Papers.arxiv_1602_02148.naiveReceive`: non-compliant retain-before-authenticate recipient
  (`main.tex:149`).

## Main results

* `Papers.arxiv_1602_02148.receive_signPacket_eq_true`: honest packet acceptance.
* `Papers.arxiv_1602_02148.replay_rejected_same_window`,
  `replay_rejected_after_trace_same_window`: deterministic within-window replay prevention
  (`main.tex:131`).
* `Papers.arxiv_1602_02148.receive_reuse_id_after_increment`, `rate_limit_same_window`:
  cross-window flush/reuse and per-window rate limiting (`main.tex:133-135`).
* `Papers.arxiv_1602_02148.cross_window_replay_rejected_of_tag_ne`,
  `id_swap_replay_gives_fresh_tmac_forgery`: cross-window and identifier-swapping security
  (`main.tex:138-142`).
* `Papers.arxiv_1602_02148.receive_legitimate_after_invalid_injections`,
  `receive_interleaving_unique_accept`, `naiveReceive_dos_attack`: DoS and race-condition analysis
  (`main.tex:147-153`).
-/

public section

namespace Papers.arxiv_1602_02148

open Cslib.Crypto

/-! ### Section 5.2: Two-Step Signing Scheme and Recipient State (`main.tex:121-136`) -/

/-- A transmitted 3-tuple `(m_i, a_i, s_i)` carrying message `msg`, TMAC tag `tag`, and unique
message identifier `id` (`main.tex:129`). -/
@[ext]
structure SignedPacket (Msg Tag ID : Type*) where
  /-- The message payload `m_i`. -/
  msg : Msg
  /-- The authentication code `a_i`. -/
  tag : Tag
  /-- The unique message identifier `s_i`. -/
  id : ID
  deriving DecidableEq

/-- Step 1 of the Section 5.2 scheme (`main.tex:125`): intermediate signature `I = HMAC(s, m)`
keyed by the unique message identifier `s`. -/
def intermediateMac {ID Msg Mid : Type*} (macId : ID → Msg → Mid) (s : ID) (m : Msg) : Mid :=
  macId s m

/-- Step 2 of the Section 5.2 scheme (`main.tex:126`): final signature `S = TMAC(K, I)` at time
counter `tc`. -/
def schemeTag {Key TC Msg Mid Tag ID : Type*} (macIn : Key → TC → Key)
    (macOut : Key → Mid → Tag) (macId : ID → Msg → Mid) (key : Key) (tc : TC) (m : Msg)
    (s : ID) : Tag :=
  tmacOfCounter macIn macOut key tc (intermediateMac macId s m)

/-- Construct the transmitted packet `(m, TMAC(K, HMAC(s, m)), s)` (`main.tex:125-129`). -/
def signPacket {Key TC Msg Mid Tag ID : Type*} (macIn : Key → TC → Key)
    (macOut : Key → Mid → Tag) (macId : ID → Msg → Mid) (key : Key) (tc : TC) (m : Msg)
    (s : ID) : SignedPacket Msg Tag ID :=
  ⟨m, schemeTag macIn macOut macId key tc m s, s⟩

/-- Stateful recipient memory holding the active time counter `counter` and the finite set `seen`
of unique message identifiers retained during the current time counter interval
(`main.tex:131, 133`). -/
@[ext]
structure RecipientState (ID : Type*) where
  /-- The recipient's current time counter value `T_C`. -/
  counter : ℕ
  /-- The finite set of message identifiers accepted during the current window `counter`. -/
  seen : Finset ID

namespace RecipientState

/-- Initial recipient state at time counter `c` with an empty retained-identifier set. -/
def init (ID : Type*) (c : ℕ) : RecipientState ID :=
  ⟨c, ∅⟩

/-- Advance the recipient to time counter `tc`: whenever `tc` strictly exceeds `st.counter`, flush
the entire retained-identifier set `seen` (`main.tex:133, 140`). -/
def syncWindow {ID : Type*} (st : RecipientState ID) (tc : ℕ) : RecipientState ID :=
  if st.counter < tc then ⟨tc, ∅⟩ else st

/-- Within the same time counter window, `syncWindow` leaves the recipient state unchanged. -/
@[simp] theorem syncWindow_self {ID : Type*} (st : RecipientState ID) :
    st.syncWindow st.counter = st := by
  simp [syncWindow]

/-- When the time counter strictly increments, `syncWindow` updates the counter and flushes `seen`.
-/
theorem syncWindow_of_lt {ID : Type*} (st : RecipientState ID) {tc : ℕ} (hlt : st.counter < tc) :
    st.syncWindow tc = ⟨tc, ∅⟩ := by
  simp [syncWindow, hlt]

/-- For any non-decreasing counter `st.counter ≤ tc`, `syncWindow` sets the counter to `tc`. -/
theorem counter_syncWindow_of_le {ID : Type*} (st : RecipientState ID) {tc : ℕ}
    (hle : st.counter ≤ tc) : (st.syncWindow tc).counter = tc := by
  unfold syncWindow
  split_ifs with hlt
  · rfl
  · omega

end RecipientState

/-- Compliant recipient transition (`main.tex:131, 147`): given a tag oracle
`computeTag tc m s`, recipient state `st`, local recipient time counter `tc`, and incoming packet
`pkt`, reject stale counters (`tc < st.counter`), flush `seen` if `tc` incremented, and retain
`pkt.id` *only after* verifying both `pkt.id ∉ seen` and `pkt.tag = computeTag tc pkt.msg pkt.id`.
-/
def receive {Msg Tag ID : Type*} [DecidableEq Tag] [DecidableEq ID]
    (computeTag : ℕ → Msg → ID → Tag) (st : RecipientState ID) (tc : ℕ)
    (pkt : SignedPacket Msg Tag ID) : Bool × RecipientState ID :=
  if tc < st.counter then
    (false, st)
  else
    let st₁ := st.syncWindow tc
    if pkt.id ∉ st₁.seen ∧ pkt.tag = computeTag tc pkt.msg pkt.id then
      (true, ⟨st₁.counter, insert pkt.id st₁.seen⟩)
    else
      (false, st₁)

/-- Sequential execution of `receive` on a list of `(tc, pkt)` arrivals, returning the list of
acceptance decisions together with the resulting recipient state. -/
def receiveTrace {Msg Tag ID : Type*} [DecidableEq Tag] [DecidableEq ID]
    (computeTag : ℕ → Msg → ID → Tag) (st : RecipientState ID) :
    List (ℕ × SignedPacket Msg Tag ID) → List Bool × RecipientState ID
  | [] => ([], st)
  | (tc, pkt) :: rest =>
      let (ok, st') := receive computeTag st tc pkt
      let (oks, st'') := receiveTrace computeTag st' rest
      (ok :: oks, st'')

/-- Appending two arrival traces composes `receiveTrace`. -/
theorem receiveTrace_append {Msg Tag ID : Type*} [DecidableEq Tag] [DecidableEq ID]
    (computeTag : ℕ → Msg → ID → Tag) (st : RecipientState ID)
    (l₁ l₂ : List (ℕ × SignedPacket Msg Tag ID)) :
    receiveTrace computeTag st (l₁ ++ l₂) =
      let r₁ := receiveTrace computeTag st l₁
      let r₂ := receiveTrace computeTag r₁.2 l₂
      (r₁.1 ++ r₂.1, r₂.2) := by
  induction l₁ generalizing st with
  | nil => simp [receiveTrace]
  | cons hd tl ih =>
      rcases hd with ⟨tc, pkt⟩
      simp only [List.cons_append, receiveTrace]
      rw [ih (receive computeTag st tc pkt).2]

/-- The recipient's time counter never decreases across `receive`. -/
theorem receive_counter_mono {Msg Tag ID : Type*} [DecidableEq Tag] [DecidableEq ID]
    (computeTag : ℕ → Msg → ID → Tag) (st : RecipientState ID) (tc : ℕ)
    (pkt : SignedPacket Msg Tag ID) :
    st.counter ≤ (receive computeTag st tc pkt).2.counter := by
  unfold receive
  split_ifs with hlt
  · exact le_rfl
  · dsimp only
    split_ifs
    · rw [st.counter_syncWindow_of_le (Nat.le_of_not_gt hlt)]
      exact Nat.le_of_not_gt hlt
    · rw [st.counter_syncWindow_of_le (Nat.le_of_not_gt hlt)]
      exact Nat.le_of_not_gt hlt

/-- Within the current time counter window, `receive` preserves `counter` and monotonically enlarges
`seen`. -/
theorem receive_same_window_state {Msg Tag ID : Type*} [DecidableEq Tag] [DecidableEq ID]
    (computeTag : ℕ → Msg → ID → Tag) (st : RecipientState ID) (pkt : SignedPacket Msg Tag ID) :
    (receive computeTag st st.counter pkt).2.counter = st.counter ∧
      st.seen ⊆ (receive computeTag st st.counter pkt).2.seen := by
  unfold receive
  simp only [lt_self_iff_false, ↓reduceIte, RecipientState.syncWindow_self]
  split_ifs
  · exact ⟨rfl, Finset.subset_insert pkt.id st.seen⟩
  · exact ⟨rfl, Finset.Subset.rfl⟩

/-- Acceptance characterization for `receive` at a non-decreasing counter `st.counter ≤ tc`. -/
theorem receive_fst_eq_true_iff {Msg Tag ID : Type*} [DecidableEq Tag] [DecidableEq ID]
    (computeTag : ℕ → Msg → ID → Tag) (st : RecipientState ID) {tc : ℕ}
    (hle : st.counter ≤ tc) (pkt : SignedPacket Msg Tag ID) :
    (receive computeTag st tc pkt).1 = true ↔
      pkt.id ∉ (st.syncWindow tc).seen ∧ pkt.tag = computeTag tc pkt.msg pkt.id := by
  unfold receive
  have hnot : ¬ tc < st.counter := by omega
  simp only [hnot, ↓reduceIte]
  split_ifs with h <;> simp [h]

/-- Honest completeness (`main.tex:129-131`): an honestly signed packet `signPacket` arriving at
`tc ≥ st.counter` with a fresh identifier `s ∉ (st.syncWindow tc).seen` is accepted and retains `s`.
-/
theorem receive_signPacket_eq_true {Key Msg Mid Tag ID : Type*} [DecidableEq Tag]
    [DecidableEq ID] (macIn : Key → ℕ → Key) (macOut : Key → Mid → Tag)
    (macId : ID → Msg → Mid) (key : Key) (st : RecipientState ID) {tc : ℕ}
    (hle : st.counter ≤ tc) (m : Msg) (s : ID) (hfresh : s ∉ (st.syncWindow tc).seen) :
    receive (schemeTag macIn macOut macId key) st tc
        (signPacket macIn macOut macId key tc m s) =
      (true, ⟨tc, insert s (st.syncWindow tc).seen⟩) := by
  unfold receive
  have hnot : ¬ tc < st.counter := by omega
  simp only [hnot, ↓reduceIte, signPacket, hfresh, not_false_eq_true, and_self,
    st.counter_syncWindow_of_le hle]

/-! ### Section 5.3: Replay-Attack Resistance (`main.tex:131-143`) -/

private theorem receive_eq_true_state {Msg Tag ID : Type*} [DecidableEq Tag] [DecidableEq ID]
    (computeTag : ℕ → Msg → ID → Tag) (st : RecipientState ID) (tc : ℕ)
    (pkt : SignedPacket Msg Tag ID) (hacc : (receive computeTag st tc pkt).1 = true) :
    (receive computeTag st tc pkt).2.counter = tc ∧
      pkt.id ∈ (receive computeTag st tc pkt).2.seen := by
  unfold receive at hacc ⊢
  by_cases hlt : tc < st.counter
  · simp [hlt] at hacc
  · simp only [hlt, ↓reduceIte] at hacc ⊢
    by_cases hcond :
        pkt.id ∉ (st.syncWindow tc).seen ∧ pkt.tag = computeTag tc pkt.msg pkt.id
    · simp only [hcond]
      exact ⟨st.counter_syncWindow_of_le (Nat.le_of_not_gt hlt), Finset.mem_insert_self _ _⟩
    · simp [hcond] at hacc

/-- Immediate same-window replay resistance (`main.tex:131`): once `pkt` is accepted at counter
`tc`, any subsequent packet `pkt'` sharing `pkt.id` (in particular an exact replay `pkt' = pkt`)
in the same time counter window `tc` is deterministically rejected. -/
theorem replay_rejected_same_window {Msg Tag ID : Type*} [DecidableEq Tag] [DecidableEq ID]
    (computeTag : ℕ → Msg → ID → Tag) (st : RecipientState ID) (tc : ℕ)
    (pkt pkt' : SignedPacket Msg Tag ID)
    (hacc : (receive computeTag st tc pkt).1 = true) (hid : pkt'.id = pkt.id) :
    (receive computeTag (receive computeTag st tc pkt).2 tc pkt').1 = false := by
  have hst' := receive_eq_true_state computeTag st tc pkt hacc
  set st' := (receive computeTag st tc pkt).2
  have hsync : st'.syncWindow tc = st' := by
    unfold RecipientState.syncWindow
    simp [hst'.1]
  have hmem : pkt'.id ∈ st'.seen := hid ▸ hst'.2
  unfold receive
  simp [hst'.1, hsync, hmem]

/-- Persistence of retained identifiers across any sequence of arrivals within the same window:
if `s ∈ st.seen`, then after any trace of packets arriving at counter `st.counter`, the counter
remains `st.counter` and `s` remains in `seen`. -/
theorem mem_seen_after_trace_same_window {Msg Tag ID : Type*} [DecidableEq Tag] [DecidableEq ID]
    (computeTag : ℕ → Msg → ID → Tag) (st : RecipientState ID)
    (trace : List (ℕ × SignedPacket Msg Tag ID))
    (hsame : ∀ e ∈ trace, e.1 = st.counter) :
    (receiveTrace computeTag st trace).2.counter = st.counter ∧
      st.seen ⊆ (receiveTrace computeTag st trace).2.seen := by
  induction trace generalizing st with
  | nil => exact ⟨rfl, Finset.Subset.rfl⟩
  | cons hd tl ih =>
      rcases hd with ⟨tc, pkt⟩
      have htc : tc = st.counter := hsame (tc, pkt) (by simp)
      subst htc
      have hstep := receive_same_window_state computeTag st pkt
      have htl : ∀ e ∈ tl, e.1 = (receive computeTag st st.counter pkt).2.counter := by
        intro e he
        rw [hstep.1]
        exact hsame e (by simp [he])
      have hrec := ih (receive computeTag st st.counter pkt).2 htl
      simp only [receiveTrace]
      exact ⟨hrec.1.trans hstep.1, hstep.2.trans hrec.2⟩

/-- Arbitrary-delay same-window replay resistance (`main.tex:131`): after `pkt` is accepted at
counter `tc` and arbitrarily many other packets arrive within the same window `tc`, any replay
packet `pkt'` with `pkt'.id = pkt.id` is still deterministically rejected. -/
theorem replay_rejected_after_trace_same_window {Msg Tag ID : Type*} [DecidableEq Tag]
    [DecidableEq ID] (computeTag : ℕ → Msg → ID → Tag) (st : RecipientState ID) (tc : ℕ)
    (pkt pkt' : SignedPacket Msg Tag ID) (trace : List (ℕ × SignedPacket Msg Tag ID))
    (hacc : (receive computeTag st tc pkt).1 = true)
    (hsame : ∀ e ∈ trace, e.1 = tc) (hid : pkt'.id = pkt.id) :
    let st₁ := (receive computeTag st tc pkt).2
    let st₂ := (receiveTrace computeTag st₁ trace).2
    (receive computeTag st₂ tc pkt').1 = false := by
  intro st₁ st₂
  have hst₁ : st₁.counter = tc ∧ pkt.id ∈ st₁.seen :=
    receive_eq_true_state computeTag st tc pkt hacc
  have htrace := mem_seen_after_trace_same_window computeTag st₁ trace
    (fun e he ↦ (hsame e he).trans hst₁.1.symm)
  have hcnt : st₂.counter = tc := htrace.1.trans hst₁.1
  have hmem : pkt'.id ∈ st₂.seen := hid ▸ htrace.2 hst₁.2
  have hsync : st₂.syncWindow tc = st₂ := by
    unfold RecipientState.syncWindow
    simp [hcnt]
  unfold receive
  simp [hcnt, hsync, hmem]

/-- Cross-window flush and identifier reuse (`main.tex:133`): once the time counter strictly
increments (`st.counter < tc'`), `syncWindow` flushes `seen` so even a previously retained
identifier `s ∈ st.seen` can be reused in a freshly signed packet and accepted. -/
theorem receive_reuse_id_after_increment {Key Msg Mid Tag ID : Type*} [DecidableEq Tag]
    [DecidableEq ID] (macIn : Key → ℕ → Key) (macOut : Key → Mid → Tag)
    (macId : ID → Msg → Mid) (key : Key) (st : RecipientState ID) {tc' : ℕ}
    (hlt : st.counter < tc') (m' : Msg) (s : ID) :
    receive (schemeTag macIn macOut macId key) st tc'
        (signPacket macIn macOut macId key tc' m' s) =
      (true, ⟨tc', {s}⟩) := by
  have hfresh : s ∉ (st.syncWindow tc').seen := by
    rw [st.syncWindow_of_lt hlt]
    simp
  have h := receive_signPacket_eq_true macIn macOut macId key st (le_of_lt hlt) m' s hfresh
  rw [st.syncWindow_of_lt hlt] at h
  simpa using h

/-- Cross-window replay rejection (`main.tex:140`): if `pkt` was signed at counter `tc₁` and
replayed at a later counter `tc₂ > st.counter` after the identifier list is flushed, `receive`
rejects `pkt` whenever the recomputed tag at `tc₂` differs from the original tag at `tc₁`.
(See `Security.tmac_cross_window_replay_prob_le` for the PRF upper bound on the probability that
the tags collide across distinct windows.) -/
theorem cross_window_replay_rejected_of_tag_ne {Msg Tag ID : Type*} [DecidableEq Tag]
    [DecidableEq ID] (computeTag : ℕ → Msg → ID → Tag) (st : RecipientState ID)
    {tc₁ tc₂ : ℕ} (hlt : st.counter < tc₂) (pkt : SignedPacket Msg Tag ID)
    (horig : pkt.tag = computeTag tc₁ pkt.msg pkt.id)
    (hne : computeTag tc₂ pkt.msg pkt.id ≠ computeTag tc₁ pkt.msg pkt.id) :
    (receive computeTag st tc₂ pkt).1 = false := by
  unfold receive
  have hnot : ¬ tc₂ < st.counter := by omega
  have htag : pkt.tag ≠ computeTag tc₂ pkt.msg pkt.id := by
    rw [horig]
    exact hne.symm
  simp [hnot, htag]

/-- Identifier-swapping replay reduces to a fresh-message TMAC forgery (`main.tex:119, 138, 142`):
suppose an adversary observes a list `observed` of honestly signed packets in window `tc` and
produces a packet `pkt` accepted in window `tc`. Under Section 5.1 collision resistance of the
intermediate HMAC (no observed packet has the same intermediate digest `HMAC(s_i, m_i)` as
`I* = HMAC(pkt.id, pkt.msg)`), `(I*, pkt.tag)` is a valid fresh-message forgery for
`TMAC(K, tc, ·)`. -/
theorem id_swap_replay_gives_fresh_tmac_forgery {Key Msg Mid Tag ID : Type*} [DecidableEq Tag]
    [DecidableEq ID] (macIn : Key → ℕ → Key) (macOut : Key → Mid → Tag)
    (macId : ID → Msg → Mid) (key : Key) (st : RecipientState ID) {tc : ℕ}
    (hle : st.counter ≤ tc) (observed : List (SignedPacket Msg Tag ID))
    (pkt : SignedPacket Msg Tag ID)
    (hacc : (receive (schemeTag macIn macOut macId key) st tc pkt).1 = true)
    (hnoColl : ∀ q ∈ observed, intermediateMac macId q.id q.msg ≠
      intermediateMac macId pkt.id pkt.msg) :
    let midStar := intermediateMac macId pkt.id pkt.msg
    midStar ∉ observed.map (fun q ↦ intermediateMac macId q.id q.msg) ∧
      pkt.tag = tmacOfCounter macIn macOut key tc midStar := by
  have hcond := (receive_fst_eq_true_iff _ st hle pkt).mp hacc
  refine ⟨?_, hcond.2⟩
  intro hmem
  rcases List.mem_map.mp hmem with ⟨q, hq, heq⟩
  exact hnoColl q hq heq

/-- Per-window rate limiting and bounded memory (`main.tex:133-135`): across any trace of arrivals
in the same time counter window whose identifiers lie in a finite assigned pool `U : Finset ID`,
every accepted arrival strictly enlarges `seen` inside `st.seen ∪ U`, so the number of accepted
messages in that window is bounded by `(U \ st.seen).card` (hence at most `U.card`). -/
theorem rate_limit_same_window {Msg Tag ID : Type*} [DecidableEq Tag] [DecidableEq ID]
    (computeTag : ℕ → Msg → ID → Tag) (st : RecipientState ID) (U : Finset ID)
    (trace : List (ℕ × SignedPacket Msg Tag ID))
    (hsame : ∀ e ∈ trace, e.1 = st.counter)
    (hpool : ∀ e ∈ trace, e.2.id ∈ U) :
    (receiveTrace computeTag st trace).2.seen ⊆ st.seen ∪ U ∧
      ((receiveTrace computeTag st trace).1.count true) ≤ (U \ st.seen).card := by
  induction trace generalizing st with
  | nil =>
      simp [receiveTrace]
  | cons hd tl ih =>
      rcases hd with ⟨tc, pkt⟩
      have htc : tc = st.counter := hsame (tc, pkt) (by simp)
      subst htc
      have hpktU : pkt.id ∈ U := hpool (st.counter, pkt) (by simp)
      have hstep := receive_same_window_state computeTag st pkt
      have htl_same : ∀ e ∈ tl, e.1 = (receive computeTag st st.counter pkt).2.counter := by
        intro e he
        rw [hstep.1]
        exact hsame e (by simp [he])
      have htl_pool : ∀ e ∈ tl, e.2.id ∈ U := fun e he ↦ hpool e (by simp [he])
      have hrec := ih (receive computeTag st st.counter pkt).2 htl_same htl_pool
      simp only [receiveTrace]
      by_cases hcond : pkt.id ∉ st.seen ∧ pkt.tag = computeTag st.counter pkt.msg pkt.id
      · have hrcv : receive computeTag st st.counter pkt =
            (true, ⟨st.counter, insert pkt.id st.seen⟩) := by
          unfold receive
          simp [hcond]
        rw [hrcv] at hrec ⊢
        simp only [List.count_cons_self]
        refine ⟨?_, ?_⟩
        · intro x hx
          have hx' := hrec.1 hx
          rcases Finset.mem_union.mp hx' with hx1 | hx2
          · rcases Finset.mem_insert.mp hx1 with rfl | hx1'
            · exact Finset.mem_union_right _ hpktU
            · exact Finset.mem_union_left _ hx1'
          · exact Finset.mem_union_right _ hx2
        · have hmem_sdiff : pkt.id ∈ U \ st.seen := Finset.mem_sdiff.mpr ⟨hpktU, hcond.1⟩
          have hsdiff_eq : U \ insert pkt.id st.seen = (U \ st.seen).erase pkt.id := by
            ext x
            simp [and_left_comm]
          have hcard : (U \ insert pkt.id st.seen).card + 1 = (U \ st.seen).card := by
            rw [hsdiff_eq, Finset.card_erase_add_one hmem_sdiff]
          have hrec2 : List.count true
              (receiveTrace computeTag ⟨st.counter, insert pkt.id st.seen⟩ tl).1 ≤
              (U \ insert pkt.id st.seen).card := hrec.2
          omega
      · have hrcv : receive computeTag st st.counter pkt = (false, st) := by
          unfold receive
          simp [hcond]
        rw [hrcv] at hrec ⊢
        simpa [List.count_cons_of_ne] using hrec

/-- Corollary of `rate_limit_same_window` starting from an empty window `RecipientState.init`:
starting fresh in window `c`, at most `U.card` messages using identifiers from `U` can be accepted
and `seen ⊆ U`. -/
theorem rate_limit_from_init {Msg Tag ID : Type*} [DecidableEq Tag] [DecidableEq ID]
    (computeTag : ℕ → Msg → ID → Tag) (c : ℕ) (U : Finset ID)
    (trace : List (ℕ × SignedPacket Msg Tag ID))
    (hsame : ∀ e ∈ trace, e.1 = c) (hpool : ∀ e ∈ trace, e.2.id ∈ U) :
    (receiveTrace computeTag (RecipientState.init ID c) trace).2.seen ⊆ U ∧
      ((receiveTrace computeTag (RecipientState.init ID c) trace).1.count true) ≤ U.card := by
  have h :=
    rate_limit_same_window computeTag (RecipientState.init ID c) U trace hsame hpool
  simpa [RecipientState.init] using h

/-! ### Section 5.4: Implementation Rule, DoS, and Race Conditions (`main.tex:144-154`) -/

/-- Invalid packets leave the compliant recipient's state completely unchanged within the current
window (`main.tex:147`). -/
theorem receive_invalid_preserves_state {Msg Tag ID : Type*} [DecidableEq Tag] [DecidableEq ID]
    (computeTag : ℕ → Msg → ID → Tag) (st : RecipientState ID) (pkt : SignedPacket Msg Tag ID)
    (hbad : pkt.tag ≠ computeTag st.counter pkt.msg pkt.id) :
    receive computeTag st st.counter pkt = (false, st) := by
  unfold receive
  simp [hbad]

/-- Any sequence of invalid packets arriving in the current window is rejected and leaves `st`
unchanged (`main.tex:147-153`). -/
theorem receiveTrace_invalid_preserves_state {Msg Tag ID : Type*} [DecidableEq Tag]
    [DecidableEq ID] (computeTag : ℕ → Msg → ID → Tag) (st : RecipientState ID)
    (invalid : List (ℕ × SignedPacket Msg Tag ID))
    (hsame : ∀ e ∈ invalid, e.1 = st.counter)
    (hbad : ∀ e ∈ invalid, e.2.tag ≠ computeTag st.counter e.2.msg e.2.id) :
    receiveTrace computeTag st invalid = (List.replicate invalid.length false, st) := by
  induction invalid with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨tc, pkt⟩
      have htc : tc = st.counter := hsame (tc, pkt) (by simp)
      subst htc
      have hpkt : pkt.tag ≠ computeTag st.counter pkt.msg pkt.id :=
        hbad (st.counter, pkt) (by simp)
      have htl := ih (fun e he ↦ hsame e (by simp [he])) (fun e he ↦ hbad e (by simp [he]))
      simp only [receiveTrace, receive_invalid_preserves_state computeTag st pkt hpkt, htl,
        List.length_cons, List.replicate_succ]

/-- DoS prevention theorem (`main.tex:147-150`): under the compliant authenticate-before-retain
rule, injecting arbitrarily many invalid/dummy packets in window `st.counter` — even carrying the
legitimate message's identifier `legit.id` — cannot prevent the legitimate packet `legit` from
being accepted when it arrives. -/
theorem receive_legitimate_after_invalid_injections {Msg Tag ID : Type*} [DecidableEq Tag]
    [DecidableEq ID] (computeTag : ℕ → Msg → ID → Tag) (st : RecipientState ID)
    (invalid : List (ℕ × SignedPacket Msg Tag ID)) (legit : SignedPacket Msg Tag ID)
    (hsame : ∀ e ∈ invalid, e.1 = st.counter)
    (hbad : ∀ e ∈ invalid, e.2.tag ≠ computeTag st.counter e.2.msg e.2.id)
    (hfresh : legit.id ∉ st.seen) (hvalid : legit.tag = computeTag st.counter legit.msg legit.id) :
    let st₁ := (receiveTrace computeTag st invalid).2
    receive computeTag st₁ st.counter legit = (true, ⟨st.counter, insert legit.id st.seen⟩) := by
  intro st₁
  have hst₁ : st₁ = st := congrArg Prod.snd
    (receiveTrace_invalid_preserves_state computeTag st invalid hsame hbad)
  rw [hst₁]
  unfold receive
  simp [hfresh, hvalid]

/-- Race-condition immunity under parallel interleaving (`main.tex:151`): for any interleaving of a
single legitimate packet `legit` (with fresh `legit.id ∉ st.seen`) and arbitrary invalid packets
`before` and `after` (which may reuse `legit.id`) in the same window `st.counter`, `legit` is
accepted regardless of arrival order, all invalid packets are rejected, and the total accepted
count is exactly `1`. -/
theorem receive_interleaving_unique_accept {Msg Tag ID : Type*} [DecidableEq Tag]
    [DecidableEq ID] (computeTag : ℕ → Msg → ID → Tag) (st : RecipientState ID)
    (before after : List (ℕ × SignedPacket Msg Tag ID)) (legit : SignedPacket Msg Tag ID)
    (hsame_b : ∀ e ∈ before, e.1 = st.counter)
    (hbad_b : ∀ e ∈ before, e.2.tag ≠ computeTag st.counter e.2.msg e.2.id)
    (hsame_a : ∀ e ∈ after, e.1 = st.counter)
    (hbad_a : ∀ e ∈ after, e.2.tag ≠ computeTag st.counter e.2.msg e.2.id)
    (hfresh : legit.id ∉ st.seen) (hvalid : legit.tag = computeTag st.counter legit.msg legit.id) :
    let res := receiveTrace computeTag st (before ++ [(st.counter, legit)] ++ after)
    res.1 = List.replicate before.length false ++ [true] ++ List.replicate after.length false ∧
      res.1.count true = 1 ∧
      res.2 = ⟨st.counter, insert legit.id st.seen⟩ := by
  intro res
  have hb := receiveTrace_invalid_preserves_state computeTag st before hsame_b hbad_b
  let st' : RecipientState ID := ⟨st.counter, insert legit.id st.seen⟩
  have hlegit : receive computeTag st st.counter legit = (true, st') := by
    unfold receive
    simp [hfresh, hvalid, st']
  have ha := receiveTrace_invalid_preserves_state computeTag st' after hsame_a hbad_a
  have hres : res =
      (List.replicate before.length false ++ [true] ++ List.replicate after.length false, st') := by
    unfold res
    rw [List.append_assoc, receiveTrace_append, hb]
    simp only [receiveTrace, hlegit, ha, List.cons_append, List.nil_append, List.append_assoc]
  refine ⟨congrArg Prod.fst hres, ?_, congrArg Prod.snd hres⟩
  rw [congrArg Prod.fst hres]
  simp [List.count_append, List.count_replicate]

/-- Non-compliant recipient that retains `pkt.id` *before* authenticating `pkt.tag`
(`main.tex:149`). -/
def naiveReceive {Msg Tag ID : Type*} [DecidableEq Tag] [DecidableEq ID]
    (computeTag : ℕ → Msg → ID → Tag) (st : RecipientState ID) (tc : ℕ)
    (pkt : SignedPacket Msg Tag ID) : Bool × RecipientState ID :=
  if tc < st.counter then
    (false, st)
  else
    let st₁ := st.syncWindow tc
    if pkt.id ∈ st₁.seen then
      (false, st₁)
    else
      (decide (pkt.tag = computeTag tc pkt.msg pkt.id), ⟨st₁.counter, insert pkt.id st₁.seen⟩)

/-- DoS vulnerability of the naive retain-before-authenticate implementation (`main.tex:149`):
whenever `Tag` is nontrivial (at least two distinct tags exist), an adversary can fabricate an
invalid dummy packet `(m_dummy, a_bad, s)` sharing the legitimate message's identifier `s` that
is rejected by `naiveReceive` yet poisons `seen`, causing the legitimate packet
`(m, computeTag tc m s, s)` arriving immediately afterward to be falsely rejected. -/
theorem naiveReceive_dos_attack {Msg Tag ID : Type*} [DecidableEq Tag] [DecidableEq ID]
    [Nontrivial Tag] (computeTag : ℕ → Msg → ID → Tag) (st : RecipientState ID) {tc : ℕ}
    (hle : st.counter ≤ tc) (m mDummy : Msg) (s : ID) (hfresh : s ∉ (st.syncWindow tc).seen) :
    ∃ aBad : Tag,
      aBad ≠ computeTag tc mDummy s ∧
      let r₁ := naiveReceive computeTag st tc ⟨mDummy, aBad, s⟩
      let r₂ := naiveReceive computeTag r₁.2 tc ⟨m, computeTag tc m s, s⟩
      r₁.1 = false ∧ r₂.1 = false := by
  obtain ⟨aBad, hne⟩ := exists_ne (computeTag tc mDummy s)
  refine ⟨aBad, hne, ?_⟩
  have hnot : ¬ tc < st.counter := by omega
  have hr₁ : naiveReceive computeTag st tc ⟨mDummy, aBad, s⟩ =
      (false, ⟨tc, insert s (st.syncWindow tc).seen⟩) := by
    unfold naiveReceive
    simp [hnot, hfresh, hne, st.counter_syncWindow_of_le hle]
  rw [hr₁]
  refine ⟨rfl, ?_⟩
  unfold naiveReceive RecipientState.syncWindow
  simp

/-! ### Non-Degenerate Intended-Domain Joint Non-Vacuity Witness -/

/-- Unconditional non-degenerate intended-domain witness exercising the Section 5 replay-resistant
scheme instantiated with `Cslib.Crypto.HMAC.hmacSHA256` (32-byte digests) on distinct non-empty
byte-string messages and identifiers: (1) an honest packet is accepted in window `0`, (2) an exact
same-window replay is rejected, (3) an invalid dummy packet sharing a fresh identifier leaves the
compliant recipient unharmed so the subsequent legitimate packet is accepted, and (4) the naive
recipient is vulnerable to the corresponding DoS attack. -/
theorem replay_protocol_nonvacuity_witness :
    let key : List Byte := [0x01, 0x02, 0x03, 0x04]
    let m₁ : List Byte := [0x41, 0x42]
    let m₂ : List Byte := [0x43, 0x44]
    let s₁ : List Byte := [0x10, 0x20]
    let s₂ : List Byte := [0x30, 0x40]
    let macIn : List Byte → ℕ → List Byte :=
      fun k tc ↦ (HMAC.hmacSHA256 k (natToFixedBytesBE 8 tc).toList).toList
    let macOut : List Byte → List Byte → List Byte := fun k m ↦ (HMAC.hmacSHA256 k m).toList
    let macId : List Byte → List Byte → List Byte := fun s m ↦ (HMAC.hmacSHA256 s m).toList
    let computeTag := schemeTag macIn macOut macId key
    let st₀ := RecipientState.init (List Byte) 0
    let pkt₁ := signPacket macIn macOut macId key 0 m₁ s₁
    let pkt₂ := signPacket macIn macOut macId key 0 m₂ s₂
    let r₁ := receive computeTag st₀ 0 pkt₁
    r₁.1 = true ∧
      (receive computeTag r₁.2 0 pkt₁).1 = false ∧
      (∃ aBad : List Byte,
        aBad ≠ computeTag 0 m₁ s₂ ∧
        (receive computeTag (receive computeTag r₁.2 0 ⟨m₁, aBad, s₂⟩).2 0 pkt₂).1 = true ∧
        (naiveReceive computeTag (naiveReceive computeTag r₁.2 0 ⟨m₁, aBad, s₂⟩).2 0 pkt₂).1 =
          false) := by
  intro key m₁ m₂ s₁ s₂ macIn macOut macId computeTag st₀ pkt₁ pkt₂ r₁
  have hfresh₁ : s₁ ∉ (st₀.syncWindow 0).seen := by
    simp [st₀, RecipientState.init, RecipientState.syncWindow]
  have hr₁ : r₁ = (true, ⟨0, {s₁}⟩) := by
    simpa [r₁, st₀, RecipientState.init, RecipientState.syncWindow, pkt₁] using
      receive_signPacket_eq_true macIn macOut macId key st₀ le_rfl m₁ s₁ hfresh₁
  refine ⟨by rw [hr₁], ?_, ?_⟩
  · exact replay_rejected_same_window computeTag st₀ 0 pkt₁ pkt₁ (congrArg Prod.fst hr₁) rfl
  · have hs₂ : s₂ ∉ r₁.2.seen := by
      rw [hr₁]
      simp only [Finset.mem_singleton]
      decide
    have hcnt : r₁.2.counter = 0 := by rw [hr₁]
    have hnt : Nontrivial (List Byte) := ⟨⟨[0x00], [0x01], by decide⟩⟩
    obtain ⟨aBad, hne⟩ := exists_ne (computeTag 0 m₁ s₂)
    refine ⟨aBad, hne, ?_, ?_⟩
    · have hinv : receive computeTag r₁.2 0 ⟨m₁, aBad, s₂⟩ = (false, r₁.2) := by
        simpa [hcnt] using
          receive_invalid_preserves_state computeTag r₁.2 ⟨m₁, aBad, s₂⟩
            (by simpa [hcnt] using hne)
      rw [hinv]
      have hacc₂ := receive_signPacket_eq_true macIn macOut macId key r₁.2 (tc := 0) (by omega)
        m₂ s₂ (by simp [hcnt, RecipientState.syncWindow, hs₂])
      simpa [pkt₂] using congrArg Prod.fst hacc₂
    · have hnaive₁ : naiveReceive computeTag r₁.2 0 ⟨m₁, aBad, s₂⟩ =
          (false, ⟨0, insert s₂ r₁.2.seen⟩) := by
        unfold naiveReceive RecipientState.syncWindow
        simp [hcnt, hs₂, hne]
      rw [hnaive₁]
      unfold naiveReceive RecipientState.syncWindow
      simp [pkt₂, signPacket]

end Papers.arxiv_1602_02148

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Schultz, Ian Dardik, Stavros
   Tripakis, "Formal Verification of a Distributed Dynamic Reconfiguration Protocol",
   arXiv:2109.11987, https://arxiv.org/abs/2109.11987, DOI:
   https://doi.org/10.1145/3497775.3503688. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.OmegaExecution
public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Finite.Defs

import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Prod.Lex.Basic

/-!
# MongoRaftReconfig Protocol Specification and Safety Properties

Formalization of the *MongoRaftReconfig* distributed dynamic reconfiguration protocol from
William Schultz, Ian Dardik, and Stavros Tripakis, *"Formal Verification of a Distributed Dynamic
Reconfiguration Protocol"* (`arXiv:2109.11987`, DOI `10.1145/3497775.3503688`).

## Main definitions

* `Papers.arxiv_2109_11987.ServerState`: Primary or secondary server role (Figure 2).
* `Papers.arxiv_2109_11987.CommittedEntry`: Committed `(index, entryTerm, commitTerm)` record
  (Figure 2 and Figure 5).
* `Papers.arxiv_2109_11987.State`: Protocol state variables (`log`, `committed`, `currentTerm`,
  `state`, `config`, `configVersion`, `configTerm`), statically enforcing Figure 2 `TypeOK`.
* `Papers.arxiv_2109_11987.Quorums`, `Papers.arxiv_2109_11987.QuorumsOverlap`: Majority quorum
  sets and quorum intersection.
* `Papers.arxiv_2109_11987.InLog`, `Papers.arxiv_2109_11987.lastTerm`,
  `Papers.arxiv_2109_11987.LogUpToDate`: 1-based log membership and Raft log recency order.
* `Papers.arxiv_2109_11987.NewerConfig`, `Papers.arxiv_2109_11987.ConfigDisabled`,
  `Papers.arxiv_2109_11987.ActiveConfigSet`: Lexicographic `(configTerm, configVersion)` order
  and active configurations.
* `Papers.arxiv_2109_11987.Action`, `Papers.arxiv_2109_11987.ActionStep`,
  `Papers.arxiv_2109_11987.MRRInit`, `Papers.arxiv_2109_11987.MRRNext`,
  `Papers.arxiv_2109_11987.mrrLTS`, `Papers.arxiv_2109_11987.MRRSpec`: The eight protocol
  actions (Figure 3), labelled transition system over `Cslib.LTS`, and temporal specification
  (Section 3, Definition 3).
* `Papers.arxiv_2109_11987.LeaderCompleteness` (`def:leader-completeness`) and
  `Papers.arxiv_2109_11987.StateMachineSafety` (`def:state-machine-safety`): Target safety
  invariants.
-/

public section

namespace Papers.arxiv_2109_11987

/-- The role of a server in *MongoRaftReconfig* (Figure 2). -/
inductive ServerState : Type where
  /-- Primary (leader) server. -/
  | primary
  /-- Secondary (follower) server. -/
  | secondary
  deriving DecidableEq, Repr

/-- A committed log entry record storing its 1-based log index, the term recorded in the log at
that index, and the term in which the entry was committed (Figure 2 and Figure 5). -/
@[ext]
structure CommittedEntry : Type where
  /-- 1-based log index of the committed entry. -/
  index : ℕ
  /-- Term stored at `index` in the log. -/
  entryTerm : ℕ
  /-- Term in which the primary committed the entry. -/
  commitTerm : ℕ
  deriving DecidableEq, Repr

/-- State of the *MongoRaftReconfig* protocol over a server type `Server` (Figure 2). Lean's type
system statically enforces the TLA+ `TypeOK` domain and codomain constraints. -/
@[ext]
structure State (Server : Type*) where
  /-- Operation log (sequence of entry terms) at each server. -/
  log : Server → List ℕ
  /-- Set of committed entry records. -/
  committed : Set CommittedEntry
  /-- Current election term at each server. -/
  currentTerm : Server → ℕ
  /-- Current role (`primary` or `secondary`) of each server. -/
  state : Server → ServerState
  /-- Member set of each server's installed configuration. -/
  config : Server → Finset Server
  /-- Numeric version of each server's installed configuration. -/
  configVersion : Server → ℕ
  /-- Numeric term of each server's installed configuration. -/
  configTerm : Server → ℕ

section Quorums

variable {Server : Type*}

/-- The set of majority quorums of a finite server set `m`: subsets `Q ⊆ m` satisfying
`2 * |Q| > |m|`. -/
def Quorums (m : Finset Server) : Set (Finset Server) :=
  { Q | Q ⊆ m ∧ m.card < 2 * Q.card }

/-- Two configurations `m₁` and `m₂` have overlapping quorums if every majority quorum of `m₁`
intersects every majority quorum of `m₂`. -/
def QuorumsOverlap (m₁ m₂ : Finset Server) : Prop :=
  ∀ Q₁ ∈ Quorums m₁, ∀ Q₂ ∈ Quorums m₂, ∃ n : Server, n ∈ Q₁ ∧ n ∈ Q₂

/-- Characterization of `QuorumsOverlap`. -/
theorem quorumsOverlap_iff {m₁ m₂ : Finset Server} :
    QuorumsOverlap m₁ m₂ ↔
      ∀ Q₁ ∈ Quorums m₁, ∀ Q₂ ∈ Quorums m₂, ∃ n : Server, n ∈ Q₁ ∧ n ∈ Q₂ := Iff.rfl

/-- Extract a common server from overlapping quorums. -/
theorem QuorumsOverlap.exists_mem {m₁ m₂ Q₁ Q₂ : Finset Server}
    (h : QuorumsOverlap m₁ m₂) (hQ₁ : Q₁ ∈ Quorums m₁) (hQ₂ : Q₂ ∈ Quorums m₂) :
    ∃ n : Server, n ∈ Q₁ ∧ n ∈ Q₂ :=
  h Q₁ hQ₁ Q₂ hQ₂

/-- Membership characterization for `Quorums`. -/
theorem mem_quorums_iff {m Q : Finset Server} :
    Q ∈ Quorums m ↔ Q ⊆ m ∧ m.card < 2 * Q.card := Iff.rfl

/-- Every majority quorum is nonempty. -/
theorem quorum_nonempty {m Q : Finset Server} (hQ : Q ∈ Quorums m) : Q.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hEmpty
  have hcard : m.card < 2 * Q.card := hQ.2
  rw [hEmpty, Finset.card_empty] at hcard
  omega

/-- A nonempty configuration is itself a majority quorum. -/
theorem self_mem_quorums {m : Finset Server} (hm : m.Nonempty) : m ∈ Quorums m := by
  refine ⟨Finset.Subset.refl m, ?_⟩
  have hpos : 0 < m.card := Finset.card_pos.mpr hm
  omega

/-- Any two majority quorums of the same configuration intersect. -/
theorem quorumsOverlap_self (m : Finset Server) : QuorumsOverlap m m := by
  classical
  intro Q₁ hQ₁ Q₂ hQ₂
  have hunion : Q₁ ∪ Q₂ ⊆ m := Finset.union_subset hQ₁.1 hQ₂.1
  have hcard_u : (Q₁ ∪ Q₂).card ≤ m.card := Finset.card_le_card hunion
  have hadd : (Q₁ ∪ Q₂).card + (Q₁ ∩ Q₂).card = Q₁.card + Q₂.card :=
    Finset.card_union_add_card_inter Q₁ Q₂
  have hpos : 0 < (Q₁ ∩ Q₂).card := by
    have h1 := hQ₁.2
    have h2 := hQ₂.2
    omega
  obtain ⟨n, hn⟩ := Finset.card_pos.mp hpos
  exact ⟨n, Finset.mem_inter.mp hn⟩

/-- Quorum overlap is symmetric. -/
theorem quorumsOverlap_symm {m₁ m₂ : Finset Server}
    (h : QuorumsOverlap m₁ m₂) : QuorumsOverlap m₂ m₁ := by
  intro Q₂ hQ₂ Q₁ hQ₁
  obtain ⟨n, hn1, hn2⟩ := h Q₁ hQ₁ Q₂ hQ₂
  exact ⟨n, hn2, hn1⟩

end Quorums

section Logs

variable {Server : Type*}

/-- `InLog st i t s` holds when server `s`'s log has 1-based index `i` within bounds and stores
term `t` at position `i` (Section 3, Definition 1 and Figure 5). -/
def InLog (st : State Server) (i t : ℕ) (s : Server) : Prop :=
  0 < i ∧ (st.log s)[i - 1]? = some t

/-- Characterization of `InLog`. -/
theorem inLog_iff {st : State Server} {i t : ℕ} {s : Server} :
    InLog st i t s ↔ 0 < i ∧ (st.log s)[i - 1]? = some t := Iff.rfl

/-- An entry in a server's log has 1-based index at most the log length. -/
theorem inLog_le_length {st : State Server} {i t : ℕ} {s : Server}
    (h : InLog st i t s) : i ≤ (st.log s).length := by
  have hlt : i - 1 < (st.log s).length := by
    by_contra hge
    have hnone : (st.log s)[i - 1]? = none := List.getElem?_eq_none (by omega)
    have hsome : (st.log s)[i - 1]? = some t := h.2
    rw [hnone] at hsome
    cases hsome
  have hpos := h.1
  omega

/-- An entry in a server's log belongs to the list `st.log s`. -/
theorem inLog_mem_log {st : State Server} {i t : ℕ} {s : Server}
    (h : InLog st i t s) : t ∈ st.log s :=
  List.mem_of_getElem? h.2

/-- A server's log stores at most one term at any given 1-based index. -/
theorem inLog_term_unique {st : State Server} {i t₁ t₂ : ℕ} {s : Server}
    (h₁ : InLog st i t₁ s) (h₂ : InLog st i t₂ s) : t₁ = t₂ := by
  have hsome : some t₁ = some t₂ := h₁.2.symm.trans h₂.2
  exact Option.some.inj hsome

/-- The 1-based index of an `InLog` entry is positive. -/
theorem inLog_pos {st : State Server} {i t : ℕ} {s : Server}
    (h : InLog st i t s) : 0 < i := h.1

/-- Extracting the 0-based `getElem` from `InLog`. -/
theorem inLog_getElem {st : State Server} {i t : ℕ} {s : Server}
    (h : InLog st i t s) :
    ∃ hlt : i - 1 < (st.log s).length, (st.log s)[i - 1] = t := by
  have hlt : i - 1 < (st.log s).length := by
    have hle := inLog_le_length h
    have hpos := h.1
    omega
  refine ⟨hlt, ?_⟩
  have hget : (st.log s)[i - 1]? = some (st.log s)[i - 1] := List.getElem?_eq_getElem hlt
  exact Option.some.inj (hget.symm.trans h.2)

/-- Constructing `InLog` from a valid 0-based `getElem`. -/
theorem inLog_of_getElem {st : State Server} {i t : ℕ} {s : Server}
    (hpos : 0 < i) (hlt : i - 1 < (st.log s).length) (heq : (st.log s)[i - 1] = t) :
    InLog st i t s := by
  refine ⟨hpos, ?_⟩
  rw [List.getElem?_eq_getElem hlt, heq]

/-- The term of the last entry in a log, or `0` if the log is empty (TLA+ `LastTerm`). -/
def lastTerm (l : List ℕ) : ℕ :=
  (l[l.length - 1]?).getD 0

/-- `lastTerm` of the empty log is `0`. -/
@[simp]
theorem lastTerm_nil : lastTerm [] = 0 := by
  unfold lastTerm
  rfl

/-- `lastTerm` of a nonempty log equals its last element at index `l.length - 1`. -/
theorem lastTerm_eq_getElem {l : List ℕ} (hl : 0 < l.length) :
    lastTerm l = l[l.length - 1]'(by omega) := by
  unfold lastTerm
  rw [List.getElem?_eq_getElem (by omega)]
  rfl

/-- For a nonempty log, `(l.length, lastTerm l)` is present in the log. -/
theorem inLog_lastTerm {st : State Server} {s : Server} (hl : 0 < (st.log s).length) :
    InLog st (st.log s).length (lastTerm (st.log s)) s := by
  refine inLog_of_getElem hl (by omega) ?_
  exact (lastTerm_eq_getElem hl).symm

/-- `LogUpToDate l₁ l₂` holds when log `l₁` is at least as up-to-date as log `l₂` in the standard
Raft election comparison (`LastTerm(l₁) > LastTerm(l₂)` or equal last terms and
`Len(l₁) ≥ Len(l₂)`). -/
def LogUpToDate (l₁ l₂ : List ℕ) : Prop :=
  lastTerm l₂ < lastTerm l₁ ∨ (lastTerm l₁ = lastTerm l₂ ∧ l₂.length ≤ l₁.length)

/-- Characterization of `LogUpToDate`. -/
theorem logUpToDate_iff {l₁ l₂ : List ℕ} :
    LogUpToDate l₁ l₂ ↔
      lastTerm l₂ < lastTerm l₁ ∨ (lastTerm l₁ = lastTerm l₂ ∧ l₂.length ≤ l₁.length) := Iff.rfl

/-- `LogUpToDate` is reflexive. -/
theorem logUpToDate_refl (l : List ℕ) : LogUpToDate l l :=
  Or.inr ⟨rfl, le_rfl⟩

/-- `InLog` depends only on the server's log. -/
theorem inLog_congr_log {st₁ st₂ : State Server} {i t : ℕ} {s : Server}
    (hlog : st₁.log s = st₂.log s) : InLog st₁ i t s ↔ InLog st₂ i t s := by
  simp only [inLog_iff, hlog]

/-- Appending an entry to a log preserves all existing `InLog` entries. -/
theorem inLog_of_append {st st' : State Server} {s : Server} {e i t : ℕ}
    (hlog : st'.log s = st.log s ++ [e]) (h : InLog st i t s) : InLog st' i t s := by
  obtain ⟨hlt, heq⟩ := inLog_getElem h
  refine inLog_of_getElem h.1 ?_ ?_
  · rw [hlog, List.length_append, List.length_singleton]
    omega
  · simp only [hlog]
    rw [List.getElem_append_left hlt, heq]

/-- An entry in an appended log either already existed in the original log or is the newly appended
last entry. -/
theorem inLog_append_cases {st st' : State Server} {s : Server} {e i t : ℕ}
    (hlog : st'.log s = st.log s ++ [e]) (h : InLog st' i t s) :
    InLog st i t s ∨ (i = (st.log s).length + 1 ∧ t = e) := by
  obtain ⟨hlt, heq⟩ := inLog_getElem h
  rw [hlog, List.length_append, List.length_singleton] at hlt
  have hpos := h.1
  by_cases hlt' : i - 1 < (st.log s).length
  · left
    refine inLog_of_getElem hpos hlt' ?_
    have hlt_app : i - 1 < (st'.log s).length := by
      rw [hlog, List.length_append, List.length_singleton]
      omega
    have hget : (st'.log s)[i - 1]'hlt_app = (st.log s)[i - 1]'hlt' := by
      simp only [hlog]
      exact List.getElem_append_left hlt'
    exact hget.symm.trans heq
  · right
    have hi : i = (st.log s).length + 1 := by omega
    refine ⟨hi, ?_⟩
    have hlt_app : i - 1 < (st'.log s).length := by
      rw [hlog, List.length_append, List.length_singleton]
      omega
    have hget : (st'.log s)[i - 1]'hlt_app = e := by
      simp only [hlog, hi, Nat.add_sub_cancel]
      simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton]
    exact heq.symm.trans hget

/-- The newly appended entry is present at index `(st.log s).length + 1`. -/
theorem inLog_append_last {st st' : State Server} {s : Server} {e : ℕ}
    (hlog : st'.log s = st.log s ++ [e]) :
    InLog st' ((st.log s).length + 1) e s := by
  refine inLog_of_getElem (Nat.succ_pos _) ?_ ?_
  · rw [hlog, List.length_append, List.length_singleton]
    omega
  · simp only [hlog, Nat.add_sub_cancel]
    simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton]

/-- `InLog` on a `dropLast` log is equivalent to `InLog` on the original log at an index strictly
less than the original length. -/
theorem inLog_dropLast_iff {st st' : State Server} {s : Server} {i t : ℕ}
    (hlog : st'.log s = (st.log s).dropLast) :
    InLog st' i t s ↔ InLog st i t s ∧ i < (st.log s).length := by
  constructor
  · intro h
    obtain ⟨hlt, heq⟩ := inLog_getElem h
    have hlen : (st'.log s).length = (st.log s).length - 1 := by
      rw [hlog, List.length_dropLast]
    have hlt_orig : i - 1 < (st.log s).length := by omega
    have hi_lt : i < (st.log s).length := by
      have hpos := h.1
      omega
    refine ⟨inLog_of_getElem h.1 hlt_orig ?_, hi_lt⟩
    have hget : (st'.log s)[i - 1]'hlt = (st.log s)[i - 1]'hlt_orig := by
      simp only [hlog, List.getElem_dropLast]
    exact hget.symm.trans heq
  · rintro ⟨h, hi_lt⟩
    obtain ⟨hlt_orig, heq⟩ := inLog_getElem h
    have hlt : i - 1 < (st'.log s).length := by
      rw [hlog, List.length_dropLast]
      have hpos := h.1
      omega
    refine inLog_of_getElem h.1 hlt ?_
    have hget : (st'.log s)[i - 1]'hlt = (st.log s)[i - 1]'hlt_orig := by
      simp only [hlog, List.getElem_dropLast]
    exact hget.trans heq

/-- If `st₁.log s₁` is a prefix of `st₂.log s₂`, then any `InLog` entry in `s₁` is in `s₂`. -/
theorem inLog_of_prefix {st₁ st₂ : State Server} {s₁ s₂ : Server} {i t : ℕ}
    (hpre : st₁.log s₁ <+: st₂.log s₂) (h : InLog st₁ i t s₁) : InLog st₂ i t s₂ := by
  obtain ⟨r, hr⟩ := hpre
  obtain ⟨hlt, heq⟩ := inLog_getElem h
  refine inLog_of_getElem h.1 ?_ ?_
  · rw [← hr, List.length_append]
    omega
  · simp only [← hr]
    rw [List.getElem_append_left hlt, heq]

/-- If `st₁.log s₁` is a prefix of `st₂.log s₂`, then any `InLog` entry in `s₂` at an index
bounded by `(st₁.log s₁).length` is also in `s₁`. -/
theorem inLog_of_prefix_le {st₁ st₂ : State Server} {s₁ s₂ : Server} {i t : ℕ}
    (hpre : st₁.log s₁ <+: st₂.log s₂) (h : InLog st₂ i t s₂) (hle : i ≤ (st₁.log s₁).length) :
    InLog st₁ i t s₁ := by
  obtain ⟨r, hr⟩ := hpre
  obtain ⟨hlt₂, heq⟩ := inLog_getElem h
  have hlt₁ : i - 1 < (st₁.log s₁).length := by
    have hpos := h.1
    omega
  refine inLog_of_getElem h.1 hlt₁ ?_
  have hget : (st₂.log s₂)[i - 1]'hlt₂ = (st₁.log s₁)[i - 1]'hlt₁ := by
    simp only [← hr]
    exact List.getElem_append_left hlt₁
  exact hget.symm.trans heq

end Logs

section ConfigOrder

variable {Server : Type*}

/-- `NewerConfig st s t` holds when server `s`'s configuration is strictly newer than server `t`'s
in the lexicographic `(configTerm, configVersion)` order (Section 2.2). -/
def NewerConfig (st : State Server) (s t : Server) : Prop :=
  st.configTerm t < st.configTerm s ∨
    (st.configTerm s = st.configTerm t ∧ st.configVersion t < st.configVersion s)

/-- `NewerOrEqualConfig st s t` holds when server `s`'s configuration is at least as new as server
`t`'s in the lexicographic `(configTerm, configVersion)` order. -/
def NewerOrEqualConfig (st : State Server) (s t : Server) : Prop :=
  st.configTerm t < st.configTerm s ∨
    (st.configTerm s = st.configTerm t ∧ st.configVersion t ≤ st.configVersion s)

/-- Characterization of `NewerConfig`. -/
theorem newerConfig_iff {st : State Server} {s t : Server} :
    NewerConfig st s t ↔
      st.configTerm t < st.configTerm s ∨
        (st.configTerm s = st.configTerm t ∧ st.configVersion t < st.configVersion s) := Iff.rfl

/-- Characterization of `NewerOrEqualConfig`. -/
theorem newerOrEqualConfig_iff {st : State Server} {s t : Server} :
    NewerOrEqualConfig st s t ↔
      st.configTerm t < st.configTerm s ∨
        (st.configTerm s = st.configTerm t ∧ st.configVersion t ≤ st.configVersion s) := Iff.rfl

/-- `NewerConfig` is irreflexive. -/
theorem newerConfig_irrefl (st : State Server) (s : Server) : ¬ NewerConfig st s s := by
  intro h
  rcases h with hlt | ⟨_, hlt⟩ <;> omega

/-- `NewerConfig` is transitive. -/
theorem newerConfig_trans {st : State Server} {a b c : Server}
    (hab : NewerConfig st a b) (hbc : NewerConfig st b c) : NewerConfig st a c := by
  rcases hab with h1 | ⟨heq1, hv1⟩ <;> rcases hbc with h2 | ⟨heq2, hv2⟩
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inr ⟨heq1.trans heq2, by omega⟩

/-- `NewerOrEqualConfig st s t` is the negation of `NewerConfig st t s`. -/
theorem newerOrEqualConfig_iff_not_newerConfig {st : State Server} {s t : Server} :
    NewerOrEqualConfig st s t ↔ ¬ NewerConfig st t s := by
  constructor
  · intro h hneg
    rcases h with h1 | ⟨heq1, hv1⟩ <;> rcases hneg with h2 | ⟨heq2, hv2⟩ <;> omega
  · intro hnot
    by_cases hlt : st.configTerm t < st.configTerm s
    · exact Or.inl hlt
    · by_cases hgt : st.configTerm s < st.configTerm t
      · exact False.elim (hnot (Or.inl hgt))
      · have heq : st.configTerm s = st.configTerm t := by omega
        refine Or.inr ⟨heq, ?_⟩
        by_contra hvn
        exact hnot (Or.inr ⟨heq.symm, by omega⟩)

/-- `NewerConfig` implies `configTerm` is weakly increasing. -/
theorem newerConfig_configTerm_le {st : State Server} {s t : Server}
    (h : NewerConfig st s t) : st.configTerm t ≤ st.configTerm s := by
  rcases h with hlt | ⟨heq, _⟩ <;> omega

/-- `NewerOrEqualConfig` is reflexive. -/
theorem newerOrEqualConfig_refl (st : State Server) (s : Server) :
    NewerOrEqualConfig st s s :=
  Or.inr ⟨rfl, le_rfl⟩

/-- `NewerConfig` implies `NewerOrEqualConfig`. -/
theorem newerOrEqualConfig_of_newerConfig {st : State Server} {s t : Server}
    (h : NewerConfig st s t) : NewerOrEqualConfig st s t := by
  rcases h with hlt | ⟨heq, hv⟩
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, le_of_lt hv⟩

/-- Server `s`'s configuration is disabled if every quorum of `st.config s` contains some server
with a strictly newer configuration. -/
def ConfigDisabled (st : State Server) (s : Server) : Prop :=
  ∀ Q ∈ Quorums (st.config s), ∃ n ∈ Q, NewerConfig st n s

/-- The set of servers whose configurations are not disabled (`ActiveConfigSet`). -/
def ActiveConfigSet (st : State Server) : Set Server :=
  { s | ¬ ConfigDisabled st s }

/-- Characterization of membership in `ActiveConfigSet`. -/
theorem mem_activeConfigSet_iff {st : State Server} {s : Server} :
    s ∈ ActiveConfigSet st ↔ ∃ Q ∈ Quorums (st.config s), ∀ n ∈ Q, NewerOrEqualConfig st s n := by
  unfold ActiveConfigSet ConfigDisabled
  simp only [Set.mem_ofPred_eq, not_forall, not_exists, not_and]
  constructor
  · rintro ⟨Q, hQ, hall⟩
    exact ⟨Q, hQ, fun n hn ↦ newerOrEqualConfig_iff_not_newerConfig.mpr (hall n hn)⟩
  · rintro ⟨Q, hQ, hall⟩
    exact ⟨Q, hQ, fun n hn ↦ newerOrEqualConfig_iff_not_newerConfig.mp (hall n hn)⟩

/-- On a finite nonempty server set with nonempty configurations, `ActiveConfigSet` is nonempty
(witnessed by any server maximizing `(configTerm, configVersion)`). -/
theorem activeConfigSet_nonempty [Finite Server] [Nonempty Server]
    {st : State Server} (hne : ∀ s : Server, (st.config s).Nonempty) :
    (ActiveConfigSet st).Nonempty := by
  have _ : Fintype Server := Fintype.ofFinite Server
  let f : Server → Lex (ℕ × ℕ) := fun s ↦ toLex (st.configTerm s, st.configVersion s)
  obtain ⟨smax, _, hmax⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  refine ⟨smax, mem_activeConfigSet_iff.mpr ⟨st.config smax, self_mem_quorums (hne smax), ?_⟩⟩
  intro n _
  have hle : f n ≤ f smax := hmax n (Finset.mem_univ n)
  rw [Prod.Lex.le_iff] at hle
  rw [newerOrEqualConfig_iff]
  rcases hle with hlt | ⟨heq, hv⟩
  · exact Or.inl hlt
  · exact Or.inr ⟨heq.symm, hv⟩

/-- `ActiveConfigSet` depends only on `config`, `configVersion`, and `configTerm`. -/
theorem activeConfigSet_congr {st₁ st₂ : State Server}
    (hc : st₁.config = st₂.config) (hv : st₁.configVersion = st₂.configVersion)
    (ht : st₁.configTerm = st₂.configTerm) :
    ActiveConfigSet st₁ = ActiveConfigSet st₂ := by
  ext s
  simp only [mem_activeConfigSet_iff, newerOrEqualConfig_iff, hc, hv, ht]

/-- `ActiveConfigSet` is preserved when `config`, `configVersion`, and `configTerm` are pointwise
unchanged. -/
theorem mem_activeConfigSet_congr {st₁ st₂ : State Server} {s : Server}
    (hc : st₁.config = st₂.config) (hv : st₁.configVersion = st₂.configVersion)
    (ht : st₁.configTerm = st₂.configTerm) :
    s ∈ ActiveConfigSet st₁ ↔ s ∈ ActiveConfigSet st₂ := by
  rw [activeConfigSet_congr hc hv ht]

/-- Monotonicity of `NewerOrEqualConfig` when all servers' `(configTerm, configVersion)` only
increase and `s` stays fixed. -/
theorem mem_activeConfigSet_of_monotone {st st' : State Server} {s : Server}
    (hcfg : st'.config s = st.config s)
    (hver : st'.configVersion s = st.configVersion s)
    (hterm : st'.configTerm s = st.configTerm s)
    (hmono : ∀ n : Server,
      st.configTerm n < st'.configTerm n ∨
        (st'.configTerm n = st.configTerm n ∧ st.configVersion n ≤ st'.configVersion n))
    (hact : s ∈ ActiveConfigSet st') :
    s ∈ ActiveConfigSet st := by
  rw [mem_activeConfigSet_iff] at hact ⊢
  obtain ⟨Q, hQ, hall⟩ := hact
  refine ⟨Q, hcfg ▸ hQ, fun n hn ↦ ?_⟩
  have h1 := hall n hn
  rw [newerOrEqualConfig_iff, hver, hterm] at h1
  rw [newerOrEqualConfig_iff]
  rcases h1 with hlt | ⟨heq, hle⟩ <;> rcases hmono n with hmt | ⟨hmt, hmv⟩
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inr ⟨heq.trans hmt, by omega⟩

end ConfigOrder

section ActionPredicates

variable {Server : Type*}

/-- Reconfiguration quorum check: a quorum of `st.config s` has installed `s`'s exact
`(configVersion, configTerm)`. -/
def ConfigQuorumCheck (st : State Server) (s : Server) : Prop :=
  ∃ Q ∈ Quorums (st.config s), ∀ t ∈ Q,
    st.configVersion t = st.configVersion s ∧ st.configTerm t = st.configTerm s

/-- Term quorum check: a quorum of `st.config s` is in `s`'s current term. -/
def TermQuorumCheck (st : State Server) (s : Server) : Prop :=
  ∃ Q ∈ Quorums (st.config s), ∀ t ∈ Q, st.currentTerm t = st.currentTerm s

/-- Oplog commitment check for reconfiguration: every committed entry is replicated on a quorum
of `st.config s` (Figure 3). -/
def OplogCommitment (st : State Server) (s : Server) : Prop :=
  ∀ c ∈ st.committed, ∃ Q ∈ Quorums (st.config s), ∀ t ∈ Q, InLog st c.index c.entryTerm t

/-- Action `CommitEntry(s, Q, ind)`: primary `s` commits log index `ind` (whose entry term equals
`currentTerm s`) once every server in a quorum `Q ∈ Quorums (st.config s)` contains that entry
and is in `currentTerm s` (Figure 3). -/
def CommitEntry (s : Server) (Q : Finset Server) (ind : ℕ) (st st' : State Server) : Prop :=
  st.state s = .primary ∧
  Q ∈ Quorums (st.config s) ∧
  InLog st ind (st.currentTerm s) s ∧
  (∀ t ∈ Q, InLog st ind (st.currentTerm s) t ∧ st.currentTerm t = st.currentTerm s) ∧
  st' = { st with
    committed := insert ⟨ind, st.currentTerm s, st.currentTerm s⟩ st.committed }

/-- Initial state predicate `MRRInit`: all logs are empty, `committed = ∅`, all terms are `0`,
all servers are `secondary`, `configVersion = 1`, `configTerm = 0`, and all servers share some
nonempty initial configuration `initConfig` (Section 3, Definition 3). -/
def MRRInit (st : State Server) : Prop :=
  ∃ initConfig : Finset Server,
    initConfig.Nonempty ∧
    st.log = (fun _ ↦ []) ∧
    st.committed = ∅ ∧
    st.currentTerm = (fun _ ↦ 0) ∧
    st.state = (fun _ ↦ .secondary) ∧
    st.config = (fun _ ↦ initConfig) ∧
    st.configVersion = (fun _ ↦ 1) ∧
    st.configTerm = (fun _ ↦ 0)

/-- Temporal "always" operator `□ P` on an infinite behavior `ss : Cslib.ωSequence (State Server)`
(Section 2.3.1). -/
def Always (P : State Server → Prop) (ss : Cslib.ωSequence (State Server)) : Prop :=
  ∀ i : ℕ, P (ss i)

/-- Characterization of `ConfigQuorumCheck`. -/
theorem configQuorumCheck_iff {st : State Server} {s : Server} :
    ConfigQuorumCheck st s ↔
      ∃ Q ∈ Quorums (st.config s), ∀ t ∈ Q,
        st.configVersion t = st.configVersion s ∧ st.configTerm t = st.configTerm s := Iff.rfl

/-- Characterization of `TermQuorumCheck`. -/
theorem termQuorumCheck_iff {st : State Server} {s : Server} :
    TermQuorumCheck st s ↔
      ∃ Q ∈ Quorums (st.config s), ∀ t ∈ Q, st.currentTerm t = st.currentTerm s := Iff.rfl

/-- Characterization of `OplogCommitment`. -/
theorem oplogCommitment_iff {st : State Server} {s : Server} :
    OplogCommitment st s ↔
      ∀ c ∈ st.committed, ∃ Q ∈ Quorums (st.config s),
        ∀ t ∈ Q, InLog st c.index c.entryTerm t := Iff.rfl

/-- Characterization of `CommitEntry`. -/
theorem commitEntry_iff {s : Server} {Q : Finset Server} {ind : ℕ} {st st' : State Server} :
    CommitEntry s Q ind st st' ↔
      st.state s = .primary ∧
      Q ∈ Quorums (st.config s) ∧
      InLog st ind (st.currentTerm s) s ∧
      (∀ t ∈ Q, InLog st ind (st.currentTerm s) t ∧ st.currentTerm t = st.currentTerm s) ∧
      st' = { st with
        committed := insert ⟨ind, st.currentTerm s, st.currentTerm s⟩ st.committed } := Iff.rfl

/-- Characterization of `MRRInit`. -/
theorem mrrInit_iff {st : State Server} :
    MRRInit st ↔
      ∃ initConfig : Finset Server,
        initConfig.Nonempty ∧
        st.log = (fun _ ↦ []) ∧
        st.committed = ∅ ∧
        st.currentTerm = (fun _ ↦ 0) ∧
        st.state = (fun _ ↦ .secondary) ∧
        st.config = (fun _ ↦ initConfig) ∧
        st.configVersion = (fun _ ↦ 1) ∧
        st.configTerm = (fun _ ↦ 0) := Iff.rfl

/-- Characterization of `Always`. -/
theorem always_iff {P : State Server → Prop} {ss : Cslib.ωSequence (State Server)} :
    Always P ss ↔ ∀ i : ℕ, P (ss i) := Iff.rfl

/-- `MRRInit` implies `Nonempty Server`. -/
theorem nonempty_of_mrrInit {st : State Server} (h : MRRInit st) : Nonempty Server := by
  obtain ⟨initConfig, ⟨s, _⟩, _⟩ := h
  exact ⟨s⟩

end ActionPredicates

section Actions

variable {Server : Type*} [DecidableEq Server]

/-- Action `ClientRequest(s)`: primary `s` appends an entry stamped with `currentTerm s` to its
log (Figure 3). -/
def ClientRequest (s : Server) (st st' : State Server) : Prop :=
  st.state s = .primary ∧
  st' = { st with log := Function.update st.log s (st.log s ++ [st.currentTerm s]) }

/-- Action `GetEntries(s, t)`: secondary `s` appends the next entry from `t`'s log provided `t`'s
log is longer and matches `s`'s last entry when `s`'s log is nonempty (Figure 3). -/
def GetEntries (s t : Server) (st st' : State Server) : Prop :=
  st.state s = .secondary ∧
  (st.log s).length < (st.log t).length ∧
  (0 < (st.log s).length →
    (st.log t)[(st.log s).length - 1]? = some (lastTerm (st.log s))) ∧
  ∃ e : ℕ, (st.log t)[(st.log s).length]? = some e ∧
    st' = { st with log := Function.update st.log s (st.log s ++ [e]) }

/-- Action `RollbackEntries(s, t)`: secondary `s` drops the last entry of its log when `t` has a
strictly higher last term and `s`'s log does not match `t` at `s`'s last index (Figure 3). -/
def RollbackEntries (s t : Server) (st st' : State Server) : Prop :=
  st.state s = .secondary ∧
  0 < (st.log s).length ∧
  lastTerm (st.log s) < lastTerm (st.log t) ∧
  ¬ ((st.log s).length ≤ (st.log t).length ∧
      (st.log t)[(st.log s).length - 1]? = some (lastTerm (st.log s))) ∧
  st' = { st with log := Function.update st.log s (st.log s).dropLast }

/-- Action `SendConfig(s, t)`: secondary `t` installs server `s`'s strictly newer configuration
(Figure 3). -/
def SendConfig (s t : Server) (st st' : State Server) : Prop :=
  st.state t = .secondary ∧
  NewerConfig st s t ∧
  st' = { st with
    config := Function.update st.config t (st.config s)
    configVersion := Function.update st.configVersion t (st.configVersion s)
    configTerm := Function.update st.configTerm t (st.configTerm s) }

/-- Action `Reconfig(s, newConfig)`: primary `s` transitions to a new nonempty configuration
whose quorums overlap `st.config s`, provided `ConfigQuorumCheck`, `TermQuorumCheck`, and
`OplogCommitment` all hold (Figure 3). -/
def Reconfig (s : Server) (newConfig : Finset Server) (st st' : State Server) : Prop :=
  st.state s = .primary ∧
  newConfig.Nonempty ∧
  QuorumsOverlap (st.config s) newConfig ∧
  ConfigQuorumCheck st s ∧
  TermQuorumCheck st s ∧
  OplogCommitment st s ∧
  st' = { st with
    config := Function.update st.config s newConfig
    configVersion := Function.update st.configVersion s (st.configVersion s + 1)
    configTerm := Function.update st.configTerm s (st.currentTerm s) }

/-- Action `BecomeLeader(s, Q)`: server `s` wins election in `newTerm = st.currentTerm s + 1`
from a voting quorum `Q ∈ Quorums (st.config s)` with `s ∈ Q`, where every voter `v ∈ Q` has
strictly older term, older-or-equal configuration, and no more up-to-date log (Figure 3). -/
def BecomeLeader (s : Server) (Q : Finset Server) (st st' : State Server) : Prop :=
  s ∈ Q ∧
  Q ∈ Quorums (st.config s) ∧
  (∀ v ∈ Q, st.currentTerm v < st.currentTerm s + 1) ∧
  (∀ v ∈ Q, NewerOrEqualConfig st s v) ∧
  (∀ v ∈ Q, LogUpToDate (st.log s) (st.log v)) ∧
  st' = { st with
    currentTerm := fun v ↦ if v ∈ Q then st.currentTerm s + 1 else st.currentTerm v
    state := fun v ↦ if v = s then .primary else if v ∈ Q then .secondary else st.state v
    configTerm := Function.update st.configTerm s (st.currentTerm s + 1) }

/-- Action `UpdateTerms(s, t)`: server `t` adopts server `s`'s strictly higher term and steps
down to `secondary` (Figure 3). -/
def UpdateTerms (s t : Server) (st st' : State Server) : Prop :=
  st.currentTerm t < st.currentTerm s ∧
  st' = { st with
    currentTerm := Function.update st.currentTerm t (st.currentTerm s)
    state := Function.update st.state t .secondary }

/-- Label type enumerating the eight actions of *MongoRaftReconfig* (Figure 3). -/
inductive Action (Server : Type*) where
  /-- `ClientRequest(s)`. -/
  | clientRequest (s : Server)
  /-- `GetEntries(s, t)`. -/
  | getEntries (s t : Server)
  /-- `RollbackEntries(s, t)`. -/
  | rollbackEntries (s t : Server)
  /-- `CommitEntry(s, Q, ind)`. -/
  | commitEntry (s : Server) (Q : Finset Server) (ind : ℕ)
  /-- `SendConfig(s, t)`. -/
  | sendConfig (s t : Server)
  /-- `Reconfig(s, newConfig)`. -/
  | reconfig (s : Server) (newConfig : Finset Server)
  /-- `BecomeLeader(s, Q)`. -/
  | becomeLeader (s : Server) (Q : Finset Server)
  /-- `UpdateTerms(s, t)`. -/
  | updateTerms (s t : Server)

/-- Transition predicate associated with each `Action` label. -/
def ActionStep (a : Action Server) (st st' : State Server) : Prop :=
  match a with
  | .clientRequest s => ClientRequest s st st'
  | .getEntries s t => GetEntries s t st st'
  | .rollbackEntries s t => RollbackEntries s t st st'
  | .commitEntry s Q ind => CommitEntry s Q ind st st'
  | .sendConfig s t => SendConfig s t st st'
  | .reconfig s newConfig => Reconfig s newConfig st st'
  | .becomeLeader s Q => BecomeLeader s Q st st'
  | .updateTerms s t => UpdateTerms s t st st'

/-- Next-state relation `MRRNext` as the disjunction of the eight actions (Figure 3 and Equation
(6)). -/
def MRRNext (st st' : State Server) : Prop :=
  ∃ a : Action Server, ActionStep a st st'

/-- Next-state relation allowing stuttering steps `[MRRNext]_vars` (Section 2.3.1 and
Definition 3). -/
def MRRNextOrStutter (st st' : State Server) : Prop :=
  MRRNext st st' ∨ st' = st

/-- The *MongoRaftReconfig* protocol as a `Cslib.LTS` whose `some a` transitions execute action
`a` and whose `none` transitions represent TLA+ stuttering steps. -/
def mrrLTS : Cslib.LTS (State Server) (Option (Action Server)) where
  Tr st μ st' :=
    match μ with
    | some a => ActionStep a st st'
    | none => st' = st

/-- The *MongoRaftReconfig* temporal specification `MRRSpec ≜ MRRInit ∧ □ [MRRNext]_vars`
(Section 3, Definition 3). -/
def MRRSpec (ss : Cslib.ωSequence (State Server)) : Prop :=
  MRRInit (ss 0) ∧ ∀ i : ℕ, MRRNextOrStutter (ss i) (ss (i + 1))

/-- Equivalence between `MRRSpec` and `Cslib.LTS.OmegaExecution` of `mrrLTS`. -/
theorem mrrSpec_iff_omegaExecution {ss : Cslib.ωSequence (State Server)} :
    MRRSpec ss ↔
      MRRInit (ss 0) ∧ ∃ μs, (mrrLTS (Server := Server)).OmegaExecution ss μs := by
  constructor
  · rintro ⟨hinit, hstep⟩
    refine ⟨hinit, ?_⟩
    classical
    have htr : ∀ i : ℕ, ∃ μ : Option (Action Server),
        (mrrLTS (Server := Server)).Tr (ss i) μ (ss (i + 1)) := by
      intro i
      rcases hstep i with ⟨a, ha⟩ | heq
      · exact ⟨some a, ha⟩
      · exact ⟨none, heq⟩
    choose μs hμs using htr
    exact ⟨μs, hμs⟩
  · rintro ⟨hinit, μs, hω⟩
    refine ⟨hinit, fun i ↦ ?_⟩
    have htr := hω i
    cases hμ : μs i with
    | none =>
      rw [hμ] at htr
      exact Or.inr htr
    | some a =>
      rw [hμ] at htr
      exact Or.inl ⟨a, htr⟩

/-- Characterization of `ClientRequest`. -/
theorem clientRequest_iff {s : Server} {st st' : State Server} :
    ClientRequest s st st' ↔
      st.state s = .primary ∧
      st' = { st with log := Function.update st.log s (st.log s ++ [st.currentTerm s]) } := Iff.rfl

/-- Characterization of `GetEntries`. -/
theorem getEntries_iff {s t : Server} {st st' : State Server} :
    GetEntries s t st st' ↔
      st.state s = .secondary ∧
      (st.log s).length < (st.log t).length ∧
      (0 < (st.log s).length →
        (st.log t)[(st.log s).length - 1]? = some (lastTerm (st.log s))) ∧
      ∃ e : ℕ, (st.log t)[(st.log s).length]? = some e ∧
        st' = { st with log := Function.update st.log s (st.log s ++ [e]) } := Iff.rfl

/-- Characterization of `RollbackEntries`. -/
theorem rollbackEntries_iff {s t : Server} {st st' : State Server} :
    RollbackEntries s t st st' ↔
      st.state s = .secondary ∧
      0 < (st.log s).length ∧
      lastTerm (st.log s) < lastTerm (st.log t) ∧
      ¬ ((st.log s).length ≤ (st.log t).length ∧
          (st.log t)[(st.log s).length - 1]? = some (lastTerm (st.log s))) ∧
      st' = { st with log := Function.update st.log s (st.log s).dropLast } := Iff.rfl

/-- Characterization of `SendConfig`. -/
theorem sendConfig_iff {s t : Server} {st st' : State Server} :
    SendConfig s t st st' ↔
      st.state t = .secondary ∧
      NewerConfig st s t ∧
      st' = { st with
        config := Function.update st.config t (st.config s)
        configVersion := Function.update st.configVersion t (st.configVersion s)
        configTerm := Function.update st.configTerm t (st.configTerm s) } := Iff.rfl

/-- Characterization of `Reconfig`. -/
theorem reconfig_iff {s : Server} {newConfig : Finset Server} {st st' : State Server} :
    Reconfig s newConfig st st' ↔
      st.state s = .primary ∧
      newConfig.Nonempty ∧
      QuorumsOverlap (st.config s) newConfig ∧
      ConfigQuorumCheck st s ∧
      TermQuorumCheck st s ∧
      OplogCommitment st s ∧
      st' = { st with
        config := Function.update st.config s newConfig
        configVersion := Function.update st.configVersion s (st.configVersion s + 1)
        configTerm := Function.update st.configTerm s (st.currentTerm s) } := Iff.rfl

/-- Characterization of `BecomeLeader`. -/
theorem becomeLeader_iff {s : Server} {Q : Finset Server} {st st' : State Server} :
    BecomeLeader s Q st st' ↔
      s ∈ Q ∧
      Q ∈ Quorums (st.config s) ∧
      (∀ v ∈ Q, st.currentTerm v < st.currentTerm s + 1) ∧
      (∀ v ∈ Q, NewerOrEqualConfig st s v) ∧
      (∀ v ∈ Q, LogUpToDate (st.log s) (st.log v)) ∧
      st' = { st with
        currentTerm := fun v ↦ if v ∈ Q then st.currentTerm s + 1 else st.currentTerm v
        state := fun v ↦ if v = s then .primary else if v ∈ Q then .secondary else st.state v
        configTerm := Function.update st.configTerm s (st.currentTerm s + 1) } := Iff.rfl

/-- Characterization of `UpdateTerms`. -/
theorem updateTerms_iff {s t : Server} {st st' : State Server} :
    UpdateTerms s t st st' ↔
      st.currentTerm t < st.currentTerm s ∧
      st' = { st with
        currentTerm := Function.update st.currentTerm t (st.currentTerm s)
        state := Function.update st.state t .secondary } := Iff.rfl

/-- Characterization of `ActionStep` on `clientRequest`. -/
@[simp]
theorem actionStep_clientRequest {s : Server} {st st' : State Server} :
    ActionStep (.clientRequest s) st st' ↔ ClientRequest s st st' := Iff.rfl

/-- Characterization of `ActionStep` on `getEntries`. -/
@[simp]
theorem actionStep_getEntries {s t : Server} {st st' : State Server} :
    ActionStep (.getEntries s t) st st' ↔ GetEntries s t st st' := Iff.rfl

/-- Characterization of `ActionStep` on `rollbackEntries`. -/
@[simp]
theorem actionStep_rollbackEntries {s t : Server} {st st' : State Server} :
    ActionStep (.rollbackEntries s t) st st' ↔ RollbackEntries s t st st' := Iff.rfl

/-- Characterization of `ActionStep` on `commitEntry`. -/
@[simp]
theorem actionStep_commitEntry {s : Server} {Q : Finset Server} {ind : ℕ} {st st' : State Server} :
    ActionStep (.commitEntry s Q ind) st st' ↔ CommitEntry s Q ind st st' := Iff.rfl

/-- Characterization of `ActionStep` on `sendConfig`. -/
@[simp]
theorem actionStep_sendConfig {s t : Server} {st st' : State Server} :
    ActionStep (.sendConfig s t) st st' ↔ SendConfig s t st st' := Iff.rfl

/-- Characterization of `ActionStep` on `reconfig`. -/
@[simp]
theorem actionStep_reconfig {s : Server} {newConfig : Finset Server} {st st' : State Server} :
    ActionStep (.reconfig s newConfig) st st' ↔ Reconfig s newConfig st st' := Iff.rfl

/-- Characterization of `ActionStep` on `becomeLeader`. -/
@[simp]
theorem actionStep_becomeLeader {s : Server} {Q : Finset Server} {st st' : State Server} :
    ActionStep (.becomeLeader s Q) st st' ↔ BecomeLeader s Q st st' := Iff.rfl

/-- Characterization of `ActionStep` on `updateTerms`. -/
@[simp]
theorem actionStep_updateTerms {s t : Server} {st st' : State Server} :
    ActionStep (.updateTerms s t) st st' ↔ UpdateTerms s t st st' := Iff.rfl

/-- Characterization of `MRRNext`. -/
theorem mrrNext_iff {st st' : State Server} :
    MRRNext st st' ↔ ∃ a : Action Server, ActionStep a st st' := Iff.rfl

/-- Characterization of `MRRNextOrStutter`. -/
theorem mrrNextOrStutter_iff {st st' : State Server} :
    MRRNextOrStutter st st' ↔ MRRNext st st' ∨ st' = st := Iff.rfl

/-- Transition characterization for `mrrLTS` on action labels. -/
@[simp]
theorem mrrLTS_tr_some {a : Action Server} {st st' : State Server} :
    (mrrLTS (Server := Server)).Tr st (some a) st' ↔ ActionStep a st st' := Iff.rfl

/-- Transition characterization for `mrrLTS` on stuttering labels. -/
@[simp]
theorem mrrLTS_tr_none {st st' : State Server} :
    (mrrLTS (Server := Server)).Tr st none st' ↔ st' = st := Iff.rfl

/-- Characterization of `MRRSpec`. -/
theorem mrrSpec_iff {ss : Cslib.ωSequence (State Server)} :
    MRRSpec ss ↔ MRRInit (ss 0) ∧ ∀ i : ℕ, MRRNextOrStutter (ss i) (ss (i + 1)) := Iff.rfl

end Actions

section SafetyProperties

variable {Server : Type*}

/-- **Definition 1 (`def:leader-completeness`)**: *Leader Completeness*. Every committed entry
committed in a term strictly earlier than a primary's current term is present in that primary's
log. -/
def LeaderCompleteness (st : State Server) : Prop :=
  ∀ s : Server, ∀ c ∈ st.committed,
    st.state s = .primary → c.commitTerm < st.currentTerm s → InLog st c.index c.entryTerm s

/-- Characterization of `LeaderCompleteness`. -/
theorem leaderCompleteness_iff {st : State Server} :
    LeaderCompleteness st ↔
      ∀ s : Server, ∀ c ∈ st.committed,
        st.state s = .primary → c.commitTerm < st.currentTerm s →
          InLog st c.index c.entryTerm s := Iff.rfl

/-- `LeaderCompleteness` is preserved when `log`, `committed`, `state`, and `currentTerm` are
unchanged. -/
theorem LeaderCompleteness.congr {st st' : State Server} (h : LeaderCompleteness st)
    (hlog : st'.log = st.log) (hcomm : st'.committed = st.committed)
    (hstate : st'.state = st.state) (hterm : st'.currentTerm = st.currentTerm) :
    LeaderCompleteness st' := by
  intro s c hc hs hlt
  rw [hcomm] at hc
  rw [hstate] at hs
  rw [hterm] at hlt
  exact (inLog_congr_log (congrFun hlog s)).mpr (h s c hc hs hlt)

/-- **Definition 2 (`def:state-machine-safety`) & Figure 5**: *State Machine Safety*. Any two
committed entries at the same log index are identical (in particular, have the same term). -/
def StateMachineSafety (st : State Server) : Prop :=
  ∀ c₁ ∈ st.committed, ∀ c₂ ∈ st.committed, c₁.index = c₂.index → c₁ = c₂

/-- Characterization of `StateMachineSafety`. -/
theorem stateMachineSafety_iff {st : State Server} :
    StateMachineSafety st ↔
      ∀ c₁ ∈ st.committed, ∀ c₂ ∈ st.committed, c₁.index = c₂.index → c₁ = c₂ := Iff.rfl

/-- Term-equality form of `StateMachineSafety` matching Definition 2 (`ind_i = ind_j ⇒ t_i = t_j`)
literally. -/
theorem stateMachineSafety_term_eq {st : State Server} (h : StateMachineSafety st)
    {c₁ c₂ : CommittedEntry} (hc₁ : c₁ ∈ st.committed) (hc₂ : c₂ ∈ st.committed)
    (hidx : c₁.index = c₂.index) :
    c₁.entryTerm = c₂.entryTerm ∧ c₁.commitTerm = c₂.commitTerm := by
  have heq := h c₁ hc₁ c₂ hc₂ hidx
  exact ⟨congrArg CommittedEntry.entryTerm heq, congrArg CommittedEntry.commitTerm heq⟩

end SafetyProperties

end Papers.arxiv_2109_11987

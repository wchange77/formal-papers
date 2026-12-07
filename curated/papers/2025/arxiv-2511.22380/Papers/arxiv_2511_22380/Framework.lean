module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaya Alpturer, Ron van der Meyden, Sushmita
   Ruj, Godfrey Wong, "Optimality of Simultaneous Consensus with Limited Information Exchange
   (Extended Abstract)", arXiv:2511.22380, https://arxiv.org/abs/2511.22380, DOI:
   https://doi.org/10.4204/EPTCS.437.17. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Simultaneous Byzantine Agreement with Limited Information Exchange: Framework

This module formalizes Section 2 (`sec:framework`) and the protocol-comparison definitions of
Section 3 (`sec:optimality`) of Alpturer, van der Meyden, Ruj, and Wong,
*Optimality of Simultaneous Consensus with Limited Information Exchange (Extended Abstract)*
(`arXiv:2511.22380`).

## Main definitions

- `Action`: decision actions (`decide v` for `v : Fin 2`, or `noop`).
- `Adversary n t`: hard crash-failure adversary in `Crash_t` over `n` agents.
- `LocalExchange` / `Exchange`: synchronous round-based information-exchange protocols.
- `DecisionProtocol`: per-agent decision functions on nonfailed local states.
- `RunId n t` and `runState`: uniquely determined runs of `(P, E)` in `Crash_t`.
- `Formula` and `Formula.Satisfies`: epistemic modal logic with `K_i`, `E_N`, `C_N`, and `D_N`.
- `Agreement`, `Validity`, `Simultaneity`, `Termination`, `SelfAgreement`, `IsSBA`, `ProtLe`,
  `IsOptimalSBA`, and `IsOptimumSBA`.
-/

namespace Papers.arxiv_2511_22380

public section

/-- Actions available to each agent in the Simultaneous Byzantine Agreement (SBA) problem:
either decide a binary value `v ∈ {0, 1}` or perform `noop`. -/
inductive Action : Type
  | decide (v : Fin 2)
  | noop
  deriving DecidableEq, Repr

/-- Extract the decided value if an action is `Action.decide v`, or `none` for `Action.noop`. -/
def Action.decidedVal : Action → Option (Fin 2)
  | .decide v => some v
  | .noop => none

/-- `decidedVal` on `Action.decide v` returns `some v`. -/
@[simp]
theorem Action.decidedVal_decide (v : Fin 2) : (Action.decide v).decidedVal = some v := by rfl

/-- `decidedVal` on `Action.noop` returns `none`. -/
@[simp]
theorem Action.decidedVal_noop : Action.noop.decidedVal = none := by rfl

/-- An adversary in the hard crash-failure model `Crash_t` for `n` agents (`sec:framework`).
`deliver m i j = true` means agent `i`'s round-`m + 1` message is delivered to agent `j`;
`deliver m i i = false` indicates that agent `i` crashes in (or before) round `m + 1`. -/
@[ext]
structure Adversary (n t : ℕ) : Type where
  /-- Delivery predicate: `deliver m i j = true` iff `i`'s message in round `m + 1` reaches `j`. -/
  deliver : ℕ → Fin n → Fin n → Bool
  /-- Only a crashing (or already crashed) agent can fail to deliver a message. -/
  crash_of_drop : ∀ m i j, deliver m i j = false → deliver m i i = false
  /-- Once an agent crashes in round `m + 1`, it sends no messages in any later round `m' + 1`. -/
  stay_crashed : ∀ m m' i k, m < m' → deliver m i i = false → deliver m' i k = false
  /-- At most `t` agents ever experience a failure. -/
  card_faulty_le : ∀ S : Finset (Fin n), (∀ i ∈ S, ∃ m, deliver m i i = false) → S.card ≤ t

/-- The set of agents that crash at some round under adversary `F`. -/
noncomputable def Adversary.faultySet {n t : ℕ} (F : Adversary n t) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i : Fin n ↦ ∃ m, F.deliver m i i = false

/-- Membership characterization of `Adversary.faultySet`. -/
theorem Adversary.mem_faultySet {n t : ℕ} (F : Adversary n t) (i : Fin n) :
    i ∈ F.faultySet ↔ ∃ m, F.deliver m i i = false := by
  classical
  change i ∈ Finset.univ.filter (fun j : Fin n ↦ ∃ m, F.deliver m j j = false) ↔ _
  simp

/-- The set of faulty agents under `F` has cardinality at most `t`. -/
theorem Adversary.card_faultySet_le {n t : ℕ} (F : Adversary n t) :
    F.faultySet.card ≤ t :=
  F.card_faulty_le F.faultySet fun i hi ↦ (F.mem_faultySet i).mp hi

/-- Whether agent `i` is nonfailed at time `m` under adversary `F`:
at time `0` every agent is alive; at time `m + 1`, agent `i` is alive iff `F.deliver m i i = true`.
By `stay_crashed`, this is equivalent to `∀ k < m, F.deliver k i i = true`. -/
def Adversary.isAlive {n t : ℕ} (F : Adversary n t) : ℕ → Fin n → Bool
  | 0, _ => true
  | m + 1, i => F.deliver m i i

/-- Every agent is alive at time `0`. -/
@[simp]
theorem Adversary.isAlive_zero {n t : ℕ} (F : Adversary n t) (i : Fin n) :
    F.isAlive 0 i = true := by rfl

/-- At time `m + 1`, agent `i` is alive iff `F.deliver m i i = true`. -/
@[simp]
theorem Adversary.isAlive_succ {n t : ℕ} (F : Adversary n t) (m : ℕ) (i : Fin n) :
    F.isAlive (m + 1) i = F.deliver m i i := by rfl

/-- Agent `i` is alive at time `m` iff it did not crash in any earlier round `k < m`. -/
theorem Adversary.isAlive_iff_forall_lt {n t : ℕ} (F : Adversary n t) (m : ℕ) (i : Fin n) :
    F.isAlive m i = true ↔ ∀ k < m, F.deliver k i i = true := by
  cases m with
  | zero => simp
  | succ m =>
    constructor
    · intro h k hk
      by_cases hlt : k < m
      · by_contra hne
        have hf : F.deliver k i i = false := Bool.eq_false_iff.mpr hne
        have := F.stay_crashed k m i i hlt hf
        simp [this] at h
      · have heq : k = m := by omega
        subst heq
        exact h
    · intro h
      exact h m (Nat.lt_succ_self m)

/-- Survival is downward closed in time. -/
theorem Adversary.isAlive_of_le {n t : ℕ} (F : Adversary n t) {m₁ m₂ : ℕ} {i : Fin n}
    (hle : m₁ ≤ m₂) (h : F.isAlive m₂ i = true) : F.isAlive m₁ i = true := by
  rw [F.isAlive_iff_forall_lt] at h ⊢
  intro k hk
  exact h k (lt_of_lt_of_le hk hle)

/-- An agent already crashed at time `m` sends no messages in round `m + 1`. -/
theorem Adversary.deliver_eq_false_of_isAlive_false {n t : ℕ} (F : Adversary n t) {m : ℕ}
    {i j : Fin n} (h : F.isAlive m i = false) : F.deliver m i j = false := by
  cases m with
  | zero => simp at h
  | succ m => exact F.stay_crashed m (m + 1) i j (Nat.lt_succ_self m) h

/-- An agent that survives round `m + 1` delivers its message to every agent in round `m + 1`. -/
theorem Adversary.deliver_eq_true_of_isAlive_succ {n t : ℕ} (F : Adversary n t) {m : ℕ}
    {i j : Fin n} (h : F.isAlive (m + 1) i = true) : F.deliver m i j = true := by
  by_contra hne
  have hf : F.deliver m i j = false := Bool.eq_false_iff.mpr hne
  have := F.crash_of_drop m i j hf
  simp [this] at h

/-- An agent crashed at time `m` belongs to `faultySet`. -/
theorem Adversary.mem_faultySet_of_isAlive_false {n t : ℕ} (F : Adversary n t) {m : ℕ}
    {i : Fin n} (h : F.isAlive m i = false) : i ∈ F.faultySet := by
  cases m with
  | zero => simp at h
  | succ m =>
    rw [F.mem_faultySet]
    exact ⟨m, h⟩

/-- Any agent that drops a message in round `m + 1` belongs to `faultySet`. -/
theorem Adversary.mem_faultySet_of_deliver_false {n t : ℕ} (F : Adversary n t) {m : ℕ}
    {i j : Fin n} (h : F.deliver m i j = false) : i ∈ F.faultySet := by
  rw [F.mem_faultySet]
  exact ⟨m, F.crash_of_drop m i j h⟩

/-- The set `N(r, m)` of nonfailed agents at time `m` under adversary `F`. -/
def Adversary.nonfailed {n t : ℕ} (F : Adversary n t) (m : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ F.isAlive m i = true

/-- The set of agents that have crashed by time `m` under adversary `F`. -/
def Adversary.crashedBy {n t : ℕ} (F : Adversary n t) (m : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ F.isAlive m i = false

/-- Membership characterization of `Adversary.nonfailed`. -/
theorem Adversary.mem_nonfailed {n t : ℕ} (F : Adversary n t) (m : ℕ) (i : Fin n) :
    i ∈ F.nonfailed m ↔ F.isAlive m i = true := by
  change i ∈ Finset.univ.filter (fun j ↦ F.isAlive m j = true) ↔ _
  simp

/-- Membership characterization of `Adversary.crashedBy`. -/
theorem Adversary.mem_crashedBy {n t : ℕ} (F : Adversary n t) (m : ℕ) (i : Fin n) :
    i ∈ F.crashedBy m ↔ F.isAlive m i = false := by
  change i ∈ Finset.univ.filter (fun j ↦ F.isAlive m j = false) ↔ _
  simp

/-- Nonfailed sets are antitone in time. -/
theorem Adversary.nonfailed_anti {n t : ℕ} (F : Adversary n t) {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) :
    F.nonfailed m₂ ⊆ F.nonfailed m₁ := by
  intro i hi
  rw [F.mem_nonfailed] at hi ⊢
  exact F.isAlive_of_le hle hi

/-- Every agent crashed by time `m` belongs to `faultySet`. -/
theorem Adversary.crashedBy_subset_faultySet {n t : ℕ} (F : Adversary n t) (m : ℕ) :
    F.crashedBy m ⊆ F.faultySet := by
  intro i hi
  rw [F.mem_crashedBy] at hi
  exact F.mem_faultySet_of_isAlive_false hi

/-- At most `t` agents have crashed by time `m`. -/
theorem Adversary.card_crashedBy_le {n t : ℕ} (F : Adversary n t) (m : ℕ) :
    (F.crashedBy m).card ≤ t :=
  le_trans (Finset.card_le_card (F.crashedBy_subset_faultySet m)) F.card_faultySet_le

/-- Crashed sets are monotone in time. -/
theorem Adversary.crashedBy_mono {n t : ℕ} (F : Adversary n t) {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) :
    F.crashedBy m₁ ⊆ F.crashedBy m₂ := by
  intro i hi
  rw [F.mem_crashedBy] at hi ⊢
  by_contra hne
  have ht : F.isAlive m₂ i = true := Bool.eq_true_of_not_eq_false hne
  have := F.isAlive_of_le hle ht
  simp [hi] at this

/-- Nonfailed and crashed agents partition `Fin n` at every time `m`. -/
theorem Adversary.card_nonfailed_add_card_crashedBy {n t : ℕ} (F : Adversary n t) (m : ℕ) :
    (F.nonfailed m).card + (F.crashedBy m).card = n := by
  have hdisj : Disjoint (F.nonfailed m) (F.crashedBy m) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    rw [F.mem_nonfailed] at h1
    rw [F.mem_crashedBy] at h2
    simp [h1] at h2
  have hunion : F.nonfailed m ∪ F.crashedBy m = Finset.univ := by
    ext i
    simp only [Finset.mem_union, F.mem_nonfailed, F.mem_crashedBy, Finset.mem_univ, iff_true]
    cases F.isAlive m i <;> simp
  have := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, Fintype.card_fin] at this
  exact this.symm

/-- Under the standing assumption `t < n`, at least one agent is nonfailed at every time `m`. -/
theorem Adversary.nonfailed_nonempty {n t : ℕ} (F : Adversary n t) (ht : t < n) (m : ℕ) :
    (F.nonfailed m).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hemp
  have h1 := F.card_nonfailed_add_card_crashedBy m
  rw [hemp, Finset.card_empty, zero_add] at h1
  have h2 := F.card_crashedBy_le m
  omega

/-- The failure-free adversary in `Crash_t` in which all messages are always delivered. -/
def Adversary.failureFree (n t : ℕ) : Adversary n t where
  deliver _ _ _ := true
  crash_of_drop _ _ _ h := by simp at h
  stay_crashed _ _ _ _ _ h := by simp at h
  card_faulty_le S hS := by
    have hempty : S = ∅ := by
      ext i
      simp only [Finset.notMem_empty, iff_false]
      intro hi
      obtain ⟨m, hm⟩ := hS i hi
      simp at hm
    simp [hempty]

/-- `failureFree` delivers every message in every round. -/
@[simp]
theorem Adversary.failureFree_deliver (n t m : ℕ) (i j : Fin n) :
    (Adversary.failureFree n t).deliver m i j = true := by rfl

/-- Whether an adversary is failure-free (no agent ever crashes or drops a message). -/
def Adversary.IsFailureFree {n t : ℕ} (F : Adversary n t) : Prop :=
  ∀ m i j, F.deliver m i j = true

/-- Characterization of `Adversary.IsFailureFree`. -/
theorem Adversary.isFailureFree_iff {n t : ℕ} (F : Adversary n t) :
    F.IsFailureFree ↔ ∀ m i j, F.deliver m i j = true := by rfl

/-- `Adversary.failureFree` satisfies `IsFailureFree`. -/
theorem Adversary.failureFree_isFailureFree (n t : ℕ) : (Adversary.failureFree n t).IsFailureFree :=
  fun _ _ _ ↦ rfl

/-- Any failure-free adversary equals `Adversary.failureFree`. -/
theorem Adversary.eq_failureFree_of_isFailureFree {n t : ℕ} {F : Adversary n t}
    (h : F.IsFailureFree) : F = Adversary.failureFree n t := by
  ext m i j
  exact h m i j

/-- Round `m` (`1 ≤ m`, corresponding to transition index `m - 1`) is **clean** under adversary `F`
if for all nonfailed agents `i, j ∈ N(F, m)` and every sender `k`, `i` receives a message from `k`
in round `m` implies `j` also receives a message from `k` in round `m` (Definition "Clean Round",
Section 4, lines 923–927). -/
def Adversary.CleanRound {n t : ℕ} (F : Adversary n t) (m : ℕ) : Prop :=
  1 ≤ m ∧ ∀ i ∈ F.nonfailed m, ∀ j ∈ F.nonfailed m, ∀ k : Fin n,
    F.deliver (m - 1) k i = true → F.deliver (m - 1) k j = true

/-- Characterization of `Adversary.CleanRound`. -/
theorem Adversary.cleanRound_iff {n t : ℕ} (F : Adversary n t) (m : ℕ) :
    F.CleanRound m ↔
      1 ≤ m ∧ ∀ i ∈ F.nonfailed m, ∀ j ∈ F.nonfailed m, ∀ k : Fin n,
        F.deliver (m - 1) k i = true → F.deliver (m - 1) k j = true := by rfl

/-- Round `m` (`1 ≤ m`) has no newly crashing agents: every agent that crashes by time `m` had
already crashed by time `m - 1`. -/
def Adversary.NoNewCrash {n t : ℕ} (F : Adversary n t) (m : ℕ) : Prop :=
  1 ≤ m ∧ F.crashedBy m = F.crashedBy (m - 1)

/-- Characterization of `Adversary.NoNewCrash`. -/
theorem Adversary.noNewCrash_iff {n t : ℕ} (F : Adversary n t) (m : ℕ) :
    F.NoNewCrash m ↔ 1 ≤ m ∧ F.crashedBy m = F.crashedBy (m - 1) := by rfl

/-- Any round with no new crashes is clean. -/
theorem Adversary.cleanRound_of_noNewCrash {n t : ℕ} (F : Adversary n t) {m : ℕ}
    (h : F.NoNewCrash m) : F.CleanRound m := by
  refine ⟨h.1, fun i _ j _ k hki ↦ ?_⟩
  cases hm : m with
  | zero => exact absurd hm (by have := h.1; omega)
  | succ r =>
    subst hm
    simp only [Nat.add_sub_cancel] at hki ⊢
    by_contra hkj
    have hkjf : F.deliver r k j = false := Bool.eq_false_iff.mpr hkj
    have hkcrash : F.deliver r k k = false := F.crash_of_drop r k j hkjf
    have hmem : k ∈ F.crashedBy (r + 1) := by
      rw [F.mem_crashedBy, F.isAlive_succ]
      exact hkcrash
    have hmem' : k ∈ F.crashedBy r := by
      have heq : F.crashedBy (r + 1) = F.crashedBy r := by
        simpa using h.2
      rwa [← heq]
    rw [F.mem_crashedBy] at hmem'
    have hdrop := F.deliver_eq_false_of_isAlive_false (j := i) hmem'
    simp [hdrop] at hki

/-- Pigeonhole principle for crashes: across any `d` consecutive rounds `k + 1, ..., k + d`,
either some round has no new crash, or at least `d` new agents crash by time `k + d`. -/
theorem Adversary.exists_noNewCrash_or_card_crashedBy_ge {n t : ℕ} (F : Adversary n t)
    (k d : ℕ) :
    (∃ s, k + 1 ≤ s ∧ s ≤ k + d ∧ F.NoNewCrash s) ∨
      (F.crashedBy k).card + d ≤ (F.crashedBy (k + d)).card := by
  induction d with
  | zero => right; simp
  | succ d ih =>
    rcases ih with ⟨s, hs1, hs2, hnc⟩ | hcard
    · left; exact ⟨s, hs1, by omega, hnc⟩
    · by_cases heq : F.crashedBy (k + d + 1) = F.crashedBy (k + d)
      · left
        refine ⟨k + d + 1, by omega, by omega, by omega, ?_⟩
        rw [Nat.add_sub_cancel]
        exact heq
      · right
        have hsub : F.crashedBy (k + d) ⊆ F.crashedBy (k + d + 1) :=
          F.crashedBy_mono (Nat.le_succ _)
        have hssub : F.crashedBy (k + d) ⊂ F.crashedBy (k + d + 1) :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦ heq h.symm⟩
        have hlt := Finset.card_lt_card hssub
        have hidx : k + (d + 1) = k + d + 1 := by omega
        rw [hidx]
        omega

/-- By time `m ≥ min (t + 1) (n - 1)`, either some round `1 ≤ s ≤ m` has no new crashes (and hence
is clean), or at most one nonfailed agent remains at time `m`. -/
theorem Adversary.exists_noNewCrash_or_card_nonfailed_le_one {n t : ℕ} (F : Adversary n t)
    {m : ℕ} (hm : min (t + 1) (n - 1) ≤ m) :
    (∃ s, 1 ≤ s ∧ s ≤ m ∧ F.NoNewCrash s) ∨ (F.nonfailed m).card ≤ 1 := by
  rcases F.exists_noNewCrash_or_card_crashedBy_ge 0 m with ⟨s, hs1, hs2, hnc⟩ | hcard
  · left
    exact ⟨s, by omega, by omega, hnc⟩
  · right
    have hct := F.card_crashedBy_le m
    have hsum := F.card_nonfailed_add_card_crashedBy m
    have h0 : (F.crashedBy 0).card = 0 := by
      simp [Adversary.crashedBy]
    rw [h0, zero_add] at hcard
    omega

/-- A local synchronous information-exchange protocol `E_i` for agent `i` in an `n`-agent system
(`sec:framework`). Nonfailed local states live in `State`, while the crashed state is represented
by `none : Option State` in `runState`. -/
@[ext]
structure LocalExchange (n : ℕ) (State : Type*) (Msg : Fin n → Type*) (i : Fin n) : Type _ where
  /-- Bijective embedding of binary initial values `{0, 1}` into initial local states `I_i`. -/
  init : Fin 2 → State
  /-- Distinct initial values correspond to distinct initial states (`init_i` is a bijection). -/
  init_injective : Function.Injective init
  /-- Local clock reading `time_i : L_i → ℕ`. -/
  time : State → ℕ
  /-- Initial states have clock reading `0`. -/
  time_init : ∀ v, time (init v) = 0
  /-- Message selection function `μ_i(s, a)` returning the message vector to send. -/
  send : State → Action → (j : Fin n) → Option (Msg i)
  /-- Non-crashed state update function `δ_i(s, a, recv)`. -/
  update : State → Action → ((j : Fin n) → Option (Msg j)) → State
  /-- Synchrony: each round increments the local clock by `1`. -/
  time_update : ∀ s a recv, time (update s a recv) = time s + 1

/-- An information-exchange protocol `E = ⟨E_1, ..., E_n⟩` for `n` agents. -/
abbrev Exchange (n : ℕ) (State Msg : Fin n → Type*) : Type _ :=
  ∀ i : Fin n, LocalExchange n (State i) Msg i

/-- An information-exchange protocol does not transmit information about actions (`sec:framework`,
lines 432–438) if neither `send` nor `update` depends on the action argument. -/
def Exchange.ActionIndependent {n : ℕ} {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) : Prop :=
  ∀ (i : Fin n) (s : State i) (a₁ a₂ : Action),
    (E i).send s a₁ = (E i).send s a₂ ∧
    ∀ recv, (E i).update s a₁ recv = (E i).update s a₂ recv

/-- Characterization of `Exchange.ActionIndependent`. -/
theorem Exchange.actionIndependent_iff {n : ℕ} {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) :
    E.ActionIndependent ↔
      ∀ (i : Fin n) (s : State i) (a₁ a₂ : Action),
        (E i).send s a₁ = (E i).send s a₂ ∧
        ∀ recv, (E i).update s a₁ recv = (E i).update s a₂ recv := Iff.rfl

/-- A decision protocol `P = ⟨P_1, ..., P_n⟩` mapping each nonfailed local state of agent `i`
to an action in `Action`. -/
abbrev DecisionProtocol (n : ℕ) (State : Fin n → Type*) : Type _ :=
  ∀ i : Fin n, State i → Action

/-- The noop decision protocol that always outputs `Action.noop`. -/
def DecisionProtocol.noop {n : ℕ} {State : Fin n → Type*} : DecisionProtocol n State :=
  fun _ _ ↦ Action.noop

/-- Identifying data of a run in `I_{P, E, Crash_t}`: initial values for all agents and a crash
adversary `adv ∈ Crash_t`. Because transitions are deterministic, `RunId n t` uniquely indexes
all runs of any protocol in `Crash_t`, and corresponding runs across protocols share the exact
same `RunId`. -/
@[ext]
structure RunId (n t : ℕ) : Type where
  /-- Initial binary value `init_i(r_i(0))` of each agent `i`. -/
  initVal : Fin n → Fin 2
  /-- Environment state encoding the crash adversary `F ∈ Crash_t`. -/
  adv : Adversary n t

/-- Local state `r_i(m)` of agent `i` at time `m` in run `r` of protocol `(P, E)`.
`none` represents the special `crashed` state; `some s` represents nonfailed local state `s`. -/
def runState {n t : ℕ} {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State)
    (r : RunId n t) : ℕ → ∀ i : Fin n, Option (State i)
  | 0, i => some ((E i).init (r.initVal i))
  | m + 1, i =>
    match runState E P r m i with
    | none => none
    | some si =>
      if r.adv.deliver m i i = false then
        none
      else
        let recv : (j : Fin n) → Option (Msg j) := fun j ↦
          if r.adv.deliver m j i = true then
            match runState E P r m j with
            | none => none
            | some sj => (E j).send sj (P j sj) i
          else
            none
        some ((E i).update si (P i si) recv)

/-- Initial local state of agent `i` at time `0`. -/
@[simp]
theorem runState_zero {n t : ℕ} {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State)
    (r : RunId n t) (i : Fin n) :
    runState E P r 0 i = some ((E i).init (r.initVal i)) := by rfl

/-- Transition equation for `runState` at round `m + 1`. -/
theorem runState_succ {n t : ℕ} {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State)
    (r : RunId n t) (m : ℕ) (i : Fin n) :
    runState E P r (m + 1) i =
      match runState E P r m i with
      | none => none
      | some si =>
        if r.adv.deliver m i i = false then
          none
        else
          let recv : (j : Fin n) → Option (Msg j) := fun j ↦
            if r.adv.deliver m j i = true then
              match runState E P r m j with
              | none => none
              | some sj => (E j).send sj (P j sj) i
            else
              none
          some ((E i).update si (P i si) recv) := by rfl

/-- An agent's local state is `some _` iff it is alive under the adversary. -/
theorem runState_isSome_iff_isAlive {n t : ℕ} {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State)
    (r : RunId n t) (m : ℕ) (i : Fin n) :
    (runState E P r m i).isSome = r.adv.isAlive m i := by
  induction m with
  | zero => simp [runState]
  | succ m ih =>
    simp only [runState_succ, Adversary.isAlive_succ]
    cases hst : runState E P r m i with
    | none =>
      have hal : r.adv.isAlive m i = false := by
        simpa [hst] using ih.symm
      have hdel := r.adv.deliver_eq_false_of_isAlive_false (j := i) hal
      simp [hdel]
    | some si =>
      cases hdel : r.adv.deliver m i i <;> simp

/-- An agent's local state is `none` (`crashed`) iff `r.adv.isAlive m i = false`. -/
theorem runState_eq_none_iff_isAlive_false {n t : ℕ} {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State)
    (r : RunId n t) (m : ℕ) (i : Fin n) :
    runState E P r m i = none ↔ r.adv.isAlive m i = false := by
  have h := runState_isSome_iff_isAlive E P r m i
  cases hst : runState E P r m i <;> cases hal : r.adv.isAlive m i <;> simp_all

/-- An agent's local state is non-crashed iff it belongs to `N(r, m)`. -/
theorem runState_ne_none_iff_mem_nonfailed {n t : ℕ} {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State)
    (r : RunId n t) (m : ℕ) (i : Fin n) :
    runState E P r m i ≠ none ↔ i ∈ r.adv.nonfailed m := by
  rw [r.adv.mem_nonfailed, ne_eq, runState_eq_none_iff_isAlive_false]
  cases r.adv.isAlive m i <;> simp

/-- Synchrony: every nonfailed local state at time `m` has clock reading `m`. -/
theorem time_of_runState_eq_some {n t : ℕ} {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State)
    (r : RunId n t) (m : ℕ) (i : Fin n) {s : State i}
    (hs : runState E P r m i = some s) :
    (E i).time s = m := by
  induction m generalizing s with
  | zero =>
    simp only [runState_zero, Option.some.injEq] at hs
    rw [← hs, (E i).time_init]
  | succ m ih =>
    simp only [runState_succ] at hs
    cases hprev : runState E P r m i with
    | none => simp [hprev] at hs
    | some si =>
      simp only [hprev] at hs
      cases hdel : r.adv.deliver m i i with
      | false => simp [hdel] at hs
      | true =>
        simp only [hdel, Bool.true_eq_false, ↓reduceIte, Option.some.injEq] at hs
        rw [← hs, (E i).time_update, ih hprev]

/-- If `E` does not transmit information about actions, runs do not depend on `P`. -/
theorem runState_eq_of_actionIndependent {n t : ℕ} {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (hInd : E.ActionIndependent)
    (P₁ P₂ : DecisionProtocol n State) (r : RunId n t) (m : ℕ) (i : Fin n) :
    runState E P₁ r m i = runState E P₂ r m i := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
    simp only [runState_succ, ih]
    cases hst : runState E P₂ r m i with
    | none => rfl
    | some si =>
      cases hdel : r.adv.deliver m i i with
      | false => simp
      | true =>
        simp only [Bool.true_eq_false, ↓reduceIte, Option.some.injEq]
        refine Eq.trans ?_ ((hInd i si (P₁ i si) (P₂ i si)).2 _)
        congr 1
        funext j
        split_ifs with hji
        · cases runState E P₂ r m j with
          | none => rfl
          | some sj =>
            have hsend := (hInd j sj (P₁ j sj) (P₂ j sj)).1
            exact congrFun hsend i
        · rfl

/-- Canonical run state for an action-independent information exchange `E`, using `noop`. -/
def exchangeState {n t : ℕ} {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (r : RunId n t) (m : ℕ) (i : Fin n) : Option (State i) :=
  runState E DecisionProtocol.noop r m i

/-- `exchangeState` equals `runState` under `DecisionProtocol.noop`. -/
theorem exchangeState_eq_runState {n t : ℕ} {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (r : RunId n t) (m : ℕ) (i : Fin n) :
    exchangeState E r m i = runState E DecisionProtocol.noop r m i := by rfl

/-- For action-independent `E`, `runState E P` coincides with `exchangeState E`. -/
theorem runState_eq_exchangeState {n t : ℕ} {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (hInd : E.ActionIndependent)
    (P : DecisionProtocol n State) (r : RunId n t) (m : ℕ) (i : Fin n) :
    runState E P r m i = exchangeState E r m i :=
  runState_eq_of_actionIndependent E hInd P DecisionProtocol.noop r m i

/-- Indistinguishability `(r, m) ~_i (r', m')` in `I_{P, E, Crash_t}` (`sec:framework`, L568). -/
def Indist {n t : ℕ} {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State)
    (i : Fin n) (r : RunId n t) (m : ℕ) (r' : RunId n t) (m' : ℕ) : Prop :=
  runState E P r m i = runState E P r' m' i

/-- Characterization of `Indist` in terms of equal local states. -/
theorem indist_iff {n t : ℕ} {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State)
    (i : Fin n) (r : RunId n t) (m : ℕ) (r' : RunId n t) (m' : ℕ) :
    Indist E P i r m r' m' ↔ runState E P r m i = runState E P r' m' i := by rfl

/-- Reflexivity of indistinguishability. -/
theorem Indist.refl {n t : ℕ} {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State)
    (i : Fin n) (r : RunId n t) (m : ℕ) :
    Indist E P i r m r m := by rfl

/-- Symmetry of indistinguishability. -/
theorem Indist.symm {n t : ℕ} {State Msg : Fin n → Type*}
    {E : Exchange n State Msg} {P : DecisionProtocol n State}
    {i : Fin n} {r r' : RunId n t} {m m' : ℕ}
    (h : Indist E P i r m r' m') : Indist E P i r' m' r m := by
  exact Eq.symm h

/-- Transitivity of indistinguishability. -/
theorem Indist.trans {n t : ℕ} {State Msg : Fin n → Type*}
    {E : Exchange n State Msg} {P : DecisionProtocol n State}
    {i : Fin n} {r₁ r₂ r₃ : RunId n t} {m₁ m₂ m₃ : ℕ}
    (h₁ : Indist E P i r₁ m₁ r₂ m₂) (h₂ : Indist E P i r₂ m₂ r₃ m₃) :
    Indist E P i r₁ m₁ r₃ m₃ := by
  exact Eq.trans h₁ h₂

/-- Synchrony forces indistinguishable points for a nonfailed agent `i` to have equal times. -/
theorem Indist.time_eq {n t : ℕ} {State Msg : Fin n → Type*}
    {E : Exchange n State Msg} {P : DecisionProtocol n State}
    {i : Fin n} {r r' : RunId n t} {m m' : ℕ}
    (hi : i ∈ r.adv.nonfailed m) (h : Indist E P i r m r' m') : m = m' := by
  have hne : runState E P r m i ≠ none := (runState_ne_none_iff_mem_nonfailed E P r m i).mpr hi
  obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp hne
  have hs' : runState E P r' m' i = some s := Eq.trans (Eq.symm h) hs
  rw [← time_of_runState_eq_some E P r m i hs, time_of_runState_eq_some E P r' m' i hs']

/-- If `i` is nonfailed at `(r, m)` and `(r, m) ~_i (r', m')`, then `i` is nonfailed at
`(r', m')`. -/
theorem Indist.mem_nonfailed {n t : ℕ} {State Msg : Fin n → Type*}
    {E : Exchange n State Msg} {P : DecisionProtocol n State}
    {i : Fin n} {r r' : RunId n t} {m m' : ℕ}
    (hi : i ∈ r.adv.nonfailed m) (h : Indist E P i r m r' m') : i ∈ r'.adv.nonfailed m' := by
  rw [← runState_ne_none_iff_mem_nonfailed E P] at hi ⊢
  rwa [← h]

/-- One-step `N`-reachability between points in `I_{P, E, Crash_t}`. -/
def NStep {n t : ℕ} {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State)
    (r : RunId n t) (m : ℕ) (r' : RunId n t) (m' : ℕ) : Prop :=
  ∃ i ∈ r.adv.nonfailed m, Indist E P i r m r' m'

/-- Characterization of `NStep`. -/
theorem nStep_iff {n t : ℕ} {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State)
    (r : RunId n t) (m : ℕ) (r' : RunId n t) (m' : ℕ) :
    NStep E P r m r' m' ↔ ∃ i ∈ r.adv.nonfailed m, Indist E P i r m r' m' := by rfl

/-- Constructor for `NStep`. -/
theorem NStep.mk {n t : ℕ} {State Msg : Fin n → Type*}
    {E : Exchange n State Msg} {P : DecisionProtocol n State}
    {r r' : RunId n t} {m m' : ℕ} (i : Fin n) (hi : i ∈ r.adv.nonfailed m)
    (hind : Indist E P i r m r' m') : NStep E P r m r' m' :=
  ⟨i, hi, hind⟩

/-- One `N`-step preserves time by synchrony. -/
theorem NStep.time_eq {n t : ℕ} {State Msg : Fin n → Type*}
    {E : Exchange n State Msg} {P : DecisionProtocol n State}
    {r r' : RunId n t} {m m' : ℕ} (h : NStep E P r m r' m') : m = m' := by
  obtain ⟨i, hi, hind⟩ := h
  exact hind.time_eq hi

/-- One-step `N`-reachability is symmetric. -/
theorem NStep.symm {n t : ℕ} {State Msg : Fin n → Type*}
    {E : Exchange n State Msg} {P : DecisionProtocol n State}
    {r r' : RunId n t} {m m' : ℕ} (h : NStep E P r m r' m') : NStep E P r' m' r m := by
  obtain ⟨i, hi, hind⟩ := h
  exact ⟨i, hind.mem_nonfailed hi, hind.symm⟩

/-- `k`-step `N`-reachability between points in `I_{P, E, Crash_t}`. -/
inductive NReach {n t : ℕ} {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State) :
    ℕ → RunId n t → ℕ → RunId n t → ℕ → Prop
  | zero (r : RunId n t) (m : ℕ) : NReach E P 0 r m r m
  | succ {k : ℕ} {r₁ r₂ r₃ : RunId n t} {m₁ m₂ m₃ : ℕ} :
      NStep E P r₁ m₁ r₂ m₂ → NReach E P k r₂ m₂ r₃ m₃ → NReach E P (k + 1) r₁ m₁ r₃ m₃

/-- `k`-step `N`-reachability preserves time. -/
theorem NReach.time_eq {n t : ℕ} {State Msg : Fin n → Type*}
    {E : Exchange n State Msg} {P : DecisionProtocol n State}
    {k : ℕ} {r r' : RunId n t} {m m' : ℕ} (h : NReach E P k r m r' m') : m = m' := by
  induction h with
  | zero => rfl
  | succ hstep _ ih => exact hstep.time_eq.trans ih

/-- Concatenation of `N`-reachable paths. -/
theorem NReach.trans {n t : ℕ} {State Msg : Fin n → Type*}
    {E : Exchange n State Msg} {P : DecisionProtocol n State}
    {k₁ k₂ : ℕ} {r₁ r₂ r₃ : RunId n t} {m₁ m₂ m₃ : ℕ}
    (h₁ : NReach E P k₁ r₁ m₁ r₂ m₂) (h₂ : NReach E P k₂ r₂ m₂ r₃ m₃) :
    NReach E P (k₁ + k₂) r₁ m₁ r₃ m₃ := by
  induction h₁ with
  | zero => simpa using h₂
  | succ hstep _ ih =>
    rw [Nat.succ_add]
    exact .succ hstep (ih h₂)

/-- Reversal of a `k`-step `N`-reachable path. -/
theorem NReach.symm {n t : ℕ} {State Msg : Fin n → Type*}
    {E : Exchange n State Msg} {P : DecisionProtocol n State}
    {k : ℕ} {r r' : RunId n t} {m m' : ℕ} (h : NReach E P k r m r' m') :
    NReach E P k r' m' r m := by
  induction h with
  | zero => exact .zero _ _
  | succ hstep _ ih =>
    have h1 : NReach E P 1 _ _ _ _ := .succ hstep.symm (.zero _ _)
    simpa [Nat.add_comm] using ih.trans h1

/-- Multi-step `N`-reachability between points in `I_{P, E, Crash_t}`. -/
def NConnected {n t : ℕ} {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State)
    (r : RunId n t) (m : ℕ) (r' : RunId n t) (m' : ℕ) : Prop :=
  ∃ k, NReach E P k r m r' m'

/-- Characterization of `NConnected`. -/
theorem nConnected_iff {n t : ℕ} {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State)
    (r : RunId n t) (m : ℕ) (r' : RunId n t) (m' : ℕ) :
    NConnected E P r m r' m' ↔ ∃ k, NReach E P k r m r' m' := by rfl

/-- Reflexivity of `NConnected`. -/
theorem NConnected.refl {n t : ℕ} {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State)
    (r : RunId n t) (m : ℕ) : NConnected E P r m r m :=
  ⟨0, .zero r m⟩

/-- A single `N`-step implies `NConnected`. -/
theorem NConnected.of_step {n t : ℕ} {State Msg : Fin n → Type*}
    {E : Exchange n State Msg} {P : DecisionProtocol n State}
    {r r' : RunId n t} {m m' : ℕ} (h : NStep E P r m r' m') :
    NConnected E P r m r' m' :=
  ⟨1, .succ h (.zero _ _)⟩

/-- Transitivity of `NConnected`. -/
theorem NConnected.trans {n t : ℕ} {State Msg : Fin n → Type*}
    {E : Exchange n State Msg} {P : DecisionProtocol n State}
    {r₁ r₂ r₃ : RunId n t} {m₁ m₂ m₃ : ℕ}
    (h₁ : NConnected E P r₁ m₁ r₂ m₂) (h₂ : NConnected E P r₂ m₂ r₃ m₃) :
    NConnected E P r₁ m₁ r₃ m₃ := by
  obtain ⟨k₁, hk₁⟩ := h₁
  obtain ⟨k₂, hk₂⟩ := h₂
  exact ⟨k₁ + k₂, hk₁.trans hk₂⟩

/-- Symmetry of `NConnected`. -/
theorem NConnected.symm {n t : ℕ} {State Msg : Fin n → Type*}
    {E : Exchange n State Msg} {P : DecisionProtocol n State}
    {r r' : RunId n t} {m m' : ℕ} (h : NConnected E P r m r' m') :
    NConnected E P r' m' r m := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, hk.symm⟩

/-- Point-level proposition that some agent has initial value `v` (`∃ v`). -/
def existsInitVal {n t : ℕ} (v : Fin 2) (r : RunId n t) (_ : ℕ) : Prop :=
  ∃ j : Fin n, r.initVal j = v

/-- Characterization of `existsInitVal`. -/
theorem existsInitVal_iff {n t : ℕ} (v : Fin 2) (r : RunId n t) (m : ℕ) :
    existsInitVal v r m ↔ ∃ j : Fin n, r.initVal j = v := by rfl

/-- Point-level proposition that agent `i` is deciding value `v` at `(r, m)` (`deciding_i(v)`). -/
def isDeciding {n t : ℕ} {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State)
    (i : Fin n) (v : Fin 2) (r : RunId n t) (m : ℕ) : Prop :=
  ∃ s : State i, runState E P r m i = some s ∧ P i s = Action.decide v

/-- Characterization of `isDeciding`. -/
theorem isDeciding_iff {n t : ℕ} {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State)
    (i : Fin n) (v : Fin 2) (r : RunId n t) (m : ℕ) :
    isDeciding E P i v r m ↔
      ∃ s : State i, runState E P r m i = some s ∧ P i s = Action.decide v := by rfl

/-- Semantic knowledge operator `K_i φ` on point propositions (`sec:framework`, L580–582). -/
def Knows {n t : ℕ} {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State)
    (i : Fin n) (φ : RunId n t → ℕ → Prop) (r : RunId n t) (m : ℕ) : Prop :=
  ∀ r' m', Indist E P i r m r' m' → φ r' m'

/-- Characterization of `Knows`. -/
theorem knows_iff {n t : ℕ} {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State)
    (i : Fin n) (φ : RunId n t → ℕ → Prop) (r : RunId n t) (m : ℕ) :
    Knows E P i φ r m ↔ ∀ r' m', Indist E P i r m r' m' → φ r' m' := by rfl

/-- Semantic operator `E_N φ`: everyone in `N(r, m)` knows `φ` (`sec:framework`, L586–591). -/
def EveryoneKnows {n t : ℕ} {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State)
    (φ : RunId n t → ℕ → Prop) (r : RunId n t) (m : ℕ) : Prop :=
  ∀ i ∈ r.adv.nonfailed m, Knows E P i φ r m

/-- Characterization of `EveryoneKnows`. -/
theorem everyoneKnows_iff {n t : ℕ} {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State)
    (φ : RunId n t → ℕ → Prop) (r : RunId n t) (m : ℕ) :
    EveryoneKnows E P φ r m ↔ ∀ i ∈ r.adv.nonfailed m, Knows E P i φ r m := by rfl

/-- Iterated group knowledge `E_N^k φ` (`k ≥ 0`), with `E_N^0 φ = φ` and
`E_N^{k+1} φ = E_N (E_N^k φ)`. -/
def IterEveryoneKnows {n t : ℕ} {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State) :
    ℕ → (RunId n t → ℕ → Prop) → (RunId n t → ℕ → Prop)
  | 0, φ => φ
  | k + 1, φ => EveryoneKnows E P (IterEveryoneKnows E P k φ)

/-- Semantic common knowledge `C_N φ`: `∀ k ≥ 1, E_N^k φ` (`sec:framework`, L597–598). -/
def CommonKnowledge {n t : ℕ} {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State)
    (φ : RunId n t → ℕ → Prop) (r : RunId n t) (m : ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → IterEveryoneKnows E P k φ r m

/-- Characterization of `CommonKnowledge`. -/
theorem commonKnowledge_iff {n t : ℕ} {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State)
    (φ : RunId n t → ℕ → Prop) (r : RunId n t) (m : ℕ) :
    CommonKnowledge E P φ r m ↔ ∀ k : ℕ, 1 ≤ k → IterEveryoneKnows E P k φ r m := by rfl

/-- Semantic distributed knowledge `D_N φ` amongst `N(r, m)` (`sec:framework`, L601–606). -/
def DistributedKnowledge {n t : ℕ} {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State)
    (φ : RunId n t → ℕ → Prop) (r : RunId n t) (m : ℕ) : Prop :=
  ∀ r' : RunId n t, (∀ i ∈ r.adv.nonfailed m, Indist E P i r m r' m) → φ r' m

/-- Characterization of `DistributedKnowledge`. -/
theorem distributedKnowledge_iff {n t : ℕ} {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State)
    (φ : RunId n t → ℕ → Prop) (r : RunId n t) (m : ℕ) :
    DistributedKnowledge E P φ r m ↔
      ∀ r' : RunId n t, (∀ i ∈ r.adv.nonfailed m, Indist E P i r m r' m) → φ r' m := by rfl

/-- `E_N^1 φ` at `(r, m)` implies `φ r m` whenever `i ∈ N(r, m)`. -/
theorem eval_of_commonKnowledge {n t : ℕ} {State Msg : Fin n → Type*}
    {E : Exchange n State Msg} {P : DecisionProtocol n State}
    {φ : RunId n t → ℕ → Prop} {r : RunId n t} {m : ℕ} {i : Fin n}
    (hi : i ∈ r.adv.nonfailed m) (hck : CommonKnowledge E P φ r m) : φ r m :=
  hck 1 (le_refl 1) i hi r m (Indist.refl E P i r m)

/-- Congruence of `CommonKnowledge` under pointwise equivalence of propositions. -/
theorem commonKnowledge_congr {n t : ℕ} {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State)
    {φ ψ : RunId n t → ℕ → Prop} (h : ∀ r m, φ r m ↔ ψ r m) (r : RunId n t) (m : ℕ) :
    CommonKnowledge E P φ r m ↔ CommonKnowledge E P ψ r m := by
  have heq : φ = ψ := funext fun r' ↦ funext fun m' ↦ propext (h r' m')
  rw [heq]

/-- `E_N^k φ` holds at `(r, m)` iff `φ` holds at all `k`-step `N`-reachable points. -/
theorem iterEveryoneKnows_iff_nReach {n t : ℕ} {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State)
    (k : ℕ) (φ : RunId n t → ℕ → Prop) (r : RunId n t) (m : ℕ) :
    IterEveryoneKnows E P k φ r m ↔ ∀ r' m', NReach E P k r m r' m' → φ r' m' := by
  induction k generalizing r m with
  | zero =>
    constructor
    · intro h r' m' hreach
      cases hreach
      exact h
    · intro h
      exact h r m (.zero r m)
  | succ k ih =>
    constructor
    · intro h r' m' hreach
      cases hreach with
      | succ hstep hrest =>
        obtain ⟨i, hi, hind⟩ := hstep
        exact (ih _ _).mp (h i hi _ _ hind) _ _ hrest
    · intro h i hi r' m' hind
      rw [ih]
      intro r'' m'' hrest
      exact h r'' m'' (.succ ⟨i, hi, hind⟩ hrest)

/-- If `N(r, m)` is nonempty, `C_N φ` at `(r, m)` implies `φ` at every `N`-connected point. -/
theorem commonKnowledge_eval_of_nConnected {n t : ℕ} {State Msg : Fin n → Type*}
    {E : Exchange n State Msg} {P : DecisionProtocol n State}
    {φ : RunId n t → ℕ → Prop} {r r' : RunId n t} {m m' : ℕ}
    (hne : (r.adv.nonfailed m).Nonempty)
    (hck : CommonKnowledge E P φ r m) (hconn : NConnected E P r m r' m') :
    φ r' m' := by
  obtain ⟨k, hk⟩ := hconn
  cases k with
  | zero =>
    cases hk
    obtain ⟨i, hi⟩ := hne
    exact hck 1 (le_refl 1) i hi r m (Indist.refl E P i r m)
  | succ k =>
    exact (iterEveryoneKnows_iff_nReach E P (k + 1) φ r m).mp
      (hck (k + 1) (Nat.succ_pos k)) r' m' hk

/-- When `t < n`, `C_N φ` holds at `(r, m)` iff `φ` holds at all `N`-connected points. -/
theorem commonKnowledge_iff_nConnected {n t : ℕ} {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State)
    (ht : t < n) (φ : RunId n t → ℕ → Prop) (r : RunId n t) (m : ℕ) :
    CommonKnowledge E P φ r m ↔ ∀ r' m', NConnected E P r m r' m' → φ r' m' := by
  constructor
  · intro hck r' m' ⟨k, hk⟩
    cases k with
    | zero =>
      cases hk
      obtain ⟨i, hi⟩ := r.adv.nonfailed_nonempty ht m
      exact hck 1 (le_refl 1) i hi r m (Indist.refl E P i r m)
    | succ k =>
      have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
      exact (iterEveryoneKnows_iff_nReach E P (k + 1) φ r m).mp (hck (k + 1) hk1) r' m' hk
  · intro hall k _
    rw [iterEveryoneKnows_iff_nReach]
    intro r' m' hreach
    exact hall r' m' ⟨k, hreach⟩

/-- For any nonfailed agent `i ∈ N(r, m)`, `K_i(C_N φ)` is equivalent to `C_N φ`. -/
theorem knows_commonKnowledge_iff {n t : ℕ} {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State)
    (φ : RunId n t → ℕ → Prop) {r : RunId n t} {m : ℕ} {i : Fin n}
    (hi : i ∈ r.adv.nonfailed m) :
    Knows E P i (CommonKnowledge E P φ) r m ↔ CommonKnowledge E P φ r m := by
  constructor
  · intro h
    exact h r m (Indist.refl E P i r m)
  · intro hck r' m' hind k hk
    exact hck (k + 1) (by omega) i hi r' m' hind

/-- Common knowledge is invariant across `N`-connected points when `t < n`. -/
theorem commonKnowledge_invariant_nConnected {n t : ℕ} {State Msg : Fin n → Type*}
    {E : Exchange n State Msg} {P : DecisionProtocol n State}
    (ht : t < n) {φ : RunId n t → ℕ → Prop} {r r' : RunId n t} {m m' : ℕ}
    (hconn : NConnected E P r m r' m') :
    CommonKnowledge E P φ r m ↔ CommonKnowledge E P φ r' m' := by
  rw [commonKnowledge_iff_nConnected E P ht, commonKnowledge_iff_nConnected E P ht]
  exact ⟨fun h r'' m'' h2 ↦ h r'' m'' (hconn.trans h2),
         fun h r'' m'' h2 ↦ h r'' m'' (hconn.symm.trans h2)⟩

/-- For an action-independent exchange `E`, common knowledge of any fixed point proposition
does not depend on the decision protocol `P`. -/
theorem commonKnowledge_eq_of_actionIndependent {n t : ℕ} {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (hInd : E.ActionIndependent)
    (P₁ P₂ : DecisionProtocol n State) (φ : RunId n t → ℕ → Prop)
    (r : RunId n t) (m : ℕ) :
    CommonKnowledge E P₁ φ r m ↔ CommonKnowledge E P₂ φ r m := by
  have hind : ∀ (i : Fin n) (r₁ : RunId n t) (m₁ : ℕ) (r₂ : RunId n t) (m₂ : ℕ),
      Indist E P₁ i r₁ m₁ r₂ m₂ ↔ Indist E P₂ i r₁ m₁ r₂ m₂ := by
    intro i r₁ m₁ r₂ m₂
    simp only [Indist, runState_eq_of_actionIndependent E hInd P₁ P₂]
  have hstep : ∀ (r₁ : RunId n t) (m₁ : ℕ) (r₂ : RunId n t) (m₂ : ℕ),
      NStep E P₁ r₁ m₁ r₂ m₂ ↔ NStep E P₂ r₁ m₁ r₂ m₂ := by
    intro r₁ m₁ r₂ m₂
    simp only [NStep, hind]
  have hreach : ∀ (k : ℕ) (r₁ : RunId n t) (m₁ : ℕ) (r₂ : RunId n t) (m₂ : ℕ),
      NReach E P₁ k r₁ m₁ r₂ m₂ ↔ NReach E P₂ k r₁ m₁ r₂ m₂ := by
    intro k
    induction k with
    | zero =>
      intro r₁ m₁ r₂ m₂
      constructor <;> intro h <;> cases h <;> exact .zero _ _
    | succ k ih =>
      intro r₁ m₁ r₂ m₂
      constructor
      · intro h
        cases h with
        | succ hs hr => exact .succ ((hstep _ _ _ _).mp hs) ((ih _ _ _ _).mp hr)
      · intro h
        cases h with
        | succ hs hr => exact .succ ((hstep _ _ _ _).mpr hs) ((ih _ _ _ _).mpr hr)
  simp only [CommonKnowledge, iterEveryoneKnows_iff_nReach]
  exact ⟨fun h k hk r' m' hr ↦ h k hk r' m' ((hreach k r m r' m').mpr hr),
         fun h k hk r' m' hr ↦ h k hk r' m' ((hreach k r m r' m').mp hr)⟩

/-- Syntax of the epistemic modal logic used in `sec:framework` (lines 539–607), including
atomic propositions `∃ v`, `i ∈ N`, `clean`, and `deciding_i(v)`, boolean connectives,
and modal operators `K_i`, `E_N`, `C_N`, `D_N`. -/
inductive Formula (n : ℕ) : Type
  | existsVal (v : Fin 2)
  | memNonfailed (i : Fin n)
  | clean
  | deciding (i : Fin n) (v : Fin 2)
  | not (φ : Formula n)
  | and (φ ψ : Formula n)
  | or (φ ψ : Formula n)
  | knows (i : Fin n) (φ : Formula n)
  | everyoneKnows (φ : Formula n)
  | commonKnowledge (φ : Formula n)
  | distributedKnowledge (φ : Formula n)

/-- Satisfaction relation `(I_{P, E, Crash_t}, r, m) ⊨ φ` (`sec:framework`, lines 560–607). -/
def Formula.Satisfies {n t : ℕ} {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State) :
    Formula n → RunId n t → ℕ → Prop
  | .existsVal v, r, m => existsInitVal v r m
  | .memNonfailed i, r, m => i ∈ r.adv.nonfailed m
  | .clean, r, m => ∃ s, 1 ≤ s ∧ s ≤ m ∧ r.adv.CleanRound s
  | .deciding i v, r, m => isDeciding E P i v r m
  | .not φ, r, m => ¬ φ.Satisfies E P r m
  | .and φ ψ, r, m => φ.Satisfies E P r m ∧ ψ.Satisfies E P r m
  | .or φ ψ, r, m => φ.Satisfies E P r m ∨ ψ.Satisfies E P r m
  | .knows i φ, r, m => Knows E P i (φ.Satisfies E P) r m
  | .everyoneKnows φ, r, m => EveryoneKnows E P (φ.Satisfies E P) r m
  | .commonKnowledge φ, r, m => CommonKnowledge E P (φ.Satisfies E P) r m
  | .distributedKnowledge φ, r, m => DistributedKnowledge E P (φ.Satisfies E P) r m

/-- Satisfaction of atomic proposition `∃ v`. -/
@[simp]
theorem Formula.satisfies_existsVal {n t : ℕ} {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State) (v : Fin 2) (r : RunId n t) (m : ℕ) :
    (Formula.existsVal v).Satisfies E P r m ↔ existsInitVal v r m := by rfl

/-- Satisfaction of atomic proposition `i ∈ N`. -/
@[simp]
theorem Formula.satisfies_memNonfailed {n t : ℕ} {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State) (i : Fin n) (r : RunId n t) (m : ℕ) :
    (Formula.memNonfailed i).Satisfies E P r m ↔ i ∈ r.adv.nonfailed m := by rfl

/-- Satisfaction of atomic proposition `clean`. -/
@[simp]
theorem Formula.satisfies_clean {n t : ℕ} {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State) (r : RunId n t) (m : ℕ) :
    (Formula.clean : Formula n).Satisfies E P r m ↔
      ∃ s, 1 ≤ s ∧ s ≤ m ∧ r.adv.CleanRound s := by rfl

/-- Satisfaction of atomic proposition `deciding_i(v)`. -/
@[simp]
theorem Formula.satisfies_deciding {n t : ℕ} {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State) (i : Fin n) (v : Fin 2)
    (r : RunId n t) (m : ℕ) :
    (Formula.deciding i v).Satisfies E P r m ↔ isDeciding E P i v r m := by rfl

/-- Satisfaction of negation `¬ φ`. -/
@[simp]
theorem Formula.satisfies_not {n t : ℕ} {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State) (φ : Formula n)
    (r : RunId n t) (m : ℕ) :
    (Formula.not φ).Satisfies E P r m ↔ ¬ φ.Satisfies E P r m := by rfl

/-- Satisfaction of conjunction `φ ∧ ψ`. -/
@[simp]
theorem Formula.satisfies_and {n t : ℕ} {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State) (φ ψ : Formula n)
    (r : RunId n t) (m : ℕ) :
    (Formula.and φ ψ).Satisfies E P r m ↔ φ.Satisfies E P r m ∧ ψ.Satisfies E P r m := by rfl

/-- Satisfaction of disjunction `φ ∨ ψ`. -/
@[simp]
theorem Formula.satisfies_or {n t : ℕ} {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State) (φ ψ : Formula n)
    (r : RunId n t) (m : ℕ) :
    (Formula.or φ ψ).Satisfies E P r m ↔ φ.Satisfies E P r m ∨ ψ.Satisfies E P r m := by rfl

/-- Satisfaction of knowledge `K_i φ`. -/
@[simp]
theorem Formula.satisfies_knows {n t : ℕ} {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State) (i : Fin n) (φ : Formula n)
    (r : RunId n t) (m : ℕ) :
    (Formula.knows i φ).Satisfies E P r m ↔ Knows E P i (φ.Satisfies E P) r m := by rfl

/-- Satisfaction of everyone-knows `E_N φ`. -/
@[simp]
theorem Formula.satisfies_everyoneKnows {n t : ℕ} {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State) (φ : Formula n)
    (r : RunId n t) (m : ℕ) :
    (Formula.everyoneKnows φ).Satisfies E P r m ↔ EveryoneKnows E P (φ.Satisfies E P) r m := by rfl

/-- Satisfaction of common knowledge `C_N φ`. -/
@[simp]
theorem Formula.satisfies_commonKnowledge {n t : ℕ} {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State) (φ : Formula n)
    (r : RunId n t) (m : ℕ) :
    (Formula.commonKnowledge φ).Satisfies E P r m ↔
      CommonKnowledge E P (φ.Satisfies E P) r m := by rfl

/-- Satisfaction of distributed knowledge `D_N φ`. -/
@[simp]
theorem Formula.satisfies_distributedKnowledge {n t : ℕ} {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State) (φ : Formula n)
    (r : RunId n t) (m : ℕ) :
    (Formula.distributedKnowledge φ).Satisfies E P r m ↔
      DistributedKnowledge E P (φ.Satisfies E P) r m := by rfl

/-- For a nonfailed agent `i ∈ N(r, m)`, satisfaction of `K_i (C_N φ)` is equivalent to
semantic common knowledge `CommonKnowledge E P (φ.Satisfies E P) r m`. -/
theorem Formula.satisfies_knows_commonKnowledge {n t : ℕ} {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State) (φ : Formula n)
    {r : RunId n t} {m : ℕ} {i : Fin n} (hi : i ∈ r.adv.nonfailed m) :
    (Formula.knows i (Formula.commonKnowledge φ)).Satisfies E P r m ↔
      CommonKnowledge E P (φ.Satisfies E P) r m := by
  have heq : (Formula.commonKnowledge φ).Satisfies (t := t) E P =
      CommonKnowledge E P (φ.Satisfies (t := t) E P) :=
    funext fun (r' : RunId n t) ↦ funext fun m' ↦
      propext (Formula.satisfies_commonKnowledge E P φ r' m')
  rw [Formula.satisfies_knows, heq]
  exact knows_commonKnowledge_iff E P (φ.Satisfies E P) hi

/-- For a nonfailed agent `i ∈ N(r, m)`, satisfaction of `K_i (C_N (∃ v))` is equivalent to
`CommonKnowledge E P (existsInitVal v) r m`. -/
theorem Formula.satisfies_knows_commonKnowledge_existsVal {n t : ℕ} {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State) (v : Fin 2)
    {r : RunId n t} {m : ℕ} {i : Fin n} (hi : i ∈ r.adv.nonfailed m) :
    (Formula.knows i (Formula.commonKnowledge (Formula.existsVal v))).Satisfies E P r m ↔
      CommonKnowledge E P (existsInitVal v) r m := by
  rw [Formula.satisfies_knows_commonKnowledge E P (Formula.existsVal v) hi]
  exact commonKnowledge_congr E P (fun r' m' ↦ Formula.satisfies_existsVal E P v r' m') r m

/-- Satisfaction of `C_N (∃ v)` is equivalent to `CommonKnowledge E P (existsInitVal v) r m`. -/
theorem Formula.satisfies_commonKnowledge_existsVal {n t : ℕ} {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State) (v : Fin 2)
    (r : RunId n t) (m : ℕ) :
    (Formula.commonKnowledge (Formula.existsVal v)).Satisfies E P r m ↔
      CommonKnowledge E P (existsInitVal v) r m := by
  rw [Formula.satisfies_commonKnowledge]
  exact commonKnowledge_congr E P (fun r' m' ↦ Formula.satisfies_existsVal E P v r' m') r m

/-- Agreement (`sec:framework`, L355–356): if nonfailed agents `i` and `j` decide `v` and `v'`
(possibly at different times `m₁, m₂`), then `v = v'`. -/
def Agreement {n : ℕ} (t : ℕ) {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State) : Prop :=
  ∀ (r : RunId n t) (m₁ m₂ : ℕ) (i j : Fin n) (v v' : Fin 2),
    isDeciding E P i v r m₁ → isDeciding E P j v' r m₂ → v = v'

/-- Characterization of `Agreement`. -/
theorem agreement_iff {n : ℕ} (t : ℕ) {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State) :
    Agreement t E P ↔
      ∀ (r : RunId n t) (m₁ m₂ : ℕ) (i j : Fin n) (v v' : Fin 2),
        isDeciding E P i v r m₁ → isDeciding E P j v' r m₂ → v = v' := by rfl

/-- Validity (`sec:framework`, L357–358): if a nonfailed agent decides `v`, then some agent has
`v` as its initial value. -/
def Validity {n : ℕ} (t : ℕ) {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State) : Prop :=
  ∀ (r : RunId n t) (m : ℕ) (i : Fin n) (v : Fin 2),
    isDeciding E P i v r m → existsInitVal v r m

/-- Characterization of `Validity`. -/
theorem validity_iff {n : ℕ} (t : ℕ) {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State) :
    Validity t E P ↔
      ∀ (r : RunId n t) (m : ℕ) (i : Fin n) (v : Fin 2),
        isDeciding E P i v r m → existsInitVal v r m := by rfl

/-- Simultaneity (`sec:framework`, L366–367): if a nonfailed agent decides in a round, then every
nonfailed agent decides in the same round. -/
def Simultaneity {n : ℕ} (t : ℕ) {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State) : Prop :=
  ∀ (r : RunId n t) (m : ℕ) (i j : Fin n) (v : Fin 2),
    isDeciding E P i v r m → j ∈ r.adv.nonfailed m → ∃ v' : Fin 2, isDeciding E P j v' r m

/-- Characterization of `Simultaneity`. -/
theorem simultaneity_iff {n : ℕ} (t : ℕ) {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State) :
    Simultaneity t E P ↔
      ∀ (r : RunId n t) (m : ℕ) (i j : Fin n) (v : Fin 2),
        isDeciding E P i v r m → j ∈ r.adv.nonfailed m → ∃ v' : Fin 2, isDeciding E P j v' r m :=
  by rfl

/-- Termination (`sec:framework`, L371): in every run, every agent eventually decides or fails. -/
def Termination {n : ℕ} (t : ℕ) {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State) : Prop :=
  ∀ (r : RunId n t) (i : Fin n),
    ∃ m : ℕ, i ∉ r.adv.nonfailed m ∨ ∃ v : Fin 2, isDeciding E P i v r m

/-- Characterization of `Termination`. -/
theorem termination_iff {n : ℕ} (t : ℕ) {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State) :
    Termination t E P ↔
      ∀ (r : RunId n t) (i : Fin n),
        ∃ m : ℕ, i ∉ r.adv.nonfailed m ∨ ∃ v : Fin 2, isDeciding E P i v r m := by rfl

/-- Self-Agreement (`sec:optimality`, L812–813): if agent `i` decides `v` and later decides `v'`,
then `v = v'`. -/
def SelfAgreement {n : ℕ} (t : ℕ) {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State) : Prop :=
  ∀ (r : RunId n t) (m₁ m₂ : ℕ) (i : Fin n) (v v' : Fin 2),
    m₁ ≤ m₂ → isDeciding E P i v r m₁ → isDeciding E P i v' r m₂ → v = v'

/-- Characterization of `SelfAgreement`. -/
theorem selfAgreement_iff {n : ℕ} (t : ℕ) {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State) :
    SelfAgreement t E P ↔
      ∀ (r : RunId n t) (m₁ m₂ : ℕ) (i : Fin n) (v v' : Fin 2),
        m₁ ≤ m₂ → isDeciding E P i v r m₁ → isDeciding E P i v' r m₂ → v = v' := by rfl

/-- Simultaneous Byzantine Agreement (SBA) specification (`sec:framework`, L362–368):
Agreement, Validity, and Simultaneity. -/
structure IsSBA {n : ℕ} (t : ℕ) {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State) : Prop where
  /-- All decisions made by nonfailed agents agree. -/
  agreement : Agreement t E P
  /-- Any decided value is some agent's initial value. -/
  validity : Validity t E P
  /-- Nonfailed agents decide in the same round. -/
  simultaneity : Simultaneity t E P

/-- Protocol preorder `P ≤_E P'` (`sec:optimality`, L636–637): whenever a nonfailed agent decides
in `P`, it also decides (possibly a different value) at the same time in the corresponding run
of `P'`. -/
def ProtLe {n : ℕ} (t : ℕ) {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P P' : DecisionProtocol n State) : Prop :=
  ∀ (r : RunId n t) (m : ℕ) (i : Fin n) (v : Fin 2),
    isDeciding E P i v r m → ∃ w : Fin 2, isDeciding E P' i w r m

/-- Characterization of `ProtLe`. -/
theorem protLe_iff {n : ℕ} (t : ℕ) {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P P' : DecisionProtocol n State) :
    ProtLe t E P P' ↔
      ∀ (r : RunId n t) (m : ℕ) (i : Fin n) (v : Fin 2),
        isDeciding E P i v r m → ∃ w : Fin 2, isDeciding E P' i w r m := by rfl

/-- `P` is an optimal SBA protocol with respect to `E` in `Crash_t` (`sec:optimality`, L638–639). -/
def IsOptimalSBA {n : ℕ} (t : ℕ) {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State) : Prop :=
  IsSBA t E P ∧ ∀ P' : DecisionProtocol n State, IsSBA t E P' → ProtLe t E P P' → ProtLe t E P' P

/-- Characterization of `IsOptimalSBA`. -/
theorem isOptimalSBA_iff {n : ℕ} (t : ℕ) {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State) :
    IsOptimalSBA t E P ↔
      IsSBA t E P ∧
        ∀ P' : DecisionProtocol n State, IsSBA t E P' → ProtLe t E P P' → ProtLe t E P' P :=
  Iff.rfl

/-- `P` is an optimum SBA protocol with respect to `E` in `Crash_t` (`sec:optimality`, L640–642). -/
def IsOptimumSBA {n : ℕ} (t : ℕ) {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State) : Prop :=
  IsSBA t E P ∧ ∀ P' : DecisionProtocol n State, IsSBA t E P' → ProtLe t E P' P

/-- Characterization of `IsOptimumSBA`. -/
theorem isOptimumSBA_iff {n : ℕ} (t : ℕ) {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State) :
    IsOptimumSBA t E P ↔
      IsSBA t E P ∧ ∀ P' : DecisionProtocol n State, IsSBA t E P' → ProtLe t E P' P := Iff.rfl

/-- Every optimum SBA protocol is also an optimal SBA protocol. -/
theorem IsOptimumSBA.isOptimalSBA {n : ℕ} {t : ℕ} {State Msg : Fin n → Type*}
    {E : Exchange n State Msg} {P : DecisionProtocol n State}
    (h : IsOptimumSBA t E P) : IsOptimalSBA t E P :=
  ⟨h.1, fun P' hSBA _ ↦ h.2 P' hSBA⟩

end

end Papers.arxiv_2511_22380

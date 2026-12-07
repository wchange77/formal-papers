module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Yu Cheng Chan, Vassos Hadzilacos,
   Xing Hu, Sam Toueg, "An Impossibility Result on Strong Linearizability in Message-Passing
   Systems", arXiv:2108.01651, https://arxiv.org/abs/2108.01651. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_01651.MessagePassing
public import Papers.arxiv_2108_01651.Bivalency
import Papers.arxiv_2108_01651.TestOrSetAlg
import CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.CallIndex
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card

/-!
# Appendix A: Comparing Nonblocking and 1-Resilient Lock-Freedom

Formalizes Appendix A of Chan, Hadzilacos, Hu, and Toueg (`arXiv:2108.01651`):
* Definition `NonBlocking` ([AEW21]) for client-server implementations `I(c, s)`;
* **Observation `obs:one`**: for all `c ≥ 2`, every nonblocking `I(c, s)` is 1-resilient lock-free;
* **Observation `obs:two`**: for `c = 2` and every `s ≥ 2`, the `(n - 2)`-ack-waiting
  implementation of the trivial zero object is strongly linearizable and 1-resilient lock-free,
  yet not nonblocking.
-/

public section

namespace Papers.arxiv_2108_01651

open Cslib Cslib.Distributed.ConcurrentObjects

/-! ### Client-Server Model and Definition `NonBlocking` ([AEW21]) -/

/-- Access policy of a client-server implementation `I(c, s)`: only processes in `clients` may
invoke operations on the object (`main.tex:1629-1632`). -/
@[expose]
def csCanInvoke {P Op : Type*} (clients : Finset P) : CanInvoke P Op :=
  fun p _ _ => p ∈ clients

/-- Client `p` executes infinitely many operation steps (invocations or steps while holding a
pending operation) in execution `(ss, xs)`. -/
@[expose]
def Impl.ActiveClient {P M S Op : Type*} (p : P) (ss : ωSequence (ImplConfig P M S Op))
    (xs : ωSequence (ImplAction P M Op)) : Prop :=
  ∀ k : ℕ, ∃ j ≥ k, (xs j).proc = p ∧
    ((∃ op, xs j = .invoke p op) ∨ ((ss j).proc p).pending.isSome = true)

/-- **Definition `NonBlocking`** ([AEW21], `main.tex:1634-1640`):
A client-server implementation `I(c, s)` is *nonblocking* iff for every infinite reliable
execution `e = g_0 → ... → g_k → ...` starting from `I.initConfig` and every `k > 0`, if at least
one client executes infinitely many operation steps and at least `s - (c - 1)` servers execute
infinitely many steps in `e`, then some invocation completes after `g_k`. -/
@[expose]
def Impl.IsNonblocking {P M S Op Resp : Type*} [Fintype P] [DecidableEq P] [DecidableEq M]
    (I : Impl P M S Op Resp) (clients servers : Finset P) : Prop :=
  ∀ (ss : ωSequence (ImplConfig P M S Op)) (xs : ωSequence (ImplAction P M Op)),
    ss 0 = I.initConfig →
    (I.lts (csCanInvoke clients)).OmegaExecution ss xs →
    Impl.Reliable ss xs →
    (∃ p ∈ clients, Impl.ActiveClient p ss xs) →
    servers.card - (clients.card - 1) ≤ {q : P | q ∈ servers ∧ Impl.Correct q xs}.ncard →
    ∀ k : ℕ, 0 < k → ∃ m > k, Impl.totalCompleted (ss k) < Impl.totalCompleted (ss m)

/-- `History.complete` drops a trailing pending invocation appended to complete call events. -/
lemma complete_flatMap_toEvents_append_inv {P Op Resp : Type*} [DecidableEq P]
    (calls : List (OpCall P (fun _ : Unit => Op) (fun _ : Unit => Resp))) (p : P) (op : Op) :
    History.complete (calls.flatMap OpCall.toEvents ++ [.inv p () op]) =
      calls.flatMap OpCall.toEvents := by
  induction calls with
  | nil => simp [History.complete]
  | cons c rest ih =>
    simp only [List.flatMap_cons, OpCall.toEvents, List.cons_append, List.nil_append,
      History.complete, List.any_cons, Event.proc_resp, decide_true, Bool.true_or, ↓reduceIte, ih]

section ObservationOne

variable {P M S Op Resp : Type*} [DecidableEq P] [DecidableEq M]

/-- Deterministic application of a finite action list starting from configuration `c`. -/
@[expose]
def Impl.applyHist (I : Impl P M S Op Resp) (c : ImplConfig P M S Op)
    (xs : List (ImplAction P M Op)) : ImplConfig P M S Op :=
  xs.foldl (fun s a => I.applyAction a s) c

private lemma Impl.applyHist_append {I : Impl P M S Op Resp} {c : ImplConfig P M S Op}
    (xs ys : List (ImplAction P M Op)) :
    I.applyHist c (xs ++ ys) = I.applyHist (I.applyHist c xs) ys :=
  List.foldl_append

private lemma Impl.mTr_eq_applyHist {I : Impl P M S Op Resp} {canInvoke : CanInvoke P Op}
    {c c' : ImplConfig P M S Op} {xs : List (ImplAction P M Op)}
    (hmtr : (I.lts canInvoke).MTr c xs c') : c' = I.applyHist c xs := by
  induction hmtr with
  | refl => rfl
  | stepL htr _ ih =>
    obtain rfl := Impl.tr_eq_applyAction htr
    exact ih

private lemma Impl.mTr_take_step {I : Impl P M S Op Resp} {canInvoke : CanInvoke P Op}
    {c c' : ImplConfig P M S Op} {xs : List (ImplAction P M Op)}
    (hmtr : (I.lts canInvoke).MTr c xs c') {i : ℕ} (hi : i < xs.length) :
    (I.lts canInvoke).Tr (I.applyHist c (xs.take i)) xs[i]
      (I.applyHist c (xs.take (i + 1))) := by
  have hsplit : xs = xs.take i ++ (xs[i] :: xs.drop (i + 1)) := by
    rw [List.cons_getElem_drop_succ (h := hi), List.take_append_drop]
  rw [hsplit] at hmtr
  obtain ⟨c₁, h₁, h₂⟩ := (LTS.MTr.append_iff (I.lts canInvoke)).mp hmtr
  cases h₂ with
  | stepL htr _ =>
    obtain rfl := Impl.mTr_eq_applyHist h₁
    have htake : xs.take (i + 1) = xs.take i ++ [xs[i]] := List.take_succ_eq_append_getElem hi
    rw [htake, Impl.applyHist_append]
    have hnext := Impl.tr_eq_applyAction htr
    simpa [Impl.applyHist, hnext] using htr

private lemma Impl.pending_imp_client {I : Impl P M S Op Resp} {clients : Finset P}
    {xs : List (ImplAction P M Op)} {c : ImplConfig P M S Op}
    (hmtr : (I.lts (csCanInvoke clients)).MTr I.initConfig xs c) {p : P}
    (hpend : (c.proc p).pending.isSome = true) :
    0 < xs.length ∧ p ∈ clients := by
  induction xs using List.reverseRecOn generalizing c with
  | nil =>
    cases hmtr
    simp at hpend
  | append_singleton ys a ih =>
    obtain ⟨c₁, h₁, hsingle⟩ := (LTS.MTr.append_iff (I.lts (csCanInvoke clients))).mp hmtr
    cases hsingle with
    | stepL htr hrefl =>
      cases hrefl
      refine ⟨by simp, ?_⟩
      cases a with
      | invoke q op =>
        obtain ⟨_, hcan, rfl⟩ := htr
        by_cases hpq : p = q
        · subst hpq; exact hcan
        · rw [Impl.doInvoke_proc_ne _ hpq] at hpend
          exact (ih h₁ hpend).2
      | step q m? =>
        obtain ⟨_, rfl⟩ := htr
        by_cases hpq : p = q
        · subst hpq
          rw [Impl.doStep_proc_self] at hpend
          cases hp1 : (c₁.proc p).pending with
          | none => rw [hp1] at hpend; simp at hpend
          | some _ => exact (ih h₁ (by simp [hp1])).2
        · rw [Impl.doStep_proc_ne _ hpq] at hpend
          exact (ih h₁ hpend).2

private lemma Impl.pending_preserved_of_completed_eq {I : Impl P M S Op Resp}
    {canInvoke : CanInvoke P Op} {c c' : ImplConfig P M S Op} {a : ImplAction P M Op} {p : P}
    (htr : (I.lts canInvoke).Tr c a c') (hpend : (c.proc p).pending.isSome = true)
    (heq : (c'.proc p).completed = (c.proc p).completed) :
    (c'.proc p).pending.isSome = true := by
  cases a with
  | invoke q op =>
    obtain ⟨hq_pend, _, rfl⟩ := htr
    by_cases hpq : p = q
    · subst hpq; rw [hq_pend] at hpend; cases hpend
    · rw [Impl.doInvoke_proc_ne _ hpq]; exact hpend
  | step q m? =>
    obtain ⟨_, rfl⟩ := htr
    by_cases hpq : p = q
    · subst hpq
      rw [Impl.doStep_proc_self] at heq ⊢
      cases hp : (c.proc p).pending with
      | none => rw [hp] at hpend; cases hpend
      | some op =>
        cases hr : (I.onStep p (c.proc p).state m?).resp with
        | none => simp
        | some _ =>
          rw [hp, hr] at heq
          change (c.proc p).completed + 1 = (c.proc p).completed at heq
          omega
    · rw [Impl.doStep_proc_ne _ hpq]; exact hpend

/-- **Observation `obs:one`** (`main.tex:1644-1669`):
For all `c ≥ 2`, every nonblocking client-server implementation `I(c, s)` is 1-resilient
lock-free. -/
theorem obs_nonblocking_imp_oneResilient_lockFree [Fintype P]
    {I : Impl P M S Op Resp} {clients servers : Finset P}
    (hc : 2 ≤ clients.card) (hnb : I.IsNonblocking clients servers) :
    I.IsOneResilientLockFree (csCanInvoke clients) := by
  intro C p hreach hpend ss xs h0 homega hrel hcrash hcorr_p
  obtain ⟨H₀, hmtr₀⟩ := hreach
  obtain ⟨hk_pos, hp_client⟩ := Impl.pending_imp_client hmtr₀ hpend
  set k := H₀.length
  let ssAll : ωSequence (ImplConfig P M S Op) :=
    ωSequence.mk fun i => if i < k then I.applyHist I.initConfig (H₀.take i) else ss (i - k)
  let xsAll : ωSequence (ImplAction P M Op) :=
    ωSequence.mk fun i => if hi : i < k then H₀[i] else xs (i - k)
  have hssAll_lt : ∀ {i}, i < k → ssAll i = I.applyHist I.initConfig (H₀.take i) := by
    intro i hi; change (if i < k then _ else _) = _; simp [hi]
  have hssAll_ge : ∀ {i}, ¬ i < k → ssAll i = ss (i - k) := by
    intro i hi; change (if i < k then _ else _) = _; simp [hi]
  have hxsAll_lt : ∀ {i} (hi : i < k), xsAll i = H₀[i] := by
    intro i hi; change (if h : i < k then H₀[i] else _) = _; simp [hi]
  have hxsAll_ge : ∀ {i}, ¬ i < k → xsAll i = xs (i - k) := by
    intro i hi; change (if h : i < k then H₀[i] else _) = _; simp [hi]
  have hssAll_0 : ssAll 0 = I.initConfig := by
    rw [hssAll_lt hk_pos]; rfl
  have hssAll_k : ssAll k = C := by
    rw [hssAll_ge (Nat.lt_irrefl k), Nat.sub_self, h0]
  have homegaAll : (I.lts (csCanInvoke clients)).OmegaExecution ssAll xsAll := by
    intro i
    by_cases hi : i < k
    · have htr := Impl.mTr_take_step hmtr₀ hi
      rw [hxsAll_lt hi, hssAll_lt hi]
      by_cases hi1 : i + 1 < k
      · rw [hssAll_lt hi1]; exact htr
      · rw [hssAll_ge hi1]
        have heq_k : i + 1 = k := by omega
        rw [heq_k, Nat.sub_self, h0]
        have htake_all : H₀.take k = H₀ := List.take_length
        rw [heq_k, htake_all, ← Impl.mTr_eq_applyHist hmtr₀] at htr
        exact htr
    · rw [hxsAll_ge hi, hssAll_ge hi, hssAll_ge (by omega : ¬ i + 1 < k)]
      have hsub : i + 1 - k = i - k + 1 := by omega
      rw [hsub]
      exact homega (i - k)
  have hcorr_iff : ∀ q : P, Impl.Correct q xsAll ↔ Impl.Correct q xs := fun q => by
    constructor
    · intro h m
      obtain ⟨j, hj, hjp⟩ := h (k + m)
      refine ⟨j - k, by omega, ?_⟩
      rwa [hxsAll_ge (by omega : ¬ j < k)] at hjp
    · intro h m
      obtain ⟨j, hj, hjp⟩ := h m
      refine ⟨k + j, by omega, ?_⟩
      rw [hxsAll_ge (by omega : ¬ k + j < k), Nat.add_sub_cancel_left]
      exact hjp
  have hrelAll : Impl.Reliable ssAll xsAll := by
    intro m i hm hcm
    by_cases hi : i < k
    · by_cases hhit : ∃ j, i ≤ j ∧ j < k ∧ xsAll j = .step m.dest (some m.body)
      · obtain ⟨j, hj, _, hjeq⟩ := hhit; exact ⟨j, hj, hjeq⟩
      · have hm_k : m ∈ (ssAll k).msgs := by
          have hpres : ∀ d, i + d ≤ k → m ∈ (ssAll (i + d)).msgs := by
            intro d
            induction d with
            | zero => intro _; simpa using hm
            | succ d ih =>
              intro hle
              have hm' := ih (by omega)
              have htr := homegaAll (i + d)
              have hne_del : xsAll (i + d) ≠ .step m.dest (some m.body) :=
                fun heq => hhit ⟨i + d, by omega, by omega, heq⟩
              cases ha : xsAll (i + d) with
              | invoke r op =>
                rw [ha] at htr; obtain ⟨_, _, hnext⟩ := htr
                rw [← Nat.add_assoc, hnext]
                exact Multiset.mem_add.mpr (Or.inl hm')
              | step r m? =>
                rw [ha] at htr hne_del; obtain ⟨_, hnext⟩ := htr
                rw [← Nat.add_assoc, hnext]
                cases m? with
                | none =>
                  rw [Impl.doStep_msgs_none]
                  exact Multiset.mem_add.mpr (Or.inl hm')
                | some b =>
                  rw [Impl.doStep_msgs_some]
                  have hne_msg : m ≠ ⟨r, b⟩ := by
                    intro heq; apply hne_del; cases m; cases heq; rfl
                  exact Multiset.mem_add.mpr (Or.inl ((Multiset.mem_erase_of_ne hne_msg).mpr hm'))
          have h := hpres (k - i) (by omega)
          rwa [Nat.add_sub_of_le (by omega : i ≤ k)] at h
        have hm0 : m ∈ (ss 0).msgs := by rwa [hssAll_ge (Nat.lt_irrefl k), Nat.sub_self] at hm_k
        obtain ⟨j, _, hj⟩ := hrel m 0 hm0 ((hcorr_iff m.dest).mp hcm)
        refine ⟨k + j, by omega, ?_⟩
        rw [hxsAll_ge (by omega : ¬ k + j < k), Nat.add_sub_cancel_left]
        exact hj
    · have hmi : m ∈ (ss (i - k)).msgs := by rwa [hssAll_ge hi] at hm
      obtain ⟨j, hj, hjeq⟩ := hrel m (i - k) hmi ((hcorr_iff m.dest).mp hcm)
      refine ⟨k + j, by omega, ?_⟩
      rw [hxsAll_ge (by omega : ¬ k + j < k), Nat.add_sub_cancel_left]
      exact hjeq
  have hserv : servers.card - (clients.card - 1) ≤
      {q : P | q ∈ servers ∧ Impl.Correct q xsAll}.ncard := by
    have hsub : (servers : Set P) ⊆
        {q : P | q ∈ servers ∧ Impl.Correct q xsAll} ∪ {q : P | ¬ Impl.Correct q xsAll} := by
      intro q hq
      by_cases hcq : Impl.Correct q xsAll
      · exact Or.inl ⟨hq, hcq⟩
      · exact Or.inr hcq
    have hcard_le := (Set.ncard_le_ncard hsub).trans (Set.ncard_union_le _ _)
    rw [Set.ncard_coe_finset] at hcard_le
    have hbad : {q : P | ¬ Impl.Correct q xsAll}.ncard ≤ 1 := by
      have heq : {q : P | ¬ Impl.Correct q xsAll} = {q : P | ¬ Impl.Correct q xs} := by
        ext q; simp [hcorr_iff q]
      rw [heq]; exact hcrash
    omega
  by_contra hno_inc
  push Not at hno_inc
  have hcomp_eq : ∀ n, Impl.totalCompleted (ss n) = Impl.totalCompleted C := fun n =>
    le_antisymm (hno_inc n) (h0 ▸ Impl.mTr_totalCompleted_le (homega.extract_mTr (Nat.zero_le n)))
  have hpend_all : ∀ n, ((ss n).proc p).pending.isSome = true := by
    intro n
    induction n with
    | zero => rw [h0]; exact hpend
    | succ n ih =>
      have htot := (hcomp_eq (n + 1)).trans (hcomp_eq n).symm
      have hp_le := Impl.tr_completed_le (homega n) p
      have hp_eq : ((ss (n + 1)).proc p).completed = ((ss n).proc p).completed := by
        by_contra hne
        have hlt : ((ss n).proc p).completed < ((ss (n + 1)).proc p).completed := by omega
        have hsum_lt : Impl.totalCompleted (ss n) < Impl.totalCompleted (ss (n + 1)) :=
          Finset.sum_lt_sum (fun q _ => Impl.tr_completed_le (homega n) q)
            ⟨p, Finset.mem_univ p, hlt⟩
        omega
      exact Impl.pending_preserved_of_completed_eq (homega n) ih hp_eq
  have hact : Impl.ActiveClient p ssAll xsAll := by
    intro m
    obtain ⟨j, hj, hjp⟩ := hcorr_p m
    refine ⟨k + j, by omega, ?_, Or.inr ?_⟩
    · rw [hxsAll_ge (by omega : ¬ k + j < k), Nat.add_sub_cancel_left]; exact hjp
    · rw [hssAll_ge (by omega : ¬ k + j < k), Nat.add_sub_cancel_left]; exact hpend_all j
  obtain ⟨m, hm_gt, hlt⟩ := hnb ssAll xsAll hssAll_0 homegaAll hrelAll
    ⟨p, hp_client, hact⟩ hserv k hk_pos
  have hssAll_m : ssAll m = ss (m - k) := hssAll_ge (by omega : ¬ m < k)
  rw [hssAll_k, hssAll_m] at hlt
  have := hno_inc (m - k)
  omega

end ObservationOne

/-! ### Trivial Zero Object and `(n - 2)`-Ack-Waiting Implementation (`obs:two`) -/

/-- State transition of the trivial zero object returning `0` to every operation. -/
@[expose]
def trivialZeroStep (_ : Unit) (_ : Unit) : Unit × ℕ :=
  ((), 0)

/-- Sequential specification of the trivial object that returns `0` to all operations
(`main.tex:1683`). -/
def trivialZeroSpec (P : Type*) : SingleObjSpec P Unit ℕ :=
  SeqSpec.ofMachine () () trivialZeroStep

/-- Messages of the `(n - 2)`-acknowledgement implementation (`main.tex:1684-1688`). -/
inductive AckMsg (P : Type*) where
  /-- Operation request carrying sender and operation sequence number. -/
  | req (sender : P) (seq : ℕ)
  /-- Acknowledgement carrying responder and matching sequence number. -/
  | ack (responder : P) (seq : ℕ)
  deriving @[expose] DecidableEq

/-- Local state of each process in `ackWaitImpl`. -/
@[ext]
structure AckState (P : Type*) where
  /-- Current (or next) operation sequence number. -/
  seq : ℕ
  /-- Whether an operation is currently awaiting acknowledgements. -/
  active : Bool
  /-- Set of distinct processes (other than self) that have acknowledged `seq`. -/
  acks : Finset P

/-- Implementation of `trivialZeroSpec` in which a client broadcasts a request to the other
`n - 1` processes and returns `0` upon receiving `n - 2` distinct acknowledgements
(`main.tex:1684-1688`). -/
@[expose]
def ackWaitImpl (P : Type*) [Fintype P] [DecidableEq P] :
    Impl P (AckMsg P) (AckState P) Unit ℕ where
  init _ := ⟨0, false, ∅⟩
  onInvoke p st _ :=
    if Fintype.card P ≤ 2 then
      ⟨⟨st.seq + 1, false, ∅⟩, 0, some 0⟩
    else
      let reqs : Multiset (Msg P (AckMsg P)) :=
        (Finset.univ.erase p).val.map fun q => ⟨q, AckMsg.req p st.seq⟩
      ⟨⟨st.seq, true, ∅⟩, reqs, none⟩
  onStep p st m? :=
    match m? with
    | some (.req sender s) => ⟨st, {⟨sender, .ack p s⟩}, none⟩
    | some (.ack responder s) =>
      if st.active = true ∧ s = st.seq ∧ responder ≠ p then
        let acks' := insert responder st.acks
        if Fintype.card P - 2 ≤ acks'.card then
          ⟨⟨st.seq + 1, false, ∅⟩, 0, some 0⟩
        else
          ⟨⟨st.seq, true, acks'⟩, 0, none⟩
      else
        ⟨st, 0, none⟩
    | none => ⟨st, 0, none⟩

/-- Extract completed calls in response-event order for a `Unit → ℕ` object history. -/
@[expose]
def respToCalls {P : Type*} (H : SingleObjHist P Unit ℕ) :
    List (OpCall P (fun _ : Unit => Unit) (fun _ : Unit => ℕ)) :=
  H.filterMap fun e =>
    match e with
    | .resp p () r => some ⟨p, (), (), r⟩
    | .inv _ _ _ => none

private lemma respToCalls_append {P : Type*} (H₁ H₂ : SingleObjHist P Unit ℕ) :
    respToCalls (H₁ ++ H₂) = respToCalls H₁ ++ respToCalls H₂ :=
  List.filterMap_append

private lemma respToCalls_filter_proc {P : Type*} [DecidableEq P]
    (H : SingleObjHist P Unit ℕ) (p : P) :
    (respToCalls H).filter (fun c => decide (c.proc = p)) =
      respToCalls (History.procSubhistory H p) := by
  induction H with
  | nil => rfl
  | cons e rest ih =>
    cases e with
    | inv q u op =>
      cases u; cases op
      by_cases hqp : q = p
      · subst hqp
        change (respToCalls rest).filter (fun c => decide (c.proc = q)) =
          respToCalls (History.procSubhistory (Event.inv q () () :: rest) q)
        rw [History.procSubhistory_cons, Event.proc_inv]
        simp only [↓reduceIte]
        exact ih
      · change (respToCalls rest).filter (fun c => decide (c.proc = p)) =
          respToCalls (History.procSubhistory (Event.inv q () () :: rest) p)
        rw [History.procSubhistory_cons, Event.proc_inv]
        simp only [hqp, ↓reduceIte]
        exact ih
    | resp q u r =>
      cases u
      by_cases hqp : q = p
      · subst hqp
        change (⟨q, (), (), r⟩ :: respToCalls rest).filter (fun c => decide (c.proc = q)) =
          respToCalls (History.procSubhistory (Event.resp q () r :: rest) q)
        rw [History.procSubhistory_cons, Event.proc_resp]
        simp only [List.filter_cons, decide_true, ↓reduceIte]
        exact congrArg (⟨q, (), (), r⟩ :: ·) ih
      · change (⟨q, (), (), r⟩ :: respToCalls rest).filter (fun c => decide (c.proc = p)) =
          respToCalls (History.procSubhistory (Event.resp q () r :: rest) p)
        rw [History.procSubhistory_cons, Event.proc_resp]
        simp only [List.filter_cons, hqp, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact ih

private lemma respToCalls_flatMap_toEvents {P : Type*}
    (calls : List (OpCall P (fun _ : Unit => Unit) (fun _ : Unit => ℕ))) :
    respToCalls (calls.flatMap OpCall.toEvents) = calls := by
  induction calls with
  | nil => rfl
  | cons c rest ih =>
    cases c with
    | mk p u op r =>
      cases u; cases op
      change ⟨p, (), (), r⟩ :: respToCalls (rest.flatMap OpCall.toEvents) = _
      exact congrArg (⟨p, (), (), r⟩ :: ·) ih

private lemma evalMachine_trivialZero_of_all_zero {P : Type*}
    (calls : List (OpCall P (fun _ : Unit => Unit) (fun _ : Unit => ℕ)))
    (hzero : ∀ c ∈ calls, c.res = 0) :
    SeqSpec.evalMachine () trivialZeroStep () (calls.flatMap OpCall.toEvents) := by
  induction calls with
  | nil => simp [SeqSpec.evalMachine]
  | cons c rest ih =>
    cases c with
    | mk p u op r =>
      cases u; cases op
      have hr : r = 0 := hzero _ List.mem_cons_self
      subst hr
      simp only [List.flatMap_cons, OpCall.toEvents, List.cons_append, List.nil_append,
        SeqSpec.evalMachine, trivialZeroStep]
      exact ⟨trivial, trivial, trivial, trivial, ih fun x hx => hzero x (List.mem_cons_of_mem _ hx)⟩

private lemma nthProcPos_take_length {P : Type*} [DecidableEq P]
    {H : SingleObjHist P Unit ℕ} {p : P} {n r : ℕ}
    (hpos : History.nthProcPos p H n = some r) :
    (History.procSubhistory (H.take r) p).length = n := by
  have hr_lt := (History.nthProcPos_lt_length hpos).1
  have hr_proc := (History.nthProcPos_lt_length hpos).2
  have hsplit : H = H.take r ++ H.drop r := (List.take_append_drop r H).symm
  by_cases hgt : n < (History.procSubhistory (H.take r) p).length
  · have hleft := History.nthProcPos_append_left (H.drop r) hgt
    rw [← hsplit, hpos] at hleft
    have hlt := (History.nthProcPos_lt_length hleft.symm).1
    rw [List.length_take] at hlt
    omega
  · have hle : (History.procSubhistory (H.take r) p).length ≤ n := Nat.le_of_not_lt hgt
    have hright := History.nthProcPos_append_right (H.take r) (H.drop r) hle
    rw [← hsplit, hpos] at hright
    obtain ⟨off, hoff, hsum⟩ := Option.map_eq_some_iff.mp hright.symm
    rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hr_lt)] at hsum
    have hoff_zero : off = 0 := by omega
    subst hoff_zero
    have hdrop : H.drop r = H[r] :: H.drop (r + 1) :=
      (List.cons_getElem_drop_succ (h := hr_lt)).symm
    rw [hdrop] at hoff
    cases hd : n - (History.procSubhistory (H.take r) p).length with
    | zero => omega
    | succ d =>
      rw [hd] at hoff
      have hpr : decide ((H[r]'hr_lt).proc = p) = true := by
        rw [List.getElem?_eq_getElem hr_lt] at hr_proc
        simp only [Option.map_some, Option.some.injEq] at hr_proc
        simp [hr_proc]
      change List.nthFilterPos (fun e => decide (e.proc = p)) (H[r] :: H.drop (r + 1)) (d + 1) =
        some 0 at hoff
      rw [List.nthFilterPos_cons_succ_of_true (H.drop (r + 1)) d hpr] at hoff
      obtain ⟨k, _, hk⟩ := Option.map_eq_some_iff.mp hoff
      omega

private lemma resp_event_and_count_of_respPos {P M S : Type*} [DecidableEq P] [DecidableEq M]
    {I : Impl P M S Unit ℕ} {canInvoke : CanInvoke P Unit} {xs : List (ImplAction P M Unit)}
    {c : ImplConfig P M S Unit} (hmtr : (I.lts canInvoke).MTr I.initConfig xs c) {e : OpId P}
    {r : ℕ} (hr : History.respPos (I.objHistory xs) e = some r) :
    ∃ (hlt : r < (I.objHistory xs).length) (res : ℕ),
      (I.objHistory xs)[r]'hlt = .resp e.proc () res ∧
      (respToCalls (History.procSubhistory ((I.objHistory xs).take r) e.proc)).length = e.idx := by
  have hlt := (History.nthProcPos_lt_length hr).1
  have hget := History.nthProcPos_getElem? hr
  have htake_len := nthProcPos_take_length hr
  have hdec := Impl.objHistory_proc_decomp hmtr e.proc
  have hpre : History.procSubhistory ((I.objHistory xs).take r) e.proc <+:
      History.procSubhistory (I.objHistory xs) e.proc := by
    have hsp : I.objHistory xs = (I.objHistory xs).take r ++ (I.objHistory xs).drop r :=
      (List.take_append_drop r _).symm
    conv_rhs => rw [hsp, History.procSubhistory_append]
    exact List.prefix_append _ _
  have htake_eq : History.procSubhistory ((I.objHistory xs).take r) e.proc =
      (History.procSubhistory (I.objHistory xs) e.proc).take (2 * e.idx + 1) := by
    obtain ⟨t, ht⟩ := hpre
    rw [← ht, List.take_left' htake_len]
  have hlen_lt : 2 * e.idx + 1 < (History.procSubhistory (I.objHistory xs) e.proc).length := by
    have hr' : History.nthProcPos e.proc (I.objHistory xs) (2 * e.idx + 1) = some r := hr
    exact (History.nthProcPos_isSome_iff e.proc _ (2 * e.idx + 1)).mp (by rw [hr']; rfl)
  have hcalls_case : ∀ (calls : List (OpCall P (fun _ : Unit => Unit) (fun _ : Unit => ℕ)))
      (tail : SingleObjHist P Unit ℕ),
      History.procSubhistory (I.objHistory xs) e.proc = calls.flatMap OpCall.toEvents ++ tail →
      (tail = [] ∨ tail = [.inv e.proc () ()]) →
      ∃ res : ℕ, (I.objHistory xs)[r]'hlt = .resp e.proc () res ∧
        (respToCalls (History.procSubhistory ((I.objHistory xs).take r) e.proc)).length =
          e.idx := by
    intro calls tail hsub htail
    have he_lt : e.idx < calls.length := by
      rw [hsub, List.length_append, History.length_flatMap_toEvents] at hlen_lt
      rcases htail with rfl | rfl <;> simp at hlen_lt <;> omega
    have hget_odd : (History.procSubhistory (I.objHistory xs) e.proc)[2 * e.idx + 1]? =
        some (.resp calls[e.idx].proc calls[e.idx].obj calls[e.idx].res) := by
      rw [hsub, List.getElem?_append_left (by rw [History.length_flatMap_toEvents]; omega)]
      exact flatMap_toEvents_getElem?_odd calls e.idx he_lt
    rw [hget_odd, List.getElem?_eq_getElem hlt] at hget
    have hev := Option.some.inj hget
    have hp_eq : calls[e.idx].proc = e.proc := by
      have hpr := (History.nthProcPos_lt_length hr).2
      rw [List.getElem?_eq_getElem hlt, hev] at hpr
      simpa using hpr
    have htake_calls : (calls.flatMap OpCall.toEvents ++ tail).take (2 * e.idx + 1) =
        (calls.take e.idx).flatMap OpCall.toEvents ++
          [.inv calls[e.idx].proc calls[e.idx].obj calls[e.idx].op] := by
      have hcsplit : calls = calls.take e.idx ++ (calls[e.idx] :: calls.drop (e.idx + 1)) := by
        rw [List.cons_getElem_drop_succ (h := he_lt), List.take_append_drop]
      have hlen_t : ((calls.take e.idx).flatMap OpCall.toEvents).length = 2 * e.idx := by
        rw [History.length_flatMap_toEvents, List.length_take, Nat.min_eq_left (Nat.le_of_lt he_lt)]
      conv_lhs =>
        rw [hcsplit, List.flatMap_append, List.flatMap_cons, List.append_assoc]
        simp only [OpCall.toEvents, List.cons_append, List.nil_append]
      rw [List.take_append, hlen_t]
      have hsub1 : 2 * e.idx + 1 - 2 * e.idx = 1 := by omega
      rw [hsub1, List.take_of_length_le (by rw [hlen_t]; omega)]
      rfl
    have hobj_u : calls[e.idx].obj = () := rfl
    have hop_u : calls[e.idx].op = () := rfl
    refine ⟨calls[e.idx].res, by rw [← hp_eq, ← hobj_u]; exact hev, ?_⟩
    rw [htake_eq, hsub, htake_calls, respToCalls_append, respToCalls_flatMap_toEvents,
      hobj_u, hop_u]
    simp [respToCalls, Nat.min_eq_left (Nat.le_of_lt he_lt)]
  cases hp : (c.proc e.proc).pending with
  | none =>
    rw [hp] at hdec
    obtain ⟨calls, hcalls, _⟩ := hdec
    obtain ⟨res, h1, h2⟩ := hcalls_case calls [] (by simpa using hcalls) (Or.inl rfl)
    exact ⟨hlt, res, h1, h2⟩
  | some op =>
    cases op
    rw [hp] at hdec
    obtain ⟨calls, hcalls, _⟩ := hdec
    obtain ⟨res, h1, h2⟩ := hcalls_case calls [.inv e.proc () ()] hcalls (Or.inr rfl)
    exact ⟨hlt, res, h1, h2⟩

section AckWaitProof

variable {P : Type*} [Fintype P] [DecidableEq P]

private lemma ackWaitImpl_all_resp_zero {canInvoke : CanInvoke P Unit}
    {xs : List (ImplAction P (AckMsg P) Unit)} {c : ImplConfig P (AckMsg P) (AckState P) Unit}
    (hmtr : ((ackWaitImpl P).lts canInvoke).MTr (ackWaitImpl P).initConfig xs c) :
    ∀ ca ∈ respToCalls ((ackWaitImpl P).objHistory xs), ca.res = 0 := by
  induction xs using List.reverseRecOn generalizing c with
  | nil =>
    cases hmtr; intro _ hm; cases hm
  | append_singleton ys a ih =>
    obtain ⟨c₁, h₁, hsingle⟩ := (LTS.MTr.append_iff _).mp hmtr
    cases hsingle with
    | stepL htr hrefl =>
      cases hrefl
      have hhist : (ackWaitImpl P).objHistory (ys ++ [a]) =
          (ackWaitImpl P).objHistory ys ++ (ackWaitImpl P).stepEvents c₁ a :=
        Impl.objHistory_append_singleton h₁ htr
      rw [hhist, respToCalls_append]
      intro ca hca
      rcases List.mem_append.mp hca with hmem | hmem
      · exact ih h₁ ca hmem
      · cases a with
        | invoke p op =>
          cases op
          rw [Impl.stepEvents_invoke] at hmem
          dsimp only [ackWaitImpl] at hmem
          split_ifs at hmem
          · simp only [respToCalls, List.filterMap_cons, List.filterMap_nil,
              List.mem_singleton] at hmem
            rw [hmem]
          · simp [respToCalls] at hmem
        | step p m? =>
          rw [Impl.stepEvents_step] at hmem
          dsimp only [ackWaitImpl] at hmem
          cases hp : (c₁.proc p).pending with
          | none => rw [hp] at hmem; simp [respToCalls] at hmem
          | some op =>
            rw [hp] at hmem
            cases m? with
            | none => simp [respToCalls] at hmem
            | some msg =>
              cases msg with
              | req _ _ => simp [respToCalls] at hmem
              | ack _ _ =>
                dsimp only at hmem
                split_ifs at hmem
                · simp only [respToCalls, List.filterMap_cons, List.filterMap_nil,
                    List.mem_singleton] at hmem
                  rw [hmem]
                · simp [respToCalls] at hmem
                · simp [respToCalls] at hmem

/-- `ackWaitImpl` is strongly linearizable against `trivialZeroSpec` under any access policy. -/
theorem ackWaitImpl_isStronglyLinearizable (canInvoke : CanInvoke P Unit) :
    (ackWaitImpl P).IsStronglyLinearizable canInvoke (trivialZeroSpec P) := by
  refine ⟨fun xs => (respToCalls ((ackWaitImpl P).objHistory xs)).flatMap OpCall.toEvents, ?_, ?_⟩
  · intro xs hvalid
    obtain ⟨c, hmtr⟩ := hvalid
    set H := (ackWaitImpl P).objHistory xs
    set calls := respToCalls H
    refine ⟨H, History.IsExtension.refl ((ackWaitImpl P).objHistory_wellFormed ⟨c, hmtr⟩),
      History.isSequential_flatMap_toEvents calls, ?_, ?_, ?_⟩
    · rw [trivialZeroSpec, SeqSpec.mem_ofMachine_allowed]
      exact evalMachine_trivialZero_of_all_zero calls (ackWaitImpl_all_resp_zero hmtr)
    · intro p
      rw [History.procSubhistory_complete, History.procSubhistory_flatMap_toEvents,
        respToCalls_filter_proc]
      have hdec := Impl.objHistory_proc_decomp hmtr p
      cases hp : (c.proc p).pending with
      | none =>
        rw [hp] at hdec
        obtain ⟨cs, hcs, _⟩ := hdec
        rw [hcs, respToCalls_flatMap_toEvents,
          History.complete_eq_self_of_isSequential_even (History.isSequential_flatMap_toEvents cs)
            (by rw [History.length_flatMap_toEvents]; omega)]
      | some op =>
        cases op
        rw [hp] at hdec
        obtain ⟨cs, hcs, _⟩ := hdec
        rw [hcs, respToCalls_append, respToCalls_flatMap_toEvents,
          complete_flatMap_toEvents_append_inv]
        simp [respToCalls]
    · intro e₀ e₁ hc₀ hc₁ hprec
      obtain ⟨r₀, i₁, hr₀, hi₁, hlt01⟩ := hprec
      obtain ⟨r₁, hr₁⟩ := Option.isSome_iff_exists.mp hc₁
      obtain ⟨i₁', hi₁', hi₁'_lt⟩ := History.invPos_of_respPos hr₁
      have hi_eq : i₁ = i₁' := Option.some.inj (hi₁.symm.trans hi₁')
      have hr_lt : r₀ < r₁ := by omega
      obtain ⟨hr₀_lt, res₀, hget₀, hcnt₀⟩ := resp_event_and_count_of_respPos hmtr hr₀
      obtain ⟨hr₁_lt, res₁, hget₁, hcnt₁⟩ := resp_event_and_count_of_respPos hmtr hr₁
      have hcall_at : ∀ (e : OpId P) (r : ℕ) (hlt : r < H.length) (res : ℕ),
          H[r]'hlt = .resp e.proc () res →
          (respToCalls (History.procSubhistory (H.take r) e.proc)).length = e.idx →
          ∃ hk : (respToCalls (H.take r)).length < calls.length,
            opIdAt calls (respToCalls (H.take r)).length hk = e := by
        intro e r hlt res hget hcnt
        have hsp : H = H.take r ++ (H[r]'hlt :: H.drop (r + 1)) := by
          rw [List.cons_getElem_drop_succ (h := hlt), List.take_append_drop]
        have hcsp : calls = respToCalls (H.take r) ++
            (⟨e.proc, (), (), res⟩ :: respToCalls (H.drop (r + 1))) := by
          change respToCalls H = _
          conv_lhs => rw [hsp, respToCalls_append]
          simp [respToCalls, hget]
        have hk : (respToCalls (H.take r)).length < calls.length := by
          rw [hcsp, List.length_append]; simp
        refine ⟨hk, ?_⟩
        unfold opIdAt
        have hget_k : calls[(respToCalls (H.take r)).length]'hk = ⟨e.proc, (), (), res⟩ := by
          simp [hcsp]
        have htake_k : calls.take (respToCalls (H.take r)).length = respToCalls (H.take r) := by
          rw [hcsp, List.take_left]
        rw [hget_k, htake_k]
        dsimp only
        rw [← length_filter_proc_eq_countProcCalls, respToCalls_filter_proc, hcnt]
      obtain ⟨hk₀, hop₀⟩ := hcall_at e₀ r₀ hr₀_lt res₀ hget₀ hcnt₀
      obtain ⟨hk₁, hop₁⟩ := hcall_at e₁ r₁ hr₁_lt res₁ hget₁ hcnt₁
      rw [← hop₀, ← hop₁, prec_flatMap_toEvents_opIdAt_iff]
      have htake_sp : H.take r₁ =
          H.take r₀ ++ (H[r₀]'hr₀_lt :: (H.drop (r₀ + 1)).take (r₁ - (r₀ + 1))) := by
        have h1 : H.take r₁ = (H.take r₁).take r₀ ++ (H.take r₁).drop r₀ :=
          (List.take_append_drop r₀ _).symm
        have h2 : (H.take r₁).take r₀ = H.take r₀ := by
          rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hr_lt)]
        have h3 : (H.take r₁).drop r₀ =
            H[r₀]'hr₀_lt :: (H.drop (r₀ + 1)).take (r₁ - (r₀ + 1)) := by
          have hr₀_lt1 : r₀ < (H.take r₁).length := by
            rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hr₁_lt)]; exact hr_lt
          rw [← List.cons_getElem_drop_succ (h := hr₀_lt1)]
          congr 1
          · rw [List.getElem_take]
          · rw [List.drop_take]
        rw [h1, h2, h3]
      rw [htake_sp, respToCalls_append, List.length_append]
      have hpos :
          0 < (respToCalls (H[r₀]'hr₀_lt :: (H.drop (r₀ + 1)).take (r₁ - (r₀ + 1)))).length := by
        rw [hget₀]; simp [respToCalls]
      omega
  · intro xs ys _ ⟨c, hmtr⟩ hpre
    dsimp only
    obtain ⟨zs, rfl⟩ := hpre
    obtain ⟨c₁, h₁, h₂⟩ := (LTS.MTr.append_iff _).mp hmtr
    have hobj : (ackWaitImpl P).objHistory (xs ++ zs) =
        (ackWaitImpl P).objHistory xs ++ (ackWaitImpl P).objHistoryFrom c₁ zs :=
      Impl.objHistoryFrom_append h₁ h₂
    rw [hobj, respToCalls_append, List.flatMap_append]
    exact List.prefix_append _ _

/-- Reachability invariant for `ackWaitImpl` (`obs:two`, 1-resilient lock-freedom). -/
private structure AckInv (c : ImplConfig P (AckMsg P) (AckState P) Unit) : Prop where
  active_iff : ∀ p, (c.proc p).pending.isSome = true ↔ (c.proc p).state.active = true
  acks_lt : ∀ p, (c.proc p).state.active = true → (c.proc p).state.acks.card < Fintype.card P - 2
  in_flight : ∀ p q, (c.proc p).state.active = true → q ≠ p →
    ⟨q, .req p (c.proc p).state.seq⟩ ∈ c.msgs ∨
    ⟨p, .ack q (c.proc p).state.seq⟩ ∈ c.msgs ∨
    q ∈ (c.proc p).state.acks

private lemma ackInv_init : AckInv (P := P) (ackWaitImpl P).initConfig where
  active_iff := fun _ => by simp [ackWaitImpl]
  acks_lt := fun _ h => by cases h
  in_flight := fun _ _ h _ => by cases h

private lemma ackInv_step {canInvoke : CanInvoke P Unit}
    {c c' : ImplConfig P (AckMsg P) (AckState P) Unit} {a : ImplAction P (AckMsg P) Unit}
    (hinv : AckInv c) (htr : ((ackWaitImpl P).lts canInvoke).Tr c a c') : AckInv c' := by
  cases a with
  | invoke r op =>
    cases op
    obtain ⟨hpend_r, _, rfl⟩ := htr
    constructor
    · intro p
      by_cases hpr : p = r
      · subst hpr
        rw [Impl.doInvoke_proc_self]
        dsimp only [ackWaitImpl]
        split_ifs <;> simp
      · rw [Impl.doInvoke_proc_ne _ hpr]; exact hinv.active_iff p
    · intro p hact
      by_cases hpr : p = r
      · subst hpr
        rw [Impl.doInvoke_proc_self] at hact ⊢
        dsimp only [ackWaitImpl] at hact ⊢
        split_ifs at hact ⊢ with hle
        simp; omega
      · rw [Impl.doInvoke_proc_ne _ hpr] at hact ⊢
        exact hinv.acks_lt p hact
    · intro p q hact hqp
      rw [Impl.doInvoke_msgs]
      by_cases hpr : p = r
      · subst hpr
        rw [Impl.doInvoke_proc_self] at hact ⊢
        dsimp only [ackWaitImpl] at hact ⊢
        split_ifs at hact ⊢ with hle
        left
        refine Multiset.mem_add.mpr (Or.inr ?_)
        exact Multiset.mem_map.mpr ⟨q, Finset.mem_erase.mpr ⟨hqp, Finset.mem_univ q⟩, rfl⟩
      · rw [Impl.doInvoke_proc_ne _ hpr] at hact ⊢
        rcases hinv.in_flight p q hact hqp with h1 | h2 | h3
        · exact Or.inl (Multiset.mem_add.mpr (Or.inl h1))
        · exact Or.inr (Or.inl (Multiset.mem_add.mpr (Or.inl h2)))
        · exact Or.inr (Or.inr h3)
  | step r m? =>
    obtain ⟨_, rfl⟩ := htr
    constructor
    · intro p
      by_cases hpr : p = r
      · subst hpr
        rw [Impl.doStep_proc_self]
        dsimp only [ackWaitImpl]
        cases hpp : (c.proc p).pending with
        | none =>
          cases m? with
          | none => simpa [hpp] using hinv.active_iff p
          | some msg =>
            cases msg with
            | req _ _ => simpa [hpp] using hinv.active_iff p
            | ack resp s =>
              dsimp only
              split_ifs with h1 h2
              · have := (hinv.active_iff p).mpr h1.1; rw [hpp] at this; cases this
              · have := (hinv.active_iff p).mpr h1.1; rw [hpp] at this; cases this
              · simpa [hpp] using hinv.active_iff p
        | some _ =>
          cases m? with
          | none => simpa [hpp] using hinv.active_iff p
          | some msg =>
            cases msg with
            | req _ _ => simpa [hpp] using hinv.active_iff p
            | ack resp s =>
              dsimp only
              split_ifs with h1 h2
              · simp
              · simp
              · simpa [hpp] using hinv.active_iff p
      · rw [Impl.doStep_proc_ne _ hpr]; exact hinv.active_iff p
    · intro p hact
      by_cases hpr : p = r
      · subst hpr
        rw [Impl.doStep_proc_self] at hact ⊢
        dsimp only [ackWaitImpl] at hact ⊢
        cases hpp : (c.proc p).pending <;> rw [hpp] at hact
        · cases m? with
          | none => exact hinv.acks_lt p hact
          | some msg =>
            cases msg with
            | req _ _ => exact hinv.acks_lt p hact
            | ack resp s =>
              dsimp only at hact ⊢
              split_ifs at hact ⊢ with h1 h2
              · exact Nat.lt_of_not_ge h2
              · exact hinv.acks_lt p hact
        · cases m? with
          | none => exact hinv.acks_lt p hact
          | some msg =>
            cases msg with
            | req _ _ => exact hinv.acks_lt p hact
            | ack resp s =>
              dsimp only at hact ⊢
              split_ifs at hact ⊢ with h1 h2
              · exact Nat.lt_of_not_ge h2
              · exact hinv.acks_lt p hact
      · rw [Impl.doStep_proc_ne _ hpr] at hact ⊢
        exact hinv.acks_lt p hact
    · intro p q hact hqp
      have hsame_seq : (c.proc p).state.active = true ∧
          (((ackWaitImpl P).doStep r m? c).proc p).state.seq = (c.proc p).state.seq ∧
          (c.proc p).state.acks ⊆ (((ackWaitImpl P).doStep r m? c).proc p).state.acks := by
        by_cases hpr : p = r
        · subst hpr
          rw [Impl.doStep_proc_self] at hact ⊢
          dsimp only [ackWaitImpl] at hact ⊢
          cases hpp : (c.proc p).pending <;> rw [hpp] at hact
          · cases m? with
            | none => exact ⟨hact, rfl, Finset.Subset.refl _⟩
            | some msg =>
              cases msg with
              | req _ _ => exact ⟨hact, rfl, Finset.Subset.refl _⟩
              | ack resp s =>
                dsimp only at hact ⊢
                split_ifs at hact ⊢ with h1 h2
                · exact ⟨h1.1, rfl, Finset.subset_insert resp _⟩
                · exact ⟨hact, rfl, Finset.Subset.refl _⟩
          · cases m? with
            | none => exact ⟨hact, rfl, Finset.Subset.refl _⟩
            | some msg =>
              cases msg with
              | req _ _ => exact ⟨hact, rfl, Finset.Subset.refl _⟩
              | ack resp s =>
                dsimp only at hact ⊢
                split_ifs at hact ⊢ with h1 h2
                · exact ⟨h1.1, rfl, Finset.subset_insert resp _⟩
                · exact ⟨hact, rfl, Finset.Subset.refl _⟩
        · rw [Impl.doStep_proc_ne _ hpr] at hact ⊢
          exact ⟨hact, rfl, Finset.Subset.refl _⟩
      obtain ⟨hact_old, hseq_eq, hacks_sub⟩ := hsame_seq
      rw [hseq_eq]
      rcases hinv.in_flight p q hact_old hqp with hreq | hack | hin
      · cases m? with
        | none =>
          rw [Impl.doStep_msgs_none]
          exact Or.inl (Multiset.mem_add.mpr (Or.inl hreq))
        | some msg =>
          rw [Impl.doStep_msgs_some]
          by_cases heq : (⟨q, AckMsg.req p (c.proc p).state.seq⟩ : Msg P (AckMsg P)) = ⟨r, msg⟩
          · injection heq with hqr hmsg
            subst hqr hmsg
            dsimp only [ackWaitImpl]
            exact Or.inr (Or.inl (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _))))
          · exact Or.inl (Multiset.mem_add.mpr (Or.inl ((Multiset.mem_erase_of_ne heq).mpr hreq)))
      · cases m? with
        | none =>
          rw [Impl.doStep_msgs_none]
          exact Or.inr (Or.inl (Multiset.mem_add.mpr (Or.inl hack)))
        | some msg =>
          rw [Impl.doStep_msgs_some]
          by_cases heq : (⟨p, AckMsg.ack q (c.proc p).state.seq⟩ : Msg P (AckMsg P)) = ⟨r, msg⟩
          · injection heq with hpr hmsg
            subst hpr hmsg
            right; right
            rw [Impl.doStep_proc_self] at hact ⊢
            dsimp only [ackWaitImpl] at hact ⊢
            cases hpp : (c.proc p).pending <;> rw [hpp] at hact
            · dsimp only at hact ⊢
              split_ifs at hact ⊢ with h1 h2
              · exact Finset.mem_insert_self q _
              · exact absurd ⟨hact_old, rfl, hqp⟩ h1
            · split_ifs at hact ⊢ with h1 h2
              · exact Finset.mem_insert_self q _
              · exact absurd ⟨hact_old, rfl, hqp⟩ h1
          · exact Or.inr (Or.inl (Multiset.mem_add.mpr
              (Or.inl ((Multiset.mem_erase_of_ne heq).mpr hack))))
      · exact Or.inr (Or.inr (hacks_sub hin))

private lemma ackInv_mTr {canInvoke : CanInvoke P Unit}
    {c c' : ImplConfig P (AckMsg P) (AckState P) Unit} {xs : List (ImplAction P (AckMsg P) Unit)}
    (hinv : AckInv c) (hmtr : ((ackWaitImpl P).lts canInvoke).MTr c xs c') : AckInv c' := by
  induction hmtr with
  | refl => exact hinv
  | stepL htr _ ih => exact ih (ackInv_step hinv htr)

/-- `ackWaitImpl` is 1-resilient lock-free under any access policy (`main.tex:1692-1693`). -/
theorem ackWaitImpl_isOneResilientLockFree (canInvoke : CanInvoke P Unit) :
    (ackWaitImpl P).IsOneResilientLockFree canInvoke := by
  intro C p hreach hpend ss xs h0 homega hrel hcrash hcorr_p
  rw [Impl.atMostOneCrash_iff] at hcrash
  obtain ⟨H₀, hmtr₀⟩ := hreach
  have hinv : ∀ n, AckInv (ss n) := fun n => by
    have h1 := ackInv_mTr ackInv_init hmtr₀
    rw [← h0] at h1
    exact ackInv_mTr h1 (homega.extract_mTr (Nat.zero_le n))
  by_contra hno_inc
  push Not at hno_inc
  have hcomp_eq : ∀ n, Impl.totalCompleted (ss n) = Impl.totalCompleted C := fun n =>
    le_antisymm (hno_inc n) (h0 ▸ Impl.mTr_totalCompleted_le (homega.extract_mTr (Nat.zero_le n)))
  have hpend_all : ∀ n, ((ss n).proc p).pending.isSome = true := by
    intro n
    induction n with
    | zero => rw [h0]; exact hpend
    | succ n ih =>
      have htot := (hcomp_eq (n + 1)).trans (hcomp_eq n).symm
      have hp_eq : ((ss (n + 1)).proc p).completed = ((ss n).proc p).completed := by
        by_contra hne
        have hp_le := Impl.tr_completed_le (homega n) p
        have hsum_lt : Impl.totalCompleted (ss n) < Impl.totalCompleted (ss (n + 1)) :=
          Finset.sum_lt_sum (fun q _ => Impl.tr_completed_le (homega n) q)
            ⟨p, Finset.mem_univ p, by omega⟩
        omega
      exact Impl.pending_preserved_of_completed_eq (homega n) ih hp_eq
  have hact_all : ∀ n, ((ss n).proc p).state.active = true := fun n =>
    ((hinv n).active_iff p).mp (hpend_all n)
  have hstep_mono : ∀ n, ((ss (n + 1)).proc p).state.seq = ((ss n).proc p).state.seq ∧
      ((ss n).proc p).state.acks ⊆ ((ss (n + 1)).proc p).state.acks := by
    intro n
    have htr := homega n
    have hact1 := hact_all (n + 1)
    cases ha : xs n with
    | invoke q op =>
      cases op
      rw [ha] at htr; obtain ⟨hq_p, _, hnext⟩ := htr
      have hpq : p ≠ q := fun heq => by
        subst heq; have := hpend_all n; rw [hq_p] at this; cases this
      rw [hnext, Impl.doInvoke_proc_ne _ hpq]
      exact ⟨rfl, Finset.Subset.refl _⟩
    | step q m? =>
      rw [ha] at htr; obtain ⟨_, hnext⟩ := htr
      rw [hnext] at hact1 ⊢
      by_cases hpq : p = q
      · subst hpq
        rw [Impl.doStep_proc_self] at hact1 ⊢
        dsimp only [ackWaitImpl] at hact1 ⊢
        cases hpp : ((ss n).proc p).pending <;> rw [hpp] at hact1
        · cases m? with
          | none => exact ⟨rfl, Finset.Subset.refl _⟩
          | some msg =>
            cases msg with
            | req _ _ => exact ⟨rfl, Finset.Subset.refl _⟩
            | ack resp s =>
              dsimp only at hact1 ⊢
              split_ifs at hact1 ⊢
              · exact ⟨rfl, Finset.subset_insert resp _⟩
              · exact ⟨rfl, Finset.Subset.refl _⟩
        · cases m? with
          | none => exact ⟨rfl, Finset.Subset.refl _⟩
          | some msg =>
            cases msg with
            | req _ _ => exact ⟨rfl, Finset.Subset.refl _⟩
            | ack resp s =>
              dsimp only at hact1 ⊢
              split_ifs at hact1 ⊢
              · exact ⟨rfl, Finset.subset_insert resp _⟩
              · exact ⟨rfl, Finset.Subset.refl _⟩
      · rw [Impl.doStep_proc_ne _ hpq]; exact ⟨rfl, Finset.Subset.refl _⟩
  have hseq_const : ∀ n, ((ss n).proc p).state.seq = ((ss 0).proc p).state.seq := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => exact (hstep_mono n).1.trans ih
  have hacks_mono : ∀ {a b}, a ≤ b → ((ss a).proc p).state.acks ⊆ ((ss b).proc p).state.acks := by
    intro a b hab
    induction b with
    | zero =>
      have ha0 : a = 0 := by omega
      subst ha0; exact Finset.Subset.refl _
    | succ b ih =>
      rcases Nat.eq_or_lt_of_le hab with rfl | hlt
      · exact Finset.Subset.refl _
      · exact (ih (by omega)).trans (hstep_mono b).2
  set s₀ := ((ss 0).proc p).state.seq
  have heventual_ack : ∀ q, q ≠ p → Impl.Correct q xs →
      ∃ t : ℕ, q ∈ ((ss t).proc p).state.acks := by
    intro q hqp hcorr_q
    have hfrom_ack : ∀ k, (⟨p, AckMsg.ack q s₀⟩ : Msg P (AckMsg P)) ∈ (ss k).msgs →
        ∃ t : ℕ, q ∈ ((ss t).proc p).state.acks := by
      intro k hack_mem
      obtain ⟨j, _, hj⟩ := hrel ⟨p, .ack q s₀⟩ k hack_mem hcorr_p
      refine ⟨j + 1, ?_⟩
      have htr := homega j; rw [hj] at htr; obtain ⟨_, hnext⟩ := htr
      have hact1 := hact_all (j + 1)
      have hseqj : s₀ = ((ss j).proc p).state.seq := (hseq_const j).symm
      rw [hnext, Impl.doStep_proc_self] at hact1 ⊢
      dsimp only [ackWaitImpl] at hact1 ⊢
      cases hpp : ((ss j).proc p).pending <;> rw [hpp] at hact1
      · split_ifs at hact1 ⊢ with h1 h2
        · exact Finset.mem_insert_self q _
        · exact absurd ⟨hact_all j, hseqj, hqp⟩ h1
      · split_ifs at hact1 ⊢ with h1 h2
        · exact Finset.mem_insert_self q _
        · exact absurd ⟨hact_all j, hseqj, hqp⟩ h1
    rcases (hinv 0).in_flight p q (hact_all 0) hqp with hreq | hack | hin
    · obtain ⟨i, _, hi⟩ := hrel ⟨q, .req p s₀⟩ 0 hreq hcorr_q
      have htr := homega i; rw [hi] at htr; obtain ⟨_, hnext⟩ := htr
      have hack_mem : (⟨p, AckMsg.ack q s₀⟩ : Msg P (AckMsg P)) ∈ (ss (i + 1)).msgs := by
        rw [hnext, Impl.doStep_msgs_some]
        dsimp only [ackWaitImpl]
        exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _))
      exact hfrom_ack (i + 1) hack_mem
    · exact hfrom_ack 0 hack
    · exact ⟨0, hin⟩
  classical
  let witnessTime : P → ℕ := fun q =>
    if h : q ≠ p ∧ Impl.Correct q xs then (heventual_ack q h.1 h.2).choose else 0
  let T : ℕ := Finset.univ.sup witnessTime
  have hgood_sub : {q : P | q ≠ p ∧ Impl.Correct q xs} ⊆ (((ss T).proc p).state.acks : Set P) := by
    intro q ⟨hqp, hcq⟩
    have hmem_t : q ∈ ((ss (witnessTime q)).proc p).state.acks := by
      have hwt : witnessTime q = (heventual_ack q hqp hcq).choose := by
        simp [witnessTime, hqp, hcq]
      rw [hwt]
      exact (heventual_ack q hqp hcq).choose_spec
    exact hacks_mono (Finset.le_sup (f := witnessTime) (Finset.mem_univ q)) hmem_t
  have hcover : (Finset.univ.erase p : Set P) ⊆
      {q : P | q ≠ p ∧ Impl.Correct q xs} ∪ {q : P | ¬ Impl.Correct q xs} := by
    intro q hq
    have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
    by_cases hcq : Impl.Correct q xs
    · exact Or.inl ⟨hqp, hcq⟩
    · exact Or.inr hcq
  have hcard1 := (Set.ncard_le_ncard hcover).trans (Set.ncard_union_le _ _)
  have hcard2 := Set.ncard_le_ncard hgood_sub
  rw [Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ p),
    Finset.card_univ] at hcard1
  rw [Set.ncard_coe_finset] at hcard2
  have hlt := (hinv T).acks_lt p (hact_all T)
  omega

/-- Pure step-only `AsyncSystem` for running `I` without further invocations. -/
private def stepOnlySys {M S Op Resp : Type*}
    (I : Impl P M S Op Resp) : AsyncSystem P M (ImplProcState S Op) where
  init p := ⟨I.init p, none, [], 0⟩
  step p ps m? :=
    let out := I.onStep p ps.state m?
    let ps' : ImplProcState S Op :=
      match ps.pending, out.resp with
      | some _, some _ => ⟨out.nextState, none, ps.invoked, ps.completed + 1⟩
      | pend, _ => ⟨out.nextState, pend, ps.invoked, ps.completed⟩
    (ps', out.outgoing)

/-- `ackWaitImpl` is NOT nonblocking whenever `clients.card = 2`, `2 ≤ servers.card`, and
`clients`, `servers` partition `P` (`main.tex:1695-1703`). -/
theorem ackWaitImpl_not_nonblocking {clients servers : Finset P}
    (hdisj : Disjoint clients servers) (huniv : clients ∪ servers = Finset.univ)
    (hc : clients.card = 2) (hs : 2 ≤ servers.card) :
    ¬ (ackWaitImpl P).IsNonblocking clients servers := by
  have hcardP : Fintype.card P = 2 + servers.card := by
    rw [← Finset.card_univ, ← huniv, Finset.card_union_of_disjoint hdisj, hc]
  obtain ⟨c₁, c₂, hc₁₂, hceq⟩ := Finset.card_eq_two.mp hc
  obtain ⟨s₁, hs₁⟩ := Finset.card_pos.mp (by omega : 0 < servers.card)
  have hc₁_mem : c₁ ∈ clients := by rw [hceq]; simp
  have hc₂_mem : c₂ ∈ clients := by rw [hceq]; simp
  have hc₁s₁ : c₁ ≠ s₁ := fun heq =>
    Finset.disjoint_left.mp hdisj hc₁_mem (heq ▸ hs₁)
  have hc₂s₁ : c₂ ≠ s₁ := fun heq =>
    Finset.disjoint_left.mp hdisj hc₂_mem (heq ▸ hs₁)
  let alive : Finset P := (Finset.univ.erase c₂).erase s₁
  have hc₁_alive : c₁ ∈ alive :=
    Finset.mem_erase.mpr ⟨hc₁s₁, Finset.mem_erase.mpr ⟨hc₁₂, Finset.mem_univ c₁⟩⟩
  let cfg1 : ImplConfig P (AckMsg P) (AckState P) Unit :=
    (ackWaitImpl P).doInvoke c₁ () (ackWaitImpl P).initConfig
  have htr0 : ((ackWaitImpl P).lts (csCanInvoke clients)).Tr (ackWaitImpl P).initConfig
      (.invoke c₁ ()) cfg1 := ⟨rfl, hc₁_mem, rfl⟩
  let startAsync : AsyncConfig P (AckMsg P) (ImplProcState (AckState P) Unit) :=
    ⟨cfg1.msgs, cfg1.proc⟩
  obtain ⟨ssA, xsA, hA0, homegaA, halive, hcorrA, hrelA⟩ :=
    (stepOnlySys (ackWaitImpl P)).exists_fair_exec_on ⟨c₁, hc₁_alive⟩ startAsync
  let ss : ωSequence (ImplConfig P (AckMsg P) (AckState P) Unit) :=
    ωSequence.mk fun i =>
      match i with
      | 0 => (ackWaitImpl P).initConfig
      | n + 1 => ⟨(ssA n).msgs, (ssA n).proc⟩
  let xs : ωSequence (ImplAction P (AckMsg P) Unit) :=
    ωSequence.mk fun i =>
      match i with
      | 0 => .invoke c₁ ()
      | n + 1 => .step (xsA n).proc (xsA n).msg
  have homega : ((ackWaitImpl P).lts (csCanInvoke clients)).OmegaExecution ss xs := by
    intro i
    cases i with
    | zero =>
      change ((ackWaitImpl P).lts (csCanInvoke clients)).Tr (ackWaitImpl P).initConfig
        (.invoke c₁ ()) ⟨(ssA 0).msgs, (ssA 0).proc⟩
      rw [hA0]; exact htr0
    | succ n =>
      obtain ⟨hen, hnext⟩ := homegaA n
      refine ⟨hen, ?_⟩
      change (⟨(ssA (n + 1)).msgs, (ssA (n + 1)).proc⟩ :
          ImplConfig P (AckMsg P) (AckState P) Unit) =
        (ackWaitImpl P).doStep (xsA n).proc (xsA n).msg ⟨(ssA n).msgs, (ssA n).proc⟩
      rw [hnext]
      ext1
      · rw [AsyncSystem.applyStep_msgs]
        dsimp only [stepOnlySys]
        cases (xsA n).msg <;> simp
      · funext q
        rw [AsyncSystem.applyStep_proc]
        dsimp only [stepOnlySys]
        by_cases hqp : q = (xsA n).proc
        · rw [hqp, Function.update_self, Impl.doStep_proc_self]
          cases ((ssA n).proc (xsA n).proc).pending <;>
            cases ((ackWaitImpl P).onStep (xsA n).proc
              ((ssA n).proc (xsA n).proc).state (xsA n).msg).resp <;> rfl
        · simp [hqp]
  have hcorr_iff : ∀ q : P, Impl.Correct q xs ↔ AsyncCorrect q xsA := fun q => by
    constructor
    · intro h k
      obtain ⟨j, hj, hjp⟩ := h (k + 1)
      cases j with
      | zero => omega
      | succ n => exact ⟨n, by omega, hjp⟩
    · intro h k
      obtain ⟨n, hn, hnp⟩ := h k
      exact ⟨n + 1, by omega, hnp⟩
  have hrel : Impl.Reliable ss xs := by
    intro m k hm hcm
    cases k with
    | zero => cases hm
    | succ n =>
      obtain ⟨j, hj, hjm⟩ := hrelA m n hm ((hcorr_iff m.dest).mp hcm)
      refine ⟨j + 1, by omega, ?_⟩
      change ImplAction.step (xsA j).proc (xsA j).msg = .step m.dest (some m.body)
      rw [hjm]
  -- Safety invariant: `c₂` and `s₁` never send acks, so `c₁` never completes its operation.
  have hsafe : ∀ n,
      (∀ d seq, (⟨d, .ack c₂ seq⟩ : Msg P (AckMsg P)) ∉ (ssA n).msgs) ∧
      (∀ d seq, (⟨d, .ack s₁ seq⟩ : Msg P (AckMsg P)) ∉ (ssA n).msgs) ∧
      ((ssA n).proc c₁).pending = some () ∧
      ((ssA n).proc c₁).state.active = true ∧
      ((ssA n).proc c₁).state.acks ⊆ ((Finset.univ.erase c₁).erase c₂).erase s₁ ∧
      (∀ q, ((ssA n).proc q).completed = 0) := by
    intro n
    induction n with
    | zero =>
      rw [hA0]
      have hcard_gt2 : ¬ Fintype.card P ≤ 2 := by omega
      have hcfg1_msgs : ∀ d r s, (⟨d, .ack r s⟩ : Msg P (AckMsg P)) ∉ cfg1.msgs := by
        intro d r s hm
        dsimp only [cfg1] at hm
        rw [Impl.doInvoke_msgs, Impl.initConfig_msgs, Impl.initConfig_proc] at hm
        dsimp only [ackWaitImpl] at hm
        simp only [hcard_gt2, ↓reduceIte, zero_add] at hm
        obtain ⟨q, _, hqeq⟩ := Multiset.mem_map.mp hm
        cases hqeq
      refine ⟨fun d s => hcfg1_msgs d c₂ s, fun d s => hcfg1_msgs d s₁ s, ?_, ?_, ?_, ?_⟩
      · dsimp only [startAsync, cfg1]
        rw [Impl.doInvoke_proc_self, Impl.initConfig_proc]
        dsimp only [ackWaitImpl]
        simp only [hcard_gt2, ↓reduceIte]
      · dsimp only [startAsync, cfg1]
        rw [Impl.doInvoke_proc_self, Impl.initConfig_proc]
        dsimp only [ackWaitImpl]
        simp only [hcard_gt2, ↓reduceIte]
      · dsimp only [startAsync, cfg1]
        rw [Impl.doInvoke_proc_self, Impl.initConfig_proc]
        dsimp only [ackWaitImpl]
        simp only [hcard_gt2, ↓reduceIte]; exact Finset.empty_subset _
      · intro q
        dsimp only [startAsync, cfg1]
        by_cases hqc : q = c₁
        · subst hqc
          rw [Impl.doInvoke_proc_self, Impl.initConfig_proc]
          dsimp only [ackWaitImpl]
          simp only [hcard_gt2, ↓reduceIte]
        · rw [Impl.doInvoke_proc_ne _ hqc, Impl.initConfig_proc]
    | succ n ih =>
      obtain ⟨hno_c2, hno_s1, hpend1, hact1, hacks_sub, hcomp0⟩ := ih
      obtain ⟨hen, hnext⟩ := homegaA n
      have hp_alive := halive n
      have hne_s1 : (xsA n).proc ≠ s₁ := (Finset.mem_erase.mp hp_alive).1
      have hne_c2 : (xsA n).proc ≠ c₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp hp_alive).2).1
      have hno_msg : ∀ (x : P), (∀ d s, (⟨d, .ack x s⟩ : Msg P (AckMsg P)) ∉ (ssA n).msgs) →
          (xsA n).proc ≠ x →
          ∀ d s, (⟨d, .ack x s⟩ : Msg P (AckMsg P)) ∉ (ssA (n + 1)).msgs := by
        intro x hno hnex d s hm
        rw [hnext, AsyncSystem.applyStep_msgs] at hm
        dsimp only [stepOnlySys, ackWaitImpl] at hm
        have hm_old_or_new : (⟨d, .ack x s⟩ : Msg P (AckMsg P)) ∈ (ssA n).msgs ∨
            (⟨d, .ack x s⟩ : Msg P (AckMsg P)) ∈
              ((ackWaitImpl P).onStep (xsA n).proc ((ssA n).proc (xsA n).proc).state
                (xsA n).msg).outgoing := by
          cases hmsg : (xsA n).msg with
          | none => rw [hmsg] at hm; exact Multiset.mem_add.mp hm
          | some b =>
            rw [hmsg] at hm
            rcases Multiset.mem_add.mp hm with h1 | h2
            · exact Or.inl (Multiset.mem_of_mem_erase h1)
            · exact Or.inr h2
        rcases hm_old_or_new with h1 | h2
        · exact hno d s h1
        · cases hmsg : (xsA n).msg with
          | none => rw [hmsg] at h2; cases h2
          | some b =>
            rw [hmsg] at h2
            cases b with
            | req sender seq =>
              dsimp only [ackWaitImpl] at h2
              have heq := Multiset.mem_singleton.mp h2
              injection heq with _ hbody
              injection hbody with hpx _
              exact hnex hpx.symm
            | ack resp seq =>
              dsimp only [ackWaitImpl] at h2
              split_ifs at h2 <;> cases h2
      have hsub_card_lt : ∀ resp : P, resp ≠ c₁ → resp ≠ c₂ → resp ≠ s₁ →
          (insert resp ((ssA n).proc c₁).state.acks).card < Fintype.card P - 2 := by
        intro resp hrc1 hrc2 hrs1
        have hsub' : insert resp ((ssA n).proc c₁).state.acks ⊆
            ((Finset.univ.erase c₁).erase c₂).erase s₁ := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Finset.mem_erase.mpr ⟨hrs1, Finset.mem_erase.mpr
              ⟨hrc2, Finset.mem_erase.mpr ⟨hrc1, Finset.mem_univ x⟩⟩⟩
          · exact hacks_sub hx'
        have hle := Finset.card_le_card hsub'
        have hc3 : (((Finset.univ.erase c₁).erase c₂).erase s₁).card = Fintype.card P - 3 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr
            ⟨hc₂s₁.symm, Finset.mem_erase.mpr ⟨hc₁s₁.symm, Finset.mem_univ s₁⟩⟩),
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hc₁₂.symm, Finset.mem_univ c₂⟩),
            Finset.card_erase_of_mem (Finset.mem_univ c₁), Finset.card_univ]
          omega
        omega
      have hresp_ne : ∀ (resp : P) (seq : ℕ), (xsA n).msg = some (.ack resp seq) →
          resp ≠ c₂ ∧ resp ≠ s₁ := fun resp seq hmsg => by
        have hmem := hen (.ack resp seq) hmsg
        exact ⟨fun h => hno_c2 _ seq (h ▸ hmem), fun h => hno_s1 _ seq (h ▸ hmem)⟩
      refine ⟨hno_msg c₂ hno_c2 hne_c2, hno_msg s₁ hno_s1 hne_s1, ?_, ?_, ?_, ?_⟩
      · rw [hnext, AsyncSystem.applyStep_proc]; dsimp only [stepOnlySys]
        by_cases hpc1 : (xsA n).proc = c₁
        · rw [hpc1, Function.update_self, hpend1]
          cases hmsg : (xsA n).msg with
          | none => rfl
          | some b =>
            cases b with
            | req _ _ => rfl
            | ack resp seq =>
              dsimp only [ackWaitImpl]
              split_ifs with h1 h2
              · have ⟨hrc2, hrs1⟩ := hresp_ne resp seq hmsg
                have := hsub_card_lt resp h1.2.2 hrc2 hrs1; omega
              · rfl
              · rfl
        · rw [Function.update_of_ne (Ne.symm hpc1)]; exact hpend1
      · rw [hnext, AsyncSystem.applyStep_proc]; dsimp only [stepOnlySys]
        by_cases hpc1 : (xsA n).proc = c₁
        · rw [hpc1, Function.update_self, hpend1]
          cases hmsg : (xsA n).msg with
          | none => exact hact1
          | some b =>
            cases b with
            | req _ _ => exact hact1
            | ack resp seq =>
              dsimp only [ackWaitImpl]
              split_ifs with h1 h2
              · have ⟨hrc2, hrs1⟩ := hresp_ne resp seq hmsg
                have := hsub_card_lt resp h1.2.2 hrc2 hrs1; omega
              · rfl
              · exact hact1
        · rw [Function.update_of_ne (Ne.symm hpc1)]; exact hact1
      · rw [hnext, AsyncSystem.applyStep_proc]; dsimp only [stepOnlySys]
        by_cases hpc1 : (xsA n).proc = c₁
        · rw [hpc1, Function.update_self, hpend1]
          cases hmsg : (xsA n).msg with
          | none => exact hacks_sub
          | some b =>
            cases b with
            | req _ _ => exact hacks_sub
            | ack resp seq =>
              dsimp only [ackWaitImpl]
              split_ifs with h1 h2
              · have ⟨hrc2, hrs1⟩ := hresp_ne resp seq hmsg
                have := hsub_card_lt resp h1.2.2 hrc2 hrs1; omega
              · dsimp only
                intro x hx
                rcases Finset.mem_insert.mp hx with rfl | hx'
                · have ⟨hrc2, hrs1⟩ := hresp_ne x seq hmsg
                  exact Finset.mem_erase.mpr ⟨hrs1, Finset.mem_erase.mpr
                    ⟨hrc2, Finset.mem_erase.mpr ⟨h1.2.2, Finset.mem_univ x⟩⟩⟩
                · exact hacks_sub hx'
              · exact hacks_sub
        · rw [Function.update_of_ne (Ne.symm hpc1)]; exact hacks_sub
      · intro q
        rw [hnext, AsyncSystem.applyStep_proc]; dsimp only [stepOnlySys]
        by_cases hqp : q = (xsA n).proc
        · rw [hqp, Function.update_self]
          by_cases hqc1 : (xsA n).proc = c₁
          · rw [hqc1, hpend1]
            cases hmsg : (xsA n).msg with
            | none => exact hcomp0 c₁
            | some b =>
              cases b with
              | req _ _ => exact hcomp0 c₁
              | ack resp seq =>
                dsimp only [ackWaitImpl]
                split_ifs with h1 h2
                · have ⟨hrc2, hrs1⟩ := hresp_ne resp seq hmsg
                  have := hsub_card_lt resp h1.2.2 hrc2 hrs1; omega
                · exact hcomp0 c₁
                · exact hcomp0 c₁
          · have hq_pend : ((ssA n).proc (xsA n).proc).pending = none := by
              have hno_inv : ∀ k ≤ n + 1, ((ss k).proc (xsA n).proc).pending = none := by
                intro k hk
                induction k with
                | zero => rfl
                | succ m ihm =>
                  have hprev := ihm (by omega)
                  have htrm := homega m
                  cases m with
                  | zero =>
                    obtain ⟨_, _, hnx⟩ := htrm
                    rw [hnx, Impl.doInvoke_proc_ne _ hqc1]; rfl
                  | succ m' =>
                    obtain ⟨_, hnx⟩ := htrm
                    rw [hnx]
                    by_cases hqm : (xsA n).proc = (xsA m').proc
                    · rw [hqm, Impl.doStep_proc_self]
                      have hprev' : ((ss (m' + 1)).proc (xsA m').proc).pending = none :=
                        hqm ▸ hprev
                      rw [hprev']
                    · rw [Impl.doStep_proc_ne _ hqm]; exact hprev
              exact hno_inv (n + 1) le_rfl
            rw [hq_pend]; exact hcomp0 (xsA n).proc
        · rw [Function.update_of_ne hqp]; exact hcomp0 q
  intro hnb
  have hact_c1 : Impl.ActiveClient c₁ ss xs := by
    intro k
    obtain ⟨n, hn, hnp⟩ := hcorrA c₁ hc₁_alive k
    refine ⟨n + 1, by omega, hnp, Or.inr ?_⟩
    change ((ssA n).proc c₁).pending.isSome = true
    rw [(hsafe n).2.2.1]
    rfl
  have hserv_card : servers.card - (clients.card - 1) ≤
      {q : P | q ∈ servers ∧ Impl.Correct q xs}.ncard := by
    have hsub : (servers.erase s₁ : Set P) ⊆ {q : P | q ∈ servers ∧ Impl.Correct q xs} := by
      intro q hq
      have hqs1 : q ≠ s₁ := (Finset.mem_erase.mp hq).1
      have hqs : q ∈ servers := (Finset.mem_erase.mp hq).2
      have hqc2 : q ≠ c₂ := fun heq => Finset.disjoint_left.mp hdisj hc₂_mem (heq ▸ hqs)
      have hq_alive : q ∈ alive :=
        Finset.mem_erase.mpr ⟨hqs1, Finset.mem_erase.mpr ⟨hqc2, Finset.mem_univ q⟩⟩
      exact ⟨hqs, (hcorr_iff q).mpr (hcorrA q hq_alive)⟩
    have hle := Set.ncard_le_ncard hsub
    rw [Set.ncard_coe_finset, Finset.card_erase_of_mem hs₁] at hle
    omega
  obtain ⟨m, hm_gt, hlt⟩ := hnb ss xs rfl homega hrel ⟨c₁, hc₁_mem, hact_c1⟩ hserv_card 1
    Nat.one_pos
  cases m with
  | zero => omega
  | succ m' =>
    have htot0 : Impl.totalCompleted (ss (m' + 1)) = 0 := by
      rw [Impl.totalCompleted_eq_sum]
      exact Finset.sum_eq_zero fun q _ => (hsafe m').2.2.2.2.2 q
    omega

end AckWaitProof

/-- **Observation `obs:two`** (`main.tex:1677-1705`):
For every `s ≥ 2`, there exists an implementation `I` of the trivial zero object on `2 + s`
processes (`c = 2` clients and `s` servers) that is strongly linearizable and 1-resilient
lock-free, yet NOT nonblocking. -/
theorem obs_exists_oneResilient_lockFree_not_nonblocking {s : ℕ} (hs : 2 ≤ s) :
    let P := Fin (2 + s)
    let clients : Finset P := {⟨0, by omega⟩, ⟨1, by omega⟩}
    let servers : Finset P := Finset.univ \ clients
    ∃ (M S : Type) (_ : DecidableEq M) (I : Impl P M S Unit ℕ),
      I.IsStronglyLinearizable (csCanInvoke clients) (trivialZeroSpec P) ∧
      I.IsOneResilientLockFree (csCanInvoke clients) ∧
      ¬ I.IsNonblocking clients servers := by
  dsimp only
  let P := Fin (2 + s)
  let clients : Finset P := {⟨0, by omega⟩, ⟨1, by omega⟩}
  let servers : Finset P := Finset.univ \ clients
  have hdisj : Disjoint clients servers := Finset.disjoint_sdiff
  have huniv : clients ∪ servers = Finset.univ :=
    Finset.union_sdiff_of_subset (Finset.subset_univ _)
  have hc : clients.card = 2 := by
    have hne : (⟨0, by omega⟩ : P) ≠ ⟨1, by omega⟩ := by simp
    exact Finset.card_pair hne
  have hs_card : 2 ≤ servers.card := by
    have h := Finset.card_union_of_disjoint hdisj
    rw [huniv, Finset.card_univ, Fintype.card_fin, hc] at h
    omega
  exact ⟨AckMsg P, AckState P, inferInstance, ackWaitImpl P,
    ackWaitImpl_isStronglyLinearizable (csCanInvoke clients),
    ackWaitImpl_isOneResilientLockFree (csCanInvoke clients),
    ackWaitImpl_not_nonblocking hdisj huniv hc hs_card⟩

end Papers.arxiv_2108_01651

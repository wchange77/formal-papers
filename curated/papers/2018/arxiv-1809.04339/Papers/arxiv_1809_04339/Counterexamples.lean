module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Kelly, Barak A. Pearlmutter, Phil
   Maguire, "Concurrent Robin Hood Hashing", arXiv:1809.04339v2,
   https://arxiv.org/abs/1809.04339v2. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1809_04339.Linearizability
import CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.CallIndex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Non-Linearizability Counterexamples: Figure 5 Race and Literal Figure 8 `Add`

This module formalizes two concrete non-linearizability counterexamples for concurrent Robin Hood
hashing:

1. **Section 3.2 / Figure 5 (`fig:RobinHoodProblem`, `main.tex:356-363`)**: without sharded
   timestamp validation, a concurrent `Contains(V)` racing with `Remove(Y)` (which backward-shifts
   `V` and `Z`) can inspect `Z` with `dfb = 0 < dist`, cull early, and falsely return `false`
   while `V` remains present in the table (`naiveRobinHood_not_linearizable`).
2. **Section 3.3 / Figure 8 (`fig:Add`, `main.tex:414-446`)**: in the literal pseudocode of
   Figure 8, non-swapped visited buckets are neither included in the `K-CAS` descriptor nor
   timestamp-validated, and the terminal `Nil → active_key` write does not increment a shard
   timestamp. Even with atomic `K-CAS` and unsharded 1-to-1 timestamps, a concurrent `Remove` of
   an unswapped bucket lets `Add` commit a key past an empty slot, breaking `RHInv`
   (`literalAdd_breaks_rhInv`) and violating linearizability (`literalAdd_not_linearizable`).
   The repaired `robinHoodSystem` in `Defs.lean` / `Linearizability.lean` resolves this by
   validating all visited shards and incrementing all modified shards (`literalAdd_repaired_sound`).

## Main definitions

* `Papers.arxiv_1809_04339.NaivePhase`, `Papers.arxiv_1809_04339.NaiveState`,
  `Papers.arxiv_1809_04339.naiveRobinHoodSystem`: timestamp-free concurrent Robin Hood model
  with atomic `seqAdd`/`seqRemove` and unsynchronized per-bucket `Contains` (`main.tex:356-363`).
* `Papers.arxiv_1809_04339.literalAddStep`,
  `Papers.arxiv_1809_04339.literalAddRobinHoodSystem`: concurrent Robin Hood model following
  the literal Figure 8 `Add` pseudocode (`main.tex:414-446`).

## Main results

* `Papers.arxiv_1809_04339.not_linearizable_of_add_before_contains_false`: general criterion
  ruling out linearizability whenever `Add k` strictly precedes `Contains k → false` with no
  `Remove k` invocation in a complete history.
* `Papers.arxiv_1809_04339.naiveRobinHood_not_linearizable`: formal witness of the Figure 5
  (`fig:RobinHoodProblem`) concurrency race (`main.tex:356-363`).
* `Papers.arxiv_1809_04339.literalAdd_breaks_rhInv`: literal Figure 8 `Add` reaches a table
  violating `RHInv`.
* `Papers.arxiv_1809_04339.literalAdd_not_linearizable`: literal Figure 8 `Add` reaches a
  non-linearizable history.
* `Papers.arxiv_1809_04339.literalAdd_repaired_sound`: on the same parameters and workload,
  the repaired `robinHoodSystem` preserves `RHInv` and `IsLinearizable`.
-/

public section

namespace Papers.arxiv_1809_04339

open Cslib.Distributed.ConcurrentObjects

universe u

/-! ### General Non-Linearizability Criterion -/

private theorem flatMap_toEvents_getElem?_odd {P Obj : Type*} {Op Resp : Obj → Type*} :
    ∀ (cs : List (OpCall P Op Resp)) (k : ℕ) (hk : k < cs.length),
      (cs.flatMap OpCall.toEvents)[2 * k + 1]? = some (.resp cs[k].proc cs[k].obj cs[k].res)
  | [], _, hk => by simp only [List.length_nil] at hk; omega
  | _ :: _, 0, _ => by
    simp only [Nat.mul_zero, Nat.zero_add, List.flatMap_cons, OpCall.toEvents, List.cons_append,
      List.getElem?_cons_succ, List.getElem?_cons_zero, List.getElem_cons_zero]
  | _ :: rest, k + 1, hk => by
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by omega]
    simp only [List.flatMap_cons, OpCall.toEvents, List.cons_append, List.nil_append,
      List.getElem?_cons_succ, List.getElem_cons_succ,
      flatMap_toEvents_getElem?_odd rest k (Nat.lt_of_succ_lt_succ hk)]

private theorem evalMachine_preserves_mem {P K : Type u} [DecidableEq K] (k : K) :
    ∀ (cs : List (OpCall P (fun _ : Unit => SetOp K) (fun _ : Unit => SetResp)))
      (st : Finset K),
      k ∈ st →
      SeqSpec.evalMachine () setStep st (cs.flatMap OpCall.toEvents) →
      (∀ c ∈ cs, c.op ≠ .remove k) →
      ∀ j (hj : j < cs.length), ¬ (cs[j].op = .contains k ∧ cs[j].res = .containsRet false)
  | [], _, _, _, _, _, hj => by simp only [List.length_nil] at hj; omega
  | c :: rest, st, hmem, heval, hnr, j, hj => by
    have hstep : setStep st c.op = ((setStep st c.op).1, c.res) := by
      cases c with
      | mk pr obj op res =>
        cases obj
        simp only [List.flatMap_cons, OpCall.toEvents, List.cons_append, List.nil_append] at heval
        obtain ⟨_, _, _, hres_eq, _⟩ := heval
        exact Prod.ext rfl hres_eq
    have heval_rest :
        SeqSpec.evalMachine () setStep (setStep st c.op).1 (rest.flatMap OpCall.toEvents) := by
      cases c with
      | mk pr obj op res =>
        cases obj
        simp only [List.flatMap_cons, OpCall.toEvents, List.cons_append, List.nil_append] at heval
        obtain ⟨_, _, _, _, hrest⟩ := heval
        exact hrest
    cases j with
    | zero =>
      rintro ⟨hop, hres⟩
      simp only [List.getElem_cons_zero] at hop hres
      rw [hop, hres] at hstep
      simp only [setStep_contains, hmem, decide_true, Prod.mk.injEq, SetResp.containsRet.injEq,
        Bool.true_eq_false, and_false] at hstep
    | succ j' =>
      have hmem' : k ∈ (setStep st c.op).1 := by
        cases hop : c.op with
        | contains _ => simpa only [setStep_contains] using hmem
        | add a =>
          simp only [setStep_add]
          split_ifs
          · exact hmem
          · exact Finset.mem_insert_of_mem hmem
        | remove r =>
          have hne : r ≠ k := fun h => hnr c List.mem_cons_self (h ▸ hop)
          simp only [setStep_remove]
          split_ifs
          · exact Finset.mem_erase.mpr ⟨hne.symm, hmem⟩
          · exact hmem
      exact evalMachine_preserves_mem k rest (setStep st c.op).1 hmem' heval_rest
        (fun x hx => hnr x (List.mem_cons_of_mem _ hx)) j' (Nat.lt_of_succ_lt_succ hj)

private theorem evalMachine_no_add_before_contains_false {P K : Type u} [DecidableEq K] (k : K) :
    ∀ (cs : List (OpCall P (fun _ : Unit => SetOp K) (fun _ : Unit => SetResp)))
      (st : Finset K),
      SeqSpec.evalMachine () setStep st (cs.flatMap OpCall.toEvents) →
      (∀ c ∈ cs, c.op ≠ .remove k) →
      ∀ j₁ j₂ (hj₁ : j₁ < cs.length) (hj₂ : j₂ < cs.length),
        j₁ < j₂ →
        cs[j₁].op = .add k →
        cs[j₂].op = .contains k →
        cs[j₂].res = .containsRet false → False
  | [], _, _, _, _, _, hj₁, _, _, _, _, _ => by simp only [List.length_nil] at hj₁; omega
  | c :: rest, st, heval, hnr, j₁, j₂, hj₁, hj₂, hlt, hop₁, hop₂, hres₂ => by
    have heval_rest :
        SeqSpec.evalMachine () setStep (setStep st c.op).1 (rest.flatMap OpCall.toEvents) := by
      cases c with
      | mk pr obj op res =>
        cases obj
        simp only [List.flatMap_cons, OpCall.toEvents, List.cons_append, List.nil_append] at heval
        obtain ⟨_, _, _, _, hrest⟩ := heval
        exact hrest
    cases j₁ with
    | zero =>
      cases j₂ with
      | zero => omega
      | succ j₂' =>
        simp only [List.getElem_cons_zero] at hop₁
        simp only [List.getElem_cons_succ] at hop₂ hres₂
        have hmem' : k ∈ (setStep st c.op).1 := by
          simp only [hop₁, setStep_add]
          split_ifs with h
          · exact h
          · exact Finset.mem_insert_self k st
        exact evalMachine_preserves_mem k rest (setStep st c.op).1 hmem' heval_rest
          (fun x hx => hnr x (List.mem_cons_of_mem _ hx)) j₂' (Nat.lt_of_succ_lt_succ hj₂)
          ⟨hop₂, hres₂⟩
    | succ j₁' =>
      cases j₂ with
      | zero => omega
      | succ j₂' =>
        exact evalMachine_no_add_before_contains_false k rest (setStep st c.op).1 heval_rest
          (fun x hx => hnr x (List.mem_cons_of_mem _ hx)) j₁' j₂'
          (Nat.lt_of_succ_lt_succ hj₁) (Nat.lt_of_succ_lt_succ hj₂)
          (Nat.lt_of_succ_lt_succ hlt) hop₁ hop₂ hres₂

/-- **General Non-Linearizability Criterion**: if `H` is a complete well-formed set history in
which a completed `Add k` (`e₁`) strictly precedes a completed `Contains k → false` (`e₂`) and
no `Remove k` is ever invoked, then `H` is not linearizable with respect to `setSeqSpec`. -/
theorem not_linearizable_of_add_before_contains_false {P K : Type u} [DecidableEq P] [DecidableEq K]
    {H : History P (fun _ : Unit => SetOp K) (fun _ : Unit => SetResp)}
    (hwfH : History.WellFormed H)
    (heven : ∀ p : P, (History.procSubhistory H p).length % 2 = 0)
    {e₁ e₂ : OpId P} {k : K}
    (hc₁ : History.IsCompletedOp H e₁) (hc₂ : History.IsCompletedOp H e₂)
    (hinv₁ : (History.procSubhistory H e₁.proc)[2 * e₁.idx]? =
      some (.inv e₁.proc () (.add k)))
    (hinv₂ : (History.procSubhistory H e₂.proc)[2 * e₂.idx]? =
      some (.inv e₂.proc () (.contains k)))
    (hresp₂ : (History.procSubhistory H e₂.proc)[2 * e₂.idx + 1]? =
      some (.resp e₂.proc () (.containsRet false)))
    (hprec : History.prec H e₁ e₂)
    (hnorem : ∀ q : P, .inv q () (.remove k) ∉ H) :
    ¬ IsLinearizable (fun _ : Unit => setSeqSpec K) H := by
  rintro ⟨H', ⟨R, hR_resp, rfl, hwf⟩, S, hseq, hlegal, heq, hprec_sub⟩
  have hR_nil : R = [] := by
    cases hR : R with
    | nil => rfl
    | cons ev rest =>
      exfalso
      have hseq_p : History.IsSequential
          (History.procSubhistory H ev.proc ++ History.procSubhistory R ev.proc) := by
        rw [← History.procSubhistory_append]; exact hwf ev.proc
      have hR_p_resp : History.IsRespList (History.procSubhistory R ev.proc) :=
        fun e he => hR_resp e (List.mem_filter.mp he).1
      have hnil_p := History.isRespList_eq_nil_of_isSequential_even (hwfH ev.proc) (heven ev.proc)
        hR_p_resp hseq_p
      have hmem_p : ev ∈ History.procSubhistory R ev.proc :=
        List.mem_filter.mpr ⟨by rw [hR]; exact List.mem_cons_self, decide_eq_true rfl⟩
      rw [hnil_p] at hmem_p
      exact List.not_mem_nil hmem_p
  subst hR_nil
  simp only [List.append_nil] at hwf heq hprec_sub
  have hS_even := History.even_length_of_equivalent_complete hwf hseq heq
  rcases History.isSequential_decomp hseq with ⟨calls, rfl⟩ | ⟨calls, p, x, op, rfl⟩
  · have hH_eq_S : ∀ p : P, History.procSubhistory H p =
        (calls.filter fun c => decide (c.proc = p)).flatMap OpCall.toEvents := by
      intro p
      have hcomp_p := History.complete_eq_self_of_isSequential_even (hwfH p) (heven p)
      have h1 := heq p
      rw [History.procSubhistory_complete, hcomp_p, History.procSubhistory_flatMap_toEvents] at h1
      exact h1
    have hlt₁ : e₁.idx < countProcCalls e₁.proc calls := by
      have h1 := (History.isCompletedOp_iff_lt_length H e₁).mp hc₁
      rw [hH_eq_S e₁.proc, History.length_flatMap_toEvents] at h1
      unfold countProcCalls; omega
    have hlt₂ : e₂.idx < countProcCalls e₂.proc calls := by
      have h2 := (History.isCompletedOp_iff_lt_length H e₂).mp hc₂
      rw [hH_eq_S e₂.proc, History.length_flatMap_toEvents] at h2
      unfold countProcCalls; omega
    obtain ⟨j₁, hj₁, heq₁⟩ := exists_opIdAt_of_lt_countProcCalls calls e₁ hlt₁
    obtain ⟨j₂, hj₂, heq₂⟩ := exists_opIdAt_of_lt_countProcCalls calls e₂ hlt₂
    have hprecS : History.prec (calls.flatMap OpCall.toEvents) e₁ e₂ :=
      hprec_sub e₁ e₂ hc₁ hc₂ hprec
    rw [← heq₁, ← heq₂] at hprecS
    have hj_lt : j₁ < j₂ := (prec_flatMap_toEvents_opIdAt_iff calls hj₁ hj₂).mp hprecS
    have hop₁ : calls[j₁].op = .add k := by
      obtain ⟨hinvS, _⟩ := invPos_respPos_opIdAt calls j₁ hj₁
      rw [heq₁] at hinvS
      have hg := History.nthProcPos_getElem? hinvS
      rw [flatMap_toEvents_getElem?_even calls j₁ hj₁,
        History.procSubhistory_flatMap_toEvents, ← hH_eq_S e₁.proc, hinv₁] at hg
      exact eq_of_heq (Event.inv.inj (Option.some.inj hg)).2.2
    have hop₂ : calls[j₂].op = .contains k := by
      obtain ⟨hinvS, _⟩ := invPos_respPos_opIdAt calls j₂ hj₂
      rw [heq₂] at hinvS
      have hg := History.nthProcPos_getElem? hinvS
      rw [flatMap_toEvents_getElem?_even calls j₂ hj₂,
        History.procSubhistory_flatMap_toEvents, ← hH_eq_S e₂.proc, hinv₂] at hg
      exact eq_of_heq (Event.inv.inj (Option.some.inj hg)).2.2
    have hres₂ : calls[j₂].res = .containsRet false := by
      obtain ⟨_, hrespS⟩ := invPos_respPos_opIdAt calls j₂ hj₂
      rw [heq₂] at hrespS
      have hg := History.nthProcPos_getElem? hrespS
      rw [flatMap_toEvents_getElem?_odd calls j₂ hj₂,
        History.procSubhistory_flatMap_toEvents, ← hH_eq_S e₂.proc, hresp₂] at hg
      exact eq_of_heq (Event.resp.inj (Option.some.inj hg)).2.2
    have hnr : ∀ c ∈ calls, c.op ≠ .remove k := by
      intro c hc hop
      have hmem_S : Event.inv c.proc c.obj c.op ∈
          (calls.filter fun x => decide (x.proc = c.proc)).flatMap OpCall.toEvents :=
        List.mem_flatMap.mpr ⟨c, List.mem_filter.mpr ⟨hc, decide_eq_true rfl⟩,
          by simp [OpCall.toEvents]⟩
      rw [← hH_eq_S c.proc] at hmem_S
      have hmem_H : Event.inv c.proc c.obj c.op ∈ H := (List.mem_filter.mp hmem_S).1
      cases c with
      | mk pr obj op res =>
        cases obj
        dsimp only at hop hmem_H
        rw [hop] at hmem_H
        exact hnorem pr hmem_H
    have hobj_eq : History.objSubhistory (calls.flatMap OpCall.toEvents) () =
        calls.flatMap OpCall.toEvents := by
      unfold History.objSubhistory
      refine List.filter_eq_self.mpr fun e _ => ?_
      cases e with
      | inv _ x _ => cases x; rfl
      | resp _ x _ => cases x; rfl
    have heval : SeqSpec.evalMachine () setStep (∅ : Finset K) (calls.flatMap OpCall.toEvents) := by
      have hl := hlegal ()
      rw [hobj_eq, mem_setSeqSpec_allowed] at hl
      exact hl
    exact evalMachine_no_add_before_contains_false k calls ∅ heval hnr j₁ j₂ hj₁ hj₂ hj_lt
      hop₁ hop₂ hres₂
  · simp only [List.length_append, History.length_flatMap_toEvents, List.length_singleton]
      at hS_even
    omega

/-! ### Counterexample 1: Figure 5 (`fig:RobinHoodProblem`, Section 3.2) -/

/-- Local execution phase for the timestamp-free concurrent Robin Hood model illustrating the
Figure 5 race (`main.tex:356-363`): `Contains` probes buckets one step at a time using Robin Hood
early culling without timestamp validation, while `Add` and `Remove` apply atomic `seqAdd` and
`seqRemove`. -/
inductive NaivePhase (K : Type u) where
  /-- Process has no pending operation. -/
  | idle
  /-- `Contains key` currently inspecting probe offset `dist` without timestamps. -/
  | containsProbe (key : K) (dist : ℕ)
  /-- `Add key` ready to execute atomic sequential Robin Hood insertion. -/
  | addExec (key : K)
  /-- `Remove key` ready to execute atomic sequential Robin Hood backward-shift deletion. -/
  | removeExec (key : K)
  /-- Operation finished locally and ready to emit its response event. -/
  | returning (resp : SetResp)
  deriving DecidableEq

/-- Global state of the timestamp-free concurrent Robin Hood hash table (`main.tex:356-363`). -/
@[ext]
structure NaiveState (P K : Type u) (n : ℕ) where
  /-- Open-addressing bucket array. -/
  table : Fin n → Option K
  /-- Per-process local phase. -/
  threads : P → NaivePhase K
  /-- External concurrent history. -/
  history : History P (fun _ : Unit => SetOp K) (fun _ : Unit => SetResp)

/-- Single implementation step of `naiveRobinHoodSystem` (`main.tex:356-363`). -/
@[expose]
def naiveRobinHoodStep {P K : Type u} [DecidableEq P] [DecidableEq K] {n : ℕ}
    (hash : K → Fin n) (s : NaiveState P K n) (p : P) : NaiveState P K n × Bool :=
  match s.threads p with
  | .idle => (s, false)
  | .containsProbe key dist =>
    let i := advance (hash key) dist
    match s.table i with
    | none =>
      ({ s with threads := Function.update s.threads p (.returning (.containsRet false)) }, false)
    | some k =>
      if k = key then
        ({ s with threads := Function.update s.threads p (.returning (.containsRet true)) }, false)
      else if dfb hash k i < dist then
        ({ s with threads := Function.update s.threads p (.returning (.containsRet false)) }, false)
      else
        ({ s with threads := Function.update s.threads p (.containsProbe key (dist + 1)) }, false)
  | .addExec key =>
    let res := seqAdd hash s.table key
    ({ s with
        table := res.1
        threads := Function.update s.threads p (.returning (.addRet res.2)) }, false)
  | .removeExec key =>
    let res := seqRemove hash s.table key
    ({ s with
        table := res.1
        threads := Function.update s.threads p (.returning (.removeRet res.2)) }, false)
  | .returning resp =>
    ({ s with
        threads := Function.update s.threads p .idle
        history := s.history ++ [.resp p () resp] }, true)

/-- `ProgressSystem` for the naive timestamp-free concurrent Robin Hood hash table
(`main.tex:356-363`, Fig. 5). -/
@[expose]
def naiveRobinHoodSystem (P K : Type u) [DecidableEq P] [DecidableEq K]
    (n : ℕ) (hash : K → Fin n) : ProgressSystem P where
  State := NaiveState P K n
  init := { table := fun _ => none, threads := fun _ => .idle, history := [] }
  Active s p := s.threads p ≠ .idle
  Invoke s p s' :=
    s.threads p = .idle ∧
      ((∃ k, s' = { s with
          threads := Function.update s.threads p (.containsProbe k 0)
          history := s.history ++ [.inv p () (.contains k)] }) ∨
       (∃ k, s' = { s with
          threads := Function.update s.threads p (.addExec k)
          history := s.history ++ [.inv p () (.add k)] }) ∨
       (∃ k, s' = { s with
          threads := Function.update s.threads p (.removeExec k)
          history := s.history ++ [.inv p () (.remove k)] }))
  step := naiveRobinHoodStep hash
  invoke_only_idle := fun ⟨hp, _⟩ hact => hact hp
  active_after_invoke := by
    rintro s p _ ⟨_, ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩⟩ <;>
      simp only [ne_eq, Function.update_self, reduceCtorEq, not_false_eq_true]
  invoke_frame_active := by
    rintro s p q _ ⟨_, ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩⟩ hqp <;>
      simp only [ne_eq, Function.update_of_ne hqp]
  active_after_step_false := by
    intro s p hact hf
    cases htp : s.threads p with
    | idle => exact absurd htp hact
    | returning resp => simp only [naiveRobinHoodStep, htp, Bool.true_eq_false] at hf
    | _ =>
      simp only [naiveRobinHoodStep, htp]
      (try split) <;> (try split_ifs) <;>
        simp only [ne_eq, Function.update_self, reduceCtorEq, not_false_eq_true]
  idle_after_step_true := by
    intro s p _ ht
    cases htp : s.threads p with
    | returning resp =>
      simp only [naiveRobinHoodStep, htp, ne_eq, Function.update_self, not_true_eq_false,
        not_false_eq_true]
    | containsProbe _ _ =>
      simp only [naiveRobinHoodStep, htp] at ht
      split at ht
      · exact Bool.noConfusion ht
      · split_ifs at ht
    | _ =>
      simp only [naiveRobinHoodStep, htp] at ht
      exact Bool.noConfusion ht
  step_frame_active := by
    intro s p q _ hqp
    unfold naiveRobinHoodStep
    cases s.threads p <;> dsimp only <;> (try split) <;> (try split_ifs) <;>
      simp only [ne_eq, Function.update_of_ne hqp]

/-- **Figure 5 Non-Linearizability Witness (`fig:RobinHoodProblem`, `main.tex:356-363`)**:
with keys `0` (`Y`), `1` (`V`), `2` (`Z`), capacity `4`, and `hash 0 = 0, hash 1 = 0, hash 2 = 1`,
inserting `Y, V, Z` yields `[some Y, some V, some Z, none]`. Thread `0` invokes `Contains V` and
reads `Y` at bucket `0`; thread `1` executes `Remove Y`, shifting `V` to bucket `0` and `Z` to
bucket `1` (where `dfb Z 1 = 0`). Thread `0` then reads `Z` at bucket `1` (`dist = 1 > 0 = dfb Z`),
culls early, and returns `false` while `V` is present — producing a non-linearizable history. -/
theorem naiveRobinHood_not_linearizable :
    let hash : Fin 3 → Fin 4 := fun k =>
      if k = 0 then ⟨0, by omega⟩ else if k = 1 then ⟨0, by omega⟩ else ⟨1, by omega⟩
    let sys := naiveRobinHoodSystem (Fin 2) (Fin 3) 4 hash
    ∃ s : NaiveState (Fin 2) (Fin 3) 4,
      sys.Reachable s ∧
      ¬ IsLinearizable (fun _ : Unit => setSeqSpec (Fin 3)) s.history := by
  let hash : Fin 3 → Fin 4 := fun k =>
    if k = 0 then ⟨0, by omega⟩ else if k = 1 then ⟨0, by omega⟩ else ⟨1, by omega⟩
  let sys := naiveRobinHoodSystem (Fin 2) (Fin 3) 4 hash
  have hstep : ∀ {st st' : NaiveState (Fin 2) (Fin 3) 4} (p : Fin 2),
      sys.Reachable st → st.threads p ≠ .idle →
      (naiveRobinHoodStep hash st p).1 = st' → sys.Reachable st' := fun p hr ha he =>
    he ▸ hr.step (lbl := .exec p (naiveRobinHoodStep hash _ p).2) ⟨ha, rfl⟩
  let tab0 : Fin 4 → Option (Fin 3) := fun _ => none
  let tab1 : Fin 4 → Option (Fin 3) := (seqAdd hash tab0 0).1
  let tab2 : Fin 4 → Option (Fin 3) := (seqAdd hash tab1 1).1
  let tab3 : Fin 4 → Option (Fin 3) := (seqAdd hash tab2 2).1
  let tab4 : Fin 4 → Option (Fin 3) := (seqRemove hash tab3 0).1
  have htab1_eq : tab1 = fun i => if i.val = 0 then some 0 else none := by
    have h0 : RHInv hash tab0 := rhInv_empty (by omega) hash
    have hc : seqContains hash tab0 0 = false := by
      cases h : seqContains hash tab0 0
      · rfl
      · exfalso
        have hm := (seqContains_eq_true_iff h0 0).mp h
        simp [tab0] at hm
    change (seqAdd hash tab0 0).1 = _
    rw [seqAdd_fst_of_seqContains_false hash tab0 0 hc]
    rw [seqInsertLoop_succ_none hash (hash 0) 3 0 0 0 tab0 rfl]
    funext i; fin_cases i <;> simp [tab0, advance_eq_add, hash]
  have htab2_eq : tab2 = fun i =>
      if i.val = 0 then some 0 else if i.val = 1 then some 1 else none := by
    have h1 : RHInv hash tab1 := seqAdd_rhInv (rhInv_empty (by omega) hash) 0 (Or.inr ⟨0, rfl⟩)
    have hc : seqContains hash tab1 1 = false := by
      cases h : seqContains hash tab1 1
      · rfl
      · exfalso
        obtain ⟨i, hi⟩ := mem_tableKeys_iff.mp ((seqContains_eq_true_iff h1 1).mp h)
        rw [htab1_eq] at hi; fin_cases i <;> simp at hi
    change (seqAdd hash tab1 1).1 = _
    rw [seqAdd_fst_of_seqContains_false hash tab1 1 hc, htab1_eq]
    rw [seqInsertLoop_succ_some_ge hash (hash 1) 3 0 1 0 0 _ (by simp [advance_eq_add, hash])
      (by simp [advance_eq_add, hash, dfb_eq_sub_val])]
    rw [seqInsertLoop_succ_none hash (hash 1) 2 1 1 1 _
      (by simp [advance_eq_add, Fin.add_def, hash])]
    funext i; fin_cases i <;> simp [advance_eq_add, Fin.add_def, hash]
  have htab3_eq : tab3 = fun i =>
      if i.val = 0 then some 0 else if i.val = 1 then some 1
      else if i.val = 2 then some 2 else none := by
    have h1 : RHInv hash tab1 := seqAdd_rhInv (rhInv_empty (by omega) hash) 0 (Or.inr ⟨0, rfl⟩)
    have h2 : RHInv hash tab2 := seqAdd_rhInv h1 1 (Or.inr ⟨⟨1, by omega⟩, by simp [htab1_eq]⟩)
    have hc : seqContains hash tab2 2 = false := by
      cases h : seqContains hash tab2 2
      · rfl
      · exfalso
        obtain ⟨i, hi⟩ := mem_tableKeys_iff.mp ((seqContains_eq_true_iff h2 2).mp h)
        rw [htab2_eq] at hi; fin_cases i <;> simp at hi
    change (seqAdd hash tab2 2).1 = _
    rw [seqAdd_fst_of_seqContains_false hash tab2 2 hc, htab2_eq]
    rw [seqInsertLoop_succ_some_ge hash (hash 2) 3 0 2 1 0 _ (by simp [advance_eq_add, hash])
      (by simp [advance_eq_add, hash, dfb_eq_sub_val])]
    rw [seqInsertLoop_succ_none hash (hash 2) 2 1 2 1 _
      (by simp [advance_eq_add, Fin.add_def, hash])]
    funext i; fin_cases i <;> simp [advance_eq_add, Fin.add_def, hash]
  have htab4_at1 : tab4 ⟨1, by omega⟩ = some 2 := by
    have h1 : RHInv hash tab1 := seqAdd_rhInv (rhInv_empty (by omega) hash) 0 (Or.inr ⟨0, rfl⟩)
    have h2 : RHInv hash tab2 := seqAdd_rhInv h1 1 (Or.inr ⟨⟨1, by omega⟩, by simp [htab1_eq]⟩)
    have h3 : RHInv hash tab3 := seqAdd_rhInv h2 2 (Or.inr ⟨⟨2, by omega⟩, by simp [htab2_eq]⟩)
    have hspec := seqRemove_spec h3 0
    have hmem2 : (2 : Fin 3) ∈ tableKeys tab4 := by
      rw [hspec.2.1, Finset.mem_erase]
      refine ⟨by decide, mem_tableKeys_iff.mpr ⟨⟨2, by omega⟩, by simp [htab3_eq]⟩⟩
    have hnot0 : (0 : Fin 3) ∉ tableKeys tab4 := by
      rw [hspec.2.1]; exact Finset.notMem_erase 0 _
    have hmem1 : (1 : Fin 3) ∈ tableKeys tab4 := by
      rw [hspec.2.1, Finset.mem_erase]
      refine ⟨by decide, mem_tableKeys_iff.mpr ⟨⟨1, by omega⟩, by simp [htab3_eq]⟩⟩
    -- `seqRemove` executes `backwardShift` at `pos = 0` with `L = 2`:
    have heq4 : tab4 = backwardShift tab3 ⟨0, by omega⟩ 2 := by
      have hpos : tab3 ⟨0, by omega⟩ = some 0 := by simp [htab3_eq]
      have hsh : ∀ t, 1 ≤ t → t ≤ 2 →
          ∃ z, tab3 (advance ⟨0, by omega⟩ t) = some z ∧
            0 < dfb hash z (advance ⟨0, by omega⟩ t) := by
        intro t ht1 ht2
        interval_cases t
        · exact ⟨1, by simp [htab3_eq, advance_eq_add],
            by simp [advance_eq_add, hash, dfb_eq_sub_val, Fin.val_sub]⟩
        · exact ⟨2, by simp [htab3_eq, advance_eq_add],
            by simp [advance_eq_add, hash, dfb_eq_sub_val]⟩
      have hstop : tab3 (advance ⟨0, by omega⟩ 3) = none := by simp [htab3_eq, advance_eq_add]
      exact seqRemove_fst_eq_backwardShift h3 hpos (by omega) hsh (Or.inl hstop)
    rw [heq4, backwardShift_of_lt tab3 ⟨0, by omega⟩ ⟨1, by omega⟩
      (by simp [cyclicDist_eq_sub_val])]
    simp [htab3_eq, stepFwd_eq_add_one]
  have hadd0_ret : (seqAdd hash tab0 0).2 = true := by
    have hs := (seqAdd_spec (rhInv_empty (by omega) hash) 0 (Or.inr ⟨0, rfl⟩)).2.2
    simpa [tab0] using hs
  have hadd1_ret : (seqAdd hash tab1 1).2 = true := by
    have h1 : RHInv hash tab1 := seqAdd_rhInv (rhInv_empty (by omega) hash) 0 (Or.inr ⟨0, rfl⟩)
    have hnm : (1 : Fin 3) ∉ tableKeys tab1 := by
      rw [mem_tableKeys_iff]; rintro ⟨i, hi⟩; rw [htab1_eq] at hi; fin_cases i <;> simp at hi
    have hs := (seqAdd_spec h1 1 (Or.inr ⟨⟨1, by omega⟩, by simp [htab1_eq]⟩)).2.2
    simpa [hnm] using hs
  have hadd2_ret : (seqAdd hash tab2 2).2 = true := by
    have h1 : RHInv hash tab1 := seqAdd_rhInv (rhInv_empty (by omega) hash) 0 (Or.inr ⟨0, rfl⟩)
    have h2 : RHInv hash tab2 := seqAdd_rhInv h1 1 (Or.inr ⟨⟨1, by omega⟩, by simp [htab1_eq]⟩)
    have hnm : (2 : Fin 3) ∉ tableKeys tab2 := by
      rw [mem_tableKeys_iff]; rintro ⟨i, hi⟩; rw [htab2_eq] at hi; fin_cases i <;> simp at hi
    have hs := (seqAdd_spec h2 2 (Or.inr ⟨⟨2, by omega⟩, by simp [htab2_eq]⟩)).2.2
    simpa [hnm] using hs
  have hrem0_ret : (seqRemove hash tab3 0).2 = true := by
    have h1 : RHInv hash tab1 := seqAdd_rhInv (rhInv_empty (by omega) hash) 0 (Or.inr ⟨0, rfl⟩)
    have h2 : RHInv hash tab2 := seqAdd_rhInv h1 1 (Or.inr ⟨⟨1, by omega⟩, by simp [htab1_eq]⟩)
    have h3 : RHInv hash tab3 := seqAdd_rhInv h2 2 (Or.inr ⟨⟨2, by omega⟩, by simp [htab2_eq]⟩)
    have hm : (0 : Fin 3) ∈ tableKeys tab3 := mem_tableKeys_iff.mpr ⟨0, by simp [htab3_eq]⟩
    have hs := (seqRemove_spec h3 0).2.2
    simpa [hm] using hs
  let mk (tab : Fin 4 → Option (Fin 3)) (th0 th1 : NaivePhase (Fin 3))
      (h : History (Fin 2) (fun _ : Unit => SetOp (Fin 3)) (fun _ : Unit => SetResp)) :
      NaiveState (Fin 2) (Fin 3) 4 :=
    { table := tab, threads := fun p => if p = 0 then th0 else th1, history := h }
  let H1 : History (Fin 2) (fun _ : Unit => SetOp (Fin 3)) (fun _ : Unit => SetResp) :=
    [Event.inv 0 () (.add 0), Event.resp 0 () (.addRet true)]
  have hr1 : sys.Reachable (mk tab1 .idle .idle H1) := by
    have hi : sys.Reachable (mk tab0 (.addExec 0) .idle [Event.inv 0 () (.add 0)]) := by
      have h := (ProgressSystem.Reachable.init sys).step (lbl := .invoke 0)
        ⟨rfl, Or.inr (Or.inl ⟨0, rfl⟩)⟩
      have he : { sys.init with
          threads := Function.update sys.init.threads 0 (.addExec 0)
          history := [Event.inv 0 () (.add 0)] } =
          mk tab0 (.addExec 0) .idle [Event.inv 0 () (.add 0)] := by
        apply NaiveState.ext <;> first | rfl | (funext p; fin_cases p <;> rfl)
      exact he ▸ h
    have hex : sys.Reachable (mk tab1 (.returning (.addRet true)) .idle
        [Event.inv 0 () (.add 0)]) :=
      hstep 0 hi (by simp [mk]) (by
        apply NaiveState.ext
        · rfl
        · funext p; fin_cases p <;> simp [mk, naiveRobinHoodStep, hadd0_ret]
        · rfl)
    exact hstep 0 hex (by simp [mk]) (by
      apply NaiveState.ext
      · rfl
      · funext p; fin_cases p <;> simp [mk, naiveRobinHoodStep]
      · simp [mk, naiveRobinHoodStep, H1])
  let H2 := H1 ++ [Event.inv 0 () (.add 1), Event.resp 0 () (.addRet true)]
  have hr2 : sys.Reachable (mk tab2 .idle .idle H2) := by
    let hi_h := H1 ++ [Event.inv 0 () (.add 1)]
    have hi : sys.Reachable (mk tab1 (.addExec 1) .idle hi_h) := by
      have h := hr1.step (lbl := .invoke 0) ⟨rfl, Or.inr (Or.inl ⟨1, rfl⟩)⟩
      have he : { mk tab1 .idle .idle H1 with
          threads := Function.update (mk tab1 .idle .idle H1).threads 0 (.addExec 1)
          history := hi_h } = mk tab1 (.addExec 1) .idle hi_h := by
        apply NaiveState.ext <;> first | rfl | (funext p; fin_cases p <;> rfl)
      exact he ▸ h
    have hex : sys.Reachable (mk tab2 (.returning (.addRet true)) .idle hi_h) :=
      hstep 0 hi (by simp [mk]) (by
        apply NaiveState.ext
        · rfl
        · funext p; fin_cases p <;> simp [mk, naiveRobinHoodStep, hadd1_ret]
        · rfl)
    exact hstep 0 hex (by simp [mk]) (by
      apply NaiveState.ext
      · rfl
      · funext p; fin_cases p <;> simp [mk, naiveRobinHoodStep]
      · simp [mk, naiveRobinHoodStep, H2, hi_h, List.append_assoc])
  let H3 := H2 ++ [Event.inv 0 () (.add 2), Event.resp 0 () (.addRet true)]
  have hr3 : sys.Reachable (mk tab3 .idle .idle H3) := by
    let hi_h := H2 ++ [Event.inv 0 () (.add 2)]
    have hi : sys.Reachable (mk tab2 (.addExec 2) .idle hi_h) := by
      have h := hr2.step (lbl := .invoke 0) ⟨rfl, Or.inr (Or.inl ⟨2, rfl⟩)⟩
      have he : { mk tab2 .idle .idle H2 with
          threads := Function.update (mk tab2 .idle .idle H2).threads 0 (.addExec 2)
          history := hi_h } = mk tab2 (.addExec 2) .idle hi_h := by
        apply NaiveState.ext <;> first | rfl | (funext p; fin_cases p <;> rfl)
      exact he ▸ h
    have hex : sys.Reachable (mk tab3 (.returning (.addRet true)) .idle hi_h) :=
      hstep 0 hi (by simp [mk]) (by
        apply NaiveState.ext
        · rfl
        · funext p; fin_cases p <;> simp [mk, naiveRobinHoodStep, hadd2_ret]
        · rfl)
    exact hstep 0 hex (by simp [mk]) (by
      apply NaiveState.ext
      · rfl
      · funext p; fin_cases p <;> simp [mk, naiveRobinHoodStep]
      · simp [mk, naiveRobinHoodStep, H3, hi_h, List.append_assoc])
  let H4 := H3 ++ [Event.inv 0 () (.contains 1)]
  have hr4 : sys.Reachable (mk tab3 (.containsProbe 1 1) .idle H4) := by
    have hi : sys.Reachable (mk tab3 (.containsProbe 1 0) .idle H4) := by
      have h := hr3.step (lbl := .invoke 0) ⟨rfl, Or.inl ⟨1, rfl⟩⟩
      have he : { mk tab3 .idle .idle H3 with
          threads := Function.update (mk tab3 .idle .idle H3).threads 0 (.containsProbe 1 0)
          history := H4 } = mk tab3 (.containsProbe 1 0) .idle H4 := by
        apply NaiveState.ext <;> first | rfl | (funext p; fin_cases p <;> rfl)
      exact he ▸ h
    exact hstep 0 hi (by simp [mk]) (by
      apply NaiveState.ext
      · simp [mk, naiveRobinHoodStep, htab3_eq, advance_eq_add, hash, dfb_eq_sub_val]
      · funext p; fin_cases p <;>
          simp [mk, naiveRobinHoodStep, htab3_eq, advance_eq_add, hash, dfb_eq_sub_val]
      · simp [mk, naiveRobinHoodStep, htab3_eq, advance_eq_add, hash, dfb_eq_sub_val])
  let H5 := H4 ++ [Event.inv 1 () (.remove 0), Event.resp 1 () (.removeRet true)]
  have hr5 : sys.Reachable (mk tab4 (.containsProbe 1 1) .idle H5) := by
    let hi_h := H4 ++ [Event.inv 1 () (.remove 0)]
    have hi : sys.Reachable (mk tab3 (.containsProbe 1 1) (.removeExec 0) hi_h) := by
      have h := hr4.step (lbl := .invoke 1) ⟨by simp [mk], Or.inr (Or.inr ⟨0, rfl⟩)⟩
      have he : { mk tab3 (.containsProbe 1 1) .idle H4 with
          threads := Function.update (mk tab3 (.containsProbe 1 1) .idle H4).threads 1
            (.removeExec 0)
          history := hi_h } = mk tab3 (.containsProbe 1 1) (.removeExec 0) hi_h := by
        apply NaiveState.ext <;> first | rfl | (funext p; fin_cases p <;> rfl)
      exact he ▸ h
    have hex : sys.Reachable (mk tab4 (.containsProbe 1 1) (.returning (.removeRet true)) hi_h) :=
      hstep 1 hi (by simp [mk]) (by
        apply NaiveState.ext
        · rfl
        · funext p; fin_cases p <;> simp [mk, naiveRobinHoodStep, hrem0_ret]
        · rfl)
    exact hstep 1 hex (by simp [mk]) (by
      apply NaiveState.ext
      · rfl
      · funext p; fin_cases p <;> simp [mk, naiveRobinHoodStep]
      · simp [mk, naiveRobinHoodStep, H5, hi_h, List.append_assoc])
  let H6 := H5 ++ [Event.resp 0 () (.containsRet false)]
  have hr6 : sys.Reachable (mk tab4 .idle .idle H6) := by
    have hret : sys.Reachable (mk tab4 (.returning (.containsRet false)) .idle H5) := by
      have hadv1 : tab4 (advance (hash 1) 1) = some 2 := htab4_at1
      refine hstep 0 hr5 (by simp [mk]) ?_
      apply NaiveState.ext
      · simp only [naiveRobinHoodStep, mk, ↓reduceIte, hadv1]
        simp [advance_eq_add, Fin.add_def, hash, dfb_eq_sub_val]
      · funext p; fin_cases p <;>
          (simp only [naiveRobinHoodStep, mk, ↓reduceIte, hadv1];
            simp [advance_eq_add, Fin.add_def, hash, dfb_eq_sub_val])
      · simp only [naiveRobinHoodStep, mk, ↓reduceIte, hadv1]
        simp [advance_eq_add, Fin.add_def, hash, dfb_eq_sub_val]
    exact hstep 0 hret (by simp [mk]) (by
      apply NaiveState.ext
      · rfl
      · funext p; fin_cases p <;> simp [mk, naiveRobinHoodStep]
      · simp [mk, naiveRobinHoodStep, H6])
  refine ⟨mk tab4 .idle .idle H6, hr6, ?_⟩
  refine not_linearizable_of_add_before_contains_false (e₁ := ⟨0, 1⟩) (e₂ := ⟨0, 3⟩) (k := 1)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro p; fin_cases p <;> simp [mk, H6, H5, H4, H3, H2, H1, History.procSubhistory,
      History.IsSequential]
  · intro p; fin_cases p <;> decide
  · simp [History.isCompletedOp_iff_lt_length, mk, H6, H5, H4, H3, H2, H1, History.procSubhistory]
  · simp [History.isCompletedOp_iff_lt_length, mk, H6, H5, H4, H3, H2, H1, History.procSubhistory]
  · simp [mk, H6, H5, H4, H3, H2, H1, History.procSubhistory]
  · simp [mk, H6, H5, H4, H3, H2, H1, History.procSubhistory]
  · simp [mk, H6, H5, H4, H3, H2, H1, History.procSubhistory]
  · exact ⟨3, 6, by decide, by decide, by omega⟩
  · intro q; fin_cases q <;> decide

/-! ### Counterexample 2: Literal Figure 8 `Add` (`fig:Add`, `main.tex:414-446`) -/

/-- One step of the concurrent Robin Hood hash table following the **literal Figure 8** `Add`
pseudocode (`main.tex:414-446`): non-swapped visited buckets are neither added to the `K-CAS`
descriptor nor timestamp-validated, and the terminal `Nil → active_key` write does not increment
a shard timestamp. All `Contains` and `Remove` transitions are identical to `robinHoodStep`. -/
@[expose]
def literalAddStep {P K S : Type u} [DecidableEq P] [DecidableEq K] [DecidableEq S] {n : ℕ}
    (hash : K → Fin n) (shard : Fin n → S)
    (s : RobinHoodState P K S n) (p : P) : RobinHoodState P K S n × Bool :=
  match s.threads p with
  | .addReadTs key activeKey stepIdx activeDist tsRead modShards writes =>
    if stepIdx ≥ n then
      ({ s with threads := Function.update s.threads p (.addReadTs key key 0 0 [] [] []) }, false)
    else
      ({ s with
          threads := Function.update s.threads p
            (.addLoad key activeKey stepIdx activeDist tsRead modShards writes) }, false)
  | .addLoad key activeKey stepIdx activeDist tsRead modShards writes =>
    let i := advance (hash key) stepIdx
    let sh := shard i
    match s.table i with
    | none =>
      let writes' := writes ++ [(i, none, some activeKey)]
      let desc : KCasDesc K S n := ⟨writes', buildTsOps tsRead modShards⟩
      ({ s with threads := Function.update s.threads p (.addKCas key desc) }, false)
    | some k =>
      if k = key then
        ({ s with threads := Function.update s.threads p (.returning (.addRet false)) }, false)
      else if dfb hash k i < activeDist then
        let writes' := writes ++ [(i, some k, some activeKey)]
        let tsRead' := recordShardTs tsRead sh (s.timestamps sh)
        let modShards' := addModShard modShards sh
        ({ s with
            threads := Function.update s.threads p
              (.addReadTs key k (stepIdx + 1) (dfb hash k i + 1) tsRead' modShards' writes') },
          false)
      else
        ({ s with
            threads := Function.update s.threads p
              (.addReadTs key activeKey (stepIdx + 1) (activeDist + 1) tsRead modShards writes) },
          false)
  | _ => robinHoodStep hash shard s p

private theorem literalAddStep_eq_robinHoodStep {P K S : Type u} [DecidableEq P] [DecidableEq K]
    [DecidableEq S] {n : ℕ} (hash : K → Fin n) (shard : Fin n → S)
    {s : RobinHoodState P K S n} {p : P}
    (h1 : ∀ k ak si ad ts ms ws, s.threads p ≠ .addReadTs k ak si ad ts ms ws)
    (h2 : ∀ k ak si ad ts ms ws, s.threads p ≠ .addLoad k ak si ad ts ms ws) :
    literalAddStep hash shard s p = robinHoodStep hash shard s p := by
  unfold literalAddStep
  cases htp : s.threads p with
  | addReadTs k ak si ad ts ms ws => exact absurd htp (h1 k ak si ad ts ms ws)
  | addLoad k ak si ad ts ms ws => exact absurd htp (h2 k ak si ad ts ms ws)
  | _ => rfl

/-- `ProgressSystem` for the concurrent Robin Hood hash table with literal Figure 8 `Add`
(`main.tex:414-446`). -/
@[expose]
def literalAddRobinHoodSystem (P K S : Type u) [DecidableEq P] [DecidableEq K] [DecidableEq S]
    (n : ℕ) (hash : K → Fin n) (shard : Fin n → S) : ProgressSystem P where
  State := RobinHoodState P K S n
  init := robinHoodInit P K S n
  Active s p := s.threads p ≠ .idle
  Invoke := robinHoodInvoke
  step := literalAddStep hash shard
  invoke_only_idle := (robinHoodSystem P K S n hash shard).invoke_only_idle
  active_after_invoke := (robinHoodSystem P K S n hash shard).active_after_invoke
  invoke_frame_active := (robinHoodSystem P K S n hash shard).invoke_frame_active
  active_after_step_false := by
    intro s p hact hf
    cases htp : s.threads p with
    | addReadTs key ak si ad ts ms ws =>
      simp only [literalAddStep, htp]
      split_ifs <;> simp only [ne_eq, Function.update_self, reduceCtorEq, not_false_eq_true]
    | addLoad key ak si ad ts ms ws =>
      simp only [literalAddStep, htp]
      split <;> (try split_ifs) <;>
        simp only [ne_eq, Function.update_self, reduceCtorEq, not_false_eq_true]
    | _ =>
      have hf' : (robinHoodStep hash shard s p).2 = false := by
        simpa only [literalAddStep, htp] using hf
      have h1 : (literalAddStep hash shard s p).1 = (robinHoodStep hash shard s p).1 := by
        simp only [literalAddStep, htp]
      rw [h1]
      exact (robinHoodSystem P K S n hash shard).active_after_step_false hact hf'
  idle_after_step_true := by
    intro s p hact ht
    cases htp : s.threads p with
    | addReadTs _ _ _ _ _ _ _ =>
      simp only [literalAddStep, htp] at ht; split_ifs at ht
    | addLoad _ _ _ _ _ _ _ =>
      simp only [literalAddStep, htp] at ht
      split at ht
      · exact Bool.noConfusion ht
      · split_ifs at ht
    | _ =>
      have ht' : (robinHoodStep hash shard s p).2 = true := by
        simpa only [literalAddStep, htp] using ht
      have h1 : (literalAddStep hash shard s p).1 = (robinHoodStep hash shard s p).1 := by
        simp only [literalAddStep, htp]
      rw [h1]
      exact (robinHoodSystem P K S n hash shard).idle_after_step_true hact ht'
  step_frame_active := by
    intro s p q hact hqp
    cases htp : s.threads p with
    | addReadTs _ _ _ _ _ _ _ =>
      simp only [literalAddStep, htp]; split_ifs <;> simp only [ne_eq, Function.update_of_ne hqp]
    | addLoad _ _ _ _ _ _ _ =>
      simp only [literalAddStep, htp]
      split <;> (try split_ifs) <;> simp only [ne_eq, Function.update_of_ne hqp]
    | _ =>
      have h1 : (literalAddStep hash shard s p).1 = (robinHoodStep hash shard s p).1 := by
        simp only [literalAddStep, htp]
      rw [h1]
      exact (robinHoodSystem P K S n hash shard).step_frame_active hact hqp

private def litHash : Fin 2 → Fin 2 := fun _ => ⟨0, by omega⟩
private def litShard : Fin 2 → Fin 2 := id

private theorem literalAdd_reach_bad :
    let sys := literalAddRobinHoodSystem (Fin 2) (Fin 2) (Fin 2) 2 litHash litShard
    let tabBad : Fin 2 → Option (Fin 2) := fun i => if i.val = 1 then some 1 else none
    let tsBad : Fin 2 → ℕ := fun i => if i.val = 0 then 1 else 0
    let histBad : History (Fin 2) (fun _ : Unit => SetOp (Fin 2)) (fun _ : Unit => SetResp) :=
      [Event.inv 0 () (.add 0), Event.resp 0 () (.addRet true),
       Event.inv 0 () (.add 1),
       Event.inv 1 () (.remove 0), Event.resp 1 () (.removeRet true),
       Event.resp 0 () (.addRet true)]
    sys.Reachable (RobinHoodState.mk tabBad tsBad (fun _ => .idle) histBad) := by
  let sys := literalAddRobinHoodSystem (Fin 2) (Fin 2) (Fin 2) 2 litHash litShard
  have hstep : ∀ {st st' : RobinHoodState (Fin 2) (Fin 2) (Fin 2) 2} (p : Fin 2),
      sys.Reachable st → st.threads p ≠ .idle →
      (literalAddStep litHash litShard st p).1 = st' → sys.Reachable st' := fun p hr ha he =>
    he ▸ hr.step (lbl := .exec p (literalAddStep litHash litShard _ p).2) ⟨ha, rfl⟩
  let mk (tab : Fin 2 → Option (Fin 2)) (ts : Fin 2 → ℕ)
      (th0 th1 : RobinHoodPhase (Fin 2) (Fin 2) 2)
      (h : History (Fin 2) (fun _ : Unit => SetOp (Fin 2)) (fun _ : Unit => SetResp)) :
      RobinHoodState (Fin 2) (Fin 2) (Fin 2) 2 :=
    { table := tab, timestamps := ts, threads := fun p => if p = 0 then th0 else th1, history := h }
  have hth0 : ∀ tab ts th0 th1 h, (mk tab ts th0 th1 h).threads 0 = th0 := fun _ _ _ _ _ => rfl
  have hth1 : ∀ tab ts th0 th1 h, (mk tab ts th0 th1 h).threads 1 = th1 := fun _ _ _ _ _ => rfl
  let t0 : Fin 2 → Option (Fin 2) := fun _ => none
  let tA : Fin 2 → Option (Fin 2) := fun i => if i.val = 0 then some 0 else none
  let tB : Fin 2 → Option (Fin 2) := fun i => if i.val = 1 then some 1 else none
  let ts0 : Fin 2 → ℕ := fun _ => 0
  let ts1 : Fin 2 → ℕ := fun i => if i.val = 0 then 1 else 0
  -- 1. Thread 0 completes `Add 0` → `table = [some 0, none]`, `ts = [0, 0]`.
  let h0i : History (Fin 2) (fun _ : Unit => SetOp (Fin 2)) (fun _ : Unit => SetResp) :=
    [Event.inv 0 () (.add 0)]
  let h1 := h0i ++ [Event.resp 0 () (.addRet true)]
  have hr1 : sys.Reachable (mk tA ts0 .idle .idle h1) := by
    have ha0 : sys.Reachable (mk t0 ts0 (.addReadTs 0 0 0 0 [] [] []) .idle h0i) := by
      have h := (ProgressSystem.Reachable.init sys).step (lbl := .invoke 0)
        ⟨rfl, Or.inr (Or.inl ⟨0, rfl⟩)⟩
      have he : { sys.init with
          threads := Function.update sys.init.threads 0 (.addReadTs 0 0 0 0 [] [] [])
          history := h0i } = mk t0 ts0 (.addReadTs 0 0 0 0 [] [] []) .idle h0i := by
        apply RobinHoodState.ext <;> first | rfl | (funext p; fin_cases p <;> rfl)
      exact he ▸ h
    have ha1 : sys.Reachable (mk t0 ts0 (.addLoad 0 0 0 0 [] [] []) .idle h0i) :=
      hstep 0 ha0 (by simp [mk]) (by
        apply RobinHoodState.ext <;> first | rfl | (funext p; fin_cases p <;>
          simp [mk, literalAddStep]))
    have ha2 : sys.Reachable (mk t0 ts0
        (.addKCas 0 ⟨[(⟨0, by omega⟩, none, some 0)], []⟩) .idle h0i) :=
      hstep 0 ha1 (by simp [mk]) (by
        apply RobinHoodState.ext <;> first | rfl | (funext p; fin_cases p <;>
          simp [mk, t0, literalAddStep, advance_eq_add, litHash]))
    have ha3 : sys.Reachable (mk tA ts0 (.returning (.addRet true)) .idle h0i) :=
      hstep 0 ha2 (by simp [mk]) (by
        have hst : literalAddStep litHash litShard
            (mk t0 ts0 (.addKCas 0 ⟨[(⟨0, by omega⟩, none, some 0)], []⟩) .idle h0i) 0 =
            robinHoodStep litHash litShard
              (mk t0 ts0 (.addKCas 0 ⟨[(⟨0, by omega⟩, none, some 0)], []⟩) .idle h0i) 0 := by
          simp [literalAddStep, mk]
        rw [hst, robinHoodStep_addKCas litHash litShard (hth0 _ _ _ _ _)]
        apply RobinHoodState.ext
        · funext i; fin_cases i <;> simp [mk, t0, tA]
        · funext i; fin_cases i <;> simp [mk, t0, ts0]
        · funext p; fin_cases p <;> simp [mk, t0]
        · simp [mk, t0])
    exact hstep 0 ha3 (by simp [mk]) (by
      have hst : literalAddStep litHash litShard
          (mk tA ts0 (.returning (.addRet true)) .idle h0i) 0 =
          robinHoodStep litHash litShard (mk tA ts0 (.returning (.addRet true)) .idle h0i) 0 := by
        simp [literalAddStep, mk]
      rw [hst, robinHoodStep_returning litHash litShard (hth0 _ _ _ _ _)]
      apply RobinHoodState.ext
      · rfl
      · rfl
      · funext p; fin_cases p <;> simp [mk]
      · simp [mk, h1])
  -- 2. Thread 0 invokes `Add 1`, reads `table 0 = some 0` (no swap, descriptor stays empty).
  let h2 := h1 ++ [Event.inv 0 () (.add 1)]
  have hr2 : sys.Reachable (mk tA ts0 (.addReadTs 1 1 1 1 [] [] []) .idle h2) := by
    have ha0 : sys.Reachable (mk tA ts0 (.addReadTs 1 1 0 0 [] [] []) .idle h2) := by
      have h := hr1.step (lbl := .invoke 0) ⟨rfl, Or.inr (Or.inl ⟨1, rfl⟩)⟩
      have he : { mk tA ts0 .idle .idle h1 with
          threads := Function.update (mk tA ts0 .idle .idle h1).threads 0
            (.addReadTs 1 1 0 0 [] [] [])
          history := h2 } = mk tA ts0 (.addReadTs 1 1 0 0 [] [] []) .idle h2 := by
        apply RobinHoodState.ext <;> first | rfl | (funext p; fin_cases p <;> rfl)
      exact he ▸ h
    have ha1 : sys.Reachable (mk tA ts0 (.addLoad 1 1 0 0 [] [] []) .idle h2) :=
      hstep 0 ha0 (by simp [mk]) (by
        apply RobinHoodState.ext <;> first | rfl | (funext p; fin_cases p <;>
          simp [mk, literalAddStep]))
    exact hstep 0 ha1 (by simp [mk]) (by
      apply RobinHoodState.ext <;> first | rfl | (funext p; fin_cases p <;>
        simp [mk, tA, literalAddStep, advance_eq_add, litHash, dfb_eq_sub_val]))
  -- 3. Thread 1 concurrently completes `Remove 0` → `table = [none, none]`, `ts = [1, 0]`.
  let h3i := h2 ++ [Event.inv 1 () (.remove 0)]
  let h3 := h3i ++ [Event.resp 1 () (.removeRet true)]
  have hr3 : sys.Reachable (mk t0 ts1 (.addReadTs 1 1 1 1 [] [] []) .idle h3) := by
    have hb0 : sys.Reachable (mk tA ts0 (.addReadTs 1 1 1 1 [] [] [])
        (.removeReadTs 0 0 []) h3i) := by
      have h := hr2.step (lbl := .invoke 1) ⟨by simp [mk], Or.inr (Or.inr ⟨0, rfl⟩)⟩
      have he : { mk tA ts0 (.addReadTs 1 1 1 1 [] [] []) .idle h2 with
          threads := Function.update (mk tA ts0 (.addReadTs 1 1 1 1 [] [] []) .idle h2).threads 1
            (.removeReadTs 0 0 [])
          history := h3i } =
          mk tA ts0 (.addReadTs 1 1 1 1 [] [] []) (.removeReadTs 0 0 []) h3i := by
        apply RobinHoodState.ext <;> first | rfl | (funext p; fin_cases p <;> rfl)
      exact he ▸ h
    have hb1 : sys.Reachable (mk tA ts0 (.addReadTs 1 1 1 1 [] [] [])
        (.removeLoad 0 0 [(⟨0, by omega⟩, 0)]) h3i) :=
      hstep 1 hb0 (by simp [mk]) (by
        rw [literalAddStep_eq_robinHoodStep _ _ (by simp [mk]) (by simp [mk]),
          robinHoodStep_removeReadTs litHash litShard (hth1 _ _ _ _ _)]
        apply RobinHoodState.ext <;> first | rfl | (funext p; fin_cases p <;>
          simp [mk, ts0, advance_eq_add, litHash, litShard]))
    have hb2 : sys.Reachable (mk tA ts0 (.addReadTs 1 1 1 1 [] [] [])
        (.removeShuffleReadTs 0 ⟨0, by omega⟩ 0 0 [(⟨0, by omega⟩, 0)] [⟨0, by omega⟩] []) h3i) :=
      hstep 1 hb1 (by simp [mk]) (by
        rw [literalAddStep_eq_robinHoodStep _ _ (by simp [mk]) (by simp [mk]),
          robinHoodStep_removeLoad litHash litShard (hth1 _ _ _ _ _)]
        apply RobinHoodState.ext <;> first | rfl | (funext p; fin_cases p <;>
          simp [mk, tA, advance_eq_add, litHash, litShard]))
    have hb3 : sys.Reachable (mk tA ts0 (.addReadTs 1 1 1 1 [] [] [])
        (.removeShuffleLoad 0 ⟨0, by omega⟩ 0 0 [(⟨0, by omega⟩, 0), (⟨1, by omega⟩, 0)]
          [⟨0, by omega⟩] []) h3i) :=
      hstep 1 hb2 (by simp [mk]) (by
        rw [literalAddStep_eq_robinHoodStep _ _ (by simp [mk]) (by simp [mk]),
          robinHoodStep_removeShuffleReadTs litHash litShard (hth1 _ _ _ _ _)]
        apply RobinHoodState.ext <;> first | rfl | (funext p; fin_cases p <;>
          simp [mk, ts0, advance_eq_add, Fin.add_def, litShard, recordShardTs_singleton]))
    have hb4 : sys.Reachable (mk tA ts0 (.addReadTs 1 1 1 1 [] [] [])
        (.removeKCas 0 ⟨[(⟨0, by omega⟩, some 0, none)],
          [(⟨0, by omega⟩, 0, 1), (⟨1, by omega⟩, 0, 0)]⟩) h3i) :=
      hstep 1 hb3 (by simp [mk]) (by
        rw [literalAddStep_eq_robinHoodStep _ _ (by simp [mk]) (by simp [mk]),
          robinHoodStep_removeShuffleLoad litHash litShard (hth1 _ _ _ _ _)]
        apply RobinHoodState.ext <;> first | rfl | (funext p; fin_cases p <;>
          simp [mk, tA, advance_eq_add, Fin.add_def]))
    have hb5 : sys.Reachable (mk t0 ts1 (.addReadTs 1 1 1 1 [] [] [])
        (.returning (.removeRet true)) h3i) :=
      hstep 1 hb4 (by simp [mk]) (by
        rw [literalAddStep_eq_robinHoodStep _ _ (by simp [mk]) (by simp [mk]),
          robinHoodStep_removeKCas litHash litShard (hth1 _ _ _ _ _)]
        apply RobinHoodState.ext
        · funext i; fin_cases i <;> simp [mk, t0, tA, ts0]
        · funext i; fin_cases i <;> simp [mk, tA, ts0, ts1]
        · funext p; fin_cases p <;> simp [mk, tA, ts0]
        · simp [mk, tA, ts0])
    exact hstep 1 hb5 (by simp [mk]) (by
      rw [literalAddStep_eq_robinHoodStep _ _ (by simp [mk]) (by simp [mk]),
        robinHoodStep_returning litHash litShard (hth1 _ _ _ _ _)]
      apply RobinHoodState.ext
      · rfl
      · rfl
      · funext p; fin_cases p <;> simp [mk]
      · simp [mk, h3])
  -- 4. Thread 0 resumes `Add 1` at bucket `1`, sees `none`, and commits `K-CAS`
  --    (leaving `table = [none, some 1]`).
  let h4 := h3 ++ [Event.resp 0 () (.addRet true)]
  have hc1 : sys.Reachable (mk t0 ts1 (.addLoad 1 1 1 1 [] [] []) .idle h3) :=
    hstep 0 hr3 (by simp [mk]) (by
      apply RobinHoodState.ext <;> first | rfl | (funext p; fin_cases p <;>
        simp [mk, literalAddStep]))
  have hc2 : sys.Reachable (mk t0 ts1
      (.addKCas 1 ⟨[(⟨1, by omega⟩, none, some 1)], []⟩) .idle h3) :=
    hstep 0 hc1 (by simp [mk]) (by
      apply RobinHoodState.ext <;> first | rfl | (funext p; fin_cases p <;>
        simp [mk, t0, literalAddStep, advance_eq_add, Fin.add_def, litHash]))
  have hc3 : sys.Reachable (mk tB ts1 (.returning (.addRet true)) .idle h3) :=
    hstep 0 hc2 (by simp [mk]) (by
      rw [literalAddStep_eq_robinHoodStep _ _ (by simp [mk]) (by simp [mk]),
        robinHoodStep_addKCas litHash litShard (hth0 _ _ _ _ _)]
      apply RobinHoodState.ext
      · funext i; fin_cases i <;> simp [mk, t0, tB]
      · funext i; fin_cases i <;> simp [mk, t0, ts1]
      · funext p; fin_cases p <;> simp [mk, t0]
      · simp [mk, t0])
  have hc4 : sys.Reachable (mk tB ts1 .idle .idle h4) :=
    hstep 0 hc3 (by simp [mk]) (by
      rw [literalAddStep_eq_robinHoodStep _ _ (by simp [mk]) (by simp [mk]),
        robinHoodStep_returning litHash litShard (hth0 _ _ _ _ _)]
      apply RobinHoodState.ext
      · rfl
      · rfl
      · funext p; fin_cases p <;> simp [mk]
      · simp [mk, h4])
  have heq_final : mk tB ts1 .idle .idle h4 =
      RobinHoodState.mk tB ts1 (fun _ => .idle)
        [Event.inv 0 () (.add 0), Event.resp 0 () (.addRet true),
          Event.inv 0 () (.add 1), Event.inv 1 () (.remove 0),
          Event.resp 1 () (.removeRet true), Event.resp 0 () (.addRet true)] := by
    apply RobinHoodState.ext
    · rfl
    · rfl
    · funext p; fin_cases p <;> rfl
    · rfl
  change sys.Reachable (RobinHoodState.mk tB ts1 (fun _ => .idle)
    [Event.inv 0 () (.add 0), Event.resp 0 () (.addRet true),
      Event.inv 0 () (.add 1), Event.inv 1 () (.remove 0),
      Event.resp 1 () (.removeRet true), Event.resp 0 () (.addRet true)])
  exact heq_final ▸ hc4

/-- **Literal Figure 8 `Add` breaks the Robin Hood invariant** (`main.tex:414-446`): even with
atomic `K-CAS` and unsharded 1-to-1 timestamps (`S = Fin 2, shard = id`),
`literalAddRobinHoodSystem` reaches `table = [none, some 1]` with `hash 1 = 0`, violating
`RHInv.step`. -/
theorem literalAdd_breaks_rhInv :
    let hash : Fin 2 → Fin 2 := fun _ => ⟨0, by omega⟩
    let shard : Fin 2 → Fin 2 := id
    let sys := literalAddRobinHoodSystem (Fin 2) (Fin 2) (Fin 2) 2 hash shard
    ∃ s : RobinHoodState (Fin 2) (Fin 2) (Fin 2) 2,
      sys.Reachable s ∧ ¬ RHInv hash s.table := by
  refine ⟨_, literalAdd_reach_bad, fun hrh => ?_⟩
  have h1 : (fun i : Fin 2 => if i.val = 1 then some (1 : Fin 2) else none)
      (stepFwd ⟨0, by omega⟩) = some 1 := rfl
  have hpos : 0 < dfb litHash 1 (stepFwd ⟨0, by omega⟩) := by decide
  obtain ⟨x, hx, _⟩ := hrh.step ⟨0, by omega⟩ 1 h1 hpos
  exact Option.some_ne_none x hx.symm

/-- **Literal Figure 8 `Add` violates linearizability** (`main.tex:414-446`): continuing from the
corrupted table `[none, some 1]` of `literalAdd_breaks_rhInv`, a subsequent `Contains 1` reads
`table 0 = none`, verifies the unchanged timestamp `ts 0 = 1`, and returns `false` despite
`Add 1 → true` having already completed with no `Remove 1` ever invoked. -/
theorem literalAdd_not_linearizable :
    let hash : Fin 2 → Fin 2 := fun _ => ⟨0, by omega⟩
    let shard : Fin 2 → Fin 2 := id
    let sys := literalAddRobinHoodSystem (Fin 2) (Fin 2) (Fin 2) 2 hash shard
    ∃ s : RobinHoodState (Fin 2) (Fin 2) (Fin 2) 2,
      sys.Reachable s ∧
      ¬ IsLinearizable (fun _ : Unit => setSeqSpec (Fin 2)) s.history := by
  let sys := literalAddRobinHoodSystem (Fin 2) (Fin 2) (Fin 2) 2 litHash litShard
  have hstep : ∀ {st st' : RobinHoodState (Fin 2) (Fin 2) (Fin 2) 2} (p : Fin 2),
      sys.Reachable st → st.threads p ≠ .idle →
      (literalAddStep litHash litShard st p).1 = st' → sys.Reachable st' := fun p hr ha he =>
    he ▸ hr.step (lbl := .exec p (literalAddStep litHash litShard _ p).2) ⟨ha, rfl⟩
  let tB : Fin 2 → Option (Fin 2) := fun i => if i.val = 1 then some 1 else none
  let ts1 : Fin 2 → ℕ := fun i => if i.val = 0 then 1 else 0
  let hBad : History (Fin 2) (fun _ : Unit => SetOp (Fin 2)) (fun _ : Unit => SetResp) :=
    [Event.inv 0 () (.add 0), Event.resp 0 () (.addRet true),
     Event.inv 0 () (.add 1),
     Event.inv 1 () (.remove 0), Event.resp 1 () (.removeRet true),
     Event.resp 0 () (.addRet true)]
  let mk (th1 : RobinHoodPhase (Fin 2) (Fin 2) 2)
      (h : History (Fin 2) (fun _ : Unit => SetOp (Fin 2)) (fun _ : Unit => SetResp)) :
      RobinHoodState (Fin 2) (Fin 2) (Fin 2) 2 :=
    { table := tB, timestamps := ts1,
      threads := fun p => if p = 1 then th1 else .idle, history := h }
  have hth1 : ∀ th1 h, (mk th1 h).threads 1 = th1 := fun _ _ => rfl
  have hr0 : sys.Reachable (mk .idle hBad) := by
    have he : RobinHoodState.mk tB ts1 (fun _ => RobinHoodPhase.idle) hBad = mk .idle hBad := by
      apply RobinHoodState.ext <;> first | rfl | (funext p; fin_cases p <;> rfl)
    exact he ▸ literalAdd_reach_bad
  let hCi := hBad ++ [Event.inv 1 () (.contains 1)]
  let hFinal := hCi ++ [Event.resp 1 () (.containsRet false)]
  have hc0 : sys.Reachable (mk (.containsReadTs 1 0 []) hCi) := by
    have h := hr0.step (lbl := .invoke 1) ⟨rfl, Or.inl ⟨1, rfl⟩⟩
    have he : { mk .idle hBad with
        threads := Function.update (mk .idle hBad).threads 1 (.containsReadTs 1 0 [])
        history := hCi } = mk (.containsReadTs 1 0 []) hCi := by
      apply RobinHoodState.ext <;> first | rfl | (funext p; fin_cases p <;> rfl)
    exact he ▸ h
  have hc1 : sys.Reachable (mk (.containsLoad 1 0 [(⟨0, by omega⟩, 1)]) hCi) :=
    hstep 1 hc0 (by simp [mk]) (by
      rw [literalAddStep_eq_robinHoodStep _ _ (by simp [mk]) (by simp [mk]),
        robinHoodStep_containsReadTs litHash litShard (hth1 _ _)]
      apply RobinHoodState.ext <;> first | rfl | (funext p; fin_cases p <;>
        simp [mk, ts1, advance_eq_add, litHash, litShard]))
  have hc2 : sys.Reachable (mk (.containsCheck 1 [(⟨0, by omega⟩, 1)] 0) hCi) :=
    hstep 1 hc1 (by simp [mk]) (by
      rw [literalAddStep_eq_robinHoodStep _ _ (by simp [mk]) (by simp [mk]),
        robinHoodStep_containsLoad litHash litShard (hth1 _ _)]
      apply RobinHoodState.ext <;> first | rfl | (funext p; fin_cases p <;>
        simp [mk, tB, advance_eq_add, litHash]))
  have hc3 : sys.Reachable (mk (.containsCheck 1 [(⟨0, by omega⟩, 1)] 1) hCi) :=
    hstep 1 hc2 (by simp [mk]) (by
      rw [literalAddStep_eq_robinHoodStep _ _ (by simp [mk]) (by simp [mk]),
        robinHoodStep_containsCheck litHash litShard (hth1 _ _)]
      apply RobinHoodState.ext <;> first | rfl | (funext p; fin_cases p <;>
        simp [mk, ts1, litShard]))
  have hc4 : sys.Reachable (mk (.returning (.containsRet false)) hCi) :=
    hstep 1 hc3 (by simp [mk]) (by
      rw [literalAddStep_eq_robinHoodStep _ _ (by simp [mk]) (by simp [mk]),
        robinHoodStep_containsCheck litHash litShard (hth1 _ _)]
      apply RobinHoodState.ext <;> first | rfl | (funext p; fin_cases p <;> simp [mk]))
  have hc5 : sys.Reachable (mk .idle hFinal) :=
    hstep 1 hc4 (by simp [mk]) (by
      rw [literalAddStep_eq_robinHoodStep _ _ (by simp [mk]) (by simp [mk]),
        robinHoodStep_returning litHash litShard (hth1 _ _)]
      apply RobinHoodState.ext
      · rfl
      · rfl
      · funext p; fin_cases p <;> simp [mk]
      · simp [mk, hFinal])
  refine ⟨mk .idle hFinal, hc5, ?_⟩
  refine not_linearizable_of_add_before_contains_false (e₁ := ⟨0, 1⟩) (e₂ := ⟨1, 1⟩) (k := 1)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro p; fin_cases p <;> simp [mk, hFinal, hCi, hBad, History.procSubhistory,
      History.IsSequential]
  · intro p; fin_cases p <;> decide
  · simp [History.isCompletedOp_iff_lt_length, mk, hFinal, hCi, hBad, History.procSubhistory]
  · simp [History.isCompletedOp_iff_lt_length, mk, hFinal, hCi, hBad, History.procSubhistory]
  · simp [mk, hFinal, hCi, hBad, History.procSubhistory]
  · simp [mk, hFinal, hCi, hBad, History.procSubhistory]
  · simp [mk, hFinal, hCi, hBad, History.procSubhistory]
  · exact ⟨5, 6, by decide, by decide, by omega⟩
  · intro q; fin_cases q <;> decide

/-- **Soundness of Repaired `Add` on the Counterexample Parameters**: on the exact same
parameters as
`literalAdd_breaks_rhInv` and `literalAdd_not_linearizable` (`P = Fin 2`, `K = Fin 2`, `S = Fin 2`,
`n = 2`, colliding `litHash`, unsharded `litShard`), every reachable configuration of the repaired
`robinHoodSystem` preserves `RHInv` and `IsLinearizable`. -/
theorem literalAdd_repaired_sound :
    let hash : Fin 2 → Fin 2 := fun _ => ⟨0, by omega⟩
    let shard : Fin 2 → Fin 2 := id
    let sys := robinHoodSystem (Fin 2) (Fin 2) (Fin 2) 2 hash shard
    ∀ s : RobinHoodState (Fin 2) (Fin 2) (Fin 2) 2,
      sys.Reachable s →
      RHInv hash s.table ∧
        IsLinearizable (fun _ : Unit => setSeqSpec (Fin 2)) s.history :=
  fun _ hs => ⟨robinHood_rhInv_of_reachable (by omega) hs,
    robinHood_isLinearizable (by omega) hs⟩

end Papers.arxiv_1809_04339

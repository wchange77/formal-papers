module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Panagiota Fatourou, Eric Ruppert, Ioannis
   Xiradakis, "Concurrent Double-Ended Priority Queues", arXiv:2508.13399,
   https://arxiv.org/abs/2508.13399. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13399.GenericLinearizabilityProof
public import CslibFrontier.Computability.Distributed.ConcurrentObjects.Progress
public import CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.Locality
import CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.CallIndex
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Composability, Multi-Consumer Counterexample & Progress (§3.1–3.2 of `arXiv:2508.13399`)

This module formalizes the composability, counterexample, and progress results of Section 3 of
`arXiv:2508.13399`:

1. **Herlihy–Wing Composability (`main.tex:450–452, 599–603`)**: composing linearizable `MinPQ`,
   `MaxPQ`, and `TestAndSet` objects via
   `Cslib.Distributed.ConcurrentObjects.isLinearizable_iff_forall_obj`.
2. **Multi-Consumer Counterexample (`main.tex:605–616`)**: concrete 3-process execution showing
   Algorithm 1 is not linearizable when multiple `ExtractMin` operations run concurrently.
3. **Progress (`main.tex:617–638`)**: deterministic `ProgressSystem` instantiation of Algorithm 1,
   proving `Insert` is wait-free (≤ 4 steps), Algorithm 1 is lock-free (`ProgressSystem.IsLockFree`)
   over `[Finite P]`, and Algorithm 1 is not wait-free (`¬ ProgressSystem.IsWaitFree`).

Space and amortized step complexity bounds (§3.2, `main.tex:643–666`) are formalized in
`Papers.arxiv_2508_13399.ComplexityBounds`.

## Main definitions

* `Papers.arxiv_2508_13399.GenericObj`, `Papers.arxiv_2508_13399.genericObjSpec`: typed object
  family (`MinPQ`, `MaxPQ`, and per-item `TestAndSet` bits) used by Algorithm 1.
* `Papers.arxiv_2508_13399.multiConsumerCounterexample`: 3-process multi-consumer execution
  from §3.1 (`main.tex:605–616`).
* `Papers.arxiv_2508_13399.genericProgressSystem`: deterministic `ProgressSystem P` for
  Algorithm 1.

## Main results

* `Papers.arxiv_2508_13399.genericObj_isLinearizable_iff`: Herlihy–Wing composability for
  Algorithm 1's underlying objects (`MinPQ`, `MaxPQ`, `TestAndSet`).
* `Papers.arxiv_2508_13399.genericDEPQ_multiConsumer_not_linearizable`: Algorithm 1 fails
  linearizability without the dual-consumer restriction (`main.tex:605–616`).
* `Papers.arxiv_2508_13399.genericDEPQ_insert_waitFree`,
  `Papers.arxiv_2508_13399.genericDEPQ_isLockFree`,
  `Papers.arxiv_2508_13399.genericDEPQ_not_isWaitFree`: §3.2 progress classification.
-/

public section

namespace Papers.arxiv_2508_13399

open Cslib.Distributed.ConcurrentObjects

universe u

/-! ### 1. Herlihy–Wing Composability of Underlying Shared Objects (`main.tex:450–452`) -/

/-- Shared objects used by Algorithm 1: `MinPQ` and `MaxPQ` (`.inl e`) together with one
`TestAndSet` bit per allocated item identifier (`.inr id`). -/
abbrev GenericObj : Type := Sum End ℕ

/-- Operation type of each shared object in Algorithm 1. -/
@[expose]
def GenericObjOp (Key : Type u) : GenericObj → Type u
  | .inl _ => PQOp Key
  | .inr _ => PUnit

/-- Response type of each shared object in Algorithm 1. -/
@[expose]
def GenericObjResp (Key : Type u) : GenericObj → Type u
  | .inl _ => PQResp Key
  | .inr _ => ULift Bool

/-- Sequential state machine for a single one-shot `TestAndSet` bit (`false → (true, false)`,
`true → (true, true)`). -/
@[expose]
def tasStep : Bool → PUnit.{u + 1} → Bool × ULift.{u} Bool
  | false, _ => (true, ULift.up false)
  | true, _ => (true, ULift.up true)

/-- Sequential specification of each shared object used by Algorithm 1. -/
@[expose]
def genericObjSpec {P : Type*} (Key : Type u) [LinearOrder Key] :
    ∀ x : GenericObj, SeqSpec P (GenericObjOp Key) (GenericObjResp Key) x
  | .inl e => seqSpecOfRel (Sum.inl e) ∅ (PQStepRel e)
  | .inr id => SeqSpec.ofMachine (Sum.inr id) false tasStep

/-- **Herlihy–Wing Composability for Algorithm 1 (`main.tex:450–452, 599–603`)**: a well-formed
concurrent history over Algorithm 1's shared objects (`MinPQ`, `MaxPQ`, and per-item `TestAndSet`
bits) is jointly linearizable iff each individual object subhistory is linearizable. -/
theorem genericObj_isLinearizable_iff {P Key : Type u} [DecidableEq P] [LinearOrder Key]
    {H : History P (GenericObjOp Key) (GenericObjResp Key)} (hwf : History.WellFormed H) :
    IsLinearizable (genericObjSpec Key) H ↔
      ∀ x : GenericObj, IsLinearizable (genericObjSpec Key) (History.objSubhistory H x) :=
  isLinearizable_iff_forall_obj (genericObjSpec Key) hwf

/-! ### 2. Multi-Consumer Counterexample (`main.tex:605–616`) -/

/-- Explicit 25-step action sequence of the 3-process multi-consumer counterexample
(`main.tex:605–616`). -/
private def mcActions25 (t : Fin 25) : GenericAction (Fin 3) ℕ :=
  match t.1 with
  | 0  => .invoke 0 (.insert 1)
  | 1  => .insAlloc 0 1 0
  | 2  => .insPQ 0 .min ⟨0, 1⟩
  | 3  => .insPQ 0 .max ⟨0, 1⟩
  | 4  => .ret 0 .insertAck
  | 5  => .invoke 0 (.insert 2)
  | 6  => .insAlloc 0 2 1
  | 7  => .insPQ 0 .min ⟨1, 2⟩
  | 8  => .insPQ 0 .max ⟨1, 2⟩
  | 9  => .ret 0 .insertAck
  | 10 => .invoke 0 (.extract .min)
  | 11 => .exPQSome 0 .min ⟨0, 1⟩
  | 12 => .invoke 1 (.extract .min)
  | 13 => .exPQSome 1 .min ⟨1, 2⟩
  | 14 => .exTASSucc 1 .min ⟨1, 2⟩
  | 15 => .ret 1 (.extractRet (some 2))
  | 16 => .invoke 2 (.extract .max)
  | 17 => .exPQSome 2 .max ⟨1, 2⟩
  | 18 => .exTASFail 2 .max ⟨1, 2⟩
  | 19 => .exPQSome 2 .max ⟨0, 1⟩
  | 20 => .exTASSucc 2 .max ⟨0, 1⟩
  | 21 => .ret 2 (.extractRet (some 1))
  | 22 => .exTASFail 0 .min ⟨0, 1⟩
  | 23 => .exPQEmpty 0 .min
  | _  => .ret 0 (.extractRet none)

private def mcStepFn (s : GenericState (Fin 3) ℕ) : GenericAction (Fin 3) ℕ → GenericState (Fin 3) ℕ
  | .invoke p (.insert k) =>
    { s with threads := Function.update s.threads p (.insAlloc k)
             history := s.history ++ [.inv p () (.insert k)] }
  | .invoke p (.extract e) =>
    { s with threads := Function.update s.threads p (.exLoop e)
             history := s.history ++ [.inv p () (.extract e)] }
  | .insAlloc p k id =>
    { s with nextId := id + 1
             threads := Function.update s.threads p (.insMin ⟨id, k⟩) }
  | .insPQ p .min it =>
    { s with pq := Function.update s.pq .min (insert it (s.pq .min))
             threads := Function.update s.threads p (.insMax it) }
  | .insPQ p .max it =>
    { s with pq := Function.update s.pq .max (insert it (s.pq .max))
             threads := Function.update s.threads p (.returning (.insert it.key) .insertAck) }
  | .exPQEmpty p e =>
    { s with threads := Function.update s.threads p (.returning (.extract e) (.extractRet none)) }
  | .exPQSome p e it =>
    { s with pq := Function.update s.pq e ((s.pq e).erase it)
             threads := Function.update s.threads p (.exTAS e it) }
  | .exTASSucc p e it =>
    { s with reserved := Function.update s.reserved it.id true
             threads := Function.update s.threads p
               (.returning (.extract e) (.extractRet (some it.key))) }
  | .exTASFail p e _ =>
    { s with threads := Function.update s.threads p (.exLoop e) }
  | .exDelete p e it =>
    { s with pq := Function.update s.pq e.other ((s.pq e.other).filter fun y => y.id ≠ it.id)
             threads := Function.update s.threads p
               (.returning (.extract e) (.extractRet (some it.key))) }
  | .ret p resp =>
    { s with threads := Function.update s.threads p .idle
             completed := Function.update s.completed p (s.completed p + 1)
             history := s.history ++ [.resp p () resp] }

private def mcStates : ∀ n : ℕ, n ≤ 25 → GenericState (Fin 3) ℕ
  | 0, _ => genericInit (Fin 3) ℕ
  | n + 1, hn => mcStepFn (mcStates n (Nat.le_of_succ_le hn)) (mcActions25 ⟨n, hn⟩)

/-- Concrete 3-process execution of Algorithm 1 without the dual-consumer restriction
(`dualConsumer = false`) reproducing the counterexample of `main.tex:605–616`: `Insert(1)`,
`Insert(2)`, concurrent `ExtractMin` (pausing after removing `1`) and `ExtractMin → 2`, followed
by `ExtractMax → 1`, then the first `ExtractMin` returning `none`. -/
def multiConsumerCounterexample : GenericExec (Fin 3) ℕ false false where
  len := 25
  states t := mcStates t.1 (Nat.le_of_lt_succ t.2)
  actions := mcActions25
  init_eq := rfl
  valid t := by
    fin_cases t
    · exact GenericStep.invokeInsert _ 0 1 rfl
    · exact GenericStep.insAlloc _ 0 1 rfl
    · exact GenericStep.insMin _ 0 ⟨0, 1⟩ rfl
    · exact GenericStep.insMax _ 0 ⟨0, 1⟩ rfl
    · exact GenericStep.ret _ 0 (.insert 1) .insertAck rfl
    · exact GenericStep.invokeInsert _ 0 2 rfl
    · exact GenericStep.insAlloc _ 0 2 rfl
    · exact GenericStep.insMin _ 0 ⟨1, 2⟩ rfl
    · exact GenericStep.insMax _ 0 ⟨1, 2⟩ rfl
    · exact GenericStep.ret _ 0 (.insert 2) .insertAck rfl
    · exact GenericStep.invokeExtract _ 0 .min rfl (by simp)
    · exact GenericStep.exPQSome _ 0 .min ⟨0, 1⟩ rfl (by decide)
        (by intro y hy; simp only [mcStates, mcStepFn, mcActions25, genericInit_pq,
              Function.update_self, Function.update_of_ne (by decide : End.min ≠ End.max),
              Function.update_of_ne (by decide : End.max ≠ End.min), Finset.mem_insert,
              Finset.notMem_empty, or_false] at hy
            rcases hy with rfl | rfl <;> simp)
    · exact GenericStep.invokeExtract _ 1 .min rfl (by simp)
    · exact GenericStep.exPQSome _ 1 .min ⟨1, 2⟩ rfl (by decide)
        (by intro y hy; simp only [mcStates, mcStepFn, mcActions25, genericInit_pq,
              Function.update_self, Function.update_of_ne (by decide : End.min ≠ End.max),
              Function.update_of_ne (by decide : End.max ≠ End.min), Finset.mem_erase,
              Finset.mem_insert, Finset.notMem_empty, or_false] at hy
            rcases hy with ⟨hne, rfl | rfl⟩
            · simp
            · exact absurd rfl hne)
    · exact GenericStep.exTASSucc _ 1 .min ⟨1, 2⟩ rfl rfl
    · exact GenericStep.ret _ 1 (.extract .min) (.extractRet (some 2)) rfl
    · exact GenericStep.invokeExtract _ 2 .max rfl (by simp)
    · exact GenericStep.exPQSome _ 2 .max ⟨1, 2⟩ rfl (by decide)
        (by intro y hy; simp only [mcStates, mcStepFn, mcActions25, genericInit_pq,
              Function.update_self, Function.update_of_ne (by decide : End.min ≠ End.max),
              Function.update_of_ne (by decide : End.max ≠ End.min), Finset.mem_insert,
              Finset.notMem_empty, or_false] at hy
            rcases hy with rfl | rfl <;> simp)
    · exact GenericStep.exTASFail _ 2 .max ⟨1, 2⟩ rfl rfl
    · exact GenericStep.exPQSome _ 2 .max ⟨0, 1⟩ rfl (by decide)
        (by intro y hy; simp only [mcStates, mcStepFn, mcActions25, genericInit_pq,
              Function.update_self, Function.update_of_ne (by decide : End.min ≠ End.max),
              Function.update_of_ne (by decide : End.max ≠ End.min), Finset.mem_erase,
              Finset.mem_insert, Finset.notMem_empty, or_false] at hy
            rcases hy with ⟨hne, rfl | rfl⟩
            · exact absurd rfl hne
            · simp)
    · exact GenericStep.exTASSucc _ 2 .max ⟨0, 1⟩ rfl rfl
    · exact GenericStep.ret _ 2 (.extract .max) (.extractRet (some 1)) rfl
    · exact GenericStep.exTASFail _ 0 .min ⟨0, 1⟩ rfl rfl
    · exact GenericStep.exPQEmpty _ 0 .min rfl (by decide)
    · exact GenericStep.ret _ 0 (.extract .min) (.extractRet none) rfl

private theorem mcHistory_eq :
    multiConsumerCounterexample.history =
      [ .inv 0 () (.insert 1), .resp 0 () .insertAck,
        .inv 0 () (.insert 2), .resp 0 () .insertAck,
        .inv 0 () (.extract .min),
        .inv 1 () (.extract .min), .resp 1 () (.extractRet (some 2)),
        .inv 2 () (.extract .max), .resp 2 () (.extractRet (some 1)),
        .resp 0 () (.extractRet none) ] := by
  decide

private theorem evalMachine_step_cons {P : Type*}
    {s : Multiset ℕ} {c : OpCall P (fun _ : Unit => DEPQOp ℕ) (fun _ : Unit => DEPQResp ℕ)}
    {rest : List (OpCall P (fun _ : Unit => DEPQOp ℕ) (fun _ : Unit => DEPQResp ℕ))}
    (h : SeqSpec.evalMachine () depqStep s ((c :: rest).flatMap OpCall.toEvents)) :
    ∃ s', depqStep s c.op = (s', c.res) ∧
      SeqSpec.evalMachine () depqStep s' (rest.flatMap OpCall.toEvents) := by
  rcases c with ⟨p, ⟨⟩, op, res⟩
  simp only [List.flatMap_cons, OpCall.toEvents, List.cons_append, List.nil_append,
    SeqSpec.evalMachine] at h
  obtain ⟨_, _, _, heq, hrest⟩ := h
  refine ⟨(depqStep s op).1, ?_, hrest⟩
  exact Prod.ext rfl heq

/-- **Multi-Consumer Counterexample (`main.tex:605–616`)**: without the dual-consumer restriction
(`dualConsumer = false`), Algorithm 1 is NOT linearizable. -/
theorem genericDEPQ_multiConsumer_not_linearizable :
    ¬ IsLinearizable (fun _ : Unit => depqSeqSpec ℕ (P := Fin 3))
      multiConsumerCounterexample.history := by
  rintro ⟨H', ⟨R, hR_resp, rfl, hwf'⟩, S, hseqS, hlegS, heqS, hprecS⟩
  set H := multiConsumerCounterexample.history
  have hH_eq : H =
      [ .inv 0 () (.insert 1), .resp 0 () .insertAck,
        .inv 0 () (.insert 2), .resp 0 () .insertAck,
        .inv 0 () (.extract .min),
        .inv 1 () (.extract .min), .resp 1 () (.extractRet (some 2)),
        .inv 2 () (.extract .max), .resp 2 () (.extractRet (some 1)),
        .resp 0 () (.extractRet none) ] := mcHistory_eq
  -- Every process subhistory of `H` is already complete (even length), so `R = []`.
  have hR_nil : R = [] := by
    cases R with
    | nil => rfl
    | cons ev rs =>
      have hseq_p := hwf' ev.proc
      rw [History.procSubhistory_append] at hseq_p
      have hHp_seq : History.IsSequential (History.procSubhistory H ev.proc) := by
        generalize ev.proc = p
        fin_cases p <;> simp [hH_eq, History.procSubhistory, History.IsSequential]
      have hHp_even : (History.procSubhistory H ev.proc).length % 2 = 0 := by
        generalize ev.proc = p
        fin_cases p <;> simp [hH_eq, History.procSubhistory]
      have hRp_resp : History.IsRespList (History.procSubhistory (ev :: rs) ev.proc) :=
        fun e hm => hR_resp e (List.mem_filter.mp hm).1
      have hRp_nil := History.isRespList_eq_nil_of_isSequential_even hHp_seq hHp_even hRp_resp
        hseq_p
      have hmem : ev ∈ History.procSubhistory (ev :: rs) ev.proc :=
        List.mem_filter.mpr ⟨List.mem_cons_self, decide_eq_true rfl⟩
      rw [hRp_nil] at hmem
      exact absurd hmem List.not_mem_nil
  subst hR_nil
  rw [List.append_nil] at hwf' heqS hprecS
  have hcomp_H : History.complete H = H := by
    rw [hH_eq]; decide
  rw [hcomp_H] at heqS
  -- Write `S = calls.flatMap OpCall.toEvents`.
  have hS_even : S.length % 2 = 0 :=
    History.even_length_of_equivalent_complete
      (multiConsumerCounterexample.wellFormed_history ⟨25, Nat.lt_succ_self _⟩) hseqS
      (hcomp_H ▸ heqS)
  obtain ⟨calls, rfl⟩ := History.exists_calls_of_isSequential_even hseqS hS_even
  -- Exact calls executed by each process in `calls`.
  let cI1 : OpCall (Fin 3) (fun _ : Unit => DEPQOp ℕ) (fun _ : Unit => DEPQResp ℕ) :=
    ⟨0, (), .insert 1, .insertAck⟩
  let cI2 : OpCall (Fin 3) (fun _ : Unit => DEPQOp ℕ) (fun _ : Unit => DEPQResp ℕ) :=
    ⟨0, (), .insert 2, .insertAck⟩
  let cE1 : OpCall (Fin 3) (fun _ : Unit => DEPQOp ℕ) (fun _ : Unit => DEPQResp ℕ) :=
    ⟨0, (), .extract .min, .extractRet none⟩
  let cE2 : OpCall (Fin 3) (fun _ : Unit => DEPQOp ℕ) (fun _ : Unit => DEPQResp ℕ) :=
    ⟨1, (), .extract .min, .extractRet (some 2)⟩
  let cE3 : OpCall (Fin 3) (fun _ : Unit => DEPQOp ℕ) (fun _ : Unit => DEPQResp ℕ) :=
    ⟨2, (), .extract .max, .extractRet (some 1)⟩
  have hfilt0 : calls.filter (fun c => decide (c.proc = 0)) = [cI1, cI2, cE1] := by
    apply flatMap_toEvents_injective
    rw [← History.procSubhistory_flatMap_toEvents, ← heqS 0, hH_eq]
    decide
  have hfilt1 : calls.filter (fun c => decide (c.proc = 1)) = [cE2] := by
    apply flatMap_toEvents_injective
    rw [← History.procSubhistory_flatMap_toEvents, ← heqS 1, hH_eq]
    decide
  have hfilt2 : calls.filter (fun c => decide (c.proc = 2)) = [cE3] := by
    apply flatMap_toEvents_injective
    rw [← History.procSubhistory_flatMap_toEvents, ← heqS 2, hH_eq]
    decide
  have hlen_calls : calls.length = 5 := by
    have hsum : calls.length =
        (calls.filter fun c => decide (c.proc = 0)).length +
        (calls.filter fun c => decide (c.proc = 1)).length +
        (calls.filter fun c => decide (c.proc = 2)).length := by
      clear hfilt0 hfilt1 hfilt2 heqS hlegS hprecS hseqS hS_even
      induction calls with
      | nil => simp
      | cons c cs ih =>
        rcases c with ⟨p, ⟨⟩, op, res⟩
        fin_cases p <;> simp <;> omega
    rw [hsum, hfilt0, hfilt1, hfilt2]; rfl
  -- Locate indices `jI1, jI2, jE1, jE2, jE3` of the 5 calls in `calls`.
  have hcnt0 : countProcCalls 0 calls = 3 := by dsimp only [countProcCalls]; rw [hfilt0]; rfl
  have hcnt1 : countProcCalls 1 calls = 1 := by dsimp only [countProcCalls]; rw [hfilt1]; rfl
  have hcnt2 : countProcCalls 2 calls = 1 := by dsimp only [countProcCalls]; rw [hfilt2]; rfl
  obtain ⟨jI1, hjI1, hopI1⟩ := exists_opIdAt_of_lt_countProcCalls calls ⟨0, 0⟩ (by dsimp; omega)
  obtain ⟨jI2, hjI2, hopI2⟩ := exists_opIdAt_of_lt_countProcCalls calls ⟨0, 1⟩ (by dsimp; omega)
  obtain ⟨jE1, hjE1, hopE1⟩ := exists_opIdAt_of_lt_countProcCalls calls ⟨0, 2⟩ (by dsimp; omega)
  obtain ⟨jE2, hjE2, hopE2⟩ := exists_opIdAt_of_lt_countProcCalls calls ⟨1, 0⟩ (by dsimp; omega)
  obtain ⟨jE3, hjE3, hopE3⟩ := exists_opIdAt_of_lt_countProcCalls calls ⟨2, 0⟩ (by dsimp; omega)
  -- Real-time precedence in `H`: `I1 < I2 < E1`, `I2 < E2`, `I2 < E3`, `E2 < E3`.
  have hlt_of_prec : ∀ {e₀ e₁ : OpId (Fin 3)} {i₀ i₁ : ℕ}
      (hi₀ : i₀ < calls.length) (hi₁ : i₁ < calls.length),
      opIdAt calls i₀ hi₀ = e₀ → opIdAt calls i₁ hi₁ = e₁ →
      History.IsCompletedOp H e₀ → History.IsCompletedOp H e₁ →
      History.prec H e₀ e₁ → i₀ < i₁ := by
    intro e₀ e₁ i₀ i₁ hi₀ hi₁ h0 h1 hc₀ hc₁ hpr
    have hprS := hprecS e₀ e₁ hc₀ hc₁ hpr
    rw [← h0, ← h1] at hprS
    exact (prec_flatMap_toEvents_opIdAt_iff calls hi₀ hi₁).mp hprS
  have h_I1_I2 : jI1 < jI2 := hlt_of_prec hjI1 hjI2 hopI1 hopI2
    (by rw [hH_eq]; rfl) (by rw [hH_eq]; rfl)
    ⟨1, 2, by rw [hH_eq]; rfl, by rw [hH_eq]; rfl, by omega⟩
  have h_I2_E1 : jI2 < jE1 := hlt_of_prec hjI2 hjE1 hopI2 hopE1
    (by rw [hH_eq]; rfl) (by rw [hH_eq]; rfl)
    ⟨3, 4, by rw [hH_eq]; rfl, by rw [hH_eq]; rfl, by omega⟩
  have h_I2_E2 : jI2 < jE2 := hlt_of_prec hjI2 hjE2 hopI2 hopE2
    (by rw [hH_eq]; rfl) (by rw [hH_eq]; rfl)
    ⟨3, 5, by rw [hH_eq]; rfl, by rw [hH_eq]; rfl, by omega⟩
  have h_E2_E3 : jE2 < jE3 := hlt_of_prec hjE2 hjE3 hopE2 hopE3
    (by rw [hH_eq]; rfl) (by rw [hH_eq]; rfl)
    ⟨6, 7, by rw [hH_eq]; rfl, by rw [hH_eq]; rfl, by omega⟩
  -- Since `jI1 < jI2 < {jE1, jE2, jE3}`, `jE2 < jE3`, and `jE1 ≠ jE2`, `jE1 ≠ jE3`
  -- inside `{0, 1, 2, 3, 4}`, we MUST have `jI1 = 0`, `jI2 = 1`, and `jE1 = 2 ∨ jE2 = 2`!
  have hne12 : jE1 ≠ jE2 := fun h => by
    have : (⟨0, 2⟩ : OpId (Fin 3)) = ⟨1, 0⟩ := by rw [← hopE1, ← hopE2]; congr 1
    cases this
  have hne13 : jE1 ≠ jE3 := fun h => by
    have : (⟨0, 2⟩ : OpId (Fin 3)) = ⟨2, 0⟩ := by rw [← hopE1, ← hopE3]; congr 1
    cases this
  have hjI1_eq : jI1 = 0 := by omega
  have hjI2_eq : jI2 = 1 := by omega
  have hj2_cases : jE1 = 2 ∨ jE2 = 2 := by omega
  -- Read off `calls[0] = cI1`, `calls[1] = cI2`, and `calls[2] = cE1` or `cE2`.
  have hget_from_filt : ∀ (i : ℕ) (hi : i < calls.length) (p : Fin 3) (k : ℕ),
      opIdAt calls i hi = ⟨p, k⟩ →
      (calls.filter fun c => decide (c.proc = p))[k]? = some (calls[i]'hi) := by
    intro i hi p k hop
    have hp : (calls[i]'hi).proc = p := congrArg OpId.proc hop
    have hk : countProcCalls p (calls.take i) = k := by
      have := congrArg OpId.idx hop
      dsimp only [opIdAt] at this
      rwa [hp] at this
    have hsplit : calls = calls.take i ++ (calls[i]'hi) :: calls.drop (i + 1) := by
      symm
      rw [List.cons_getElem_drop_succ, List.take_append_drop]
    conv_lhs =>
      rw [hsplit, List.filter_append, List.filter_cons]
      simp only [hp, decide_true, ↓reduceIte]
    have hlen_t : (calls.take i |>.filter fun c => decide (c.proc = p)).length = k := hk
    rw [List.getElem?_append_right (by omega), hlen_t, Nat.sub_self, List.getElem?_cons_zero]
  have hc0 : calls[0]'(by omega) = cI1 := by
    have h := hget_from_filt jI1 hjI1 0 0 hopI1
    rw [hfilt0] at h
    simpa [hjI1_eq] using (Option.some.inj h).symm
  have hc1 : calls[1]'(by omega) = cI2 := by
    have h := hget_from_filt jI2 hjI2 0 1 hopI2
    rw [hfilt0] at h
    simpa [hjI2_eq] using (Option.some.inj h).symm
  have hc2 : calls[2]'(by omega) = cE1 ∨ calls[2]'(by omega) = cE2 := by
    rcases hj2_cases with h1 | h2
    · left
      have h := hget_from_filt jE1 hjE1 0 2 hopE1
      rw [hfilt0] at h
      simpa [h1] using (Option.some.inj h).symm
    · right
      have h := hget_from_filt jE2 hjE2 1 0 hopE2
      rw [hfilt1] at h
      simpa [h2] using (Option.some.inj h).symm
  -- Evaluate the first 3 calls of `calls` in `depqSeqSpec ℕ`!
  have hleg0 : SeqSpec.evalMachine () depqStep (0 : Multiset ℕ)
      (calls.flatMap OpCall.toEvents) := by
    have h1 := hlegS ()
    rw [History.objSubhistory_eq_self_of_forall_obj fun _ _ => rfl] at h1
    simpa only [mem_depqSeqSpec_allowed] using h1
  rcases calls with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, rest⟩⟩⟩
  · simp at hlen_calls
  · simp at hlen_calls
  · simp at hlen_calls
  · simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hc0 hc1 hc2
    subst hc0 hc1
    obtain ⟨s1, hs1, hrem1⟩ := evalMachine_step_cons hleg0
    obtain ⟨s2, hs2, hrem2⟩ := evalMachine_step_cons hrem1
    obtain ⟨s3, hs3, _⟩ := evalMachine_step_cons hrem2
    simp only [cI1, cI2, depqStep_insert, Prod.mk.injEq] at hs1 hs2
    rcases hs1 with ⟨rfl, _⟩
    rcases hs2 with ⟨rfl, _⟩
    rcases hc2 with rfl | rfl
    · have hev : depqStep (2 ::ₘ 1 ::ₘ (0 : Multiset ℕ)) (.extract .min) =
          ((2 ::ₘ 1 ::ₘ (0 : Multiset ℕ)).erase 1, .extractRet (some 1)) :=
        depqStep_extract_of_extremal (by simp) (by
          intro x hx; simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
          rcases hx with rfl | rfl <;> simp)
      dsimp only [cE1] at hs3
      rw [hev] at hs3
      nomatch (Prod.mk.inj hs3).2
    · have hev : depqStep (2 ::ₘ 1 ::ₘ (0 : Multiset ℕ)) (.extract .min) =
          ((2 ::ₘ 1 ::ₘ (0 : Multiset ℕ)).erase 1, .extractRet (some 1)) :=
        depqStep_extract_of_extremal (by simp) (by
          intro x hx; simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
          rcases hx with rfl | rfl <;> simp)
      dsimp only [cE2] at hs3
      rw [hev] at hs3
      have hres := (Prod.mk.inj hs3).2
      nomatch hres

/-! ### 3. Section 3.2 Progress Properties (`main.tex:617–638`) -/

/-- State of the deterministic `ProgressSystem` for Algorithm 1. -/
@[ext]
structure GenericProgState (P Key : Type u) where
  /-- Current contents of `MinPQ` and `MaxPQ`. -/
  pq : End → Finset (PQItem Key)
  /-- Per-item `TestAndSet` reservation bits. -/
  reserved : ℕ → Bool
  /-- Monotonically increasing item identifier allocator. -/
  nextId : ℕ
  /-- Per-process control phase. -/
  threads : P → GenericPhase Key

/-- Initial state of the deterministic `ProgressSystem` for Algorithm 1. -/
@[expose]
def genericProgInit (P Key : Type u) : GenericProgState P Key where
  pq := fun _ => ∅
  reserved := fun _ => false
  nextId := 0
  threads := fun _ => .idle

/-- Every nonempty finite set of `PQItem Key` has an extremal element for `beforeLe · · e`. -/
theorem exists_extremal {Key : Type u} [LinearOrder Key] (e : End)
    (s : Finset (PQItem Key)) (hne : s.Nonempty) :
    ∃ it ∈ s, ∀ y ∈ s, beforeLe it.key y.key e := by
  classical
  cases e
  · have hne' : (s.image PQItem.key).Nonempty := hne.image _
    obtain ⟨it, hit, hkey⟩ := Finset.mem_image.mp (Finset.min'_mem _ hne')
    exact ⟨it, hit, fun y hy => hkey ▸ Finset.min'_le _ y.key (Finset.mem_image_of_mem _ hy)⟩
  · have hne' : (s.image PQItem.key).Nonempty := hne.image _
    obtain ⟨it, hit, hkey⟩ := Finset.mem_image.mp (Finset.max'_mem _ hne')
    exact ⟨it, hit, fun y hy => hkey ▸ Finset.le_max' _ y.key (Finset.mem_image_of_mem _ hy)⟩

/-- Deterministic extremal item selector on a non-empty `Finset (PQItem Key)`. -/
@[expose]
noncomputable def pickExtremal {Key : Type u} [LinearOrder Key] (e : End)
    (s : Finset (PQItem Key)) (hne : s.Nonempty) : PQItem Key :=
  (exists_extremal e s hne).choose

theorem pickExtremal_mem {Key : Type u} [LinearOrder Key] (e : End)
    (s : Finset (PQItem Key)) (hne : s.Nonempty) :
    pickExtremal e s hne ∈ s :=
  (exists_extremal e s hne).choose_spec.1

/-- Deterministic single implementation step of process `p` in Algorithm 1. -/
@[expose]
noncomputable def genericProgStep {P Key : Type u} [DecidableEq P] [LinearOrder Key]
    (wd : Bool) (s : GenericProgState P Key) (p : P) : GenericProgState P Key × Bool := by
  classical
  exact match s.threads p with
  | .idle => (s, false)
  | .insAlloc k =>
    ({ s with nextId := s.nextId + 1
              threads := Function.update s.threads p (.insMin ⟨s.nextId, k⟩) }, false)
  | .insMin it =>
    ({ s with pq := Function.update s.pq .min (insert it (s.pq .min))
              threads := Function.update s.threads p (.insMax it) }, false)
  | .insMax it =>
    ({ s with pq := Function.update s.pq .max (insert it (s.pq .max))
              threads := Function.update s.threads p (.returning (.insert it.key) .insertAck) },
     false)
  | .exLoop e =>
    if hne : (s.pq e).Nonempty then
      let it := pickExtremal e (s.pq e) hne
      ({ s with pq := Function.update s.pq e ((s.pq e).erase it)
                threads := Function.update s.threads p (.exTAS e it) }, false)
    else
      ({ s with threads := Function.update s.threads p
                  (.returning (.extract e) (.extractRet none)) }, false)
  | .exTAS e it =>
    if s.reserved it.id = false then
      ({ s with reserved := Function.update s.reserved it.id true
                threads := Function.update s.threads p
                  (if wd then .exDel e it
                   else .returning (.extract e) (.extractRet (some it.key))) }, false)
    else
      ({ s with threads := Function.update s.threads p (.exLoop e) }, false)
  | .exDel e it =>
    ({ s with pq := Function.update s.pq e.other ((s.pq e.other).filter fun y => y.id ≠ it.id)
              threads := Function.update s.threads p
                (.returning (.extract e) (.extractRet (some it.key))) }, false)
  | .returning _ _ =>
    ({ s with threads := Function.update s.threads p .idle }, true)

/-- Invocation relation for Algorithm 1's `ProgressSystem` (enforcing `dc = true` when
requested). -/
@[expose]
def GenericProgInvoke {P Key : Type u} [DecidableEq P] (dc : Bool)
    (s : GenericProgState P Key) (p : P) (s' : GenericProgState P Key) : Prop :=
  s.threads p = .idle ∧
    ((∃ k : Key, s' = { s with threads := Function.update s.threads p (.insAlloc k) }) ∨
     (∃ e : End, (dc = true → ∀ q, ¬ (s.threads q).isActiveExtract e) ∧
       s' = { s with threads := Function.update s.threads p (.exLoop e) }))

/-- Deterministic `ProgressSystem` formalizing Algorithm 1 (`generic-alg`) for arbitrary `wd`,
`dc : Bool` over upstream `Cslib.Distributed.ConcurrentObjects.ProgressSystem`. -/
@[expose]
noncomputable def genericProgressSystem (P Key : Type u) [DecidableEq P] [LinearOrder Key]
    (wd dc : Bool) : ProgressSystem P where
  State := GenericProgState P Key
  init := genericProgInit P Key
  Active s p := s.threads p ≠ .idle
  Invoke := GenericProgInvoke dc
  step := genericProgStep wd
  invoke_only_idle h hact := hact h.1
  active_after_invoke := by
    rintro s p s' ⟨_, ⟨k, rfl⟩ | ⟨e, _, rfl⟩⟩ <;> simp [Function.update_self]
  invoke_frame_active := by
    rintro s p q s' ⟨_, ⟨k, rfl⟩ | ⟨e, _, rfl⟩⟩ hqp <;> simp [Function.update_of_ne hqp]
  active_after_step_false := by
    intro s p hact hf
    unfold genericProgStep at hf ⊢
    cases hph : s.threads p with
    | idle => exact absurd hph hact
    | insAlloc k => simp [Function.update_self]
    | insMin it => simp [Function.update_self]
    | insMax it => simp [Function.update_self]
    | exLoop e =>
      clear hf; by_cases hne : (s.pq e).Nonempty <;> simp [hne, Function.update_self]
    | exTAS e it =>
      clear hf; by_cases hres : s.reserved it.id = false <;>
        (simp only [hres, ↓reduceIte]; cases wd <;> simp [Function.update_self])
    | exDel e it => simp [Function.update_self]
    | returning op resp => simp [hph] at hf
  idle_after_step_true := by
    intro s p hact ht
    unfold genericProgStep at ht ⊢
    cases hph : s.threads p with
    | idle => exact absurd hph hact
    | insAlloc k | insMin it | insMax it | exDel e it => simp [hph] at ht
    | exLoop e =>
      simp only [hph] at ht; by_cases hne : (s.pq e).Nonempty <;> simp [hne] at ht
    | exTAS e it =>
      simp only [hph] at ht; by_cases hres : s.reserved it.id = false <;> simp [hres] at ht
    | returning op resp => simp [Function.update_self]
  step_frame_active := by
    intro s p q _ hqp
    unfold genericProgStep
    cases hph : s.threads p with
    | idle => rfl
    | insAlloc k | insMin it | insMax it | exDel e it | returning _ _ =>
      simp [Function.update_of_ne hqp]
    | exLoop e => by_cases hne : (s.pq e).Nonempty <;> simp [hne, Function.update_of_ne hqp]
    | exTAS e it =>
      by_cases hres : s.reserved it.id = false <;> simp [hres, Function.update_of_ne hqp]

private def insPhaseRem {Key : Type u} : GenericPhase Key → ℕ
  | .insAlloc _ => 3
  | .insMin _ => 2
  | .insMax _ => 1
  | _ => 0

private def exPhaseRank {Key : Type u} : GenericPhase Key → ℕ
  | .exTAS _ _ => 2
  | .exLoop _ => 1
  | .exDel _ _ => 1
  | _ => 0

/-- **Wait-freedom of `Insert` (`main.tex:625–626`)**: once a process invokes `Insert(k)`
(entering phase `.insAlloc k`), it completes its `Insert` on its 4th implementation step,
regardless of concurrent steps by all other processes. -/
theorem genericDEPQ_insert_waitFree {P Key : Type u} [DecidableEq P] [LinearOrder Key]
    {wd dc : Bool} (exec : (genericProgressSystem P Key wd dc).InfiniteExec)
    {p : P} {t₀ : ℕ} {k : Key}
    (hins : (exec.states t₀).threads p = .insAlloc k)
    (hfair : ∀ M ≥ t₀, ∃ n ≥ M, (exec.labels n).isExec = true ∧ (exec.labels n).proc = p) :
    ∃ n ≥ t₀, exec.labels n = .exec p true := by
  -- Define remaining steps to completion for an active `Insert`: `insAlloc↦4, insMin↦3, insMax↦2,
  -- returning↦1`. Each non-`p` step preserves `threads p`; each `p` step either completes or
  -- strictly decreases this remaining step count!
  let insSteps : GenericPhase Key → ℕ
    | .insAlloc _ => 4
    | .insMin _ => 3
    | .insMax _ => 2
    | .returning (.insert _) .insertAck => 1
    | _ => 0
  have hother : ∀ n, (exec.labels n).proc ≠ p →
      (exec.states (n + 1)).threads p = (exec.states n).threads p := by
    intro n hne
    have htr := exec.valid n
    cases hlbl : exec.labels n with
    | invoke q =>
      rw [hlbl] at htr hne
      simp only [StepLabel.proc_invoke] at hne
      rcases htr with ⟨_, ⟨_, heq⟩ | ⟨_, _, heq⟩⟩ <;>
        rw [heq] <;> simp [Function.update_of_ne (Ne.symm hne)]
    | exec q done =>
      rw [hlbl] at htr hne
      simp only [StepLabel.proc_exec] at hne
      have hs : (genericProgStep wd (exec.states n) q).1 = exec.states (n + 1) :=
        congrArg Prod.fst htr.2
      rw [← hs]
      unfold genericProgStep
      cases (exec.states n).threads q with
      | idle => rfl
      | insAlloc _ | insMin _ | insMax _ | exDel _ _ | returning _ _ =>
        simp [Function.update_of_ne (Ne.symm hne)]
      | exLoop e =>
        by_cases hne_pq : ((exec.states n).pq e).Nonempty <;>
          simp [hne_pq, Function.update_of_ne (Ne.symm hne)]
      | exTAS e it =>
        by_cases hres : (exec.states n).reserved it.id = false <;>
          simp [hres, Function.update_of_ne (Ne.symm hne)]
  have haux : ∀ m (t : ℕ), 0 < insSteps ((exec.states t).threads p) →
      insSteps ((exec.states t).threads p) ≤ m → t₀ ≤ t →
      ∃ n ≥ t, exec.labels n = .exec p true := by
    intro m
    induction m with
    | zero => intro _ hpos hle _; omega
    | succ m ih =>
      intro t hpos hle ht₀
      -- Find the FIRST step `n ≥ t` with `(exec.labels n).isExec = true ∧ proc = p`.
      have hex : ∃ d, (exec.labels (t + d)).isExec = true ∧ (exec.labels (t + d)).proc = p := by
        obtain ⟨n, hn, he, hp⟩ := hfair t ht₀
        exact ⟨n - t, by rwa [Nat.add_sub_cancel' hn], by rwa [Nat.add_sub_cancel' hn]⟩
      classical
      let d := Nat.find hex
      have hd_spec := Nat.find_spec hex
      have hstay : ∀ j ≤ d, (exec.states (t + j)).threads p = (exec.states t).threads p := by
        intro j hj
        induction j with
        | zero => rfl
        | succ j' ihj =>
          have hprev := ihj (Nat.le_of_succ_le hj)
          have hmin := Nat.find_min hex (Nat.lt_of_succ_le hj)
          have hne_proc : (exec.labels (t + j')).proc ≠ p := by
            intro hp
            cases hlbl : exec.labels (t + j') with
            | invoke q =>
              rw [hlbl] at hp; simp only [StepLabel.proc_invoke] at hp; subst hp
              have htr := exec.valid (t + j'); rw [hlbl] at htr
              have hidle := htr.1
              rw [hprev] at hidle
              rw [hidle] at hpos; simp [insSteps] at hpos
            | exec q done =>
              rw [hlbl] at hp; simp only [StepLabel.proc_exec] at hp; subst hp
              exact hmin ⟨by rw [hlbl]; rfl, by rw [hlbl]; rfl⟩
          rw [show t + (j' + 1) = (t + j') + 1 by omega]
          exact (hother (t + j') hne_proc).trans hprev
      have hph_td : (exec.states (t + d)).threads p = (exec.states t).threads p :=
        hstay d (le_refl d)
      have htr := exec.valid (t + d)
      cases hlbl : exec.labels (t + d) with
      | invoke q => rw [hlbl] at hd_spec; simp at hd_spec
      | exec q done =>
        rw [hlbl] at hd_spec htr
        simp only [StepLabel.proc_exec] at hd_spec
        obtain ⟨_, rfl⟩ := hd_spec
        cases done
        · have hs1 : (genericProgStep wd (exec.states (t + d)) q).1 = exec.states (t + d + 1) :=
            congrArg Prod.fst htr.2
          have hs2 : (genericProgStep wd (exec.states (t + d)) q).2 = false :=
            congrArg Prod.snd htr.2
          have hdec : 0 < insSteps ((exec.states (t + d + 1)).threads q) ∧
              insSteps ((exec.states (t + d + 1)).threads q) <
                insSteps ((exec.states t).threads q) := by
            rw [← hs1]
            unfold genericProgStep at hs2 ⊢
            rw [hph_td] at hs2 ⊢
            cases hph : (exec.states t).threads q with
            | insAlloc k' => simp [Function.update_self, insSteps]
            | insMin it => simp [Function.update_self, insSteps]
            | insMax it => simp [Function.update_self, insSteps]
            | returning op resp =>
              cases op <;> cases resp <;> simp [hph, insSteps] at hpos hs2
            | idle | exLoop _ | exTAS _ _ | exDel _ _ => simp [hph, insSteps] at hpos
          obtain ⟨n, hn, hdone⟩ := ih (t + d + 1) hdec.1 (by omega) (by omega)
          exact ⟨n, by omega, hdone⟩
        · exact ⟨t + d, by omega, hlbl⟩
  exact haux 4 t₀ (by rw [hins]; simp [insSteps]) (by rw [hins]) (le_refl t₀)

/-- **Lock-freedom of Algorithm 1 (`main.tex:625–630`)**: over finitely many processes `[Finite P]`,
Algorithm 1 is lock-free (`ProgressSystem.IsLockFree`) for all `wd, dc : Bool` via the strict
natural-number potential `Φ(s) = 10·∑ insPhaseRem + 4·(|MinPQ| + |MaxPQ|) + ∑ exPhaseRank`. -/
theorem genericDEPQ_isLockFree {P Key : Type u} [DecidableEq P] [LinearOrder Key] [Finite P]
    (wd dc : Bool) : (genericProgressSystem P Key wd dc).IsLockFree := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  let Φ : GenericProgState P Key → ℕ := fun s =>
    10 * (∑ p : P, insPhaseRem (s.threads p)) +
    4 * ((s.pq .min).card + (s.pq .max).card) +
    ∑ p : P, exPhaseRank (s.threads p)
  have hdec : ∀ (s : GenericProgState P Key) (p : P),
      s.threads p ≠ .idle → (genericProgStep wd s p).2 = false →
      Φ (genericProgStep wd s p).1 < Φ s := by
    intro s p hne hf
    have hsum_upd : ∀ (f : GenericPhase Key → ℕ) (ph : GenericPhase Key) (n₁ n₂ : ℕ),
        f (s.threads p) = n₁ → f ph = n₂ →
        (∑ q : P, f (Function.update s.threads p ph q)) + n₁ = (∑ q : P, f (s.threads q)) + n₂ := by
      intro f ph n₁ n₂ hn₁ hn₂
      have h1 := Finset.add_sum_erase (Finset.univ : Finset P)
        (fun q => f (Function.update s.threads p ph q)) (Finset.mem_univ p)
      have h2 := Finset.add_sum_erase (Finset.univ : Finset P)
        (fun q => f (s.threads q)) (Finset.mem_univ p)
      have hrest : ∑ q ∈ Finset.univ.erase p, f (Function.update s.threads p ph q) =
          ∑ q ∈ Finset.univ.erase p, f (s.threads q) :=
        Finset.sum_congr rfl fun q hq => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)]
      rw [Function.update_self, hn₂] at h1
      rw [hn₁] at h2
      omega
    dsimp only [Φ]
    unfold genericProgStep at hf ⊢
    cases hph : s.threads p with
    | idle => exact absurd hph hne
    | insAlloc k =>
      dsimp only
      have hi := hsum_upd insPhaseRem (.insMin ⟨s.nextId, k⟩) 3 2 (by rw [hph]; rfl) rfl
      have he := hsum_upd exPhaseRank (.insMin ⟨s.nextId, k⟩) 0 0 (by rw [hph]; rfl) rfl
      omega
    | insMin it =>
      dsimp only
      have hi := hsum_upd insPhaseRem (.insMax it) 2 1 (by rw [hph]; rfl) rfl
      have he := hsum_upd exPhaseRank (.insMax it) 0 0 (by rw [hph]; rfl) rfl
      have hcard : (Function.update s.pq .min (insert it (s.pq .min)) .min).card +
          (Function.update s.pq .min (insert it (s.pq .min)) .max).card ≤
          (s.pq .min).card + (s.pq .max).card + 1 := by
        simp only [Function.update_self, Function.update_of_ne (by decide : End.max ≠ End.min)]
        have := Finset.card_insert_le it (s.pq .min)
        omega
      omega
    | insMax it =>
      dsimp only
      have hi := hsum_upd insPhaseRem (.returning (.insert it.key) .insertAck) 1 0
        (by rw [hph]; rfl) rfl
      have he := hsum_upd exPhaseRank (.returning (.insert it.key) .insertAck) 0 0
        (by rw [hph]; rfl) rfl
      have hcard : (Function.update s.pq .max (insert it (s.pq .max)) .min).card +
          (Function.update s.pq .max (insert it (s.pq .max)) .max).card ≤
          (s.pq .min).card + (s.pq .max).card + 1 := by
        simp only [Function.update_self, Function.update_of_ne (by decide : End.min ≠ End.max)]
        have := Finset.card_insert_le it (s.pq .max)
        omega
      omega
    | exLoop e =>
      clear hf
      by_cases hne_pq : (s.pq e).Nonempty
      · simp only [hne_pq, ↓reduceDIte]
        have hi := hsum_upd insPhaseRem (.exTAS e (pickExtremal e (s.pq e) hne_pq)) 0 0
          (by rw [hph]; rfl) rfl
        have he := hsum_upd exPhaseRank (.exTAS e (pickExtremal e (s.pq e) hne_pq)) 1 2
          (by rw [hph]; rfl) rfl
        have hmem_pick := pickExtremal_mem e (s.pq e) hne_pq
        have hcard_lt :
            (Function.update s.pq e ((s.pq e).erase (pickExtremal e (s.pq e) hne_pq)) .min).card +
            (Function.update s.pq e ((s.pq e).erase (pickExtremal e (s.pq e) hne_pq)) .max).card +
            1 = (s.pq .min).card + (s.pq .max).card := by
          cases e
          · simp only [Function.update_self, Function.update_of_ne (by decide : End.max ≠ End.min)]
            have := Finset.card_erase_add_one hmem_pick
            omega
          · simp only [Function.update_self, Function.update_of_ne (by decide : End.min ≠ End.max)]
            have := Finset.card_erase_add_one hmem_pick
            omega
        omega
      · simp only [hne_pq, ↓reduceDIte]
        have hi := hsum_upd insPhaseRem (.returning (.extract e) (.extractRet none)) 0 0
          (by rw [hph]; rfl) rfl
        have he := hsum_upd exPhaseRank (.returning (.extract e) (.extractRet none)) 1 0
          (by rw [hph]; rfl) rfl
        omega
    | exTAS e it =>
      clear hf
      by_cases hres : s.reserved it.id = false
      · simp only [hres, ↓reduceIte]
        cases wd
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hi := hsum_upd insPhaseRem (.returning (.extract e) (.extractRet (some it.key))) 0 0
            (by rw [hph]; rfl) rfl
          have he := hsum_upd exPhaseRank (.returning (.extract e) (.extractRet (some it.key))) 2 0
            (by rw [hph]; rfl) rfl
          omega
        · simp only [↓reduceIte]
          have hi := hsum_upd insPhaseRem (.exDel e it) 0 0 (by rw [hph]; rfl) rfl
          have he := hsum_upd exPhaseRank (.exDel e it) 2 1 (by rw [hph]; rfl) rfl
          omega
      · simp only [hres, ↓reduceIte, Bool.true_eq_false]
        have hi := hsum_upd insPhaseRem (.exLoop e) 0 0 (by rw [hph]; rfl) rfl
        have he := hsum_upd exPhaseRank (.exLoop e) 2 1 (by rw [hph]; rfl) rfl
        omega
    | exDel e it =>
      dsimp only
      have hi := hsum_upd insPhaseRem (.returning (.extract e) (.extractRet (some it.key))) 0 0
        (by rw [hph]; rfl) rfl
      have he := hsum_upd exPhaseRank (.returning (.extract e) (.extractRet (some it.key))) 1 0
        (by rw [hph]; rfl) rfl
      have hcard_le : (Function.update s.pq e.other
            ((s.pq e.other).filter fun y => y.id ≠ it.id) .min).card +
          (Function.update s.pq e.other
            ((s.pq e.other).filter fun y => y.id ≠ it.id) .max).card ≤
          (s.pq .min).card + (s.pq .max).card := by
        cases e
        · simp only [End.other_min, Function.update_self,
            Function.update_of_ne (by decide : End.min ≠ End.max)]
          have := Finset.card_filter_le (s.pq .max) (fun y => y.id ≠ it.id)
          omega
        · simp only [End.other_max, Function.update_self,
            Function.update_of_ne (by decide : End.max ≠ End.min)]
          have := Finset.card_filter_le (s.pq .min) (fun y => y.id ≠ it.id)
          omega
      omega
    | returning op resp => simp [hph] at hf
  -- Now prove `IsLockFree`: if no completion occurs at or after `M`, then beyond `N₁ ≥ M`
  -- every transition is `.exec p false`, so `Φ` decreases infinitely often — impossible!
  intro exec _ M
  by_contra hnone
  have hno : ∀ n ≥ M, (exec.labels n).isCompleted = false :=
    fun n hn => Bool.of_not_eq_true fun hb => hnone ⟨n, hn, hb⟩
  obtain ⟨N₁, hN₁, honly_exec⟩ := exec.eventually_isExec_of_no_completion hno
  have hdrop : ∀ k : ℕ, Φ (exec.states (N₁ + k)) + k ≤ Φ (exec.states N₁) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have he := honly_exec (N₁ + k) (by omega)
      have hc := hno (N₁ + k) (by omega)
      have htr := exec.valid (N₁ + k)
      cases hlbl : exec.labels (N₁ + k) with
      | invoke _ => rw [hlbl] at he; simp at he
      | exec p done =>
        rw [hlbl] at hc htr
        simp only [StepLabel.isCompleted_exec] at hc
        subst hc
        have hlt := hdec (exec.states (N₁ + k)) p htr.1 (congrArg Prod.snd htr.2)
        have hs1 : (genericProgStep wd (exec.states (N₁ + k)) p).1 = exec.states (N₁ + k + 1) :=
          congrArg Prod.fst htr.2
        rw [hs1] at hlt
        rw [show N₁ + (k + 1) = (N₁ + k) + 1 by omega]
        omega
  have := hdrop (Φ (exec.states N₁) + 1)
  omega

/-- **Algorithm 1 is not wait-free (`main.tex:630–638`)**: even under the dual-consumer restriction
(`dc = true`) with 2 processes (`Fin 2`), an `ExtractMin` can be starved forever by alternating
`Insert(0)` and `ExtractMax` operations on process 1. -/
theorem genericDEPQ_not_isWaitFree (wd : Bool) :
    ¬ (genericProgressSystem (Fin 2) ℕ wd true).IsWaitFree := by
  intro hwf
  let sys := genericProgressSystem (Fin 2) ℕ wd true
  let s_base (k : ℕ) : GenericProgState (Fin 2) ℕ :=
    { pq := fun _ => ∅
      reserved := fun id => decide (id < k)
      nextId := k
      threads := fun p => if p = 0 then .exLoop .min else .idle }
  have hs0_reach : sys.Reachable (s_base 0) := by
    have htr : sys.lts.Tr sys.init (.invoke 0) (s_base 0) := by
      refine ⟨rfl, Or.inr ⟨.min, fun _ _ => by simp [sys, genericProgressSystem, genericProgInit],
        ?_⟩⟩
      ext <;> simp [sys, genericProgressSystem, genericProgInit, s_base, Function.update]
    exact (ProgressSystem.Reachable.init sys).step htr
  -- Step function advancing a single cycle of length `L = if wd then 12 else 11`.
  let L : ℕ := if wd then 12 else 11
  have hL_pos : 0 < L := by cases wd <;> decide
  let cycLabel (r : ℕ) : StepLabel (Fin 2) :=
    if r = 0 then .invoke 1
    else if r = 1 then .exec 1 false
    else if r = 2 then .exec 1 false
    else if r = 3 then .exec 1 false
    else if r = 4 then .exec 1 true
    else if r = 5 then .exec 0 false
    else if r = 6 then .invoke 1
    else if r = 7 then .exec 1 false
    else if r = 8 then .exec 1 false
    else if wd then
      if r = 9 then .exec 1 false
      else if r = 10 then .exec 1 true
      else .exec 0 false
    else
      if r = 9 then .exec 1 true
      else .exec 0 false
  let cycState (k r : ℕ) : GenericProgState (Fin 2) ℕ :=
    let it : PQItem ℕ := ⟨k, 0⟩
    if r = 0 then s_base k
    else if r = 1 then
      { s_base k with threads := Function.update (s_base k).threads 1 (.insAlloc 0) }
    else if r = 2 then
      { s_base k with nextId := k + 1
                      threads := Function.update (s_base k).threads 1 (.insMin it) }
    else if r = 3 then
      { s_base k with nextId := k + 1
                      pq := Function.update (s_base k).pq .min {it}
                      threads := Function.update (s_base k).threads 1 (.insMax it) }
    else if r = 4 then
      { s_base k with nextId := k + 1
                      pq := fun _ => {it}
                      threads := Function.update (s_base k).threads 1
                        (.returning (.insert 0) .insertAck) }
    else if r = 5 then
      { s_base k with nextId := k + 1
                      pq := fun _ => {it} }
    else if r = 6 then
      { s_base k with nextId := k + 1
                      pq := Function.update (s_base k).pq .max {it}
                      threads := Function.update (s_base k).threads 0 (.exTAS .min it) }
    else if r = 7 then
      { s_base k with nextId := k + 1
                      pq := Function.update (s_base k).pq .max {it}
                      threads := fun p => if p = 0 then .exTAS .min it else .exLoop .max }
    else if r = 8 then
      { s_base k with nextId := k + 1
                      threads := fun p => if p = 0 then .exTAS .min it else .exTAS .max it }
    else if wd then
      if r = 9 then
        { s_base (k + 1) with threads := fun p => if p = 0 then .exTAS .min it else .exDel .max it }
      else if r = 10 then
        { s_base (k + 1) with threads := fun p => if p = 0 then .exTAS .min it
            else (.returning (.extract .max) (.extractRet (some 0))) }
      else
        { s_base (k + 1) with threads := fun p => if p = 0 then .exTAS .min it else .idle }
    else
      if r = 9 then
        { s_base (k + 1) with threads := fun p => if p = 0 then .exTAS .min it
            else (.returning (.extract .max) (.extractRet (some 0))) }
      else
        { s_base (k + 1) with threads := fun p => if p = 0 then .exTAS .min it else .idle }
  have hpick_sing : ∀ (e : End) (it : PQItem ℕ) (hne : ({it} : Finset (PQItem ℕ)).Nonempty),
      pickExtremal e {it} hne = it := fun e it hne =>
    Finset.mem_singleton.mp (pickExtremal_mem e {it} hne)
  have hres_upd : ∀ k : ℕ, Function.update (fun id => decide (id < k)) k true =
      fun id => decide (id < k + 1) := by
    intro k; funext id
    by_cases hid : id = k
    · subst hid; simp [Function.update_self]
    · simp only [Function.update_of_ne hid]
      by_cases hlt : id < k
      · simp [hlt, Nat.lt_succ_of_lt hlt]
      · have : ¬ id < k + 1 := by omega
        simp [hlt, this]
  have hcyc_tr : ∀ k r, r < L →
      sys.lts.Tr (cycState k r) (cycLabel r)
        (if r + 1 = L then s_base (k + 1) else cycState k (r + 1)) := by
    intro k r hr
    dsimp only [sys, genericProgressSystem, ProgressSystem.lts]
    have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨
        r = 9 ∨ r = 10 ∨ (wd = true ∧ r = 11) := by
      cases wd
      · have hr' : r < 11 := by simpa [L] using hr
        omega
      · have hr' : r < 12 := by simpa [L] using hr
        interval_cases r <;> simp
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨rfl, rfl⟩
    · have hneL : ¬ (1 = L) := by cases wd <;> decide
      simp only [cycLabel, cycState, ↓reduceIte, hneL, Nat.reduceAdd]
      exact ⟨by simp [s_base], Or.inl ⟨0, rfl⟩⟩
    · have hneL : ¬ (2 = L) := by cases wd <;> decide
      simp only [cycLabel, cycState, ↓reduceIte, hneL, Nat.reduceEqDiff, Nat.reduceAdd]
      refine ⟨by simp [Function.update_self], ?_⟩
      unfold genericProgStep
      simp only [Function.update_self, Prod.mk.injEq, and_true]
      ext x <;> simp [s_base, Function.update_idem]
    · have hneL : ¬ (3 = L) := by cases wd <;> decide
      simp only [cycLabel, cycState, ↓reduceIte, hneL, Nat.reduceEqDiff, Nat.reduceAdd]
      refine ⟨by simp [Function.update_self], ?_⟩
      unfold genericProgStep
      simp only [Function.update_self, Prod.mk.injEq, and_true]
      ext x <;> simp [s_base, Function.update_idem]
    · have hneL : ¬ (4 = L) := by cases wd <;> decide
      simp only [cycLabel, cycState, ↓reduceIte, hneL, Nat.reduceEqDiff, Nat.reduceAdd]
      refine ⟨by simp [Function.update_self], ?_⟩
      unfold genericProgStep
      simp only [Function.update_self, Prod.mk.injEq, and_true]
      ext x <;> simp [s_base, Function.update_idem]
      cases x <;> simp [Function.update]
    · have hneL : ¬ (5 = L) := by cases wd <;> decide
      simp only [cycLabel, cycState, ↓reduceIte, hneL, Nat.reduceEqDiff, Nat.reduceAdd]
      refine ⟨by simp [Function.update_self], ?_⟩
      unfold genericProgStep
      simp only [Function.update_self, Prod.mk.injEq, and_true]
      ext p <;> try rfl
      fin_cases p <;> simp [s_base, Function.update]
    · have hneL : ¬ (6 = L) := by cases wd <;> decide
      simp only [cycLabel, cycState, ↓reduceIte, hneL, Nat.reduceEqDiff, Nat.reduceAdd]
      refine ⟨by simp [s_base], ?_⟩
      unfold genericProgStep
      simp only [s_base, ↓reduceIte, Finset.singleton_nonempty, ↓reduceDIte, hpick_sing,
        Finset.erase_singleton, Prod.mk.injEq, and_true]
      ext x <;> simp
      cases x <;> simp [Function.update]
    · have hneL : ¬ (7 = L) := by cases wd <;> decide
      simp only [cycLabel, cycState, ↓reduceIte, hneL, Nat.reduceEqDiff, Nat.reduceAdd]
      refine ⟨by simp [s_base, Function.update], Or.inr ⟨.max, ?_, ?_⟩⟩
      · intro _ q
        fin_cases q <;> simp [s_base, Function.update]
      · ext p <;> try rfl
        fin_cases p <;> simp [Function.update]
    · have hneL : ¬ (8 = L) := by cases wd <;> decide
      simp only [cycLabel, cycState, ↓reduceIte, hneL, Nat.reduceEqDiff, Nat.reduceAdd]
      refine ⟨by simp, ?_⟩
      unfold genericProgStep
      simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Function.update_self,
        Finset.singleton_nonempty, ↓reduceDIte, hpick_sing, Finset.erase_singleton, Prod.mk.injEq,
        and_true]
      ext x
      · cases x <;> simp [s_base, Function.update]
      · rfl
      · rfl
      · fin_cases x <;> simp [Function.update]
    · have hneL : ¬ (9 = L) := by cases wd <;> decide
      simp only [cycLabel, cycState, ↓reduceIte, hneL, Nat.reduceEqDiff, Nat.reduceAdd]
      refine ⟨by simp, ?_⟩
      unfold genericProgStep
      simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, s_base, Nat.lt_irrefl, decide_false,
        Prod.mk.injEq, and_true]
      cases wd <;>
        (simp only [↓reduceIte, Bool.false_eq_true]; ext x
         · rfl
         · exact congrFun (hres_upd k) x
         · rfl
         · fin_cases x <;> simp [Function.update])
    · have hneL : ¬ (10 = L) := by cases wd <;> decide
      cases wd
      · simp only [cycLabel, cycState, ↓reduceIte, Bool.false_eq_true, hneL, Nat.reduceEqDiff,
          Nat.reduceAdd]
        refine ⟨by simp, ?_⟩
        unfold genericProgStep
        simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Prod.mk.injEq, and_true]
        ext x <;> try rfl
        fin_cases x <;> simp [Function.update]
      · simp only [cycLabel, cycState, ↓reduceIte, hneL, Nat.reduceEqDiff, Nat.reduceAdd]
        refine ⟨by simp, ?_⟩
        unfold genericProgStep
        simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Prod.mk.injEq, and_true]
        ext x
        · cases x <;> simp [s_base, Function.update]
        · rfl
        · rfl
        · fin_cases x <;> simp [Function.update]
    · cases wd
      · simp only [cycLabel, cycState, L, ↓reduceIte, Bool.false_eq_true, Nat.reduceEqDiff,
          Nat.reduceAdd]
        refine ⟨by simp, ?_⟩
        unfold genericProgStep
        simp only [↓reduceIte, s_base, Nat.lt_succ_self, decide_true, Bool.true_eq_false,
          Prod.mk.injEq, and_true]
        ext x <;> try rfl
        fin_cases x <;> simp [Function.update]
      · simp only [cycLabel, cycState, L, ↓reduceIte, Nat.reduceEqDiff, Nat.reduceAdd]
        refine ⟨by simp, ?_⟩
        unfold genericProgStep
        simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Prod.mk.injEq, and_true]
        ext x <;> try rfl
        fin_cases x <;> simp [Function.update]
    · simp only [cycLabel, cycState, L, ↓reduceIte, Nat.reduceEqDiff, Nat.reduceAdd]
      refine ⟨by simp, ?_⟩
      unfold genericProgStep
      simp only [↓reduceIte, s_base, Nat.lt_succ_self, decide_true, Bool.true_eq_false,
        Prod.mk.injEq, and_true]
      ext x <;> try rfl
      fin_cases x <;> simp [Function.update]
  -- Assemble the infinite execution `n ↦ cycState (n / L) (n % L)`.
  let exec : sys.InfiniteExec :=
    { states := fun n => cycState (n / L) (n % L)
      labels := fun n => cycLabel (n % L)
      reachable_zero := by simpa [cycState] using hs0_reach
      valid := fun n => by
        have hr : n % L < L := Nat.mod_lt n hL_pos
        have hstep := hcyc_tr (n / L) (n % L) hr
        by_cases hwrap : n % L + 1 = L
        · simp only [hwrap, ↓reduceIte] at hstep
          have h1 : n + 1 = (n / L + 1) * L := by
            have hdm := Nat.div_add_mod n L
            rw [Nat.mul_comm L (n / L)] at hdm
            rw [Nat.add_mul, Nat.one_mul]; omega
          have hdiv : (n + 1) / L = n / L + 1 := by
            rw [h1, Nat.mul_div_cancel _ hL_pos]
          have hmod : (n + 1) % L = 0 := by
            rw [h1, Nat.mul_mod_left]
          simpa only [hdiv, hmod, cycState, ↓reduceIte] using hstep
        · simp only [hwrap, ↓reduceIte] at hstep
          have hmod_lt : n % L + 1 < L := by omega
          have h1 : n + 1 = L * (n / L) + (n % L + 1) := by
            have hdm := Nat.div_add_mod n L; omega
          have hdiv : (n + 1) / L = n / L := by
            rw [h1, Nat.mul_add_div hL_pos, Nat.div_eq_of_lt hmod_lt, Nat.add_zero]
          have hmod : (n + 1) % L = n % L + 1 := by
            rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hmod_lt]
          simpa only [hdiv, hmod] using hstep }
  have hact0 : sys.Active (exec.states 0) 0 := by
    simp [exec, sys, genericProgressSystem, cycState, s_base]
  have hfair0 : ∀ M ≥ 0, ∃ n ≥ M, (exec.labels n).isExec = true ∧ (exec.labels n).proc = 0 := by
    intro M _
    refine ⟨(M / L + 1) * L + 5, ?_, ?_, ?_⟩
    · have hdm := Nat.div_add_mod M L
      have hml : M % L < L := Nat.mod_lt M hL_pos
      have hmul : (M / L + 1) * L = L * (M / L) + L := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (M / L) L]
      omega
    · have hmod : ((M / L + 1) * L + 5) % L = 5 := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by cases wd <;> decide)]
      simp [exec, hmod, cycLabel]
    · have hmod : ((M / L + 1) * L + 5) % L = 5 := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by cases wd <;> decide)]
      simp [exec, hmod, cycLabel]
  obtain ⟨n, _, hdone⟩ := hwf exec 0 0 hact0 hfair0
  dsimp only [exec] at hdone
  set r := n % L
  have hr : r < L := Nat.mod_lt n hL_pos
  have hne_done : cycLabel r ≠ .exec 0 true := by
    cases wd
    · simp only [L, Bool.false_eq_true, ↓reduceIte] at hr
      interval_cases r <;> simp [cycLabel]
    · simp only [L, ↓reduceIte] at hr
      interval_cases r <;> simp [cycLabel]
  exact hne_done hdone


end Papers.arxiv_2508_13399

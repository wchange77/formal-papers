module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Derrick, Simon Doherty, Brijesh
   Dongol, Gerhard Schellhorn, Heike Wehrheim, "On Strong Observational Refinement and Forward
   Simulation", arXiv:2107.14509, https://arxiv.org/abs/2107.14509. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_14509.ProgressiveSimulation
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.FinCases

/-!
# Motivating Example: LL/SC Fetch-and-Add and Joint Non-Vacuity Witnesses

Formalizes the two-thread fetch-and-add motivating example from Sections 2–3 of `arXiv:2107.14509`
(`sec:ex`, `main.tex:113-185, 272-286, 316`), showing that standard `(C ∪ R)`-forward simulation
does not imply strong observational refinement when infinite internal stuttering is possible.
Also provides a concrete non-degenerate progressive forward simulation witness demonstrating joint
satisfiability of all hypotheses of `strongObsRefines_of_progressiveForwardSimulation`.

## Main definitions

- `FaaCall`, `FaaRet`, `FaaProgAct`: call, return, and program actions for two-thread
  fetch-and-add.
- `faaAbstractObj`: atomic abstract fetch-and-add object `O₂`.
- `faaLLSCObj`: non-atomic LL/SC fetch-and-add implementation `O₁` using Luchangco–Moir–Shavit
  LL interference semantics (`fig:bad-stack`).
- `faaClientProg`: two-thread client program `P` calling `fetch_and_add` and assigning return
  values to local variables.
- `faaBoundedObj`: a non-atomic fetch-and-add implementation with bounded stuttering for joint
  non-vacuity of `strongObsRefines_of_progressiveForwardSimulation`.

## Main results

- `faa_isForwardSimulation`: there exists a `(C ∪ R)`-forward simulation from `faaLLSCObj` to
  `faaAbstractObj`.
- `faa_not_strongObsRefines`: `faaLLSCObj` does not strongly observationally refine
  `faaAbstractObj`.
- `faa_not_exists_progressiveForwardSimulation`: no progressive `(C ∪ R)`-forward simulation
  exists from `faaLLSCObj` to `faaAbstractObj`.
- `exists_forwardSimulation_not_strongObsRefines`: `(C ∪ R)`-forward simulation does not imply
  strong observational refinement.
- `faaBounded_isProgressiveForwardSimulation`, `faaBounded_strongObsRefines`,
  `faaBounded_joint_nonvacuity`: concrete non-degenerate witness that all hypotheses of
  `strongObsRefines_of_progressiveForwardSimulation` and the Appendix A lemmas are jointly
  satisfiable with genuine stuttering.
-/

public section

namespace Papers.arxiv_2107_14509

open Cslib

/-- Call actions of two-thread `fetch_and_add`: `(t, k)` invokes `fetch_and_add(k)` on thread
`t`. -/
abbrev FaaCall := Fin 2 × ℤ

/-- Return actions of two-thread `fetch_and_add`: `(t, n)` returns `n` to thread `t`. -/
abbrev FaaRet := Fin 2 × ℤ

/-- Program actions `Σ_P` of the two-thread client program: local variable assignment and
termination `idle`. -/
inductive FaaProgAct where
  /-- Thread `t` assigns returned value `n` to its local variable. -/
  | assign (t : Fin 2) (n : ℤ)
  /-- Idle action enabled once both threads have finished. -/
  | idle
  deriving DecidableEq

/-- Per-thread control state of the abstract atomic fetch-and-add object `O₂`. -/
inductive FaaAbsThread where
  /-- Operation has not been invoked yet. -/
  | idle
  /-- Operation invoked with increment `k`, awaiting atomic execution. -/
  | pending (k : ℤ)
  /-- Atomic fetch-and-add completed with return value `n`, awaiting return. -/
  | readyRet (n : ℤ)
  /-- Operation has returned. -/
  | done
  deriving DecidableEq

/-- Global state of the abstract atomic fetch-and-add object `O₂`. -/
@[ext]
structure FaaAbsState where
  /-- Shared integer register `current_val`. -/
  val : ℤ
  /-- Per-thread abstract status. -/
  status : Fin 2 → FaaAbsThread

/-- Internal action of `O₂`: atomic linearization step for thread `t`. -/
inductive FaaAbsInt where
  /-- Atomic fetch-and-add step executed by thread `t`. -/
  | doFaa (t : Fin 2)
  deriving DecidableEq

/-- Transition relation of the abstract atomic fetch-and-add object `O₂`. -/
def faaAbstractObj : PointedLTS FaaAbsState (ObjAct FaaAbsInt FaaCall FaaRet) where
  init := ⟨0, fun _ ↦ .idle⟩
  Tr s a s' :=
    match a with
    | .inr (.inl (t, k)) =>
      s.status t = .idle ∧ s' = ⟨s.val, Function.update s.status t (.pending k)⟩
    | .inl (.doFaa t) =>
      ∃ k, s.status t = .pending k ∧
        s' = ⟨s.val + k, Function.update s.status t (.readyRet s.val)⟩
    | .inr (.inr (t, n)) =>
      s.status t = .readyRet n ∧ s' = ⟨s.val, Function.update s.status t .done⟩

/-- `faaAbstractObj` is deterministic as a `Cslib.LTS`. -/
instance faaAbstractObj_lts_deterministic : faaAbstractObj.toLTS.Deterministic where
  deterministic s a s₁ s₂ h₁ h₂ := by
    cases a with
    | inl act =>
      cases act with
      | doFaa t =>
        rcases h₁ with ⟨k₁, hs₁, rfl⟩
        rcases h₂ with ⟨k₂, hs₂, rfl⟩
        rw [hs₁] at hs₂
        injection hs₂ with hk
        rw [hk]
    | inr cr =>
      cases cr with
      | inl c =>
        rcases c with ⟨t, k⟩
        rcases h₁ with ⟨_, rfl⟩
        rcases h₂ with ⟨_, rfl⟩
        rfl
      | inr r =>
        rcases r with ⟨t, n⟩
        rcases h₁ with ⟨_, rfl⟩
        rcases h₂ with ⟨_, rfl⟩
        rfl

/-- `faaAbstractObj` is a deterministic pointed LTS. -/
theorem faaAbstractObj_isDeterministic : faaAbstractObj.IsDeterministic :=
  PointedLTS.isDeterministic_of_lts faaAbstractObj

/-- Per-thread control state of the LL/SC fetch-and-add implementation `O₁` (`fig:bad-stack`). -/
inductive FaaImplThread where
  /-- Operation has not been invoked yet. -/
  | idle
  /-- Ready to execute `LL(&current_val)` with argument `k`. -/
  | ready (k : ℤ)
  /-- Executed `LL`, observing `n`, ready to execute `SC(&current_val, n + k)`. -/
  | loaded (k : ℤ) (n : ℤ)
  /-- `SC` succeeded, ready to return `n`. -/
  | succeeded (n : ℤ)
  /-- Operation has returned. -/
  | done
  deriving DecidableEq

/-- Global state of the LL/SC fetch-and-add implementation `O₁`. -/
@[ext]
structure FaaImplState where
  /-- Shared integer register `current_val`. -/
  val : ℤ
  /-- Most recent thread to execute `LL` (invalidated by any other thread's `LL` or any `SC`),
  modeling the Luchangco–Moir–Shavit LL/SC algorithm from Section 2. -/
  lastLL : Option (Fin 2)
  /-- Per-thread implementation control state. -/
  status : Fin 2 → FaaImplThread

/-- Internal actions of the LL/SC fetch-and-add implementation `O₁`. -/
inductive FaaImplInt where
  /-- `LL(&current_val)` executed by thread `t`. -/
  | ll (t : Fin 2)
  /-- Successful `SC(&current_val, n + k)` executed by thread `t`. -/
  | scOk (t : Fin 2)
  /-- Failed `SC(&current_val, n + k)` executed by thread `t`. -/
  | scFail (t : Fin 2)
  deriving DecidableEq

/-- Transition relation of the LL/SC fetch-and-add implementation `O₁` (`fig:bad-stack`). -/
def faaLLSCObj : PointedLTS FaaImplState (ObjAct FaaImplInt FaaCall FaaRet) where
  init := ⟨0, none, fun _ ↦ .idle⟩
  Tr s a s' :=
    match a with
    | .inr (.inl (t, k)) =>
      s.status t = .idle ∧ s' = ⟨s.val, s.lastLL, Function.update s.status t (.ready k)⟩
    | .inl (.ll t) =>
      ∃ k, s.status t = .ready k ∧
        s' = ⟨s.val, some t, Function.update s.status t (.loaded k s.val)⟩
    | .inl (.scOk t) =>
      ∃ k n, s.status t = .loaded k n ∧ s.lastLL = some t ∧
        s' = ⟨n + k, none, Function.update s.status t (.succeeded n)⟩
    | .inl (.scFail t) =>
      ∃ k n, s.status t = .loaded k n ∧ s.lastLL ≠ some t ∧
        s' = ⟨s.val, s.lastLL, Function.update s.status t (.ready k)⟩
    | .inr (.inr (t, n)) =>
      s.status t = .succeeded n ∧ s' = ⟨s.val, s.lastLL, Function.update s.status t .done⟩

/-- `faaLLSCObj` is deterministic as a `Cslib.LTS`. -/
instance faaLLSCObj_lts_deterministic : faaLLSCObj.toLTS.Deterministic where
  deterministic s a s₁ s₂ h₁ h₂ := by
    cases a with
    | inl act =>
      cases act with
      | ll t =>
        rcases h₁ with ⟨k₁, hs₁, rfl⟩
        rcases h₂ with ⟨k₂, hs₂, rfl⟩
        rw [hs₁] at hs₂
        injection hs₂ with hk
        rw [hk]
      | scOk t =>
        rcases h₁ with ⟨k₁, n₁, hs₁, _, rfl⟩
        rcases h₂ with ⟨k₂, n₂, hs₂, _, rfl⟩
        rw [hs₁] at hs₂
        injection hs₂ with hk hn
        rw [hk, hn]
      | scFail t =>
        rcases h₁ with ⟨k₁, n₁, hs₁, _, rfl⟩
        rcases h₂ with ⟨k₂, n₂, hs₂, _, rfl⟩
        rw [hs₁] at hs₂
        injection hs₂ with hk _
        rw [hk]
    | inr cr =>
      cases cr with
      | inl c =>
        rcases c with ⟨t, k⟩
        rcases h₁ with ⟨_, rfl⟩
        rcases h₂ with ⟨_, rfl⟩
        rfl
      | inr r =>
        rcases r with ⟨t, n⟩
        rcases h₁ with ⟨_, rfl⟩
        rcases h₂ with ⟨_, rfl⟩
        rfl

/-- `faaLLSCObj` is a deterministic pointed LTS. -/
theorem faaLLSCObj_isDeterministic : faaLLSCObj.IsDeterministic :=
  PointedLTS.isDeterministic_of_lts faaLLSCObj

/-- Per-thread correspondence between concrete LL/SC thread states and abstract thread states. -/
def faaThreadRel : FaaImplThread → FaaAbsThread → Prop
  | .idle, .idle => True
  | .ready k, .pending k' => k = k'
  | .loaded k _, .pending k' => k = k'
  | .succeeded n, .readyRet n' => n = n'
  | .done, .done => True
  | _, _ => False

/-- Forward simulation relation `F` from `faaLLSCObj` to `faaAbstractObj`. -/
def faaForwardRel (s₁ : FaaImplState) (s₂ : FaaAbsState) : Prop :=
  s₁.val = s₂.val ∧
  (∀ t k n, s₁.status t = .loaded k n → s₁.lastLL = some t → n = s₁.val) ∧
  ∀ t, faaThreadRel (s₁.status t) (s₂.status t)

/-- There exists a `(C ∪ R)`-forward simulation from `faaLLSCObj` to `faaAbstractObj`
(Section 2, `main.tex:180-185`). -/
theorem faa_isForwardSimulation :
    IsForwardSimulation faaLLSCObj faaAbstractObj faaForwardRel where
  init_rel := by
    refine ⟨rfl, ?_, fun _ ↦ trivial⟩
    intro t k n h _
    cases h
  step s₁ s₂ hF a s₁' htr := by
    rcases hF with ⟨hval, hinv, hth⟩
    cases a with
    | inl act =>
      cases act with
      | ll t =>
        rcases htr with ⟨k, hst, rfl⟩
        refine ⟨[], s₂, rfl, Cslib.LTS.MTr.refl, hval, ?_, ?_⟩
        · intro t' k' n' hl hll
          by_cases ht : t' = t
          · subst ht
            simp only [Function.update_self] at hl
            injection hl with _ hn
            exact hn.symm
          · simp only [Option.some.injEq] at hll
            exact absurd hll.symm ht
        · intro t'
          by_cases ht : t' = t
          · subst t'
            have h0 := hth t
            rw [hst] at h0
            simp only [Function.update_self]
            cases hs2 : s₂.status t <;> simp_all [faaThreadRel]
          · simp only [Function.update_of_ne ht]
            exact hth t'
      | scOk t =>
        rcases htr with ⟨k, n, hst, hll, rfl⟩
        have hnval : n = s₁.val := hinv t k n hst hll
        have h0 := hth t
        rw [hst] at h0
        have hs2t : s₂.status t = .pending k := by
          cases hs2 : s₂.status t <;> simp_all [faaThreadRel]
        let s₂' : FaaAbsState := ⟨s₂.val + k, Function.update s₂.status t (.readyRet s₂.val)⟩
        refine ⟨[.inl (.doFaa t)], s₂', rfl,
          Cslib.LTS.MTr.single _ ⟨k, hs2t, rfl⟩, ?_, ?_, ?_⟩
        · dsimp only [s₂']
          rw [hnval, hval]
        · intro t' k' n' _ hnone
          cases hnone
        · intro t'
          dsimp only [s₂']
          by_cases ht : t' = t
          · subst ht
            simp only [Function.update_self, faaThreadRel]
            rw [hnval, hval]
          · simp only [Function.update_of_ne ht]
            exact hth t'
      | scFail t =>
        rcases htr with ⟨k, n, hst, _, rfl⟩
        refine ⟨[], s₂, rfl, Cslib.LTS.MTr.refl, hval, ?_, ?_⟩
        · intro t' k' n' hl hll
          by_cases ht : t' = t
          · subst ht
            simp only [Function.update_self] at hl
            cases hl
          · simp only [Function.update_of_ne ht] at hl
            exact hinv t' k' n' hl hll
        · intro t'
          by_cases ht : t' = t
          · subst t'
            have h0 := hth t
            rw [hst] at h0
            simp only [Function.update_self]
            cases hs2 : s₂.status t <;> simp_all [faaThreadRel]
          · simp only [Function.update_of_ne ht]
            exact hth t'
    | inr cr =>
      cases cr with
      | inl c =>
        rcases c with ⟨t, k⟩
        rcases htr with ⟨hst, rfl⟩
        have h0 := hth t
        rw [hst] at h0
        have hs2t : s₂.status t = .idle := by
          cases hs2 : s₂.status t <;> simp_all [faaThreadRel]
        let s₂' : FaaAbsState := ⟨s₂.val, Function.update s₂.status t (.pending k)⟩
        refine ⟨[.inr (.inl (t, k))], s₂', rfl,
          Cslib.LTS.MTr.single _ ⟨hs2t, rfl⟩, hval, ?_, ?_⟩
        · intro t' k' n' hl hll
          by_cases ht : t' = t
          · subst ht
            simp only [Function.update_self] at hl
            cases hl
          · simp only [Function.update_of_ne ht] at hl
            exact hinv t' k' n' hl hll
        · intro t'
          dsimp only [s₂']
          by_cases ht : t' = t
          · subst ht
            simp only [Function.update_self, faaThreadRel]
          · simp only [Function.update_of_ne ht]
            exact hth t'
      | inr r =>
        rcases r with ⟨t, n⟩
        rcases htr with ⟨hst, rfl⟩
        have h0 := hth t
        rw [hst] at h0
        have hs2t : s₂.status t = .readyRet n := by
          cases hs2 : s₂.status t <;> simp_all [faaThreadRel]
        let s₂' : FaaAbsState := ⟨s₂.val, Function.update s₂.status t .done⟩
        refine ⟨[.inr (.inr (t, n))], s₂', rfl,
          Cslib.LTS.MTr.single _ ⟨hs2t, rfl⟩, hval, ?_, ?_⟩
        · intro t' k' n' hl hll
          by_cases ht : t' = t
          · subst ht
            simp only [Function.update_self] at hl
            cases hl
          · simp only [Function.update_of_ne ht] at hl
            exact hinv t' k' n' hl hll
        · intro t'
          dsimp only [s₂']
          by_cases ht : t' = t
          · subst ht
            simp only [Function.update_self, faaThreadRel]
          · simp only [Function.update_of_ne ht]
            exact hth t'

/-- Per-thread control state of the two-thread client program `P` (Section 2). -/
inductive FaaProgThread where
  /-- Thread has not yet called `fetch_and_add`. -/
  | start
  /-- Thread has called `fetch_and_add` and is waiting for return. -/
  | waiting
  /-- Thread received return value `n` and is ready to assign it to its local variable. -/
  | gotRet (n : ℤ)
  /-- Thread completed its local variable assignment. -/
  | finished
  deriving DecidableEq

/-- Two-thread client program `P`: each thread `t` executes one `fetch_and_add(k t)` call and
assigns the return value to a local variable, then idles once both threads finish. -/
def faaClientProg (k : Fin 2 → ℤ) :
    PointedLTS (Fin 2 → FaaProgThread) (ProgAct FaaProgAct FaaCall FaaRet) where
  init := fun _ ↦ .start
  Tr p a p' :=
    match a with
    | .inr (.inl (t, kv)) =>
      p t = .start ∧ kv = k t ∧ p' = Function.update p t .waiting
    | .inr (.inr (t, n)) =>
      p t = .waiting ∧ p' = Function.update p t (.gotRet n)
    | .inl (.assign t n) =>
      p t = .gotRet n ∧ p' = Function.update p t .finished
    | .inl .idle =>
      p 0 = .finished ∧ p 1 = .finished ∧ p' = p

/-- `faaClientProg` is deterministic as a `Cslib.LTS`. -/
instance faaClientProg_lts_deterministic (k : Fin 2 → ℤ) :
    (faaClientProg k).toLTS.Deterministic where
  deterministic p a p₁ p₂ h₁ h₂ := by
    cases a with
    | inl act =>
      cases act with
      | assign t n => rcases h₁ with ⟨_, rfl⟩; rcases h₂ with ⟨_, rfl⟩; rfl
      | idle => rcases h₁ with ⟨_, _, rfl⟩; rcases h₂ with ⟨_, _, rfl⟩; rfl
    | inr cr =>
      cases cr with
      | inl c =>
        rcases c with ⟨t, kv⟩
        rcases h₁ with ⟨_, _, rfl⟩
        rcases h₂ with ⟨_, _, rfl⟩
        rfl
      | inr r =>
        rcases r with ⟨t, n⟩
        rcases h₁ with ⟨_, rfl⟩
        rcases h₂ with ⟨_, rfl⟩
        rfl

/-- `faaClientProg` is a deterministic pointed LTS. -/
theorem faaClientProg_isDeterministic (k : Fin 2 → ℤ) : (faaClientProg k).IsDeterministic :=
  PointedLTS.isDeterministic_of_lts (faaClientProg k)

/-- The infinite alternating `LL`/`SC`-fail action sequence on `P × O₁` (Section 2):
`call(0, 1), call(1, 1), LL(0), LL(1), SC_fail(0), LL(0), SC_fail(1), LL(1), ...`. -/
private def faaDivergingAct (n : ℕ) : ProdAct FaaProgAct FaaImplInt FaaCall FaaRet :=
  match n with
  | 0 => .cr (.inl (0, 1))
  | 1 => .cr (.inl (1, 1))
  | 2 => .obj (.ll 0)
  | 3 => .obj (.ll 1)
  | m + 4 =>
    match m % 4 with
    | 0 => .obj (.scFail 0)
    | 1 => .obj (.ll 0)
    | 2 => .obj (.scFail 1)
    | _ => .obj (.ll 1)

/-- The deterministic scheduler `S₁` driving `P × O₁` along `faaDivergingAct`. -/
def faaDivergingSched : Scheduler (ProdAct FaaProgAct FaaImplInt FaaCall FaaRet) :=
  fun σ ↦ {faaDivergingAct σ.length}

/-- `faaDivergingSched` is deterministic (every choice is a singleton). -/
theorem faaDivergingSched_isDeterministic : IsDeterministicScheduler faaDivergingSched := by
  rw [isDeterministicScheduler_iff]
  intro σ
  right
  exact ⟨faaDivergingAct σ.length, rfl⟩

/-- Exact state reached by `P × O₁` after `n` steps of `faaDivergingAct`. -/
private def faaDivergingState (n : ℕ) : (Fin 2 → FaaProgThread) × FaaImplState :=
  match n with
  | 0 => (fun _ ↦ .start, ⟨0, none, fun _ ↦ .idle⟩)
  | 1 => (fun t ↦ if t = 0 then .waiting else .start,
      ⟨0, none, fun t ↦ if t = 0 then .ready 1 else .idle⟩)
  | 2 => (fun _ ↦ .waiting, ⟨0, none, fun _ ↦ .ready 1⟩)
  | 3 => (fun _ ↦ .waiting, ⟨0, some 0, fun t ↦ if t = 0 then .loaded 1 0 else .ready 1⟩)
  | m + 4 =>
    match m % 4 with
    | 0 => (fun _ ↦ .waiting, ⟨0, some 1, fun _ ↦ .loaded 1 0⟩)
    | 1 => (fun _ ↦ .waiting, ⟨0, some 1, fun t ↦ if t = 0 then .ready 1 else .loaded 1 0⟩)
    | 2 => (fun _ ↦ .waiting, ⟨0, some 0, fun _ ↦ .loaded 1 0⟩)
    | _ => (fun _ ↦ .waiting, ⟨0, some 0, fun t ↦ if t = 0 then .loaded 1 0 else .ready 1⟩)

/-- Every step of `faaDivergingAct` is a valid transition of `faaClientProg (fun _ ↦ 1) × O₁`. -/
private theorem faaDivergingState_step (n : ℕ) :
    (syncProd (faaClientProg (fun _ ↦ 1)) faaLLSCObj).Tr
      (faaDivergingState n) (faaDivergingAct n) (faaDivergingState (n + 1)) := by
  match n with
  | 0 =>
    rw [faaDivergingAct, syncProd_tr_cr]
    refine ⟨⟨rfl, rfl, ?_⟩, ⟨rfl, ?_⟩⟩
    · funext t; fin_cases t <;> rfl
    · ext t <;> try rfl
      fin_cases t <;> rfl
  | 1 =>
    rw [faaDivergingAct, syncProd_tr_cr]
    refine ⟨⟨rfl, rfl, ?_⟩, ⟨rfl, ?_⟩⟩
    · funext t; fin_cases t <;> rfl
    · ext t <;> try rfl
      fin_cases t <;> rfl
  | 2 =>
    rw [faaDivergingAct, syncProd_tr_obj]
    refine ⟨rfl, ⟨1, rfl, ?_⟩⟩
    ext t <;> try rfl
    fin_cases t <;> rfl
  | 3 =>
    rw [faaDivergingAct, syncProd_tr_obj]
    refine ⟨rfl, ⟨1, rfl, ?_⟩⟩
    ext t <;> try rfl
    fin_cases t <;> rfl
  | m + 4 =>
    have hmod : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
    rcases hmod with h0 | h1 | h2 | h3
    · have hm1 : (m + 1) % 4 = 1 := by omega
      simp only [faaDivergingState, faaDivergingAct, h0, hm1, syncProd_tr_obj]
      refine ⟨trivial, ⟨1, 0, rfl, by decide, ?_⟩⟩
      ext t <;> try rfl
      fin_cases t <;> rfl
    · have hm1 : (m + 1) % 4 = 2 := by omega
      simp only [faaDivergingState, faaDivergingAct, h1, hm1, syncProd_tr_obj]
      refine ⟨trivial, ⟨1, rfl, ?_⟩⟩
      ext t <;> try rfl
      fin_cases t <;> rfl
    · have hm1 : (m + 1) % 4 = 3 := by omega
      simp only [faaDivergingState, faaDivergingAct, h2, hm1, syncProd_tr_obj]
      refine ⟨trivial, ⟨1, 0, rfl, by decide, ?_⟩⟩
      ext t <;> try rfl
      fin_cases t <;> rfl
    · have hm1 : (m + 1) % 4 = 0 := by omega
      simp only [faaDivergingState, faaDivergingAct, h3, hm1, syncProd_tr_obj]
      refine ⟨trivial, ⟨1, rfl, ?_⟩⟩
      ext t <;> try rfl
      fin_cases t <;> rfl

/-- `faaDivergingSched` is admitted by `faaClientProg (fun _ ↦ 1) × faaLLSCObj`. -/
theorem faaDivergingSched_isAdmitted :
    IsAdmitted (syncProd (faaClientProg (fun _ ↦ 1)) faaLLSCObj) faaDivergingSched := by
  rw [isAdmitted_iff]
  intro σ s hm hcons
  have hprefix : ∀ k ≤ σ.length,
      (syncProd (faaClientProg (fun _ ↦ 1)) faaLLSCObj).toLTS.MTr
        (syncProd (faaClientProg (fun _ ↦ 1)) faaLLSCObj).init (σ.take k)
        (faaDivergingState k) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [syncProd_init]
      exact Cslib.LTS.MTr.refl
    | succ k ih =>
      intro hk
      have hlt : k < σ.length := Nat.lt_of_succ_le hk
      have hak : σ[k] = faaDivergingAct k := by
        have hc := (isConsistent_fin_iff faaDivergingSched σ).mp hcons k hlt
        simp only [faaDivergingSched, List.length_take, Nat.min_eq_left (Nat.le_of_lt hlt),
          Set.mem_singleton_iff] at hc
        exact hc
      rw [List.take_succ_eq_append_getElem hlt, hak]
      exact (ih (Nat.le_of_succ_le hk)).stepR _ (faaDivergingState_step k)
  have hm' : (syncProd (faaClientProg (fun _ ↦ 1)) faaLLSCObj).toLTS.MTr
      (syncProd (faaClientProg (fun _ ↦ 1)) faaLLSCObj).init σ (faaDivergingState σ.length) := by
    simpa using hprefix σ.length (Nat.le_refl _)
  have hsEq : s = faaDivergingState σ.length :=
    (PointedLTS.isDeterministic_iff _).mp
      (syncProd_isDeterministic (faaClientProg_isDeterministic _) faaLLSCObj_isDeterministic)
      σ s _ hm hm'
  refine ⟨⟨faaDivergingAct σ.length, Set.mem_singleton _⟩, ?_⟩
  intro a ha
  rw [faaDivergingSched, Set.mem_singleton_iff] at ha
  rw [ha, hsEq]
  exact ⟨faaDivergingState (σ.length + 1), faaDivergingState_step σ.length⟩

/-- No action of `faaDivergingAct` is a program action in `Σ_P`. -/
private theorem faaDivergingAct_toProgOnly?_eq_none (n : ℕ) :
    (faaDivergingAct n).toProgOnly? = none := by
  match n with
  | 0 => simp [faaDivergingAct]
  | 1 => simp [faaDivergingAct]
  | 2 => simp [faaDivergingAct]
  | 3 => simp [faaDivergingAct]
  | m + 4 =>
    have hmod : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
    rcases hmod with h0 | h1 | h2 | h3
    · simp [faaDivergingAct, h0]
    · simp [faaDivergingAct, h1]
    · simp [faaDivergingAct, h2]
    · simp [faaDivergingAct, h3]

/-- Every trace consistent with `faaDivergingSched` projects to the empty trace `[]` on `Σ_P`. -/
private theorem faaDivergingSched_projProg_eq_nil
    {t : Trace (ProdAct FaaProgAct FaaImplInt FaaCall FaaRet)}
    (ht : t ∈ schedTraces (syncProd (faaClientProg (fun _ ↦ 1)) faaLLSCObj) faaDivergingSched) :
    t.filterMap ProdAct.toProgOnly? = Trace.fin [] := by
  have hc := isConsistent_of_mem_schedTraces ht
  apply Trace.ext_fin_prefix
  intro ρ
  rw [Trace.isPrefix_fin_filterMap_iff, Trace.isPrefix_fin_fin]
  constructor
  · rintro ⟨σ, hσ, hρ⟩
    have hcσ : IsConsistent faaDivergingSched (.fin σ) := isConsistent_of_isPrefix hc hσ
    have hnil : σ.filterMap ProdAct.toProgOnly? = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro a ha
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
      have hact := (isConsistent_fin_iff faaDivergingSched σ).mp hcσ k hk
      simp only [faaDivergingSched, List.length_take, Nat.min_eq_left (Nat.le_of_lt hk),
        Set.mem_singleton_iff] at hact
      rw [hact]
      exact faaDivergingAct_toProgOnly?_eq_none k
    rwa [hnil] at hρ
  · intro hρ
    have hnil : ρ = [] := List.prefix_nil.mp hρ
    subst hnil
    exact ⟨[], by cases t <;> simp, List.nil_prefix⟩

/-- Remaining abstract object steps for a single thread of `O₂`. -/
private def faaAbsThreadMeasure : FaaAbsThread → ℕ
  | .idle => 3
  | .pending _ => 2
  | .readyRet _ => 1
  | .done => 0

/-- Total remaining object steps across both threads of `O₂` (initially 6). -/
private def faaAbsMeasure (s : (Fin 2 → FaaProgThread) × FaaAbsState) : ℕ :=
  faaAbsThreadMeasure (s.2.status 0) + faaAbsThreadMeasure (s.2.status 1)

/-- Every non-program transition of `P × O₂` strictly decreases `faaAbsMeasure`. -/
private theorem faaAbsMeasure_lt_of_non_prog
    {s s' : (Fin 2 → FaaProgThread) × FaaAbsState}
    {a : ProdAct FaaProgAct FaaAbsInt FaaCall FaaRet}
    (htr : (syncProd (faaClientProg (fun _ ↦ 1)) faaAbstractObj).Tr s a s')
    (hnone : a.toProgOnly? = none) :
    faaAbsMeasure s' < faaAbsMeasure s := by
  cases a with
  | prog p =>
    rw [ProdAct.toProgOnly?_prog] at hnone
    cases hnone
  | obj act =>
    cases act with
    | doFaa t =>
      rw [syncProd_tr_obj] at htr
      rcases htr with ⟨_, k, hst, hsEq⟩
      rcases s with ⟨p, os⟩
      rcases s' with ⟨p', os'⟩
      dsimp only at hst hsEq
      subst hsEq
      rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
      · simp only [faaAbsMeasure, Function.update_self,
          Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), hst, faaAbsThreadMeasure]
        omega
      · simp only [faaAbsMeasure, Function.update_self,
          Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), hst, faaAbsThreadMeasure]
        omega
  | cr cr =>
    cases cr with
    | inl c =>
      rcases c with ⟨t, kv⟩
      rw [syncProd_tr_cr] at htr
      rcases htr with ⟨_, ho0, hoEq⟩
      rcases s with ⟨p, os⟩
      rcases s' with ⟨p', os'⟩
      dsimp only at ho0 hoEq
      subst hoEq
      rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
      · simp only [faaAbsMeasure, Function.update_self,
          Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), ho0, faaAbsThreadMeasure]
        omega
      · simp only [faaAbsMeasure, Function.update_self,
          Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), ho0, faaAbsThreadMeasure]
        omega
    | inr r =>
      rcases r with ⟨t, n⟩
      rw [syncProd_tr_cr] at htr
      rcases htr with ⟨_, ho0, hoEq⟩
      rcases s with ⟨p, os⟩
      rcases s' with ⟨p', os'⟩
      dsimp only at ho0 hoEq
      subst hoEq
      rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
      · simp only [faaAbsMeasure, Function.update_self,
          Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), ho0, faaAbsThreadMeasure]
        omega
      · simp only [faaAbsMeasure, Function.update_self,
          Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), ho0, faaAbsThreadMeasure]
        omega

/-- Any finite trace of `P × O₂` containing no program actions has length at most `faaAbsMeasure`
of its starting state. -/
private theorem length_le_faaAbsMeasure_of_no_prog
    {s s' : (Fin 2 → FaaProgThread) × FaaAbsState}
    {σ : List (ProdAct FaaProgAct FaaAbsInt FaaCall FaaRet)}
    (hm : (syncProd (faaClientProg (fun _ ↦ 1)) faaAbstractObj).toLTS.MTr s σ s')
    (hnone : σ.filterMap ProdAct.toProgOnly? = []) :
    σ.length + faaAbsMeasure s' ≤ faaAbsMeasure s := by
  induction hm with
  | refl => simp
  | @stepL s₁ a s₂ σ s₃ htr _ ih =>
    have ha_none : a.toProgOnly? = none := by
      cases ha : a.toProgOnly? with
      | none => rfl
      | some p =>
        simp [ha] at hnone
    have hσ_none : σ.filterMap ProdAct.toProgOnly? = [] := by
      simpa [List.filterMap_cons, ha_none] using hnone
    have hlt := faaAbsMeasure_lt_of_non_prog htr ha_none
    have hih := ih hσ_none
    simp only [List.length_cons]
    omega

/-- `faaLLSCObj` does not strongly observationally refine `faaAbstractObj`
(Sections 2–3, `main.tex:272-286`). -/
theorem faa_not_strongObsRefines :
    ¬ StrongObsRefines.{0, 0} faaLLSCObj faaAbstractObj := by
  intro href
  rw [strongObsRefines_iff] at href
  obtain ⟨S₂, _, hAdm₂, heq⟩ := href (Fin 2 → FaaProgThread) FaaProgAct
    (faaClientProg (fun _ ↦ 1)) (faaClientProg_isDeterministic _)
    faaDivergingSched faaDivergingSched_isDeterministic faaDivergingSched_isAdmitted
  have hfin0 : Trace.fin ([] : List (ProdAct FaaProgAct FaaAbsInt FaaCall FaaRet)) ∈
      schedTraces (syncProd (faaClientProg (fun _ ↦ 1)) faaAbstractObj) S₂ :=
    mem_schedTraces_mk (PointedLTS.nil_mem_traces _) (isConsistent_nil _)
  obtain ⟨τ₂, hτ₂, _⟩ := exists_inf_extends_fin hAdm₂ hfin0
  have htake7 : Trace.fin (τ₂.take 7) ∈
      schedTraces (syncProd (faaClientProg (fun _ ↦ 1)) faaAbstractObj) S₂ :=
    mem_schedTraces_of_isPrefix hτ₂ (by simp)
  have hmem2 : (Trace.fin (τ₂.take 7)).filterMap ProdAct.toProgOnly? ∈
      projProgSet (schedTraces (syncProd (faaClientProg (fun _ ↦ 1)) faaAbstractObj) S₂) :=
    (mem_projProgSet_iff ..).mpr ⟨.fin (τ₂.take 7), htake7, rfl⟩
  rw [← heq, mem_projProgSet_iff] at hmem2
  obtain ⟨t₁, ht₁, ht₁eq⟩ := hmem2
  have hnil1 := faaDivergingSched_projProg_eq_nil ht₁
  rw [hnil1, Trace.filterMap_fin] at ht₁eq
  have hfilt7 : (τ₂.take 7).filterMap ProdAct.toProgOnly? = [] := by
    injection ht₁eq with h
    exact h.symm
  have htr7 := mem_traces_of_mem_schedTraces htake7
  rw [PointedLTS.mem_traces_fin_iff] at htr7
  obtain ⟨s₇, hm₇⟩ := htr7
  have hbound := length_le_faaAbsMeasure_of_no_prog hm₇ hfilt7
  have hinit : faaAbsMeasure (syncProd (faaClientProg (fun _ ↦ 1)) faaAbstractObj).init = 6 := by
    rw [syncProd_init]
    rfl
  rw [hinit, ωSequence.length_take] at hbound
  omega

/-- No progressive `(C ∪ R)`-forward simulation exists from `faaLLSCObj` to `faaAbstractObj`
(Section 4, `main.tex:316`). -/
theorem faa_not_exists_progressiveForwardSimulation :
    ¬ ∃ (F : FaaImplState → FaaAbsState → Prop) (lt : FaaImplState → FaaImplState → Prop),
      IsProgressiveForwardSimulation faaLLSCObj faaAbstractObj F lt := by
  rintro ⟨F, lt, hsim⟩
  exact faa_not_strongObsRefines
    (strongObsRefines_of_progressiveForwardSimulation
      faaLLSCObj_isDeterministic faaAbstractObj_isDeterministic hsim)

/-- Main negative result of Sections 2–3 (`main.tex:286`): the existence of a `(C ∪ R)`-forward
simulation between deterministic objects does not imply strong observational refinement. -/
theorem exists_forwardSimulation_not_strongObsRefines :
    ∃ (Q₁ Q₂ Act₁ Act₂ C R : Type)
      (O₁ : PointedLTS Q₁ (ObjAct Act₁ C R)) (O₂ : PointedLTS Q₂ (ObjAct Act₂ C R))
      (F : Q₁ → Q₂ → Prop),
      O₁.IsDeterministic ∧ O₂.IsDeterministic ∧
      IsForwardSimulation O₁ O₂ F ∧
      ¬ StrongObsRefines.{0, 0} O₁ O₂ :=
  ⟨FaaImplState, FaaAbsState, FaaImplInt, FaaAbsInt, FaaCall, FaaRet,
    faaLLSCObj, faaAbstractObj, faaForwardRel,
    faaLLSCObj_isDeterministic, faaAbstractObj_isDeterministic,
    faa_isForwardSimulation, faa_not_strongObsRefines⟩

/-! ### Non-Degenerate Joint Non-Vacuity Witness for Progressive Forward Simulation

We define a bounded two-step non-atomic fetch-and-add implementation `faaBoundedObj` in which each
thread executes one stuttering internal `prep` step (matching `α = ε` while strictly decreasing a
well-founded state measure) before executing its linearizing `commit` step. This exhibits a
non-degenerate intended-domain witness with genuine stuttering for
`strongObsRefines_of_progressiveForwardSimulation` and all Appendix A theorems. -/

/-- Per-thread control state of the bounded non-atomic fetch-and-add object `faaBoundedObj`. -/
inductive FaaBoundedThread where
  /-- Operation not yet invoked. -/
  | idle
  /-- Invoked with `k`, ready to perform a stuttering `prep` step. -/
  | prep (k : ℤ)
  /-- Prepared with `k`, ready to execute the linearizing `commit` step. -/
  | armed (k : ℤ)
  /-- Linearization completed with return value `n`. -/
  | readyRet (n : ℤ)
  /-- Operation returned. -/
  | done
  deriving DecidableEq

/-- Global state of `faaBoundedObj`. -/
@[ext]
structure FaaBoundedState where
  /-- Shared integer register. -/
  val : ℤ
  /-- Per-thread control state. -/
  status : Fin 2 → FaaBoundedThread

/-- Internal actions of `faaBoundedObj`. -/
inductive FaaBoundedInt where
  /-- Stuttering preparation step for thread `t` (mapped to `α = ε`). -/
  | prepStep (t : Fin 2)
  /-- Linearizing commit step for thread `t` (mapped to `[doFaa t]`). -/
  | commit (t : Fin 2)
  deriving DecidableEq

/-- Transition relation of `faaBoundedObj`. -/
def faaBoundedObj : PointedLTS FaaBoundedState (ObjAct FaaBoundedInt FaaCall FaaRet) where
  init := ⟨0, fun _ ↦ .idle⟩
  Tr s a s' :=
    match a with
    | .inr (.inl (t, k)) =>
      s.status t = .idle ∧ s' = ⟨s.val, Function.update s.status t (.prep k)⟩
    | .inl (.prepStep t) =>
      ∃ k, s.status t = .prep k ∧ s' = ⟨s.val, Function.update s.status t (.armed k)⟩
    | .inl (.commit t) =>
      ∃ k, s.status t = .armed k ∧
        s' = ⟨s.val + k, Function.update s.status t (.readyRet s.val)⟩
    | .inr (.inr (t, n)) =>
      s.status t = .readyRet n ∧ s' = ⟨s.val, Function.update s.status t .done⟩

/-- `faaBoundedObj` is deterministic as a `Cslib.LTS`. -/
instance faaBoundedObj_lts_deterministic : faaBoundedObj.toLTS.Deterministic where
  deterministic s a s₁ s₂ h₁ h₂ := by
    cases a with
    | inl act =>
      cases act with
      | prepStep t =>
        rcases h₁ with ⟨k₁, hs₁, rfl⟩
        rcases h₂ with ⟨k₂, hs₂, rfl⟩
        rw [hs₁] at hs₂; injection hs₂ with hk; rw [hk]
      | commit t =>
        rcases h₁ with ⟨k₁, hs₁, rfl⟩
        rcases h₂ with ⟨k₂, hs₂, rfl⟩
        rw [hs₁] at hs₂; injection hs₂ with hk; rw [hk]
    | inr cr =>
      cases cr with
      | inl c =>
        rcases c with ⟨t, k⟩; rcases h₁ with ⟨_, rfl⟩; rcases h₂ with ⟨_, rfl⟩; rfl
      | inr r =>
        rcases r with ⟨t, n⟩; rcases h₁ with ⟨_, rfl⟩; rcases h₂ with ⟨_, rfl⟩; rfl

/-- `faaBoundedObj` is a deterministic pointed LTS. -/
theorem faaBoundedObj_isDeterministic : faaBoundedObj.IsDeterministic :=
  PointedLTS.isDeterministic_of_lts faaBoundedObj

/-- Per-thread simulation relation from `faaBoundedObj` to `faaAbstractObj`. -/
def faaBoundedThreadRel : FaaBoundedThread → FaaAbsThread → Prop
  | .idle, .idle => True
  | .prep k, .pending k' => k = k'
  | .armed k, .pending k' => k = k'
  | .readyRet n, .readyRet n' => n = n'
  | .done, .done => True
  | _, _ => False

/-- Simulation relation `F` from `faaBoundedObj` to `faaAbstractObj`. -/
def faaBoundedRel (s₁ : FaaBoundedState) (s₂ : FaaAbsState) : Prop :=
  s₁.val = s₂.val ∧ ∀ t, faaBoundedThreadRel (s₁.status t) (s₂.status t)

/-- Number of threads currently in `prep` state (decreases on every stuttering step). -/
def faaBoundedStutterRank (s : FaaBoundedState) : ℕ :=
  (match s.status 0 with | .prep _ => 1 | _ => 0) +
    (match s.status 1 with | .prep _ => 1 | _ => 0)

/-- Well-founded ordering `≪` on `FaaBoundedState` induced by `faaBoundedStutterRank`. -/
def faaBoundedLt (s₁ s₂ : FaaBoundedState) : Prop :=
  faaBoundedStutterRank s₁ < faaBoundedStutterRank s₂

/-- `(faaBoundedRel, faaBoundedLt)` is a progressive `(C ∪ R)`-forward simulation from
`faaBoundedObj` to `faaAbstractObj` with genuine stuttering on `prepStep`. -/
theorem faaBounded_isProgressiveForwardSimulation :
    IsProgressiveForwardSimulation faaBoundedObj faaAbstractObj faaBoundedRel faaBoundedLt where
  wf := InvImage.wf faaBoundedStutterRank wellFounded_lt
  init_rel := ⟨rfl, fun _ ↦ trivial⟩
  step s₁ s₂ hF a s₁' htr := by
    rcases hF with ⟨hval, hth⟩
    cases a with
    | inl act =>
      cases act with
      | prepStep t =>
        rcases htr with ⟨k, hst, rfl⟩
        refine ⟨[], s₂, rfl, Cslib.LTS.MTr.refl, ⟨hval, ?_⟩, ?_⟩
        · intro t'
          by_cases ht : t' = t
          · subst t'
            have h0 := hth t
            rw [hst] at h0
            simp only [Function.update_self]
            cases hs2 : s₂.status t <;> simp_all [faaBoundedThreadRel]
          · simp only [Function.update_of_ne ht]
            exact hth t'
        · intro _
          dsimp only [faaBoundedLt, faaBoundedStutterRank]
          rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
          · simp only [Function.update_self,
              Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), hst]
            omega
          · simp only [Function.update_self,
              Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), hst]
            omega
      | commit t =>
        rcases htr with ⟨k, hst, rfl⟩
        have h0 := hth t
        rw [hst] at h0
        have hs2t : s₂.status t = .pending k := by
          cases hs2 : s₂.status t <;> simp_all [faaBoundedThreadRel]
        let s₂' : FaaAbsState := ⟨s₂.val + k, Function.update s₂.status t (.readyRet s₂.val)⟩
        refine ⟨[.inl (.doFaa t)], s₂', rfl,
          Cslib.LTS.MTr.single _ ⟨k, hs2t, rfl⟩, ⟨?_, ?_⟩, ?_⟩
        · dsimp only [s₂']; rw [hval]
        · intro t'
          dsimp only [s₂']
          by_cases ht : t' = t
          · subst ht
            simp only [Function.update_self, faaBoundedThreadRel, hval]
          · simp only [Function.update_of_ne ht]
            exact hth t'
        · intro hnil; cases hnil
    | inr cr =>
      cases cr with
      | inl c =>
        rcases c with ⟨t, k⟩
        rcases htr with ⟨hst, rfl⟩
        have h0 := hth t
        rw [hst] at h0
        have hs2t : s₂.status t = .idle := by
          cases hs2 : s₂.status t <;> simp_all [faaBoundedThreadRel]
        let s₂' : FaaAbsState := ⟨s₂.val, Function.update s₂.status t (.pending k)⟩
        refine ⟨[.inr (.inl (t, k))], s₂', rfl,
          Cslib.LTS.MTr.single _ ⟨hs2t, rfl⟩, ⟨hval, ?_⟩, ?_⟩
        · intro t'
          dsimp only [s₂']
          by_cases ht : t' = t
          · subst ht; simp only [Function.update_self, faaBoundedThreadRel]
          · simp only [Function.update_of_ne ht]; exact hth t'
        · intro hnil; cases hnil
      | inr r =>
        rcases r with ⟨t, n⟩
        rcases htr with ⟨hst, rfl⟩
        have h0 := hth t
        rw [hst] at h0
        have hs2t : s₂.status t = .readyRet n := by
          cases hs2 : s₂.status t <;> simp_all [faaBoundedThreadRel]
        let s₂' : FaaAbsState := ⟨s₂.val, Function.update s₂.status t .done⟩
        refine ⟨[.inr (.inr (t, n))], s₂', rfl,
          Cslib.LTS.MTr.single _ ⟨hs2t, rfl⟩, ⟨hval, ?_⟩, ?_⟩
        · intro t'
          dsimp only [s₂']
          by_cases ht : t' = t
          · subst ht; simp only [Function.update_self, faaBoundedThreadRel]
          · simp only [Function.update_of_ne ht]; exact hth t'
        · intro hnil; cases hnil

/-- Corollary of Theorem `lem:progforward`: `faaBoundedObj` strongly observationally refines
`faaAbstractObj`. -/
theorem faaBounded_strongObsRefines.{uP, vP} :
    StrongObsRefines.{uP, vP} faaBoundedObj faaAbstractObj :=
  strongObsRefines_of_progressiveForwardSimulation
    faaBoundedObj_isDeterministic faaAbstractObj_isDeterministic
    faaBounded_isProgressiveForwardSimulation

/-- Concrete terminating + idling action schedule for `faaClientProg (fun _ ↦ 1) × faaBoundedObj`
exercising both threads, stuttering `prepStep` actions, commits, returns, assignments, and
`idle`. -/
private def faaBoundedAct (n : ℕ) : ProdAct FaaProgAct FaaBoundedInt FaaCall FaaRet :=
  match n with
  | 0 => .cr (.inl (0, 1))
  | 1 => .obj (.prepStep 0)
  | 2 => .obj (.commit 0)
  | 3 => .cr (.inr (0, 0))
  | 4 => .prog (.assign 0 0)
  | 5 => .cr (.inl (1, 1))
  | 6 => .obj (.prepStep 1)
  | 7 => .obj (.commit 1)
  | 8 => .cr (.inr (1, 1))
  | 9 => .prog (.assign 1 1)
  | _ => .prog .idle

/-- Concrete deterministic scheduler on `faaClientProg (fun _ ↦ 1) × faaBoundedObj`. -/
def faaBoundedSched : Scheduler (ProdAct FaaProgAct FaaBoundedInt FaaCall FaaRet) :=
  fun σ ↦ {faaBoundedAct σ.length}

/-- Exact state reached after `n` steps of `faaBoundedAct`. -/
private def faaBoundedExecState (n : ℕ) : (Fin 2 → FaaProgThread) × FaaBoundedState :=
  match n with
  | 0 => (fun _ ↦ .start, ⟨0, fun _ ↦ .idle⟩)
  | 1 => (fun t ↦ if t = 0 then .waiting else .start,
      ⟨0, fun t ↦ if t = 0 then .prep 1 else .idle⟩)
  | 2 => (fun t ↦ if t = 0 then .waiting else .start,
      ⟨0, fun t ↦ if t = 0 then .armed 1 else .idle⟩)
  | 3 => (fun t ↦ if t = 0 then .waiting else .start,
      ⟨1, fun t ↦ if t = 0 then .readyRet 0 else .idle⟩)
  | 4 => (fun t ↦ if t = 0 then .gotRet 0 else .start,
      ⟨1, fun t ↦ if t = 0 then .done else .idle⟩)
  | 5 => (fun t ↦ if t = 0 then .finished else .start,
      ⟨1, fun t ↦ if t = 0 then .done else .idle⟩)
  | 6 => (fun t ↦ if t = 0 then .finished else .waiting,
      ⟨1, fun t ↦ if t = 0 then .done else .prep 1⟩)
  | 7 => (fun t ↦ if t = 0 then .finished else .waiting,
      ⟨1, fun t ↦ if t = 0 then .done else .armed 1⟩)
  | 8 => (fun t ↦ if t = 0 then .finished else .waiting,
      ⟨2, fun t ↦ if t = 0 then .done else .readyRet 1⟩)
  | 9 => (fun t ↦ if t = 0 then .finished else .gotRet 1,
      ⟨2, fun _ ↦ .done⟩)
  | _ => (fun _ ↦ .finished, ⟨2, fun _ ↦ .done⟩)

/-- Every step of `faaBoundedAct` is a valid transition of `faaClientProg (fun _ ↦ 1) ×
faaBoundedObj`. -/
private theorem faaBoundedExecState_step (n : ℕ) :
    (syncProd (faaClientProg (fun _ ↦ 1)) faaBoundedObj).Tr
      (faaBoundedExecState n) (faaBoundedAct n) (faaBoundedExecState (n + 1)) := by
  match n with
  | 0 =>
    rw [faaBoundedAct, syncProd_tr_cr]
    refine ⟨⟨rfl, rfl, ?_⟩, ⟨rfl, ?_⟩⟩
    · funext t; fin_cases t <;> rfl
    · ext t <;> try rfl
      fin_cases t <;> rfl
  | 1 =>
    rw [faaBoundedAct, syncProd_tr_obj]
    refine ⟨rfl, ⟨1, rfl, ?_⟩⟩
    ext t <;> try rfl
    fin_cases t <;> rfl
  | 2 =>
    rw [faaBoundedAct, syncProd_tr_obj]
    refine ⟨rfl, ⟨1, rfl, ?_⟩⟩
    ext t <;> try rfl
    fin_cases t <;> rfl
  | 3 =>
    rw [faaBoundedAct, syncProd_tr_cr]
    refine ⟨⟨rfl, ?_⟩, ⟨rfl, ?_⟩⟩
    · funext t; fin_cases t <;> rfl
    · ext t <;> try rfl
      fin_cases t <;> rfl
  | 4 =>
    rw [faaBoundedAct, syncProd_tr_prog]
    refine ⟨⟨rfl, ?_⟩, rfl⟩
    funext t; fin_cases t <;> rfl
  | 5 =>
    rw [faaBoundedAct, syncProd_tr_cr]
    refine ⟨⟨rfl, rfl, ?_⟩, ⟨rfl, ?_⟩⟩
    · funext t; fin_cases t <;> rfl
    · ext t <;> try rfl
      fin_cases t <;> rfl
  | 6 =>
    rw [faaBoundedAct, syncProd_tr_obj]
    refine ⟨rfl, ⟨1, rfl, ?_⟩⟩
    ext t <;> try rfl
    fin_cases t <;> rfl
  | 7 =>
    rw [faaBoundedAct, syncProd_tr_obj]
    refine ⟨rfl, ⟨1, rfl, ?_⟩⟩
    ext t <;> try rfl
    fin_cases t <;> rfl
  | 8 =>
    rw [faaBoundedAct, syncProd_tr_cr]
    refine ⟨⟨rfl, ?_⟩, ⟨rfl, ?_⟩⟩
    · funext t; fin_cases t <;> rfl
    · ext t <;> try rfl
      fin_cases t <;> rfl
  | 9 =>
    rw [faaBoundedAct, syncProd_tr_prog]
    refine ⟨⟨rfl, ?_⟩, rfl⟩
    funext t; fin_cases t <;> rfl
  | m + 10 =>
    simp [faaBoundedAct, faaBoundedExecState, faaClientProg]

/-- Joint non-vacuity witness: all hypotheses of the headline refinement theorem and Appendix A
constructions are jointly satisfied on the two-thread concurrent fetch-and-add system
`(faaClientProg (fun _ ↦ 1), faaBoundedObj, faaAbstractObj, faaBoundedSched)` with genuine
stuttering steps. -/
theorem faaBounded_joint_nonvacuity :
    (faaClientProg (fun _ ↦ 1)).IsDeterministic ∧
    faaBoundedObj.IsDeterministic ∧
    faaAbstractObj.IsDeterministic ∧
    IsProgressiveForwardSimulation faaBoundedObj faaAbstractObj faaBoundedRel faaBoundedLt ∧
    IsDeterministicScheduler faaBoundedSched ∧
    IsAdmitted (syncProd (faaClientProg (fun _ ↦ 1)) faaBoundedObj) faaBoundedSched := by
  refine ⟨faaClientProg_isDeterministic _, faaBoundedObj_isDeterministic,
    faaAbstractObj_isDeterministic, faaBounded_isProgressiveForwardSimulation, ?_, ?_⟩
  · rw [isDeterministicScheduler_iff]
    intro σ
    right
    exact ⟨faaBoundedAct σ.length, rfl⟩
  · rw [isAdmitted_iff]
    intro σ s hm hcons
    have hprefix : ∀ k ≤ σ.length,
        (syncProd (faaClientProg (fun _ ↦ 1)) faaBoundedObj).toLTS.MTr
          (syncProd (faaClientProg (fun _ ↦ 1)) faaBoundedObj).init (σ.take k)
          (faaBoundedExecState k) := by
      intro k
      induction k with
      | zero => intro _; rw [syncProd_init]; exact Cslib.LTS.MTr.refl
      | succ k ih =>
        intro hk
        have hlt : k < σ.length := Nat.lt_of_succ_le hk
        have hak : σ[k] = faaBoundedAct k := by
          have hc := (isConsistent_fin_iff faaBoundedSched σ).mp hcons k hlt
          simp only [faaBoundedSched, List.length_take, Nat.min_eq_left (Nat.le_of_lt hlt),
            Set.mem_singleton_iff] at hc
          exact hc
        rw [List.take_succ_eq_append_getElem hlt, hak]
        exact (ih (Nat.le_of_succ_le hk)).stepR _ (faaBoundedExecState_step k)
    have hm' : (syncProd (faaClientProg (fun _ ↦ 1)) faaBoundedObj).toLTS.MTr
        (syncProd (faaClientProg (fun _ ↦ 1)) faaBoundedObj).init σ
        (faaBoundedExecState σ.length) := by
      simpa using hprefix σ.length (Nat.le_refl _)
    have hsEq : s = faaBoundedExecState σ.length :=
      (PointedLTS.isDeterministic_iff _).mp
        (syncProd_isDeterministic (faaClientProg_isDeterministic _) faaBoundedObj_isDeterministic)
        σ s _ hm hm'
    refine ⟨⟨faaBoundedAct σ.length, Set.mem_singleton _⟩, ?_⟩
    intro a ha
    rw [faaBoundedSched, Set.mem_singleton_iff] at ha
    rw [ha, hsEq]
    exact ⟨faaBoundedExecState (σ.length + 1), faaBoundedExecState_step σ.length⟩

end Papers.arxiv_2107_14509

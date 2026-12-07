module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thanh-Hai Tran, Igor Konnov, Josef Widder,
   "A case study on parametric verification of failure detectors", arXiv:2112.08826,
   https://arxiv.org/abs/2112.08826, DOI: https://doi.org/10.46298/lmcs-19(1:17)2023. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.Disjoint

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Set.Image
import Mathlib.Data.Set.Insert

/-!
# Symmetric Point-to-Point Process Model, Sub-Rounds, Partial Synchrony, and Symmetry

This module formalizes the process template, global distributed system semantics, age-tagged
partial synchrony constraints, and index-permutation / transposition symmetry lemmas for
symmetric point-to-point algorithms (`arXiv:2112.08826v1`), proved under standard Lean axioms.

## Main declarations

- `SymPointToPointAlg`, `IsWellFormedLoc`, `TemplateState`, `templateInit`, `TemplateTrans`,
  `TemplateStep`, `TemplateStep.deterministic`: symmetric point-to-point algorithms, process
  template states, transitions, and determinism.
- `GlobalConfig`, `UntimedConfig`, `TimedConfig`, `globalInit`, `ProcEnabled`, `FrozenS`,
  `FrozenR`, `FrozenC`, `SendingPred`, `ReceivingPred`, `SubroundTag`, `SchedStepU`, `SndStepU`,
  `RcvStepU`, `CompStep`, `UntimedInternalStep`, `UntimedRoundStep`, `IsUntimedSubroundRun`,
  `IsSyncSubroundRun`, `IsAsyncSubroundRun`: untimed sub-round and round transition semantics.
- `SndStepLiteral`, `RcvStepLiteral`, `CompStepLiteral`, `sndStepLiteral_iff_sndStepU`,
  `exists_rcvStepLiteral_deadlock`, `exists_compStepLiteral_not_stutter_refl`,
  `exists_compStepLiteral_proj_fails`: exact comparison and errata counterexamples for the
  literal biconditional sub-round specifications.
- `detagMsgs`, `incBufAges`, `SendingPredT`, `ReceivingPredT`, `SchedStepT`, `SndStepT`,
  `RcvStepT`, `CompStepT`, `TimedInternalStep`, `TimedRoundStep`, `IsTimedSubroundRun`,
  `HoldsPS1`, `HoldsPS2`: age-tagged partial synchrony semantics.
- `localPerm`, `rcvTransPerm`, `transPerm`, `globalPerm`, `symProcTemp`, `symGlobalSys_untimed`,
  `symGlobalSys_timed`: general permutation and transposition actions on template states, receive
  transitions, global configurations, and runs, establishing the symmetry lemmas for both untimed
  and age-tagged global systems.

## Source correspondence

- `netys20/models.tex` Section 3.1: `SymPointToPointAlg`, `TemplateState`, `templateInit`,
  `TemplateTrans`, `TemplateStep`, `TemplateStep.deterministic`.
- `netys20/models.tex` Section 3.2: `GlobalConfig`, `UntimedConfig`, `globalInit`,
  `ProcEnabled`, `FrozenS`, `FrozenR`, `SendingPred`, `ReceivingPred`, `SchedStepU`, `SndStepU`,
  `RcvStepU`, `CompStep`, `UntimedInternalStep`, `UntimedRoundStep`, `IsUntimedSubroundRun`,
  `IsSyncSubroundRun`, `IsAsyncSubroundRun`.
- `netys20/models.tex` Section 3.3: `TimedConfig`, `detagMsgs`, `incBufAges`, `SendingPredT`,
  `ReceivingPredT`, `SchedStepT`, `SndStepT`, `RcvStepT`, `CompStepT`, `TimedInternalStep`,
  `TimedRoundStep`, `IsTimedSubroundRun`, `HoldsPS1`, `HoldsPS2`.
- `netys20/trans_template.tex`, `netys20/cutoffswithtranspositions.tex` Section 4.1, and
  `netys20/netys20-appendix.tex` Sections 5.1–5.2: `localPerm`, `globalPerm`, `rcvTransPerm`,
  `symProcTemp`, `symGlobalSys_untimed`, and `symGlobalSys_timed`.

## Formalization Notes

In `netys20/models.tex` Section 3.2, the literal biconditional formulas for `Rcv` and `Comp`
(`RcvStepLiteral` and `CompStepLiteral`) conflict with `\begin{rem}` on global stuttering
(allowing `κ = κ'` when no enabled process moves) and with index projection in Sections 4.2 and
5.3 (`exists_rcvStepLiteral_deadlock`, `exists_compStepLiteral_not_stutter_refl`,
`exists_compStepLiteral_proj_fails`), whereas the one-way guarded rules `RcvStepU` and `CompStep`
satisfy both stuttering and index projection while agreeing with the biconditional form on `Snd`
(`sndStepLiteral_iff_sndStepU`).
-/

@[expose] public section

namespace Papers.arxiv_2112_08826

section ProcessTemplate

/-- A symmetric point-to-point algorithm parameterized by location type `Loc`, message type
`Msg`, and local variable type `D`. -/
@[ext]
structure SymPointToPointAlg (Loc Msg D : Type*) where
  /-- Locations in which a process executes send actions. -/
  locSnd : Set Loc
  /-- Locations in which a process executes receive actions. -/
  locRcv : Set Loc
  /-- Locations in which a process executes purely local computation. -/
  locComp : Set Loc
  /-- Special crash location. -/
  locCrash : Loc
  /-- Initial location of every process. -/
  locInit : Loc
  /-- Initial local datum for every tracked peer index. -/
  datumInit : D
  /-- Deterministic location transition function. -/
  nextLoc : Loc → Loc
  /-- Message generator returning at most a singleton set at a location. -/
  genMsg : Loc → Set Msg
  /-- Deterministic local variable update from location, delivered messages, and old datum. -/
  nextVal : Loc → Set Msg → D → D

variable {Loc Msg D : Type*}

/-- Partition condition on the location space of a symmetric point-to-point algorithm:
`Loc` is covered by `locSnd ∪ locRcv ∪ locComp ∪ {locCrash}`, the three active sets are
pairwise disjoint, and `locCrash` lies outside all three active sets. -/
def IsWellFormedLoc (A : SymPointToPointAlg Loc Msg D) : Prop :=
  A.locSnd ∪ A.locRcv ∪ A.locComp ∪ {A.locCrash} = Set.univ ∧
    Disjoint A.locSnd A.locRcv ∧ Disjoint A.locSnd A.locComp ∧ Disjoint A.locRcv A.locComp ∧
    A.locCrash ∉ A.locSnd ∧ A.locCrash ∉ A.locRcv ∧ A.locCrash ∉ A.locComp

/-- Unfolding definition of `IsWellFormedLoc`. -/
theorem isWellFormedLoc_def (A : SymPointToPointAlg Loc Msg D) :
    IsWellFormedLoc A ↔
      A.locSnd ∪ A.locRcv ∪ A.locComp ∪ {A.locCrash} = Set.univ ∧
        Disjoint A.locSnd A.locRcv ∧ Disjoint A.locSnd A.locComp ∧
        Disjoint A.locRcv A.locComp ∧
        A.locCrash ∉ A.locSnd ∧ A.locCrash ∉ A.locRcv ∧ A.locCrash ∉ A.locComp := Iff.rfl

/-- Local state of an `N`-process template instance, recording program counter `pc`,
received message boxes `rcvd`, and local variables `lvar`. -/
@[ext]
structure TemplateState (Loc Msg D : Type*) (N : ℕ) where
  /-- Program counter location. -/
  pc : Loc
  /-- Messages received from each process `i : Fin N`. -/
  rcvd : Fin N → Set Msg
  /-- Local variable associated with each process `i : Fin N`. -/
  lvar : Fin N → D

/-- Initial template state for `N` processes. -/
def templateInit (A : SymPointToPointAlg Loc Msg D) (N : ℕ) : TemplateState Loc Msg D N where
  pc := A.locInit
  rcvd := fun _ ↦ ∅
  lvar := fun _ ↦ A.datumInit

@[simp]
theorem templateInit_pc (A : SymPointToPointAlg Loc Msg D) (N : ℕ) :
    (templateInit A N).pc = A.locInit := rfl

@[simp]
theorem templateInit_rcvd (A : SymPointToPointAlg Loc Msg D) (N : ℕ) (i : Fin N) :
    (templateInit A N).rcvd i = ∅ := rfl

@[simp]
theorem templateInit_lvar (A : SymPointToPointAlg Loc Msg D) (N : ℕ) (i : Fin N) :
    (templateInit A N).lvar i = A.datumInit := rfl

/-- Transition labels of the `N`-process template. -/
inductive TemplateTrans (Msg : Type*) (N : ℕ) where
  /-- Broadcast message `m` to all processes. -/
  | csnd (m : Msg)
  /-- Receive message sets `S i` from each process `i : Fin N`. -/
  | crcv (S : Fin N → Set Msg)
  /-- Purely local computation step. -/
  | comp
  /-- Crash step moving `pc` to `locCrash`. -/
  | crash
  /-- Stuttering step leaving the template state unchanged. -/
  | stutter

/-- Transition relation of the `N`-process template for algorithm `A`. -/
def TemplateStep (A : SymPointToPointAlg Loc Msg D) {N : ℕ}
    (ρ : TemplateState Loc Msg D N) (tr : TemplateTrans Msg N)
    (ρ' : TemplateState Loc Msg D N) : Prop :=
  match tr with
  | .csnd m =>
    ρ.pc ∈ A.locSnd ∧ ρ'.pc = A.nextLoc ρ.pc ∧ {m} = A.genMsg ρ.pc ∧
      (∀ i, ρ.rcvd i = ρ'.rcvd i) ∧ (∀ i, ρ'.lvar i = A.nextVal ρ.pc ∅ (ρ.lvar i))
  | .crcv S =>
    ρ.pc ∈ A.locRcv ∧ ρ'.pc = A.nextLoc ρ.pc ∧ ∅ = A.genMsg ρ.pc ∧
      (∀ i, ρ'.rcvd i = ρ.rcvd i ∪ S i) ∧ (∀ i, ρ'.lvar i = A.nextVal ρ.pc (S i) (ρ.lvar i))
  | .comp =>
    ρ.pc ∈ A.locComp ∧ ρ'.pc = A.nextLoc ρ.pc ∧ ∅ = A.genMsg ρ.pc ∧
      (∀ i, ρ'.rcvd i = ρ.rcvd i) ∧ (∀ i, ρ'.lvar i = A.nextVal ρ.pc ∅ (ρ.lvar i))
  | .crash =>
    ρ.pc ≠ A.locCrash ∧ ρ'.pc = A.locCrash ∧
      (∀ i, ρ.rcvd i = ρ'.rcvd i ∧ ρ.lvar i = ρ'.lvar i)
  | .stutter => ρ = ρ'

@[simp]
theorem templateStep_csnd_iff (A : SymPointToPointAlg Loc Msg D) {N : ℕ}
    (ρ ρ' : TemplateState Loc Msg D N) (m : Msg) :
    TemplateStep A ρ (.csnd m) ρ' ↔
      ρ.pc ∈ A.locSnd ∧ ρ'.pc = A.nextLoc ρ.pc ∧ {m} = A.genMsg ρ.pc ∧
        (∀ i, ρ.rcvd i = ρ'.rcvd i) ∧ (∀ i, ρ'.lvar i = A.nextVal ρ.pc ∅ (ρ.lvar i)) := Iff.rfl

@[simp]
theorem templateStep_crcv_iff (A : SymPointToPointAlg Loc Msg D) {N : ℕ}
    (ρ ρ' : TemplateState Loc Msg D N) (S : Fin N → Set Msg) :
    TemplateStep A ρ (.crcv S) ρ' ↔
      ρ.pc ∈ A.locRcv ∧ ρ'.pc = A.nextLoc ρ.pc ∧ ∅ = A.genMsg ρ.pc ∧
        (∀ i, ρ'.rcvd i = ρ.rcvd i ∪ S i) ∧
        (∀ i, ρ'.lvar i = A.nextVal ρ.pc (S i) (ρ.lvar i)) := Iff.rfl

@[simp]
theorem templateStep_comp_iff (A : SymPointToPointAlg Loc Msg D) {N : ℕ}
    (ρ ρ' : TemplateState Loc Msg D N) :
    TemplateStep A ρ .comp ρ' ↔
      ρ.pc ∈ A.locComp ∧ ρ'.pc = A.nextLoc ρ.pc ∧ ∅ = A.genMsg ρ.pc ∧
        (∀ i, ρ'.rcvd i = ρ.rcvd i) ∧ (∀ i, ρ'.lvar i = A.nextVal ρ.pc ∅ (ρ.lvar i)) := Iff.rfl

@[simp]
theorem templateStep_crash_iff (A : SymPointToPointAlg Loc Msg D) {N : ℕ}
    (ρ ρ' : TemplateState Loc Msg D N) :
    TemplateStep A ρ .crash ρ' ↔
      ρ.pc ≠ A.locCrash ∧ ρ'.pc = A.locCrash ∧
        (∀ i, ρ.rcvd i = ρ'.rcvd i ∧ ρ.lvar i = ρ'.lvar i) := Iff.rfl

@[simp]
theorem templateStep_stutter_iff (A : SymPointToPointAlg Loc Msg D) {N : ℕ}
    (ρ ρ' : TemplateState Loc Msg D N) :
    TemplateStep A ρ .stutter ρ' ↔ ρ = ρ' := Iff.rfl

/-- Determinism of the template transition relation: for a fixed starting state `ρ` and
transition `tr`, there is at most one post-state `ρ'`. -/
theorem TemplateStep.deterministic {A : SymPointToPointAlg Loc Msg D} {N : ℕ}
    {ρ ρ₁ ρ₂ : TemplateState Loc Msg D N} {tr : TemplateTrans Msg N}
    (h₁ : TemplateStep A ρ tr ρ₁) (h₂ : TemplateStep A ρ tr ρ₂) : ρ₁ = ρ₂ := by
  cases tr with
  | csnd m =>
    rcases h₁ with ⟨_, hpc₁, _, hrcvd₁, hlvar₁⟩
    rcases h₂ with ⟨_, hpc₂, _, hrcvd₂, hlvar₂⟩
    ext i
    · rw [hpc₁, hpc₂]
    · rw [← hrcvd₁ i, ← hrcvd₂ i]
    · rw [hlvar₁ i, hlvar₂ i]
  | crcv S =>
    rcases h₁ with ⟨_, hpc₁, _, hrcvd₁, hlvar₁⟩
    rcases h₂ with ⟨_, hpc₂, _, hrcvd₂, hlvar₂⟩
    ext i
    · rw [hpc₁, hpc₂]
    · rw [hrcvd₁ i, hrcvd₂ i]
    · rw [hlvar₁ i, hlvar₂ i]
  | comp =>
    rcases h₁ with ⟨_, hpc₁, _, hrcvd₁, hlvar₁⟩
    rcases h₂ with ⟨_, hpc₂, _, hrcvd₂, hlvar₂⟩
    ext i
    · rw [hpc₁, hpc₂]
    · rw [hrcvd₁ i, hrcvd₂ i]
    · rw [hlvar₁ i, hlvar₂ i]
  | crash =>
    rcases h₁ with ⟨_, hpc₁, hrest₁⟩
    rcases h₂ with ⟨_, hpc₂, hrest₂⟩
    ext i
    · rw [hpc₁, hpc₂]
    · rw [← (hrest₁ i).1, ← (hrest₂ i).1]
    · rw [← (hrest₁ i).2, ← (hrest₂ i).2]
  | stutter =>
    rw [templateStep_stutter_iff] at h₁ h₂
    exact h₁.symm.trans h₂

end ProcessTemplate

section GlobalUntimedModel

/-- Global configuration of an `N`-process system with local template states `lstate`,
point-to-point buffers `buf` storing elements of `BufElem`, and activation flags `active`. -/
@[ext]
structure GlobalConfig (Loc Msg BufElem D : Type*) (N : ℕ) where
  /-- Local template state of each process `i : Fin N`. -/
  lstate : Fin N → TemplateState Loc Msg D N
  /-- Point-to-point buffer from sender `s` to receiver `r`. -/
  buf : Fin N → Fin N → Set BufElem
  /-- Control flag recording whether process `i` can take a step in the current round. -/
  active : Fin N → Bool

/-- Global configurations for the untimed model, storing bare messages in buffers. -/
abbrev UntimedConfig (Loc Msg D : Type*) (N : ℕ) := GlobalConfig Loc Msg Msg D N

/-- Global configurations for the age-tagged partially synchronous model. -/
abbrev TimedConfig (Loc Msg D : Type*) (N : ℕ) := GlobalConfig Loc Msg (Msg × ℕ) D N

variable {Loc Msg BufElem D : Type*} {N : ℕ}

/-- Initial global configuration for algorithm `A` and `N` processes. -/
def globalInit (A : SymPointToPointAlg Loc Msg D) (N : ℕ) :
    GlobalConfig Loc Msg BufElem D N where
  lstate := fun _ ↦ templateInit A N
  buf := fun _ _ ↦ ∅
  active := fun _ ↦ false

@[simp]
theorem globalInit_lstate (A : SymPointToPointAlg Loc Msg D) (N : ℕ) (i : Fin N) :
    (globalInit (BufElem := BufElem) A N).lstate i = templateInit A N := rfl

@[simp]
theorem globalInit_buf (A : SymPointToPointAlg Loc Msg D) (N : ℕ) (s r : Fin N) :
    (globalInit (BufElem := BufElem) A N).buf s r = ∅ := rfl

@[simp]
theorem globalInit_active (A : SymPointToPointAlg Loc Msg D) (N : ℕ) (i : Fin N) :
    (globalInit (BufElem := BufElem) A N).active i = false := rfl

/-- Predicate `Enabled(κ, i, L)`: process `i` is active in `κ` and its location lies in `L`. -/
def ProcEnabled (κ : GlobalConfig Loc Msg BufElem D N) (i : Fin N) (L : Set Loc) : Prop :=
  κ.active i = true ∧ (κ.lstate i).pc ∈ L

theorem procEnabled_def (κ : GlobalConfig Loc Msg BufElem D N) (i : Fin N) (L : Set Loc) :
    ProcEnabled κ i L ↔ κ.active i = true ∧ (κ.lstate i).pc ∈ L := Iff.rfl

/-- Freeze predicate for sub-round `Send`: process `i` stutters, keeps its `active` flag,
and preserves all outgoing buffers `buf i r`. -/
def FrozenS (A : SymPointToPointAlg Loc Msg D)
    (κ κ' : GlobalConfig Loc Msg BufElem D N) (i : Fin N) : Prop :=
  TemplateStep A (κ.lstate i) .stutter (κ'.lstate i) ∧
    κ.active i = κ'.active i ∧ ∀ r, κ.buf i r = κ'.buf i r

/-- Freeze predicate for sub-round `Receive`: process `i` stutters, keeps its `active` flag,
and preserves all incoming buffers `buf s i`. -/
def FrozenR (A : SymPointToPointAlg Loc Msg D)
    (κ κ' : GlobalConfig Loc Msg BufElem D N) (i : Fin N) : Prop :=
  TemplateStep A (κ.lstate i) .stutter (κ'.lstate i) ∧
    κ.active i = κ'.active i ∧ ∀ s, κ.buf s i = κ'.buf s i

/-- Freeze predicate for sub-round `Comp`: process `i` stutters, keeps its `active` flag,
and all buffers are preserved. -/
def FrozenC (A : SymPointToPointAlg Loc Msg D)
    (κ κ' : GlobalConfig Loc Msg BufElem D N) (i : Fin N) : Prop :=
  TemplateStep A (κ.lstate i) .stutter (κ'.lstate i) ∧
    κ.active i = κ'.active i ∧ ∀ s r, κ.buf s r = κ'.buf s r

/-- Untimed send predicate `Sending(κ, κ', i, m)`: `m` is fresh in all outgoing buffers from
`i`, added to every outgoing buffer `buf i r`, and `i` executes `.csnd m`. -/
def SendingPred (A : SymPointToPointAlg Loc Msg D)
    (κ κ' : UntimedConfig Loc Msg D N) (i : Fin N) (m : Msg) : Prop :=
  (∀ r, m ∉ κ.buf i r) ∧ (∀ r, κ'.buf i r = {m} ∪ κ.buf i r) ∧
    TemplateStep A (κ.lstate i) (.csnd m) (κ'.lstate i)

/-- Untimed receive predicate `Receiving(κ, κ', i, S)`: delivered sets `S s` are removed from
incoming buffers `buf s i` and process `i` executes `.crcv S`. -/
def ReceivingPred (A : SymPointToPointAlg Loc Msg D)
    (κ κ' : UntimedConfig Loc Msg D N) (i : Fin N) (S : Fin N → Set Msg) : Prop :=
  (∀ s, S s ∩ κ'.buf s i = ∅) ∧ (∀ s, κ'.buf s i ∪ S s = κ.buf s i) ∧
    TemplateStep A (κ.lstate i) (.crcv S) (κ'.lstate i)

/-- Tags identifying the four internal sub-rounds of a global round. -/
inductive SubroundTag where
  | sched
  | snd
  | rcv
  | comp
  deriving DecidableEq, Repr

/-- Untimed `Schedule` sub-round step `κ →Sched κ'`. -/
def SchedStepU (A : SymPointToPointAlg Loc Msg D) (κ κ' : UntimedConfig Loc Msg D N) : Prop :=
  (∀ i, κ.active i = false) ∧
    (∀ i, TemplateStep A (κ.lstate i) .stutter (κ'.lstate i) ∨
      TemplateStep A (κ.lstate i) .crash (κ'.lstate i)) ∧
    (∀ i, (κ'.lstate i).pc = A.locCrash → κ'.active i = false) ∧
    (∀ s r, (κ'.lstate r).pc ≠ A.locCrash → κ.buf s r = κ'.buf s r) ∧
    (∀ r, (κ'.lstate r).pc = A.locCrash → ∀ s, κ'.buf s r = ∅)

/-- Untimed `Send` sub-round step `κ →Snd κ'`. -/
def SndStepU (A : SymPointToPointAlg Loc Msg D) (κ κ' : UntimedConfig Loc Msg D N) : Prop :=
  (∀ i, ¬ ProcEnabled κ i A.locSnd → FrozenS A κ κ' i) ∧
    (∀ i, ProcEnabled κ i A.locSnd → (∃ m, SendingPred A κ κ' i m) ∧ κ'.active i = false)

/-- Untimed `Receive` sub-round step `κ →Rcv κ'`. -/
def RcvStepU (A : SymPointToPointAlg Loc Msg D) (κ κ' : UntimedConfig Loc Msg D N) : Prop :=
  (∀ i, ¬ ProcEnabled κ i A.locRcv → FrozenR A κ κ' i) ∧
    (∀ i, ProcEnabled κ i A.locRcv → (∃ S, ReceivingPred A κ κ' i S) ∧ κ'.active i = false)

/-- `Computation` sub-round step `κ →Comp κ'`, polymorphic over buffer element type `BufElem`. -/
def CompStep (A : SymPointToPointAlg Loc Msg D)
    (κ κ' : GlobalConfig Loc Msg BufElem D N) : Prop :=
  (∀ i, ProcEnabled κ i A.locComp →
    TemplateStep A (κ.lstate i) .comp (κ'.lstate i) ∧ κ'.active i = false) ∧
    (∀ i, ¬ ProcEnabled κ i A.locComp →
      TemplateStep A (κ.lstate i) .stutter (κ'.lstate i) ∧ κ'.active i = κ.active i) ∧
    (∀ s r, κ.buf s r = κ'.buf s r)

/-- Untimed `Computation` sub-round step. -/
abbrev CompStepU (A : SymPointToPointAlg Loc Msg D)
    (κ κ' : UntimedConfig Loc Msg D N) : Prop := CompStep A κ κ'

/-- Literal biconditional `Send` sub-round formula from `models.tex` Section 3.2. -/
def SndStepLiteral (A : SymPointToPointAlg Loc Msg D)
    (κ κ' : UntimedConfig Loc Msg D N) : Prop :=
  (∀ i, ¬ ProcEnabled κ i A.locSnd ↔ FrozenS A κ κ' i) ∧
    (∀ i, ProcEnabled κ i A.locSnd ↔ ∃ m, SendingPred A κ κ' i m) ∧
    (∀ i, ProcEnabled κ i A.locSnd → κ'.active i = false)

/-- Literal biconditional `Receive` sub-round formula from `models.tex` Section 3.2. -/
def RcvStepLiteral (A : SymPointToPointAlg Loc Msg D)
    (κ κ' : UntimedConfig Loc Msg D N) : Prop :=
  (∀ i, ¬ ProcEnabled κ i A.locRcv ↔ FrozenR A κ κ' i) ∧
    (∀ i, ProcEnabled κ i A.locRcv ↔ ∃ S, ReceivingPred A κ κ' i S) ∧
    (∀ i, ProcEnabled κ i A.locRcv → κ'.active i = false)

/-- Literal biconditional `Computation` sub-round formula from `models.tex` Section 3.2. -/
def CompStepLiteral (A : SymPointToPointAlg Loc Msg D)
    (κ κ' : UntimedConfig Loc Msg D N) : Prop :=
  (∀ i, ProcEnabled κ i A.locComp ↔ TemplateStep A (κ.lstate i) .comp (κ'.lstate i)) ∧
    (∀ i, ¬ ProcEnabled κ i A.locComp ↔ TemplateStep A (κ.lstate i) .stutter (κ'.lstate i)) ∧
    (∀ s r, κ.buf s r = κ'.buf s r) ∧
    (∀ i, ProcEnabled κ i A.locComp → κ'.active i = false)

/-- For nonempty process ensembles (`NeZero N`), the literal biconditional `Send` transition is
equivalent to `SndStepU`. -/
theorem sndStepLiteral_iff_sndStepU (A : SymPointToPointAlg Loc Msg D) [NeZero N]
    (κ κ' : UntimedConfig Loc Msg D N) :
    SndStepLiteral A κ κ' ↔ SndStepU A κ κ' := by
  constructor
  · intro ⟨h1, h2, h3⟩
    exact ⟨fun i hi ↦ (h1 i).mp hi, fun i hi ↦ ⟨(h2 i).mp hi, h3 i hi⟩⟩
  · intro ⟨h1, h2⟩
    refine ⟨fun i ↦ ⟨h1 i, fun hfrz hrun ↦ ?_⟩, fun i ↦ ⟨fun hrun ↦ (h2 i hrun).1, ?_⟩, ?_⟩
    · rcases (h2 i hrun).1 with ⟨m, hm1, hm2, _⟩
      have hmem : m ∈ κ'.buf i 0 := by rw [hm2 0]; simp
      rw [← hfrz.2.2 0] at hmem
      exact hm1 0 hmem
    · rintro ⟨m, hm1, hm2, _⟩
      by_contra hnot
      have hmem : m ∈ κ'.buf i 0 := by rw [hm2 0]; simp
      rw [← (h1 i hnot).2.2 0] at hmem
      exact hm1 0 hmem
    · exact fun i hi ↦ (h2 i hi).2

/-- Untimed internal sub-round transition parameterized by `SubroundTag`. -/
def UntimedInternalStep (A : SymPointToPointAlg Loc Msg D)
    (κ : UntimedConfig Loc Msg D N) (tag : SubroundTag)
    (κ' : UntimedConfig Loc Msg D N) : Prop :=
  match tag with
  | .sched => SchedStepU A κ κ'
  | .snd => SndStepU A κ κ'
  | .rcv => RcvStepU A κ κ'
  | .comp => CompStepU A κ κ'

@[simp]
theorem untimedInternalStep_sched (A : SymPointToPointAlg Loc Msg D)
    (κ κ' : UntimedConfig Loc Msg D N) :
    UntimedInternalStep A κ .sched κ' ↔ SchedStepU A κ κ' := Iff.rfl

@[simp]
theorem untimedInternalStep_snd (A : SymPointToPointAlg Loc Msg D)
    (κ κ' : UntimedConfig Loc Msg D N) :
    UntimedInternalStep A κ .snd κ' ↔ SndStepU A κ κ' := Iff.rfl

@[simp]
theorem untimedInternalStep_rcv (A : SymPointToPointAlg Loc Msg D)
    (κ κ' : UntimedConfig Loc Msg D N) :
    UntimedInternalStep A κ .rcv κ' ↔ RcvStepU A κ κ' := Iff.rfl

@[simp]
theorem untimedInternalStep_comp (A : SymPointToPointAlg Loc Msg D)
    (κ κ' : UntimedConfig Loc Msg D N) :
    UntimedInternalStep A κ .comp κ' ↔ CompStepU A κ κ' := Iff.rfl

/-- Untimed global round transition `κ₀ ⇝ κ₄`, composing `Schedule`, `Send`, `Receive`, and
`Computation` internal sub-round transitions. -/
def UntimedRoundStep (A : SymPointToPointAlg Loc Msg D)
    (κ₀ κ₄ : UntimedConfig Loc Msg D N) : Prop :=
  ∃ κ₁ κ₂ κ₃, SchedStepU A κ₀ κ₁ ∧ SndStepU A κ₁ κ₂ ∧ RcvStepU A κ₂ κ₃ ∧ CompStepU A κ₃ κ₄

/-- Any inactive global configuration with empty crashed incoming buffers stutters under all
four untimed internal sub-rounds. -/
theorem untimedInternalStep_refl_of_inactive (A : SymPointToPointAlg Loc Msg D)
    (κ : UntimedConfig Loc Msg D N) (hact : ∀ i, κ.active i = false)
    (hclean : ∀ i, (κ.lstate i).pc = A.locCrash → ∀ s, κ.buf s i = ∅)
    (tag : SubroundTag) : UntimedInternalStep A κ tag κ := by
  cases tag with
  | sched =>
    exact ⟨hact, fun _ ↦ Or.inl rfl, fun i _ ↦ hact i, fun _ _ _ ↦ rfl, hclean⟩
  | snd =>
    exact ⟨fun _ _ ↦ ⟨rfl, rfl, fun _ ↦ rfl⟩,
      fun i hi ↦ False.elim (by simpa [hact i] using hi.1)⟩
  | rcv =>
    exact ⟨fun _ _ ↦ ⟨rfl, rfl, fun _ ↦ rfl⟩,
      fun i hi ↦ False.elim (by simpa [hact i] using hi.1)⟩
  | comp =>
    exact ⟨fun i hi ↦ False.elim (by simpa [hact i] using hi.1),
      fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ rfl⟩

/-- Any inactive global configuration with empty crashed incoming buffers stutters under an
untimed global round transition. -/
theorem untimedRoundStep_refl_of_inactive (A : SymPointToPointAlg Loc Msg D)
    (κ : UntimedConfig Loc Msg D N) (hact : ∀ i, κ.active i = false)
    (hclean : ∀ i, (κ.lstate i).pc = A.locCrash → ∀ s, κ.buf s i = ∅) :
    UntimedRoundStep A κ κ :=
  ⟨κ, κ, κ,
    untimedInternalStep_refl_of_inactive A κ hact hclean .sched,
    untimedInternalStep_refl_of_inactive A κ hact hclean .snd,
    untimedInternalStep_refl_of_inactive A κ hact hclean .rcv,
    untimedInternalStep_refl_of_inactive A κ hact hclean .comp⟩

/-- Admissible alternating untimed sub-round execution sequence starting from `globalInit A N`. -/
def IsUntimedSubroundRun (A : SymPointToPointAlg Loc Msg D)
    (π : ℕ → UntimedConfig Loc Msg D N) : Prop :=
  π 0 = globalInit A N ∧
    ∀ k, SchedStepU A (π (4 * k)) (π (4 * k + 1)) ∧
      SndStepU A (π (4 * k + 1)) (π (4 * k + 2)) ∧
      RcvStepU A (π (4 * k + 2)) (π (4 * k + 3)) ∧
      CompStepU A (π (4 * k + 3)) (π (4 * k + 4))

/-- Synchronous untimed sub-round run: every non-crashed process is activated in every
`Schedule` sub-round. -/
def IsSyncSubroundRun (A : SymPointToPointAlg Loc Msg D)
    (π : ℕ → UntimedConfig Loc Msg D N) : Prop :=
  IsUntimedSubroundRun A π ∧
    ∀ k i, ((π (4 * k + 1)).lstate i).pc ≠ A.locCrash → (π (4 * k + 1)).active i = true

/-- Asynchronous untimed sub-round run: at most one process is activated in every `Schedule`
sub-round. -/
def IsAsyncSubroundRun (A : SymPointToPointAlg Loc Msg D)
    (π : ℕ → UntimedConfig Loc Msg D N) : Prop :=
  IsUntimedSubroundRun A π ∧
    ∀ k i j, (π (4 * k + 1)).active i = true → (π (4 * k + 1)).active j = true → i = j

end GlobalUntimedModel

section LiteralErrataCounterexamples

private def errataAlg : SymPointToPointAlg (Fin 4) (Fin 2) Bool where
  locSnd := {0}
  locRcv := {1}
  locComp := {2}
  locCrash := 3
  locInit := 0
  datumInit := false
  nextLoc l := l
  genMsg _ := ∅
  nextVal l _ d := if l = 2 then true else d

private theorem errataAlg_wellFormed : IsWellFormedLoc errataAlg := by
  refine ⟨?_, ?_, ?_, ?_, by simp [errataAlg], by simp [errataAlg], by simp [errataAlg]⟩
  · ext ⟨v, hv⟩
    simp only [Set.mem_univ, iff_true, Set.mem_union, Set.mem_singleton_iff, errataAlg]
    rcases v with _ | _ | _ | _ | _ <;> simp_all; omega
  · rw [Set.disjoint_iff]; intro x hx; simp [errataAlg] at hx
  · rw [Set.disjoint_iff]; intro x hx; simp [errataAlg] at hx
  · rw [Set.disjoint_iff]; intro x hx; simp [errataAlg] at hx

/-- Erratum witness for `RcvStepLiteral`: on a well-formed non-degenerate algorithm, an
inactive process at a self-looping `locRcv` location has no `RcvStepLiteral` successor at all,
whereas `RcvStepU` allows stuttering `κ' = κ`. -/
theorem exists_rcvStepLiteral_deadlock :
    ∃ (A : SymPointToPointAlg (Fin 4) (Fin 2) Bool) (κ : UntimedConfig (Fin 4) (Fin 2) Bool 2),
      IsWellFormedLoc A ∧ (∀ i, κ.active i = false) ∧ (∀ κ', ¬ RcvStepLiteral A κ κ') ∧
        RcvStepU A κ κ := by
  let ρ : TemplateState (Fin 4) (Fin 2) Bool 2 := ⟨1, fun _ ↦ ∅, fun _ ↦ false⟩
  let κ : UntimedConfig (Fin 4) (Fin 2) Bool 2 := ⟨fun _ ↦ ρ, fun _ _ ↦ ∅, fun _ ↦ false⟩
  refine ⟨errataAlg, κ, errataAlg_wellFormed, fun _ ↦ rfl, ?_, ?_⟩
  · intro κ' ⟨h1, h2, _⟩
    have hnot : ¬ ProcEnabled κ 0 errataAlg.locRcv := by simp [ProcEnabled, κ]
    have hfrz := (h1 0).mp hnot
    have hst : κ.lstate 0 = κ'.lstate 0 := hfrz.1
    have hrecv : ReceivingPred errataAlg κ κ' 0 (fun _ ↦ ∅) := by
      refine ⟨fun _ ↦ by simp, fun s ↦ by simp [← hfrz.2.2 s], ?_⟩
      refine ⟨by simp [κ, ρ, errataAlg], ?_, by simp [κ, ρ, errataAlg],
        fun i ↦ by simp [← hst], fun i ↦ by simp [← hst, κ, ρ, errataAlg]⟩
      simp [← hst, κ, ρ, errataAlg]
    exact hnot ((h2 0).mpr ⟨fun _ ↦ ∅, hrecv⟩)
  · exact untimedInternalStep_refl_of_inactive errataAlg κ (fun _ ↦ rfl)
      (fun _ h _ ↦ by simp [κ, ρ, errataAlg] at h) .rcv

/-- Erratum witness for `CompStepLiteral` vs global stuttering (`models.tex` Section 3.2): on a
well-formed algorithm, a configuration with all processes inactive and non-crashed at `locComp`
fails reflexivity `CompStepLiteral A κ κ`, whereas `CompStepU A κ κ` holds. -/
theorem exists_compStepLiteral_not_stutter_refl :
    ∃ (A : SymPointToPointAlg (Fin 4) (Fin 2) Bool) (κ : UntimedConfig (Fin 4) (Fin 2) Bool 2),
      IsWellFormedLoc A ∧ (∀ i, κ.active i = false) ∧ ¬ CompStepLiteral A κ κ ∧
        CompStepU A κ κ := by
  let ρ : TemplateState (Fin 4) (Fin 2) Bool 2 := ⟨2, fun _ ↦ ∅, fun _ ↦ true⟩
  let κ : UntimedConfig (Fin 4) (Fin 2) Bool 2 := ⟨fun _ ↦ ρ, fun _ _ ↦ ∅, fun _ ↦ false⟩
  refine ⟨errataAlg, κ, errataAlg_wellFormed, fun _ ↦ rfl, ?_, ?_⟩
  · intro ⟨h1, _⟩
    have hcomp : TemplateStep errataAlg (κ.lstate 0) .comp (κ.lstate 0) := by
      simp [κ, ρ, errataAlg]
    have hrun := (h1 0).mpr hcomp
    simp [ProcEnabled, κ] at hrun
  · exact untimedInternalStep_refl_of_inactive errataAlg κ (fun _ ↦ rfl)
      (fun _ h _ ↦ by simp [κ, ρ, errataAlg] at h) .comp

/-- Restriction of a 3-process untimed configuration to `{0, 1}`, used in
`exists_compStepLiteral_proj_fails`. -/
def errataProj2Global {Loc Msg D : Type*} (κ : UntimedConfig Loc Msg D 3) :
    UntimedConfig Loc Msg D 2 where
  lstate i :=
    let ρ := κ.lstate (Fin.castLE (by omega) i)
    ⟨ρ.pc, fun j ↦ ρ.rcvd (Fin.castLE (by omega) j), fun j ↦ ρ.lvar (Fin.castLE (by omega) j)⟩
  buf s r := κ.buf (Fin.castLE (by omega) s) (Fin.castLE (by omega) r)
  active i := κ.active (Fin.castLE (by omega) i)

/-- Erratum witness for `CompStepLiteral` vs index projection: there exists a 3-process
step `CompStepLiteral A κ₀ κ₁` whose `{0, 1}`-projection fails `CompStepLiteral`, whereas
`CompStepU` is preserved by the projection. -/
theorem exists_compStepLiteral_proj_fails :
    ∃ (A : SymPointToPointAlg (Fin 4) (Fin 2) Bool)
      (κ₀ κ₁ : UntimedConfig (Fin 4) (Fin 2) Bool 3),
      IsWellFormedLoc A ∧ CompStepLiteral A κ₀ κ₁ ∧
        ¬ CompStepLiteral A (errataProj2Global κ₀) (errataProj2Global κ₁) ∧
        CompStepU A (errataProj2Global κ₀) (errataProj2Global κ₁) := by
  let ρ : TemplateState (Fin 4) (Fin 2) Bool 3 :=
    ⟨2, fun _ ↦ ∅, fun i ↦ if i.val < 2 then true else false⟩
  let κ : UntimedConfig (Fin 4) (Fin 2) Bool 3 :=
    ⟨fun _ ↦ ρ, fun _ _ ↦ ∅, fun _ ↦ false⟩
  refine ⟨errataAlg, κ, κ, errataAlg_wellFormed, ?_, ?_, ?_⟩
  · refine ⟨fun i ↦ ⟨fun h ↦ by simp [ProcEnabled, κ] at h, fun h ↦ ?_⟩,
      fun i ↦ ⟨fun _ ↦ rfl, fun _ h ↦ by simp [ProcEnabled, κ] at h⟩,
      fun _ _ ↦ rfl, fun i h ↦ by simp [ProcEnabled, κ] at h⟩
    have hv := h.2.2.2.2 2
    simp [κ, ρ, errataAlg] at hv
  · intro ⟨h1, _⟩
    have hcomp : TemplateStep errataAlg ((errataProj2Global κ).lstate 0) .comp
        ((errataProj2Global κ).lstate 0) := by
      refine ⟨by simp [errataProj2Global, κ, ρ, errataAlg],
        by simp [errataProj2Global, κ, ρ, errataAlg],
        by simp [errataProj2Global, κ, ρ, errataAlg], fun _ ↦ rfl, fun i ↦ ?_⟩
      simp [errataProj2Global, κ, ρ, errataAlg]
    have hrun := (h1 0).mpr hcomp
    simp [ProcEnabled, errataProj2Global, κ] at hrun
  · exact untimedInternalStep_refl_of_inactive errataAlg (errataProj2Global κ)
      (fun _ ↦ rfl) (fun _ h _ ↦ by simp [errataProj2Global, κ, ρ, errataAlg] at h) .comp

end LiteralErrataCounterexamples

section TimedPartialSynchronyModel

variable {Loc Msg D : Type*} {N : ℕ}

/-- Detagging function `g : Set (Msg × ℕ) → Set Msg`, stripping message ages. -/
def detagMsgs (S : Set (Msg × ℕ)) : Set Msg := Prod.fst '' S

theorem mem_detagMsgs_of_mem {S : Set (Msg × ℕ)} {m : Msg} {age : ℕ}
    (h : (m, age) ∈ S) : m ∈ detagMsgs S := ⟨(m, age), h, rfl⟩

theorem exists_age_of_mem_detagMsgs {S : Set (Msg × ℕ)} {m : Msg}
    (h : m ∈ detagMsgs S) : ∃ age : ℕ, (m, age) ∈ S := by
  rcases h with ⟨⟨m', age⟩, hm, rfl⟩
  exact ⟨age, hm⟩

@[simp]
theorem mem_detagMsgs_iff {S : Set (Msg × ℕ)} {m : Msg} :
    m ∈ detagMsgs S ↔ ∃ age : ℕ, (m, age) ∈ S :=
  ⟨exists_age_of_mem_detagMsgs, fun ⟨_, h⟩ ↦ mem_detagMsgs_of_mem h⟩

@[simp]
theorem detagMsgs_empty : detagMsgs (∅ : Set (Msg × ℕ)) = ∅ := Set.image_empty Prod.fst

/-- Increments the age of every tagged message in buffer `B` by `1`. -/
def incBufAges (B : Set (Msg × ℕ)) : Set (Msg × ℕ) := (fun p ↦ (p.1, p.2 + 1)) '' B

theorem mem_incBufAges_of_mem {B : Set (Msg × ℕ)} {m : Msg} {age : ℕ}
    (h : (m, age) ∈ B) : (m, age + 1) ∈ incBufAges B := ⟨(m, age), h, rfl⟩

theorem exists_of_mem_incBufAges {B : Set (Msg × ℕ)} {m' : Msg} {age' : ℕ}
    (h : (m', age') ∈ incBufAges B) : ∃ age : ℕ, (m', age) ∈ B ∧ age' = age + 1 := by
  rcases h with ⟨⟨m, age⟩, hm, heq⟩
  cases heq
  exact ⟨age, hm, rfl⟩

@[simp]
theorem mem_incBufAges_iff {B : Set (Msg × ℕ)} {m : Msg} {age : ℕ} :
    (m, age) ∈ incBufAges B ↔ ∃ age₀ : ℕ, (m, age₀) ∈ B ∧ age = age₀ + 1 :=
  ⟨exists_of_mem_incBufAges, by rintro ⟨age₀, h, rfl⟩; exact mem_incBufAges_of_mem h⟩

@[simp]
theorem incBufAges_empty : incBufAges (∅ : Set (Msg × ℕ)) = ∅ := Set.image_empty _

theorem incBufAges_eq_iff (B B' : Set (Msg × ℕ)) :
    B' = incBufAges B ↔
      (∀ m age, (m, age) ∈ B → ∃ m' age', (m', age') ∈ B' ∧ m = m' ∧ age' = age + 1) ∧
      (∀ m' age', (m', age') ∈ B' → ∃ m age, (m, age) ∈ B ∧ m = m' ∧ age' = age + 1) := by
  constructor
  · rintro rfl
    refine ⟨fun m age h ↦ ⟨m, age + 1, mem_incBufAges_of_mem h, rfl, rfl⟩, fun m' age' h ↦ ?_⟩
    rcases exists_of_mem_incBufAges h with ⟨age, hB, rfl⟩
    exact ⟨m', age, hB, rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    ext ⟨m', age'⟩
    constructor
    · intro hB'
      rcases h2 m' age' hB' with ⟨m, age, hB, rfl, rfl⟩
      exact mem_incBufAges_of_mem hB
    · intro hinc
      rcases exists_of_mem_incBufAges hinc with ⟨age, hB, rfl⟩
      rcases h1 m' age hB with ⟨m'', age'', hB', rfl, rfl⟩
      exact hB'

/-- Age-tagged send predicate `Sending'(κ, κ', i, m)`: fresh message `(m, 0)` is absent from
all outgoing buffers of `i`, added with age `0`, and `i` executes `.csnd m`. -/
def SendingPredT (A : SymPointToPointAlg Loc Msg D)
    (κ κ' : TimedConfig Loc Msg D N) (i : Fin N) (m : Msg) : Prop :=
  (∀ r, (m, 0) ∉ κ.buf i r) ∧ (∀ r, κ'.buf i r = {(m, 0)} ∪ κ.buf i r) ∧
    TemplateStep A (κ.lstate i) (.csnd m) (κ'.lstate i)

/-- Age-tagged receive predicate `Receiving'(κ, κ', i, S)`: tagged sets `S s` are removed
from incoming buffers `buf s i` and process `i` executes `.crcv (fun s ↦ detagMsgs (S s))`. -/
def ReceivingPredT (A : SymPointToPointAlg Loc Msg D)
    (κ κ' : TimedConfig Loc Msg D N) (i : Fin N) (S : Fin N → Set (Msg × ℕ)) : Prop :=
  (∀ s, S s ∩ κ'.buf s i = ∅) ∧ (∀ s, κ'.buf s i ∪ S s = κ.buf s i) ∧
    TemplateStep A (κ.lstate i) (.crcv (fun s ↦ detagMsgs (S s))) (κ'.lstate i)

/-- Age-tagged `Schedule` sub-round step: incoming buffers of non-crashed processes age by
`1`, while incoming buffers of crashed processes are cleared. -/
def SchedStepT (A : SymPointToPointAlg Loc Msg D) (κ κ' : TimedConfig Loc Msg D N) : Prop :=
  (∀ i, κ.active i = false) ∧
    (∀ i, TemplateStep A (κ.lstate i) .stutter (κ'.lstate i) ∨
      TemplateStep A (κ.lstate i) .crash (κ'.lstate i)) ∧
    (∀ i, (κ'.lstate i).pc = A.locCrash → κ'.active i = false) ∧
    (∀ s r, (κ'.lstate r).pc ≠ A.locCrash → κ'.buf s r = incBufAges (κ.buf s r)) ∧
    (∀ r, (κ'.lstate r).pc = A.locCrash → ∀ s, κ'.buf s r = ∅)

/-- Age-tagged `Send` sub-round step. -/
def SndStepT (A : SymPointToPointAlg Loc Msg D) (κ κ' : TimedConfig Loc Msg D N) : Prop :=
  (∀ i, ¬ ProcEnabled κ i A.locSnd → FrozenS A κ κ' i) ∧
    (∀ i, ProcEnabled κ i A.locSnd → (∃ m, SendingPredT A κ κ' i m) ∧ κ'.active i = false)

/-- Age-tagged `Receive` sub-round step. -/
def RcvStepT (A : SymPointToPointAlg Loc Msg D) (κ κ' : TimedConfig Loc Msg D N) : Prop :=
  (∀ i, ¬ ProcEnabled κ i A.locRcv → FrozenR A κ κ' i) ∧
    (∀ i, ProcEnabled κ i A.locRcv → (∃ S, ReceivingPredT A κ κ' i S) ∧ κ'.active i = false)

/-- Age-tagged `Computation` sub-round step. -/
abbrev CompStepT (A : SymPointToPointAlg Loc Msg D)
    (κ κ' : TimedConfig Loc Msg D N) : Prop := CompStep A κ κ'

/-- Age-tagged internal sub-round transition parameterized by `SubroundTag`. -/
def TimedInternalStep (A : SymPointToPointAlg Loc Msg D)
    (κ : TimedConfig Loc Msg D N) (tag : SubroundTag)
    (κ' : TimedConfig Loc Msg D N) : Prop :=
  match tag with
  | .sched => SchedStepT A κ κ'
  | .snd => SndStepT A κ κ'
  | .rcv => RcvStepT A κ κ'
  | .comp => CompStepT A κ κ'

@[simp]
theorem timedInternalStep_sched (A : SymPointToPointAlg Loc Msg D)
    (κ κ' : TimedConfig Loc Msg D N) :
    TimedInternalStep A κ .sched κ' ↔ SchedStepT A κ κ' := Iff.rfl

@[simp]
theorem timedInternalStep_snd (A : SymPointToPointAlg Loc Msg D)
    (κ κ' : TimedConfig Loc Msg D N) :
    TimedInternalStep A κ .snd κ' ↔ SndStepT A κ κ' := Iff.rfl

@[simp]
theorem timedInternalStep_rcv (A : SymPointToPointAlg Loc Msg D)
    (κ κ' : TimedConfig Loc Msg D N) :
    TimedInternalStep A κ .rcv κ' ↔ RcvStepT A κ κ' := Iff.rfl

@[simp]
theorem timedInternalStep_comp (A : SymPointToPointAlg Loc Msg D)
    (κ κ' : TimedConfig Loc Msg D N) :
    TimedInternalStep A κ .comp κ' ↔ CompStepT A κ κ' := Iff.rfl

/-- Age-tagged global round transition. -/
def TimedRoundStep (A : SymPointToPointAlg Loc Msg D)
    (κ₀ κ₄ : TimedConfig Loc Msg D N) : Prop :=
  ∃ κ₁ κ₂ κ₃, SchedStepT A κ₀ κ₁ ∧ SndStepT A κ₁ κ₂ ∧ RcvStepT A κ₂ κ₃ ∧ CompStepT A κ₃ κ₄

/-- Admissible alternating age-tagged sub-round execution sequence starting from `globalInit`. -/
def IsTimedSubroundRun (A : SymPointToPointAlg Loc Msg D)
    (π : ℕ → TimedConfig Loc Msg D N) : Prop :=
  π 0 = globalInit A N ∧
    ∀ k, SchedStepT A (π (4 * k)) (π (4 * k + 1)) ∧
      SndStepT A (π (4 * k + 1)) (π (4 * k + 2)) ∧
      RcvStepT A (π (4 * k + 2)) (π (4 * k + 3)) ∧
      CompStepT A (π (4 * k + 3)) (π (4 * k + 4))

/-- Partial synchrony constraint (PS1): whenever receiver `r` is enabled for `Receive` at
step `4k - 2` (time `k > 0`), every message remaining in `buf s r` at step `4k - 1` has age
strictly less than `Δ`. -/
def HoldsPS1 (A : SymPointToPointAlg Loc Msg D) (Δ : ℕ)
    (π : ℕ → TimedConfig Loc Msg D N) : Prop :=
  ∀ r : Fin N, ∀ k : ℕ, 0 < k → ProcEnabled (π (4 * k - 2)) r A.locRcv →
    ∀ s : Fin N, ∀ m age, (m, age) ∈ (π (4 * k - 1)).buf s r → age < Δ

theorem holdsPS1_iff_not_exists_ge (A : SymPointToPointAlg Loc Msg D) (Δ : ℕ)
    (π : ℕ → TimedConfig Loc Msg D N) :
    HoldsPS1 A Δ π ↔
      ∀ r : Fin N, ∀ k : ℕ, 0 < k → ProcEnabled (π (4 * k - 2)) r A.locRcv →
        ∀ s : Fin N, ¬ ∃ m age, (m, age) ∈ (π (4 * k - 1)).buf s r ∧ Δ ≤ age := by
  constructor
  · intro h r k hk hrun s ⟨m, age, hmem, hge⟩
    exact Nat.not_lt_of_ge hge (h r k hk hrun s m age hmem)
  · intro h r k hk hrun s m age hmem
    by_contra hlt
    exact h r k hk hrun s ⟨m, age, hmem, Nat.le_of_not_lt hlt⟩

/-- Partial synchrony constraint (PS2): for every process `i` and time interval `[k, k + Φ]`
(`k > 0`), if `i` remains non-crashed throughout `[4k - 3, 4(k + Φ)]`, then `i` is enabled
for `Send`, `Receive`, or `Comp` at some index `t ∈ [4k - 3, 4(k + Φ)]`. -/
def HoldsPS2 (A : SymPointToPointAlg Loc Msg D) (Φ : ℕ)
    (π : ℕ → TimedConfig Loc Msg D N) : Prop :=
  ∀ i : Fin N, ∀ k : ℕ, 0 < k →
    (∀ l, 4 * k - 3 ≤ l → l ≤ 4 * (k + Φ) → ((π l).lstate i).pc ≠ A.locCrash) →
    ∃ t, 4 * k - 3 ≤ t ∧ t ≤ 4 * (k + Φ) ∧
      (ProcEnabled (π t) i A.locSnd ∨ ProcEnabled (π t) i A.locRcv ∨
        ProcEnabled (π t) i A.locComp)

end TimedPartialSynchronyModel

section PermutationAndTranspositionSymmetry

variable {Loc Msg BufElem D : Type*} {N : ℕ}

/-- Action of a process-index permutation `α : Equiv.Perm (Fin N)` on a template state:
`pc` is unchanged, while `rcvd` and `lvar` are reindexed by `α.symm`. -/
def localPerm (α : Equiv.Perm (Fin N)) (ρ : TemplateState Loc Msg D N) :
    TemplateState Loc Msg D N where
  pc := ρ.pc
  rcvd k := ρ.rcvd (α.symm k)
  lvar k := ρ.lvar (α.symm k)

@[simp] theorem localPerm_pc (α : Equiv.Perm (Fin N)) (ρ : TemplateState Loc Msg D N) :
    (localPerm α ρ).pc = ρ.pc := rfl
@[simp] theorem localPerm_rcvd (α : Equiv.Perm (Fin N)) (ρ : TemplateState Loc Msg D N)
    (k : Fin N) : (localPerm α ρ).rcvd k = ρ.rcvd (α.symm k) := rfl
@[simp] theorem localPerm_lvar (α : Equiv.Perm (Fin N)) (ρ : TemplateState Loc Msg D N)
    (k : Fin N) : (localPerm α ρ).lvar k = ρ.lvar (α.symm k) := rfl
theorem localPerm_rcvd_apply (α : Equiv.Perm (Fin N)) (ρ : TemplateState Loc Msg D N)
    (k : Fin N) : (localPerm α ρ).rcvd (α k) = ρ.rcvd k := by simp
theorem localPerm_lvar_apply (α : Equiv.Perm (Fin N)) (ρ : TemplateState Loc Msg D N)
    (k : Fin N) : (localPerm α ρ).lvar (α k) = ρ.lvar k := by simp
theorem localPerm_swap_rcvd_left (i j : Fin N) (ρ : TemplateState Loc Msg D N) :
    (localPerm (Equiv.swap i j) ρ).rcvd j = ρ.rcvd i := by simp
theorem localPerm_swap_rcvd_right (i j : Fin N) (ρ : TemplateState Loc Msg D N) :
    (localPerm (Equiv.swap i j) ρ).rcvd i = ρ.rcvd j := by simp
theorem localPerm_swap_rcvd_of_ne {i j k : Fin N} (hki : k ≠ i) (hkj : k ≠ j)
    (ρ : TemplateState Loc Msg D N) :
    (localPerm (Equiv.swap i j) ρ).rcvd k = ρ.rcvd k := by
  simp [Equiv.swap_apply_of_ne_of_ne hki hkj]
theorem localPerm_swap_lvar_left (i j : Fin N) (ρ : TemplateState Loc Msg D N) :
    (localPerm (Equiv.swap i j) ρ).lvar j = ρ.lvar i := by simp
theorem localPerm_swap_lvar_right (i j : Fin N) (ρ : TemplateState Loc Msg D N) :
    (localPerm (Equiv.swap i j) ρ).lvar i = ρ.lvar j := by simp
theorem localPerm_swap_lvar_of_ne {i j k : Fin N} (hki : k ≠ i) (hkj : k ≠ j)
    (ρ : TemplateState Loc Msg D N) :
    (localPerm (Equiv.swap i j) ρ).lvar k = ρ.lvar k := by
  simp [Equiv.swap_apply_of_ne_of_ne hki hkj]
@[simp] theorem localPerm_refl (ρ : TemplateState Loc Msg D N) :
    localPerm (Equiv.refl (Fin N)) ρ = ρ := by ext k <;> rfl
theorem localPerm_trans (α β : Equiv.Perm (Fin N)) (ρ : TemplateState Loc Msg D N) :
    localPerm β (localPerm α ρ) = localPerm (α.trans β) ρ := by ext k <;> rfl
@[simp] theorem localPerm_symm_cancel (α : Equiv.Perm (Fin N)) (ρ : TemplateState Loc Msg D N) :
    localPerm α.symm (localPerm α ρ) = ρ := by
  rw [localPerm_trans, Equiv.self_trans_symm, localPerm_refl]
@[simp] theorem localPerm_cancel_symm (α : Equiv.Perm (Fin N)) (ρ : TemplateState Loc Msg D N) :
    localPerm α (localPerm α.symm ρ) = ρ := by
  rw [localPerm_trans, Equiv.symm_trans_self, localPerm_refl]
theorem localPerm_swap_involutive (i j : Fin N) (ρ : TemplateState Loc Msg D N) :
    localPerm (Equiv.swap i j) (localPerm (Equiv.swap i j) ρ) = ρ := by
  simpa [Equiv.symm_swap] using localPerm_symm_cancel (Equiv.swap i j) ρ

/-- Bijectivity of `localPerm α` on `TemplateState Loc Msg D N`
(`prop:TranspositionAsBijectionInTemp`). -/
def localPermEquiv (α : Equiv.Perm (Fin N)) :
    TemplateState Loc Msg D N ≃ TemplateState Loc Msg D N where
  toFun := localPerm α
  invFun := localPerm α.symm
  left_inv := localPerm_symm_cancel α
  right_inv := localPerm_cancel_symm α

theorem localPerm_bijective (α : Equiv.Perm (Fin N)) :
    Function.Bijective (localPerm α : TemplateState Loc Msg D N → TemplateState Loc Msg D N) :=
  (localPermEquiv α).bijective

theorem localPerm_swap_bijective (i j : Fin N) :
    Function.Bijective
      (localPerm (Equiv.swap i j) : TemplateState Loc Msg D N → TemplateState Loc Msg D N) :=
  localPerm_bijective (Equiv.swap i j)

/-- Every permutation fixes `templateInit` (`prop:SymInitTempConf`). -/
@[simp] theorem localPerm_templateInit (A : SymPointToPointAlg Loc Msg D)
    (α : Equiv.Perm (Fin N)) :
    localPerm α (templateInit A N) = templateInit A N := by ext k <;> rfl

theorem localPerm_swap_templateInit (A : SymPointToPointAlg Loc Msg D) (i j : Fin N) :
    localPerm (Equiv.swap i j) (templateInit A N) = templateInit A N :=
  localPerm_templateInit A (Equiv.swap i j)

/-- Permutation action on receive message arrays (`def:TransposeAndRcv`). -/
def rcvTransPerm (α : Equiv.Perm (Fin N)) (S : Fin N → Set Msg) : Fin N → Set Msg :=
  fun k ↦ S (α.symm k)

@[simp] theorem rcvTransPerm_apply (α : Equiv.Perm (Fin N)) (S : Fin N → Set Msg) (k : Fin N) :
    rcvTransPerm α S k = S (α.symm k) := rfl
theorem rcvTransPerm_app_self (α : Equiv.Perm (Fin N)) (S : Fin N → Set Msg)
    (k : Fin N) : rcvTransPerm α S (α k) = S k := by simp [rcvTransPerm]
theorem rcvTransPerm_swap_left (i j : Fin N) (S : Fin N → Set Msg) :
    rcvTransPerm (Equiv.swap i j) S j = S i := by simp [rcvTransPerm]
theorem rcvTransPerm_swap_right (i j : Fin N) (S : Fin N → Set Msg) :
    rcvTransPerm (Equiv.swap i j) S i = S j := by simp [rcvTransPerm]
theorem rcvTransPerm_swap_of_ne {i j k : Fin N} (hki : k ≠ i) (hkj : k ≠ j)
    (S : Fin N → Set Msg) : rcvTransPerm (Equiv.swap i j) S k = S k := by
  simp [rcvTransPerm, Equiv.swap_apply_of_ne_of_ne hki hkj]

/-- Action of a permutation `α` on a template transition. -/
def transPerm (α : Equiv.Perm (Fin N)) : TemplateTrans Msg N → TemplateTrans Msg N
  | .csnd m => .csnd m
  | .crcv S => .crcv (rcvTransPerm α S)
  | .comp => .comp
  | .crash => .crash
  | .stutter => .stutter

/-- `localPerm α` preserves receive transitions under `rcvTransPerm α`
(`prop:TranspositionTempReceive`). -/
theorem templateStep_crcv_localPerm (A : SymPointToPointAlg Loc Msg D) (α : Equiv.Perm (Fin N))
    {ρ ρ' : TemplateState Loc Msg D N} {S : Fin N → Set Msg}
    (h : TemplateStep A ρ (.crcv S) ρ') :
    TemplateStep A (localPerm α ρ) (.crcv (rcvTransPerm α S)) (localPerm α ρ') := by
  rcases h with ⟨hpc, hnext, hmsg, hrcvd, hlvar⟩
  exact ⟨hpc, hnext, hmsg, fun k ↦ hrcvd (α.symm k), fun k ↦ hlvar (α.symm k)⟩

theorem templateStep_crcv_localPerm_iff (A : SymPointToPointAlg Loc Msg D)
    (α : Equiv.Perm (Fin N)) (ρ ρ' : TemplateState Loc Msg D N) (S : Fin N → Set Msg) :
    TemplateStep A (localPerm α ρ) (.crcv (rcvTransPerm α S)) (localPerm α ρ') ↔
      TemplateStep A ρ (.crcv S) ρ' := by
  constructor
  · intro h
    have h' := templateStep_crcv_localPerm A α.symm h
    have hS : rcvTransPerm α.symm (rcvTransPerm α S) = S := by ext k m; simp
    simpa [localPerm_symm_cancel, hS] using h'
  · exact templateStep_crcv_localPerm A α

theorem templateStep_crcv_localPerm_swap (A : SymPointToPointAlg Loc Msg D) (i j : Fin N)
    {ρ ρ' : TemplateState Loc Msg D N} {S : Fin N → Set Msg}
    (h : TemplateStep A ρ (.crcv S) ρ') :
    TemplateStep A (localPerm (Equiv.swap i j) ρ) (.crcv (rcvTransPerm (Equiv.swap i j) S))
      (localPerm (Equiv.swap i j) ρ') :=
  templateStep_crcv_localPerm A (Equiv.swap i j) h

/-- `localPerm α` preserves `csnd`, `comp`, `crash`, and `stutter` transitions
(`prop:TranspositionOtherTempActions`). -/
theorem templateStep_csnd_localPerm (A : SymPointToPointAlg Loc Msg D) (α : Equiv.Perm (Fin N))
    {ρ ρ' : TemplateState Loc Msg D N} {m : Msg} (h : TemplateStep A ρ (.csnd m) ρ') :
    TemplateStep A (localPerm α ρ) (.csnd m) (localPerm α ρ') := by
  rcases h with ⟨hpc, hnext, hmsg, hrcvd, hlvar⟩
  exact ⟨hpc, hnext, hmsg, fun k ↦ hrcvd (α.symm k), fun k ↦ hlvar (α.symm k)⟩

theorem templateStep_comp_localPerm (A : SymPointToPointAlg Loc Msg D) (α : Equiv.Perm (Fin N))
    {ρ ρ' : TemplateState Loc Msg D N} (h : TemplateStep A ρ .comp ρ') :
    TemplateStep A (localPerm α ρ) .comp (localPerm α ρ') := by
  rcases h with ⟨hpc, hnext, hmsg, hrcvd, hlvar⟩
  exact ⟨hpc, hnext, hmsg, fun k ↦ hrcvd (α.symm k), fun k ↦ hlvar (α.symm k)⟩

theorem templateStep_crash_localPerm (A : SymPointToPointAlg Loc Msg D) (α : Equiv.Perm (Fin N))
    {ρ ρ' : TemplateState Loc Msg D N} (h : TemplateStep A ρ .crash ρ') :
    TemplateStep A (localPerm α ρ) .crash (localPerm α ρ') := by
  rcases h with ⟨hneq, hcrash, hrest⟩
  exact ⟨hneq, hcrash, fun k ↦ hrest (α.symm k)⟩

theorem templateStep_stutter_localPerm (A : SymPointToPointAlg Loc Msg D)
    (α : Equiv.Perm (Fin N)) {ρ ρ' : TemplateState Loc Msg D N}
    (h : TemplateStep A ρ .stutter ρ') :
    TemplateStep A (localPerm α ρ) .stutter (localPerm α ρ') := by
  rw [templateStep_stutter_iff] at h ⊢
  exact congrArg (localPerm α) h

theorem templateStep_localPerm (A : SymPointToPointAlg Loc Msg D) (α : Equiv.Perm (Fin N))
    {ρ ρ' : TemplateState Loc Msg D N} {tr : TemplateTrans Msg N}
    (h : TemplateStep A ρ tr ρ') :
    TemplateStep A (localPerm α ρ) (transPerm α tr) (localPerm α ρ') := by
  cases tr with
  | csnd m => exact templateStep_csnd_localPerm A α h
  | crcv S => exact templateStep_crcv_localPerm A α h
  | comp => exact templateStep_comp_localPerm A α h
  | crash => exact templateStep_crash_localPerm A α h
  | stutter => exact templateStep_stutter_localPerm A α h

theorem templateStep_localPerm_iff (A : SymPointToPointAlg Loc Msg D) (α : Equiv.Perm (Fin N))
    (ρ ρ' : TemplateState Loc Msg D N) (tr : TemplateTrans Msg N) :
    TemplateStep A (localPerm α ρ) (transPerm α tr) (localPerm α ρ') ↔
      TemplateStep A ρ tr ρ' := by
  constructor
  · intro h
    have h' := templateStep_localPerm A α.symm h
    have htr : transPerm α.symm (transPerm α tr) = tr := by
      cases tr with
      | crcv S =>
        simp only [transPerm]
        congr 1
        ext k m
        simp
      | _ => rfl
    simpa [localPerm_symm_cancel, htr] using h'
  · exact templateStep_localPerm A α

/-- Combined symmetry properties of the process template (`lem:SymProcTemp`) under any
permutation (and in particular any transposition `Equiv.swap i j`). -/
theorem symProcTemp (A : SymPointToPointAlg Loc Msg D) (α : Equiv.Perm (Fin N)) :
    Function.Bijective (localPerm α : TemplateState Loc Msg D N → TemplateState Loc Msg D N) ∧
      localPerm α (templateInit A N) = templateInit A N ∧
      (∀ ρ ρ' : TemplateState Loc Msg D N, ∀ S,
        TemplateStep A ρ (.crcv S) ρ' →
        TemplateStep A (localPerm α ρ) (.crcv (rcvTransPerm α S)) (localPerm α ρ')) ∧
      (∀ ρ ρ' : TemplateState Loc Msg D N, ∀ tr : TemplateTrans Msg N,
        (∀ S, tr ≠ .crcv S) → TemplateStep A ρ tr ρ' →
        TemplateStep A (localPerm α ρ) tr (localPerm α ρ')) := by
  refine ⟨localPerm_bijective α, localPerm_templateInit A α,
    fun _ _ _ h ↦ templateStep_crcv_localPerm A α h, fun ρ ρ' tr hne h ↦ ?_⟩
  cases tr with
  | crcv S => exact False.elim (hne S rfl)
  | csnd m => exact templateStep_csnd_localPerm A α h
  | comp => exact templateStep_comp_localPerm A α h
  | crash => exact templateStep_crash_localPerm A α h
  | stutter => exact templateStep_stutter_localPerm A α h

/-- Action of a process-index permutation `α : Equiv.Perm (Fin N)` on a global configuration
(`def:TransposAndGlobalConf`), polymorphic over `BufElem`. -/
def globalPerm (α : Equiv.Perm (Fin N)) (κ : GlobalConfig Loc Msg BufElem D N) :
    GlobalConfig Loc Msg BufElem D N where
  lstate k := localPerm α (κ.lstate (α.symm k))
  buf s r := κ.buf (α.symm s) (α.symm r)
  active k := κ.active (α.symm k)

@[simp]
theorem globalPerm_lstate (α : Equiv.Perm (Fin N)) (κ : GlobalConfig Loc Msg BufElem D N)
    (k : Fin N) : (globalPerm α κ).lstate k = localPerm α (κ.lstate (α.symm k)) := rfl

theorem globalPerm_lstate_apply (α : Equiv.Perm (Fin N)) (κ : GlobalConfig Loc Msg BufElem D N)
    (i : Fin N) : (globalPerm α κ).lstate (α i) = localPerm α (κ.lstate i) := by simp

@[simp]
theorem globalPerm_buf (α : Equiv.Perm (Fin N)) (κ : GlobalConfig Loc Msg BufElem D N)
    (s r : Fin N) : (globalPerm α κ).buf s r = κ.buf (α.symm s) (α.symm r) := rfl

theorem globalPerm_buf_apply (α : Equiv.Perm (Fin N)) (κ : GlobalConfig Loc Msg BufElem D N)
    (s r : Fin N) : (globalPerm α κ).buf (α s) (α r) = κ.buf s r := by simp

@[simp]
theorem globalPerm_active (α : Equiv.Perm (Fin N)) (κ : GlobalConfig Loc Msg BufElem D N)
    (k : Fin N) : (globalPerm α κ).active k = κ.active (α.symm k) := rfl

theorem globalPerm_active_apply (α : Equiv.Perm (Fin N)) (κ : GlobalConfig Loc Msg BufElem D N)
    (i : Fin N) : (globalPerm α κ).active (α i) = κ.active i := by simp

@[simp]
theorem globalPerm_refl (κ : GlobalConfig Loc Msg BufElem D N) :
    globalPerm (Equiv.refl (Fin N)) κ = κ := by ext k <;> simp

theorem globalPerm_trans (α β : Equiv.Perm (Fin N))
    (κ : GlobalConfig Loc Msg BufElem D N) :
    globalPerm β (globalPerm α κ) = globalPerm (α.trans β) κ := by
  apply GlobalConfig.ext
  · funext k; simp [localPerm_trans]
  · rfl
  · rfl

@[simp]
theorem globalPerm_symm_cancel (α : Equiv.Perm (Fin N))
    (κ : GlobalConfig Loc Msg BufElem D N) :
    globalPerm α.symm (globalPerm α κ) = κ := by
  rw [globalPerm_trans, Equiv.self_trans_symm, globalPerm_refl]

@[simp]
theorem globalPerm_cancel_symm (α : Equiv.Perm (Fin N))
    (κ : GlobalConfig Loc Msg BufElem D N) :
    globalPerm α (globalPerm α.symm κ) = κ := by
  rw [globalPerm_trans, Equiv.symm_trans_self, globalPerm_refl]

theorem globalPerm_swap_involutive (i j : Fin N) (κ : GlobalConfig Loc Msg BufElem D N) :
    globalPerm (Equiv.swap i j) (globalPerm (Equiv.swap i j) κ) = κ := by
  simpa [Equiv.symm_swap] using globalPerm_symm_cancel (Equiv.swap i j) κ

@[simp]
theorem procEnabled_globalPerm_apply_iff (α : Equiv.Perm (Fin N))
    (κ : GlobalConfig Loc Msg BufElem D N) (i : Fin N) (L : Set Loc) :
    ProcEnabled (globalPerm α κ) (α i) L ↔ ProcEnabled κ i L := by simp [ProcEnabled]

theorem procEnabled_globalPerm_iff (α : Equiv.Perm (Fin N))
    (κ : GlobalConfig Loc Msg BufElem D N) (k : Fin N) (L : Set Loc) :
    ProcEnabled (globalPerm α κ) k L ↔ ProcEnabled κ (α.symm k) L := by simp [ProcEnabled]

/-- Bijectivity of `globalPerm α` on global configurations
(`prop:TranspositionAsBijectionInGlobal`). -/
def globalPermEquiv (α : Equiv.Perm (Fin N)) :
    GlobalConfig Loc Msg BufElem D N ≃ GlobalConfig Loc Msg BufElem D N where
  toFun := globalPerm α
  invFun := globalPerm α.symm
  left_inv := globalPerm_symm_cancel α
  right_inv := globalPerm_cancel_symm α

theorem globalPerm_bijective (α : Equiv.Perm (Fin N)) :
    Function.Bijective
      (globalPerm α : GlobalConfig Loc Msg BufElem D N → GlobalConfig Loc Msg BufElem D N) :=
  (globalPermEquiv α).bijective

theorem globalPerm_swap_bijective (i j : Fin N) :
    Function.Bijective (globalPerm (Equiv.swap i j) :
      GlobalConfig Loc Msg BufElem D N → GlobalConfig Loc Msg BufElem D N) :=
  globalPerm_bijective (Equiv.swap i j)

/-- Every permutation fixes `globalInit` (`prop:SymInitGlobalConf`). -/
@[simp]
theorem globalPerm_globalInit (A : SymPointToPointAlg Loc Msg D) (α : Equiv.Perm (Fin N)) :
    globalPerm α (globalInit (BufElem := BufElem) A N) = globalInit A N := by
  ext k <;> simp [localPerm_templateInit]

theorem globalPerm_swap_globalInit (A : SymPointToPointAlg Loc Msg D) (i j : Fin N) :
    globalPerm (Equiv.swap i j) (globalInit (BufElem := BufElem) A N) = globalInit A N :=
  globalPerm_globalInit A (Equiv.swap i j)

theorem frozenS_globalPerm (A : SymPointToPointAlg Loc Msg D) (α : Equiv.Perm (Fin N))
    {κ κ' : GlobalConfig Loc Msg BufElem D N} {i : Fin N} (h : FrozenS A κ κ' i) :
    FrozenS A (globalPerm α κ) (globalPerm α κ') (α i) := by
  rcases h with ⟨hst, hact, hbuf⟩
  exact ⟨by simpa using templateStep_stutter_localPerm A α hst, by simpa using hact,
    fun r ↦ by simpa using hbuf (α.symm r)⟩

theorem frozenR_globalPerm (A : SymPointToPointAlg Loc Msg D) (α : Equiv.Perm (Fin N))
    {κ κ' : GlobalConfig Loc Msg BufElem D N} {i : Fin N} (h : FrozenR A κ κ' i) :
    FrozenR A (globalPerm α κ) (globalPerm α κ') (α i) := by
  rcases h with ⟨hst, hact, hbuf⟩
  exact ⟨by simpa using templateStep_stutter_localPerm A α hst, by simpa using hact,
    fun s ↦ by simpa using hbuf (α.symm s)⟩

theorem sendingPred_globalPerm (A : SymPointToPointAlg Loc Msg D) (α : Equiv.Perm (Fin N))
    {κ κ' : UntimedConfig Loc Msg D N} {i : Fin N} {m : Msg} (h : SendingPred A κ κ' i m) :
    SendingPred A (globalPerm α κ) (globalPerm α κ') (α i) m := by
  rcases h with ⟨hfresh, hadd, hstep⟩
  exact ⟨fun r ↦ by simpa using hfresh (α.symm r), fun r ↦ by simpa using hadd (α.symm r),
    by simpa using templateStep_csnd_localPerm A α hstep⟩

theorem receivingPred_globalPerm (A : SymPointToPointAlg Loc Msg D) (α : Equiv.Perm (Fin N))
    {κ κ' : UntimedConfig Loc Msg D N} {i : Fin N} {S : Fin N → Set Msg}
    (h : ReceivingPred A κ κ' i S) :
    ReceivingPred A (globalPerm α κ) (globalPerm α κ') (α i) (rcvTransPerm α S) := by
  rcases h with ⟨hdisj, hrem, hstep⟩
  exact ⟨fun s ↦ by simpa [rcvTransPerm] using hdisj (α.symm s),
    fun s ↦ by simpa [rcvTransPerm] using hrem (α.symm s),
    by simpa using templateStep_crcv_localPerm A α hstep⟩

/-- `Schedule` sub-round preservation under `globalPerm α` (`prop:SymGlobalSmallActions`). -/
theorem schedStepU_globalPerm (A : SymPointToPointAlg Loc Msg D) (α : Equiv.Perm (Fin N))
    {κ κ' : UntimedConfig Loc Msg D N} (h : SchedStepU A κ κ') :
    SchedStepU A (globalPerm α κ) (globalPerm α κ') := by
  rcases h with ⟨hact, hstep, hcrash, hkeep, hclear⟩
  refine ⟨fun k ↦ by simpa using hact (α.symm k), fun k ↦ ?_, fun k hpc ↦ ?_,
    fun s r hpc ↦ ?_, fun r hpc s ↦ ?_⟩
  · rcases hstep (α.symm k) with hst | hcr
    · exact Or.inl (templateStep_stutter_localPerm A α hst)
    · exact Or.inr (templateStep_crash_localPerm A α hcr)
  · simpa using hcrash (α.symm k) (by simpa using hpc)
  · simpa using hkeep (α.symm s) (α.symm r) (by simpa using hpc)
  · simpa using hclear (α.symm r) (by simpa using hpc) (α.symm s)

/-- `Send` sub-round preservation under `globalPerm α` (`prop:SymGlobalSmallActions`). -/
theorem sndStepU_globalPerm (A : SymPointToPointAlg Loc Msg D) (α : Equiv.Perm (Fin N))
    {κ κ' : UntimedConfig Loc Msg D N} (h : SndStepU A κ κ') :
    SndStepU A (globalPerm α κ) (globalPerm α κ') := by
  rcases h with ⟨hdis, hena⟩
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · have hk' : ¬ ProcEnabled κ (α.symm k) A.locSnd := by
      simpa [procEnabled_globalPerm_iff] using hk
    simpa using frozenS_globalPerm A α (hdis (α.symm k) hk')
  · have hk' := (procEnabled_globalPerm_iff α κ k A.locSnd).mp hk
    rcases hena (α.symm k) hk' with ⟨⟨m, hm⟩, hact⟩
    exact ⟨⟨m, by simpa using sendingPred_globalPerm A α hm⟩, by simpa using hact⟩

/-- `Receive` sub-round preservation under `globalPerm α` (`prop:SymGlobalSmallActions`). -/
theorem rcvStepU_globalPerm (A : SymPointToPointAlg Loc Msg D) (α : Equiv.Perm (Fin N))
    {κ κ' : UntimedConfig Loc Msg D N} (h : RcvStepU A κ κ') :
    RcvStepU A (globalPerm α κ) (globalPerm α κ') := by
  rcases h with ⟨hdis, hena⟩
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · have hk' : ¬ ProcEnabled κ (α.symm k) A.locRcv := by
      simpa [procEnabled_globalPerm_iff] using hk
    simpa using frozenR_globalPerm A α (hdis (α.symm k) hk')
  · have hk' := (procEnabled_globalPerm_iff α κ k A.locRcv).mp hk
    rcases hena (α.symm k) hk' with ⟨⟨S, hS⟩, hact⟩
    exact ⟨⟨rcvTransPerm α S, by simpa using receivingPred_globalPerm A α hS⟩,
      by simpa using hact⟩

/-- `Computation` sub-round preservation under `globalPerm α` (`prop:SymGlobalSmallActions`). -/
theorem compStep_globalPerm (A : SymPointToPointAlg Loc Msg D) (α : Equiv.Perm (Fin N))
    {κ κ' : GlobalConfig Loc Msg BufElem D N} (h : CompStep A κ κ') :
    CompStep A (globalPerm α κ) (globalPerm α κ') := by
  rcases h with ⟨hena, hdis, hbuf⟩
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, fun s r ↦ ?_⟩
  · have hk' := (procEnabled_globalPerm_iff α κ k A.locComp).mp hk
    rcases hena (α.symm k) hk' with ⟨hc, hact⟩
    exact ⟨templateStep_comp_localPerm A α hc, by simpa using hact⟩
  · have hk' : ¬ ProcEnabled κ (α.symm k) A.locComp := by
      simpa [procEnabled_globalPerm_iff] using hk
    rcases hdis (α.symm k) hk' with ⟨hst, hact⟩
    exact ⟨templateStep_stutter_localPerm A α hst, by simpa using hact⟩
  · simpa using hbuf (α.symm s) (α.symm r)

/-- All untimed internal sub-rounds are preserved by `globalPerm α`
(`prop:SymGlobalSmallActions`). -/
theorem untimedInternalStep_globalPerm (A : SymPointToPointAlg Loc Msg D) (α : Equiv.Perm (Fin N))
    {κ κ' : UntimedConfig Loc Msg D N} {tag : SubroundTag}
    (h : UntimedInternalStep A κ tag κ') :
    UntimedInternalStep A (globalPerm α κ) tag (globalPerm α κ') := by
  cases tag with
  | sched => exact schedStepU_globalPerm A α h
  | snd => exact sndStepU_globalPerm A α h
  | rcv => exact rcvStepU_globalPerm A α h
  | comp => exact compStep_globalPerm A α h

@[simp]
theorem untimedInternalStep_globalPerm_iff (A : SymPointToPointAlg Loc Msg D)
    (α : Equiv.Perm (Fin N)) (κ κ' : UntimedConfig Loc Msg D N) (tag : SubroundTag) :
    UntimedInternalStep A (globalPerm α κ) tag (globalPerm α κ') ↔
      UntimedInternalStep A κ tag κ' :=
  ⟨fun h ↦ by simpa [globalPerm_symm_cancel] using untimedInternalStep_globalPerm A α.symm h,
    untimedInternalStep_globalPerm A α⟩

/-- Untimed global round transitions are preserved by `globalPerm α`
(`prop:SymGlobalTransitions`). -/
theorem untimedRoundStep_globalPerm (A : SymPointToPointAlg Loc Msg D) (α : Equiv.Perm (Fin N))
    {κ₀ κ₄ : UntimedConfig Loc Msg D N} (h : UntimedRoundStep A κ₀ κ₄) :
    UntimedRoundStep A (globalPerm α κ₀) (globalPerm α κ₄) := by
  rcases h with ⟨κ₁, κ₂, κ₃, h1, h2, h3, h4⟩
  exact ⟨globalPerm α κ₁, globalPerm α κ₂, globalPerm α κ₃,
    schedStepU_globalPerm A α h1, sndStepU_globalPerm A α h2,
    rcvStepU_globalPerm A α h3, compStep_globalPerm A α h4⟩

@[simp]
theorem untimedRoundStep_globalPerm_iff (A : SymPointToPointAlg Loc Msg D)
    (α : Equiv.Perm (Fin N)) (κ₀ κ₄ : UntimedConfig Loc Msg D N) :
    UntimedRoundStep A (globalPerm α κ₀) (globalPerm α κ₄) ↔ UntimedRoundStep A κ₀ κ₄ :=
  ⟨fun h ↦ by simpa [globalPerm_symm_cancel] using untimedRoundStep_globalPerm A α.symm h,
    untimedRoundStep_globalPerm A α⟩

theorem sendingPredT_globalPerm (A : SymPointToPointAlg Loc Msg D) (α : Equiv.Perm (Fin N))
    {κ κ' : TimedConfig Loc Msg D N} {i : Fin N} {m : Msg} (h : SendingPredT A κ κ' i m) :
    SendingPredT A (globalPerm α κ) (globalPerm α κ') (α i) m := by
  rcases h with ⟨hfresh, hadd, hstep⟩
  exact ⟨fun r ↦ by simpa using hfresh (α.symm r), fun r ↦ by simpa using hadd (α.symm r),
    by simpa using templateStep_csnd_localPerm A α hstep⟩

theorem receivingPredT_globalPerm (A : SymPointToPointAlg Loc Msg D) (α : Equiv.Perm (Fin N))
    {κ κ' : TimedConfig Loc Msg D N} {i : Fin N} {S : Fin N → Set (Msg × ℕ)}
    (h : ReceivingPredT A κ κ' i S) :
    ReceivingPredT A (globalPerm α κ) (globalPerm α κ') (α i) (fun k ↦ S (α.symm k)) := by
  rcases h with ⟨hdisj, hrem, hstep⟩
  refine ⟨fun s ↦ by simpa using hdisj (α.symm s), fun s ↦ by simpa using hrem (α.symm s), ?_⟩
  simpa [rcvTransPerm] using templateStep_crcv_localPerm A α hstep

theorem schedStepT_globalPerm (A : SymPointToPointAlg Loc Msg D) (α : Equiv.Perm (Fin N))
    {κ κ' : TimedConfig Loc Msg D N} (h : SchedStepT A κ κ') :
    SchedStepT A (globalPerm α κ) (globalPerm α κ') := by
  rcases h with ⟨hact, hstep, hcrash, hage, hclear⟩
  refine ⟨fun k ↦ by simpa using hact (α.symm k), fun k ↦ ?_, fun k hpc ↦ ?_,
    fun s r hpc ↦ ?_, fun r hpc s ↦ ?_⟩
  · rcases hstep (α.symm k) with hst | hcr
    · exact Or.inl (templateStep_stutter_localPerm A α hst)
    · exact Or.inr (templateStep_crash_localPerm A α hcr)
  · simpa using hcrash (α.symm k) (by simpa using hpc)
  · simpa using hage (α.symm s) (α.symm r) (by simpa using hpc)
  · simpa using hclear (α.symm r) (by simpa using hpc) (α.symm s)

theorem sndStepT_globalPerm (A : SymPointToPointAlg Loc Msg D) (α : Equiv.Perm (Fin N))
    {κ κ' : TimedConfig Loc Msg D N} (h : SndStepT A κ κ') :
    SndStepT A (globalPerm α κ) (globalPerm α κ') := by
  rcases h with ⟨hdis, hena⟩
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · have hk' : ¬ ProcEnabled κ (α.symm k) A.locSnd := by
      simpa [procEnabled_globalPerm_iff] using hk
    simpa using frozenS_globalPerm A α (hdis (α.symm k) hk')
  · have hk' := (procEnabled_globalPerm_iff α κ k A.locSnd).mp hk
    rcases hena (α.symm k) hk' with ⟨⟨m, hm⟩, hact⟩
    exact ⟨⟨m, by simpa using sendingPredT_globalPerm A α hm⟩, by simpa using hact⟩

theorem rcvStepT_globalPerm (A : SymPointToPointAlg Loc Msg D) (α : Equiv.Perm (Fin N))
    {κ κ' : TimedConfig Loc Msg D N} (h : RcvStepT A κ κ') :
    RcvStepT A (globalPerm α κ) (globalPerm α κ') := by
  rcases h with ⟨hdis, hena⟩
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · have hk' : ¬ ProcEnabled κ (α.symm k) A.locRcv := by
      simpa [procEnabled_globalPerm_iff] using hk
    simpa using frozenR_globalPerm A α (hdis (α.symm k) hk')
  · have hk' := (procEnabled_globalPerm_iff α κ k A.locRcv).mp hk
    rcases hena (α.symm k) hk' with ⟨⟨S, hS⟩, hact⟩
    exact ⟨⟨fun s ↦ S (α.symm s), by simpa using receivingPredT_globalPerm A α hS⟩,
      by simpa using hact⟩

/-- Age-tagged internal sub-round transitions are preserved by `globalPerm α`. -/
theorem timedInternalStep_globalPerm (A : SymPointToPointAlg Loc Msg D) (α : Equiv.Perm (Fin N))
    {κ κ' : TimedConfig Loc Msg D N} {tag : SubroundTag} (h : TimedInternalStep A κ tag κ') :
    TimedInternalStep A (globalPerm α κ) tag (globalPerm α κ') := by
  cases tag with
  | sched => exact schedStepT_globalPerm A α h
  | snd => exact sndStepT_globalPerm A α h
  | rcv => exact rcvStepT_globalPerm A α h
  | comp => exact compStep_globalPerm A α h

@[simp]
theorem timedInternalStep_globalPerm_iff (A : SymPointToPointAlg Loc Msg D)
    (α : Equiv.Perm (Fin N)) (κ κ' : TimedConfig Loc Msg D N) (tag : SubroundTag) :
    TimedInternalStep A (globalPerm α κ) tag (globalPerm α κ') ↔
      TimedInternalStep A κ tag κ' :=
  ⟨fun h ↦ by simpa [globalPerm_symm_cancel] using timedInternalStep_globalPerm A α.symm h,
    timedInternalStep_globalPerm A α⟩

/-- Age-tagged global round transitions are preserved by `globalPerm α`. -/
theorem timedRoundStep_globalPerm (A : SymPointToPointAlg Loc Msg D) (α : Equiv.Perm (Fin N))
    {κ₀ κ₄ : TimedConfig Loc Msg D N} (h : TimedRoundStep A κ₀ κ₄) :
    TimedRoundStep A (globalPerm α κ₀) (globalPerm α κ₄) := by
  rcases h with ⟨κ₁, κ₂, κ₃, h1, h2, h3, h4⟩
  exact ⟨globalPerm α κ₁, globalPerm α κ₂, globalPerm α κ₃,
    schedStepT_globalPerm A α h1, sndStepT_globalPerm A α h2,
    rcvStepT_globalPerm A α h3, compStep_globalPerm A α h4⟩

@[simp]
theorem timedRoundStep_globalPerm_iff (A : SymPointToPointAlg Loc Msg D)
    (α : Equiv.Perm (Fin N)) (κ₀ κ₄ : TimedConfig Loc Msg D N) :
    TimedRoundStep A (globalPerm α κ₀) (globalPerm α κ₄) ↔ TimedRoundStep A κ₀ κ₄ :=
  ⟨fun h ↦ by simpa [globalPerm_symm_cancel] using timedRoundStep_globalPerm A α.symm h,
    timedRoundStep_globalPerm A α⟩

/-- Untimed global transition system symmetry (`lem:SymGlobalSys`). -/
theorem symGlobalSys_untimed (A : SymPointToPointAlg Loc Msg D) (α : Equiv.Perm (Fin N)) :
    Function.Bijective
        (globalPerm α : UntimedConfig Loc Msg D N → UntimedConfig Loc Msg D N) ∧
      globalPerm α (globalInit (BufElem := Msg) A N) = globalInit A N ∧
      (∀ κ κ' tag, UntimedInternalStep A κ tag κ' →
        UntimedInternalStep A (globalPerm α κ) tag (globalPerm α κ')) ∧
      (∀ κ₀ κ₄, UntimedRoundStep A κ₀ κ₄ →
        UntimedRoundStep A (globalPerm α κ₀) (globalPerm α κ₄)) :=
  ⟨globalPerm_bijective α, globalPerm_globalInit A α,
    fun _ _ _ h ↦ untimedInternalStep_globalPerm A α h,
    fun _ _ h ↦ untimedRoundStep_globalPerm A α h⟩

/-- Age-tagged global transition system symmetry (`lem:SymGlobalSys`). -/
theorem symGlobalSys_timed (A : SymPointToPointAlg Loc Msg D) (α : Equiv.Perm (Fin N)) :
    Function.Bijective
        (globalPerm α : TimedConfig Loc Msg D N → TimedConfig Loc Msg D N) ∧
      globalPerm α (globalInit (BufElem := Msg × ℕ) A N) = globalInit A N ∧
      (∀ κ κ' tag, TimedInternalStep A κ tag κ' →
        TimedInternalStep A (globalPerm α κ) tag (globalPerm α κ')) ∧
      (∀ κ₀ κ₄, TimedRoundStep A κ₀ κ₄ →
        TimedRoundStep A (globalPerm α κ₀) (globalPerm α κ₄)) :=
  ⟨globalPerm_bijective α, globalPerm_globalInit A α,
    fun _ _ _ h ↦ timedInternalStep_globalPerm A α h,
    fun _ _ h ↦ timedRoundStep_globalPerm A α h⟩

theorem symGlobalSys_untimed_swap (A : SymPointToPointAlg Loc Msg D) (i j : Fin N) :
    Function.Bijective
        (globalPerm (Equiv.swap i j) : UntimedConfig Loc Msg D N → UntimedConfig Loc Msg D N) ∧
      globalPerm (Equiv.swap i j) (globalInit (BufElem := Msg) A N) = globalInit A N ∧
      (∀ κ κ' tag, UntimedInternalStep A κ tag κ' →
        UntimedInternalStep A (globalPerm (Equiv.swap i j) κ) tag
          (globalPerm (Equiv.swap i j) κ')) ∧
      (∀ κ₀ κ₄, UntimedRoundStep A κ₀ κ₄ →
        UntimedRoundStep A (globalPerm (Equiv.swap i j) κ₀) (globalPerm (Equiv.swap i j) κ₄)) :=
  symGlobalSys_untimed A (Equiv.swap i j)

theorem symGlobalSys_timed_swap (A : SymPointToPointAlg Loc Msg D) (i j : Fin N) :
    Function.Bijective
        (globalPerm (Equiv.swap i j) : TimedConfig Loc Msg D N → TimedConfig Loc Msg D N) ∧
      globalPerm (Equiv.swap i j) (globalInit (BufElem := Msg × ℕ) A N) = globalInit A N ∧
      (∀ κ κ' tag, TimedInternalStep A κ tag κ' →
        TimedInternalStep A (globalPerm (Equiv.swap i j) κ) tag
          (globalPerm (Equiv.swap i j) κ')) ∧
      (∀ κ₀ κ₄, TimedRoundStep A κ₀ κ₄ →
        TimedRoundStep A (globalPerm (Equiv.swap i j) κ₀) (globalPerm (Equiv.swap i j) κ₄)) :=
  symGlobalSys_timed A (Equiv.swap i j)

theorem isUntimedSubroundRun_globalPerm (A : SymPointToPointAlg Loc Msg D)
    (α : Equiv.Perm (Fin N)) {π : ℕ → UntimedConfig Loc Msg D N} (h : IsUntimedSubroundRun A π) :
    IsUntimedSubroundRun A (fun t ↦ globalPerm α (π t)) := by
  rcases h with ⟨h0, hk⟩
  refine ⟨by dsimp only; rw [h0, globalPerm_globalInit], fun k ↦ ?_⟩
  rcases hk k with ⟨h1, h2, h3, h4⟩
  exact ⟨schedStepU_globalPerm A α h1, sndStepU_globalPerm A α h2,
    rcvStepU_globalPerm A α h3, compStep_globalPerm A α h4⟩

@[simp]
theorem isUntimedSubroundRun_globalPerm_iff (A : SymPointToPointAlg Loc Msg D)
    (α : Equiv.Perm (Fin N)) (π : ℕ → UntimedConfig Loc Msg D N) :
    IsUntimedSubroundRun A (fun t ↦ globalPerm α (π t)) ↔ IsUntimedSubroundRun A π :=
  ⟨fun h ↦ by simpa [globalPerm_symm_cancel] using isUntimedSubroundRun_globalPerm A α.symm h,
    isUntimedSubroundRun_globalPerm A α⟩

theorem isSyncSubroundRun_globalPerm (A : SymPointToPointAlg Loc Msg D) (α : Equiv.Perm (Fin N))
    {π : ℕ → UntimedConfig Loc Msg D N} (h : IsSyncSubroundRun A π) :
    IsSyncSubroundRun A (fun t ↦ globalPerm α (π t)) := by
  rcases h with ⟨hrun, hsync⟩
  exact ⟨isUntimedSubroundRun_globalPerm A α hrun,
    fun k i hnc ↦ by simpa using hsync k (α.symm i) (by simpa using hnc)⟩

@[simp]
theorem isSyncSubroundRun_globalPerm_iff (A : SymPointToPointAlg Loc Msg D)
    (α : Equiv.Perm (Fin N)) (π : ℕ → UntimedConfig Loc Msg D N) :
    IsSyncSubroundRun A (fun t ↦ globalPerm α (π t)) ↔ IsSyncSubroundRun A π :=
  ⟨fun h ↦ by simpa [globalPerm_symm_cancel] using isSyncSubroundRun_globalPerm A α.symm h,
    isSyncSubroundRun_globalPerm A α⟩

theorem isAsyncSubroundRun_globalPerm (A : SymPointToPointAlg Loc Msg D) (α : Equiv.Perm (Fin N))
    {π : ℕ → UntimedConfig Loc Msg D N} (h : IsAsyncSubroundRun A π) :
    IsAsyncSubroundRun A (fun t ↦ globalPerm α (π t)) := by
  rcases h with ⟨hrun, hasync⟩
  exact ⟨isUntimedSubroundRun_globalPerm A α hrun, fun k i j hi hj ↦
    α.symm.injective (hasync k (α.symm i) (α.symm j) (by simpa using hi) (by simpa using hj))⟩

@[simp]
theorem isAsyncSubroundRun_globalPerm_iff (A : SymPointToPointAlg Loc Msg D)
    (α : Equiv.Perm (Fin N)) (π : ℕ → UntimedConfig Loc Msg D N) :
    IsAsyncSubroundRun A (fun t ↦ globalPerm α (π t)) ↔ IsAsyncSubroundRun A π :=
  ⟨fun h ↦ by simpa [globalPerm_symm_cancel] using isAsyncSubroundRun_globalPerm A α.symm h,
    isAsyncSubroundRun_globalPerm A α⟩

theorem isTimedSubroundRun_globalPerm (A : SymPointToPointAlg Loc Msg D) (α : Equiv.Perm (Fin N))
    {π : ℕ → TimedConfig Loc Msg D N} (h : IsTimedSubroundRun A π) :
    IsTimedSubroundRun A (fun t ↦ globalPerm α (π t)) := by
  rcases h with ⟨h0, hk⟩
  refine ⟨by dsimp only; rw [h0, globalPerm_globalInit], fun k ↦ ?_⟩
  rcases hk k with ⟨h1, h2, h3, h4⟩
  exact ⟨schedStepT_globalPerm A α h1, sndStepT_globalPerm A α h2,
    rcvStepT_globalPerm A α h3, compStep_globalPerm A α h4⟩

@[simp]
theorem isTimedSubroundRun_globalPerm_iff (A : SymPointToPointAlg Loc Msg D)
    (α : Equiv.Perm (Fin N)) (π : ℕ → TimedConfig Loc Msg D N) :
    IsTimedSubroundRun A (fun t ↦ globalPerm α (π t)) ↔ IsTimedSubroundRun A π :=
  ⟨fun h ↦ by simpa [globalPerm_symm_cancel] using isTimedSubroundRun_globalPerm A α.symm h,
    isTimedSubroundRun_globalPerm A α⟩

theorem holdsPS1_globalPerm (A : SymPointToPointAlg Loc Msg D) (α : Equiv.Perm (Fin N))
    {Δ : ℕ} {π : ℕ → TimedConfig Loc Msg D N} (h : HoldsPS1 A Δ π) :
    HoldsPS1 A Δ (fun t ↦ globalPerm α (π t)) := by
  intro r k hk hrun s m age hmem
  have hrun' := (procEnabled_globalPerm_iff α (π (4 * k - 2)) r A.locRcv).mp hrun
  exact h (α.symm r) k hk hrun' (α.symm s) m age (by simpa using hmem)

@[simp]
theorem holdsPS1_globalPerm_iff (A : SymPointToPointAlg Loc Msg D) (α : Equiv.Perm (Fin N))
    (Δ : ℕ) (π : ℕ → TimedConfig Loc Msg D N) :
    HoldsPS1 A Δ (fun t ↦ globalPerm α (π t)) ↔ HoldsPS1 A Δ π :=
  ⟨fun h ↦ by simpa [globalPerm_symm_cancel] using holdsPS1_globalPerm A α.symm h,
    holdsPS1_globalPerm A α⟩

theorem holdsPS2_globalPerm (A : SymPointToPointAlg Loc Msg D) (α : Equiv.Perm (Fin N))
    {Φ : ℕ} {π : ℕ → TimedConfig Loc Msg D N} (h : HoldsPS2 A Φ π) :
    HoldsPS2 A Φ (fun t ↦ globalPerm α (π t)) := by
  intro i k hk hcorr
  have hcorr' : ∀ l, 4 * k - 3 ≤ l → l ≤ 4 * (k + Φ) →
      ((π l).lstate (α.symm i)).pc ≠ A.locCrash :=
    fun l hl1 hl2 ↦ by simpa using hcorr l hl1 hl2
  rcases h (α.symm i) k hk hcorr' with ⟨t, ht1, ht2, hen⟩
  refine ⟨t, ht1, ht2, ?_⟩
  rcases hen with hen | hen | hen
  · exact Or.inl ((procEnabled_globalPerm_iff α (π t) i A.locSnd).mpr hen)
  · exact Or.inr (Or.inl ((procEnabled_globalPerm_iff α (π t) i A.locRcv).mpr hen))
  · exact Or.inr (Or.inr ((procEnabled_globalPerm_iff α (π t) i A.locComp).mpr hen))

@[simp]
theorem holdsPS2_globalPerm_iff (A : SymPointToPointAlg Loc Msg D) (α : Equiv.Perm (Fin N))
    (Φ : ℕ) (π : ℕ → TimedConfig Loc Msg D N) :
    HoldsPS2 A Φ (fun t ↦ globalPerm α (π t)) ↔ HoldsPS2 A Φ π :=
  ⟨fun h ↦ by simpa [globalPerm_symm_cancel] using holdsPS2_globalPerm A α.symm h,
    holdsPS2_globalPerm A α⟩

end PermutationAndTranspositionSymmetry

end Papers.arxiv_2112_08826

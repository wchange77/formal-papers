module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Kent, Ugur Y. Yavuz, Siddhartha
   Jayanti, Stephanie Balzer, Guy Blelloch, "Mechanized Metatheory of Forward Reasoning for
   End-to-End Linearizability Proofs", arXiv:2509.06872, https://arxiv.org/abs/2509.06872.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_06872.Tracker
import Mathlib.Tactic.Common

/-!
# Case Study: End-to-End Linearizability of a Concurrent Read/Write Register from Read/CAS

This module formalizes Section 5 of Kent, Yavuz, Jayanti, Balzer,
and Blelloch (`arXiv:2509.06872`): a concurrent read/write register (`RWCell`) implemented from
a base read/compare-and-swap register (`RCASCell`), together with an end-to-end linearizability
proof via the metaconfiguration tracking adequacy theorem (`adequacy`).

The register implementation is future-dependently linearizable: a `Write(y)` first reads the
current value `x` and then executes `CAS(x, y)`. If another process modifies the base cell
between those two lines, the `CAS` fails and the write never physically updates the base cell,
yet it linearizes immediately before the concurrent overwriting write.

## Main definitions

* `Papers.arxiv_2509_06872.RWObj`, `Papers.arxiv_2509_06872.RWOp`,
  `Papers.arxiv_2509_06872.rwDelta`, and `Papers.arxiv_2509_06872.rwObjectType` —
  specification of the high-level read/write register `RWCELL`.
* `Papers.arxiv_2509_06872.RCASObj`, `Papers.arxiv_2509_06872.RCASOp`,
  `Papers.arxiv_2509_06872.rcasDelta`, and `Papers.arxiv_2509_06872.rcasObjectType` —
  specification of the base read/CAS register `RCASCELL`.
* `Papers.arxiv_2509_06872.rwImpl` — the concurrent register implementation.

## Main results

* `Papers.arxiv_2509_06872.rwImpl_tracker_nonempty` — every well-formed augmented run of
  `rwImpl v₀` has an inhabited final tracker.
* `Papers.arxiv_2509_06872.rwImpl_linearizable` — end-to-end linearizability of `rwImpl v₀`
  for every process type `Proc` and initial value `v₀ : Val`.
* `Papers.arxiv_2509_06872.rwImpl_failed_cas_run_witness` — concrete two-process augmented
  execution exercising the future-dependent failed-CAS interleaving.
* `Papers.arxiv_2509_06872.badRegisterImpl_not_linearizable` — sharpness counterexample
  demonstrating that a faulty register fails linearizability via the completeness direction of
  `adequacy`.
-/

public section

namespace Papers.arxiv_2509_06872

universe u

/-! ### High-Level Read/Write Register Specification (`RWCELL`, §5) -/

/-- Singleton object identifier set `Ω = { RWCELL }` (`main.tex`, §5). -/
inductive RWObj where
  /-- The single concurrent read/write register cell. -/
  | rwCell
  deriving DecidableEq, Repr

/-- Operations `OP_RWCELL = { Read, Write }` supported by `RWCELL` (`main.tex`, §5). -/
inductive RWOp where
  /-- Read the current value stored in the cell. -/
  | read
  /-- Overwrite the cell with the supplied argument value. -/
  | write
  deriving DecidableEq, Repr

/-- Transition relation `δ_RWCELL` (`main.tex`, §5): `read` returns the current state without
mutating it; `write(y)` updates the state to `y` and returns `Val.unit`. -/
inductive rwDelta {Proc : Type u} : Val → Proc → RWOp → Val → Val → Val → Prop where
  /-- `Read` leaves state `σ` unchanged and returns `σ`. -/
  | read (σ : Val) (π : Proc) (arg : Val) : rwDelta σ π .read arg σ σ
  /-- `Write(arg)` sets state to `arg` and returns `Val.unit`. -/
  | write (σ : Val) (π : Proc) (arg : Val) : rwDelta σ π .write arg arg .unit

/-- Object type of `RWCELL` (`main.tex`, §5). -/
abbrev rwObjectType (Proc : Type u) : ObjectType.{u, 0, 0} Proc where
  State := Val
  Op := RWOp
  delta := rwDelta

/-- `Object` instance equipping `RWObj` with `rwObjectType`. -/
instance instObjectRWObj {Proc : Type u} : Object.{u, 0, 0, 0} Proc RWObj where
  type _ := rwObjectType Proc

/-! ### Base Read/CAS Register Specification (`RCASCELL`, §5) -/

/-- Singleton base-object identifier set `Ω̄ = { RCASCELL }` (`main.tex`, §5). -/
inductive RCASObj where
  /-- The single base read/CAS register cell. -/
  | rcasCell
  deriving DecidableEq, Repr

/-- Operations `OP_RCASCELL = { Read, CAS }` supported by `RCASCELL` (`main.tex`, §5). -/
inductive RCASOp where
  /-- Read the current value stored in the base cell. -/
  | read
  /-- Compare-and-swap taking `(cur, new)` as a `Val.pair`. -/
  | cas
  deriving DecidableEq, Repr

/-- Transition relation `δ_RCASCELL` (`main.tex`, §5): `read` returns the current state;
`cas (cur, new)` writes `new` and returns `bool true` when the state equals `cur`, and leaves
the state unchanged returning `bool false` otherwise. -/
inductive rcasDelta {Proc : Type u} : Val → Proc → RCASOp → Val → Val → Val → Prop where
  /-- `Read` leaves state `σ` unchanged and returns `σ`. -/
  | read (σ : Val) (π : Proc) (arg : Val) : rcasDelta σ π .read arg σ σ
  /-- Successful `CAS(σ, newVal)` updates the state to `newVal` and returns `true`. -/
  | casSuccess (σ newVal : Val) (π : Proc) :
      rcasDelta σ π .cas (.pair σ newVal) newVal (.bool true)
  /-- Failed `CAS(cur, newVal)` when `σ ≠ cur` leaves the state `σ` unchanged and returns
  `false`. -/
  | casFail (σ cur newVal : Val) (π : Proc) (hne : σ ≠ cur) :
      rcasDelta σ π .cas (.pair cur newVal) σ (.bool false)

/-- Object type of `RCASCELL` (`main.tex`, §5). -/
abbrev rcasObjectType (Proc : Type u) : ObjectType.{u, 0, 0} Proc where
  State := Val
  Op := RCASOp
  delta := rcasDelta

/-- `Object` instance equipping `RCASObj` with `rcasObjectType`. -/
instance instObjectRCASObj {Proc : Type u} : Object.{u, 0, 0, 0} Proc RCASObj where
  type _ := rcasObjectType Proc

/-! ### Concurrent Register Implementation (§5) -/

/-- Local register name `x` used by the `RWCELL` implementation (`main.tex`, §5). -/
@[expose]
def regX : String := "x"

/-- Implementation of `RWCELL` using `RCASCELL` (`main.tex`, §5):
* `Read`: reads `RCASCELL` into `x` and returns `x`.
* `Write(y)`: reads `RCASCELL` into `x`, executes `CAS(x, y)` on `RCASCELL`, and returns
  `Val.unit`. -/
@[expose]
def rwImpl {Proc : Type u} (v₀ : Val) :
    Implementation Proc RCASObj String RWObj.rwCell where
  initialState := v₀
  initialBaseStates := fun _ ↦ v₀
  procedures
    | .read =>
        [.assign regX (.invoke .rcasCell .read .unit),
         .ret (.var regX)]
    | .write =>
        [.assign regX (.invoke .rcasCell .read .unit),
         .invoke .rcasCell .cas (.pair (.var regX) .arg),
         .ret .unit]

/-! ### Helper Utilities for Finite Active Process Linearization -/

/-- Deduplicating filter preserving membership and producing a `Nodup` list. -/
private def filterDedup {α : Type u} [DecidableEq α] (p : α → Bool) : List α → List α
  | [] => []
  | a :: xs =>
      let rest := filterDedup p xs
      if p a && !(a ∈ rest) then a :: rest else rest

private theorem mem_filterDedup {α : Type u} [DecidableEq α] (p : α → Bool) (xs : List α)
    (x : α) : x ∈ filterDedup p xs ↔ x ∈ xs ∧ p x = true := by
  induction xs with
  | nil => simp [filterDedup]
  | cons a xs ih =>
    simp only [filterDedup]
    by_cases hpa : p a = true
    · by_cases hmem : a ∈ filterDedup p xs
      · have hcond : (p a && !decide (a ∈ filterDedup p xs)) = false := by simp [hpa, hmem]
        rw [ite_eq_right (by simp [hcond]), ih]
        constructor
        · intro hx
          exact ⟨List.mem_cons_of_mem a hx.1, hx.2⟩
        · rintro ⟨hx, hpx⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact ih.mp hmem
          · exact ⟨hx', hpx⟩
      · have hcond : (p a && !decide (a ∈ filterDedup p xs)) = true := by simp [hpa, hmem]
        rw [ite_eq_left (by simp [hcond]), List.mem_cons, ih]
        constructor
        · rintro (rfl | hx)
          · exact ⟨List.mem_cons_self, hpa⟩
          · exact ⟨List.mem_cons_of_mem a hx.1, hx.2⟩
        · rintro ⟨hx, hpx⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact Or.inl rfl
          · exact Or.inr ⟨hx', hpx⟩
    · have hcond : (p a && !decide (a ∈ filterDedup p xs)) = false := by simp [hpa]
      rw [ite_eq_right (by simp [hcond]), ih]
      constructor
      · intro hx
        exact ⟨List.mem_cons_of_mem a hx.1, hx.2⟩
      · rintro ⟨hx, hpx⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact absurd hpx hpa
        · exact ⟨hx', hpx⟩

private theorem filterDedup_nodup {α : Type u} [DecidableEq α] (p : α → Bool) (xs : List α) :
    (filterDedup p xs).Nodup := by
  induction xs with
  | nil => simp [filterDedup]
  | cons a xs ih =>
    simp only [filterDedup]
    by_cases h : (p a && !decide (a ∈ filterDedup p xs)) = true
    · rw [ite_eq_left (by simp [h]), List.nodup_cons]
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
      exact ⟨h.2, ih⟩
    · rw [ite_eq_right (by simp [h])]
      exact ih

/-- Linearize a duplicate-free list `L` of pending `Write` processes in sequence on `RWObj.rwCell`.
Every process in `L` transitions from `.pending .write (argOf q)` to `.linearized .unit`, while
all other processes retain their status. -/
private theorem multistep_linearize_writes {Proc : Type u} [DecidableEq Proc]
    (L : List Proc) (hnd : L.Nodup) (σ₀ : Val) (f₀ : Proc → Status Proc RWObj.rwCell)
    (argOf : Proc → Val)
    (hpend : ∀ q ∈ L, f₀ q = .pending .write (argOf q)) :
    ∃ σ₁ : Val,
      Multistep (ω := RWObj.rwCell) σ₀ f₀ L σ₁
        (fun q ↦ if q ∈ L then .linearized .unit else f₀ q) := by
  induction L generalizing σ₀ f₀ with
  | nil =>
    refine ⟨σ₀, ?_⟩
    simpa using Multistep.nil (ω := RWObj.rwCell) σ₀ f₀
  | cons q qs ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hqnot, hqsnd⟩
    let f₁ : Proc → Status Proc RWObj.rwCell :=
      fun x ↦ if x = q then .linearized .unit else f₀ x
    have hupd₁ : IsUpdate f₀ q (.linearized .unit) f₁ :=
      isUpdate_iff.mpr ⟨by simp [f₁], fun x hx ↦ by simp [f₁, hx]⟩
    have hstep₁ : Multistep (ω := RWObj.rwCell) σ₀ f₀ [q] (argOf q) f₁ :=
      Multistep.single (hpend q List.mem_cons_self) (rwDelta.write σ₀ q (argOf q)) hupd₁
    have hpend₁ : ∀ p ∈ qs, f₁ p = .pending .write (argOf p) := by
      intro p hp
      have hpne : p ≠ q := fun heq ↦ hqnot (heq ▸ hp)
      simp only [f₁, hpne, ↓reduceIte]
      exact hpend p (List.mem_cons_of_mem q hp)
    rcases ih hqsnd (argOf q) f₁ hpend₁ with ⟨σ₁, hms₂⟩
    have hfEq :
        (fun x ↦ if x ∈ qs then .linearized .unit else f₁ x) =
        (fun x ↦ if x ∈ q :: qs then .linearized .unit else f₀ x) := by
      funext x
      by_cases hxq : x = q
      · subst hxq
        simp [hqnot, f₁]
      · by_cases hxqs : x ∈ qs <;> simp [hxq, hxqs, f₁]
    rw [hfEq] at hms₂
    exact ⟨σ₁, hstep₁.trans hms₂⟩

/-! ### Inductive Invariant for `rwImpl` -/

/-- Well-formedness of every active frame in a configuration of `rwImpl`. -/
private def RWFrameWF {Proc : Type u}
    (c : ImplConfig Proc RCASObj String RWObj.rwCell) : Prop :=
  ∀ π f, c.outstanding π = some f →
    match f.op with
    | .read => f.pc = 0 ∨ (f.pc = 1 ∧ ∃ vr, f.registers regX = some vr)
    | .write => f.pc = 0 ∨ (f.pc = 1 ∧ ∃ vOld, f.registers regX = some vOld) ∨ f.pc = 2

/-- Desired atomic status of process `π` given its concrete frame `opt` and the current physical
value `v` of `RCASCELL`:
* idle / `pc = 0`: exact corresponding `idle` / `pending` status;
* `Read` at `pc = 1` with `x = some vr`: `linearized vr`;
* `Write` at `pc = 2`: `linearized unit`;
* `Write` at `pc = 1` with `x = some vOld`: always allows `pending write arg`, and additionally
  allows `linearized unit` whenever `vOld ≠ v` (accounting for future-dependent failed CAS). -/
private def WantedStatus {Proc : Type u} (v : Val)
    (opt : Option (Frame Proc String RWObj.rwCell)) (st : Status Proc RWObj.rwCell) : Prop :=
  match opt with
  | none => st = .idle
  | some fr =>
      match fr.op with
      | .read =>
          (fr.pc = 0 ∧ st = .pending .read fr.arg) ∨
          (fr.pc = 1 ∧ ∃ vr, fr.registers regX = some vr ∧ st = .linearized vr)
      | .write =>
          (fr.pc = 0 ∧ st = .pending .write fr.arg) ∨
          (fr.pc = 1 ∧
            (st = .pending .write fr.arg ∨
              (fr.registers regX ≠ some v ∧ st = .linearized .unit))) ∨
          (fr.pc = 2 ∧ st = .linearized .unit)

/-- An atomic status map `f` matches the concrete base configuration `c`. -/
private def WantedConfig {Proc : Type u}
    (c : ImplConfig Proc RCASObj String RWObj.rwCell)
    (f : Proc → Status Proc RWObj.rwCell) : Prop :=
  ∀ π, WantedStatus (c.baseStates .rcasCell) (c.outstanding π) (f π)

/-- Full inductive invariant on augmented configurations of `rwImpl`:
1. finitely many processes have outstanding frames,
2. every outstanding frame satisfies `RWFrameWF`, and
3. the tracker contains `(c.base.baseStates .rcasCell, f)` for every `f` satisfying
   `WantedConfig c.base f`. -/
private def RWInv {Proc : Type u}
    (c : AugConfig Proc RCASObj String RWObj.rwCell) : Prop :=
  (∃ active : List Proc, ∀ π, c.base.outstanding π ≠ none → π ∈ active) ∧
  RWFrameWF c.base ∧
  ∀ f, WantedConfig c.base f → c.tracker (c.base.baseStates .rcasCell) f

/-! ### Frame-Step Inversion Lemmas for `rwImpl` -/

private theorem frameEval_read_pc0 {Proc : Type u} {v₀ : Val} {π : Proc}
    {ε ε' : (ωb : RCASObj) → ObjState Proc ωb}
    {f : Frame Proc String RWObj.rwCell} {sig : ProcedureSignal Proc String RWObj.rwCell}
    (hop : f.op = .read) (hpc : f.pc = 0)
    (heval : FrameEval (rwImpl v₀) π ε f ε' sig) :
    ε' = ε ∧ ∃ ψ', IsUpdate f.registers regX (some (ε .rcasCell)) ψ' ∧
      sig = .next { f with pc := 1, registers := ψ' } := by
  cases heval with
  | cont hstmt hseval =>
    simp only [rwImpl, hop, hpc, List.getElem?_cons_zero, Option.some.injEq] at hstmt
    subst hstmt
    rcases hseval.assign_inv with ⟨val, hteval, hregUpd, _⟩
    rcases hteval.invoke_inv with ⟨ε₁, vArg, σ', hunit, hdelta, hbaseUpd⟩
    rcases hunit.unit_inv with ⟨hε₁, rfl⟩
    rw [hε₁] at hdelta hbaseUpd
    cases hdelta with
    | read =>
      have hεEq : ε' = ε := hbaseUpd.eq_self
      exact ⟨hεEq, _, hregUpd, by simp [hpc]⟩
  | goto hstmt hseval =>
    simp only [rwImpl, hop, hpc, List.getElem?_cons_zero, Option.some.injEq] at hstmt
    subst hstmt
    rcases hseval.assign_inv with ⟨_, _, _, hsig⟩
    cases hsig
  | ret hstmt hseval =>
    simp only [rwImpl, hop, hpc, List.getElem?_cons_zero, Option.some.injEq] at hstmt
    subst hstmt
    rcases hseval.assign_inv with ⟨_, _, _, hsig⟩
    cases hsig

private theorem frameEval_read_pc1 {Proc : Type u} {v₀ : Val} {π : Proc}
    {ε ε' : (ωb : RCASObj) → ObjState Proc ωb}
    {f : Frame Proc String RWObj.rwCell} {sig : ProcedureSignal Proc String RWObj.rwCell}
    (hop : f.op = .read) (hpc : f.pc = 1)
    (heval : FrameEval (rwImpl v₀) π ε f ε' sig) :
    ε' = ε ∧ ∃ vr, f.registers regX = some vr ∧ sig = .ret vr := by
  cases heval with
  | cont hstmt hseval =>
    simp only [rwImpl, hop, hpc, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at hstmt
    subst hstmt
    rcases hseval.ret_inv with ⟨_, _, _, hsig⟩
    cases hsig
  | goto hstmt hseval =>
    simp only [rwImpl, hop, hpc, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at hstmt
    subst hstmt
    rcases hseval.ret_inv with ⟨_, _, _, hsig⟩
    cases hsig
  | ret hstmt hseval =>
    simp only [rwImpl, hop, hpc, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at hstmt
    subst hstmt
    rcases hseval.ret_inv with ⟨val', hteval, _, hsig⟩
    cases hsig
    rcases hteval.var_inv with ⟨hεEq, hvar⟩
    exact ⟨hεEq, _, hvar, rfl⟩

private theorem frameEval_write_pc0 {Proc : Type u} {v₀ : Val} {π : Proc}
    {ε ε' : (ωb : RCASObj) → ObjState Proc ωb}
    {f : Frame Proc String RWObj.rwCell} {sig : ProcedureSignal Proc String RWObj.rwCell}
    (hop : f.op = .write) (hpc : f.pc = 0)
    (heval : FrameEval (rwImpl v₀) π ε f ε' sig) :
    ε' = ε ∧ ∃ ψ', IsUpdate f.registers regX (some (ε .rcasCell)) ψ' ∧
      sig = .next { f with pc := 1, registers := ψ' } := by
  cases heval with
  | cont hstmt hseval =>
    simp only [rwImpl, hop, hpc, List.getElem?_cons_zero, Option.some.injEq] at hstmt
    subst hstmt
    rcases hseval.assign_inv with ⟨val, hteval, hregUpd, _⟩
    rcases hteval.invoke_inv with ⟨ε₁, vArg, σ', hunit, hdelta, hbaseUpd⟩
    rcases hunit.unit_inv with ⟨hε₁, rfl⟩
    rw [hε₁] at hdelta hbaseUpd
    cases hdelta with
    | read =>
      have hεEq : ε' = ε := hbaseUpd.eq_self
      exact ⟨hεEq, _, hregUpd, by simp [hpc]⟩
  | goto hstmt hseval =>
    simp only [rwImpl, hop, hpc, List.getElem?_cons_zero, Option.some.injEq] at hstmt
    subst hstmt
    rcases hseval.assign_inv with ⟨_, _, _, hsig⟩
    cases hsig
  | ret hstmt hseval =>
    simp only [rwImpl, hop, hpc, List.getElem?_cons_zero, Option.some.injEq] at hstmt
    subst hstmt
    rcases hseval.assign_inv with ⟨_, _, _, hsig⟩
    cases hsig

private theorem frameEval_write_pc1 {Proc : Type u} {v₀ : Val} {π : Proc}
    {ε ε' : (ωb : RCASObj) → ObjState Proc ωb}
    {f : Frame Proc String RWObj.rwCell} {sig : ProcedureSignal Proc String RWObj.rwCell}
    (hop : f.op = .write) (hpc : f.pc = 1)
    (heval : FrameEval (rwImpl v₀) π ε f ε' sig) :
    ∃ vOld, f.registers regX = some vOld ∧
      sig = .next { f with pc := 2 } ∧
      ((ε .rcasCell = vOld ∧ ε' .rcasCell = f.arg) ∨
       (ε .rcasCell ≠ vOld ∧ ε' .rcasCell = ε .rcasCell)) := by
  cases heval with
  | cont hstmt hseval =>
    simp only [rwImpl, hop, hpc, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at hstmt
    subst hstmt
    rcases hseval.invoke_inv with ⟨ε₁, vArg, σ', vRet, hpair, hdelta, hbaseUpd, hψEq, _⟩
    subst hψEq
    rcases hpair.pair_inv with ⟨ε₂, v₁, v₂, hvar, harg, rfl⟩
    rcases hvar.var_inv with ⟨hε₂, hreg⟩
    subst hε₂
    rcases harg.arg_inv with ⟨hε₁, rfl⟩
    subst hε₁
    refine ⟨v₁, hreg, by simp [hpc], ?_⟩
    cases hdelta with
    | casSuccess =>
      exact Or.inl ⟨rfl, hbaseUpd.apply_self⟩
    | casFail _ _ _ hne =>
      exact Or.inr ⟨hne, hbaseUpd.apply_self⟩
  | goto hstmt hseval =>
    simp only [rwImpl, hop, hpc, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at hstmt
    subst hstmt
    rcases hseval.invoke_inv with ⟨_, _, _, _, _, _, _, _, hsig⟩
    cases hsig
  | ret hstmt hseval =>
    simp only [rwImpl, hop, hpc, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at hstmt
    subst hstmt
    rcases hseval.invoke_inv with ⟨_, _, _, _, _, _, _, _, hsig⟩
    cases hsig

private theorem frameEval_write_pc2 {Proc : Type u} {v₀ : Val} {π : Proc}
    {ε ε' : (ωb : RCASObj) → ObjState Proc ωb}
    {f : Frame Proc String RWObj.rwCell} {sig : ProcedureSignal Proc String RWObj.rwCell}
    (hop : f.op = .write) (hpc : f.pc = 2)
    (heval : FrameEval (rwImpl v₀) π ε f ε' sig) :
    ε' = ε ∧ sig = .ret .unit := by
  cases heval with
  | cont hstmt hseval =>
    simp only [rwImpl, hop, hpc, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at hstmt
    subst hstmt
    rcases hseval.ret_inv with ⟨_, _, _, hsig⟩
    cases hsig
  | goto hstmt hseval =>
    simp only [rwImpl, hop, hpc, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at hstmt
    subst hstmt
    rcases hseval.ret_inv with ⟨_, _, _, hsig⟩
    cases hsig
  | ret hstmt hseval =>
    simp only [rwImpl, hop, hpc, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at hstmt
    subst hstmt
    rcases hseval.ret_inv with ⟨val', hteval, _, hsig⟩
    cases hsig
    rcases hteval.unit_inv with ⟨hεEq, rfl⟩
    exact ⟨hεEq, rfl⟩

/-! ### Preservation of `RWInv` Across Every Step -/

/-- Helper updating the finite active-process list across a single-process update. -/
private theorem active_step {Proc : Type u}
    {c c' : ImplConfig Proc RCASObj String RWObj.rwCell} {π : Proc}
    {opt : Option (Frame Proc String RWObj.rwCell)}
    (hact : ∃ active : List Proc, ∀ q, c.outstanding q ≠ none → q ∈ active)
    (hupd : IsUpdate c.outstanding π opt c'.outstanding) :
    ∃ active' : List Proc, ∀ q, c'.outstanding q ≠ none → q ∈ active' := by
  classical
  rcases hact with ⟨active, hactive⟩
  refine ⟨π :: active, fun q hq ↦ ?_⟩
  by_cases hEq : q = π
  · subst hEq
    exact List.mem_cons_self
  · rw [hupd.apply_ne hEq] at hq
    exact List.mem_cons_of_mem π (hactive q hq)

/-- Helper updating `RWFrameWF` across a single-process update. -/
private theorem frameWF_step {Proc : Type u}
    {c c' : ImplConfig Proc RCASObj String RWObj.rwCell} {π : Proc}
    {opt : Option (Frame Proc String RWObj.rwCell)}
    (hwf : RWFrameWF c)
    (hupd : IsUpdate c.outstanding π opt c'.outstanding)
    (hnew : ∀ f, opt = some f →
      match f.op with
      | .read => f.pc = 0 ∨ (f.pc = 1 ∧ ∃ vr, f.registers regX = some vr)
      | .write => f.pc = 0 ∨ (f.pc = 1 ∧ ∃ vOld, f.registers regX = some vOld) ∨ f.pc = 2) :
    RWFrameWF c' := by
  classical
  intro q f hq
  by_cases hEq : q = π
  · subst hEq
    rw [hupd.apply_self] at hq
    exact hnew f hq
  · rw [hupd.apply_ne hEq] at hq
    exact hwf q f hq

/-- Preservation of tracker coverage during a successful `CAS` step at `Write`, `pc = 1`:
concurrent writes that observed the old value `v` and are required to be `.linearized .unit` in
the target configuration are linearized immediately before `π`. -/
private theorem rwInv_cas_success_step {Proc : Type u}
    {c c' : AugConfig Proc RCASObj String RWObj.rwCell}
    {π : Proc} {fr : Frame Proc String RWObj.rwCell}
    (hact : ∃ active : List Proc, ∀ q, c.base.outstanding q ≠ none → q ∈ active)
    (hcov : ∀ f, WantedConfig c.base f → c.tracker (c.base.baseStates .rcasCell) f)
    (hout : c.base.outstanding π = some fr)
    (hop : fr.op = .write)
    (hpc : fr.pc = 1)
    (hupd : IsUpdate c.base.outstanding π (some { fr with pc := 2 }) c'.base.outstanding)
    (hnewVal : c'.base.baseStates .rcasCell = fr.arg)
    (htrk : c'.tracker = linearizePending c.tracker)
    (f' : Proc → Status Proc RWObj.rwCell)
    (hwant' : WantedConfig c'.base f') :
    c'.tracker (c'.base.baseStates .rcasCell) f' := by
  classical
  rcases hact with ⟨active, hactive⟩
  set v : Val := c.base.baseStates .rcasCell
  -- Identify all other processes `q ≠ π` at `Write pc=1` that read `v` and need to be linearized.
  let needsLin : Proc → Prop := fun q ↦
    q ≠ π ∧ ∃ g, c.base.outstanding q = some g ∧
      g.op = .write ∧ g.pc = 1 ∧ g.registers regX = some v ∧ f' q = .linearized .unit
  let L : List Proc := filterDedup (fun q ↦ decide (needsLin q)) active
  have hLnd : L.Nodup := filterDedup_nodup _ active
  have hmemL : ∀ q, q ∈ L ↔ needsLin q := by
    intro q
    rw [mem_filterDedup]
    constructor
    · intro h
      exact of_decide_eq_true h.2
    · intro h
      refine ⟨hactive q ?_, decide_eq_true h⟩
      rcases h with ⟨_, g, hg, _⟩
      simp [hg]
  have hπNotMem : π ∉ L := fun h ↦ ((hmemL π).mp h).1 rfl
  let writeArg : Proc → Val := fun q ↦
    match c.base.outstanding q with
    | some g => g.arg
    | none => .unit
  let f₀ : Proc → Status Proc RWObj.rwCell := fun q ↦
    if q = π then .pending .write fr.arg
    else if q ∈ L then .pending .write (writeArg q)
    else f' q
  -- Step 1: Show `WantedConfig c.base f₀`, so `(v, f₀)` lies in `c.tracker`.
  have hwant₀ : WantedConfig c.base f₀ := by
    intro q
    by_cases hqπ : q = π
    · subst hqπ
      simp [WantedStatus, hout, hop, hpc, f₀]
    · by_cases hqL : q ∈ L
      · rcases (hmemL q).mp hqL with ⟨_, g, hg, hgop, hgpc, _, _⟩
        simp [WantedStatus, hg, hgop, hgpc, f₀, hqπ, hqL, writeArg]
      · have hqOut : c'.base.outstanding q = c.base.outstanding q := hupd.apply_ne hqπ
        have hqWant' := hwant' q
        rw [hqOut, hnewVal] at hqWant'
        simp only [f₀, hqπ, hqL, ↓reduceIte]
        cases hcq : c.base.outstanding q with
        | none =>
          rw [hcq] at hqWant'
          exact hqWant'
        | some g =>
          rw [hcq] at hqWant'
          cases hgop : g.op with
          | read =>
            simpa [WantedStatus, hgop] using hqWant'
          | write =>
            simp only [WantedStatus, hgop] at hqWant' ⊢
            rcases hqWant' with h0 | ⟨h1, hpend | ⟨_, hlin⟩⟩ | h2
            · exact Or.inl h0
            · exact Or.inr (Or.inl ⟨h1, Or.inl hpend⟩)
            · refine Or.inr (Or.inl ⟨h1, Or.inr ⟨?_, hlin⟩⟩)
              intro hregEq
              exact hqL ((hmemL q).mpr ⟨hqπ, g, hcq, hgop, h1, hregEq, hlin⟩)
            · exact Or.inr (Or.inr h2)
  have hmem₀ : c.tracker v f₀ := hcov f₀ hwant₀
  -- Step 2: Linearize all processes in `L` starting from `(v, f₀)`.
  have hpendL : ∀ q ∈ L, f₀ q = .pending .write (writeArg q) := by
    intro q hq
    have hqne : q ≠ π := ((hmemL q).mp hq).1
    simp [f₀, hqne, hq]
  rcases multistep_linearize_writes L hLnd v f₀ writeArg hpendL with ⟨σ₁, hmsL⟩
  -- Step 3: Linearize `π` last to reach `(fr.arg, f')`.
  let f₁ : Proc → Status Proc RWObj.rwCell :=
    fun q ↦ if q ∈ L then .linearized .unit else f₀ q
  have hπPend : f₁ π = .pending .write fr.arg := by
    simp [f₁, hπNotMem, f₀]
  have hπLin' : f' π = .linearized .unit := by
    have hπWant := hwant' π
    rw [hupd.apply_self] at hπWant
    simp only [WantedStatus, hop] at hπWant
    rcases hπWant with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, hlin⟩
    · simp at h0
    · simp at h1
    · exact hlin
  have hupdFinal : IsUpdate f₁ π (.linearized .unit) f' := by
    refine isUpdate_iff.mpr ⟨hπLin', fun q hqne ↦ ?_⟩
    by_cases hqL : q ∈ L
    · have hqLin : f' q = .linearized .unit := by
        rcases (hmemL q).mp hqL with ⟨_, _, _, _, _, _, hlin⟩
        exact hlin
      simp [f₁, hqL, hqLin]
    · simp [f₁, hqL, f₀, hqne]
  have hmsAll : Multistep (ω := RWObj.rwCell) v f₀ (L ++ [π]) fr.arg f' :=
    Multistep.snoc hmsL hπPend (rwDelta.write σ₁ π fr.arg) hupdFinal
  rw [htrk, hnewVal]
  exact linearizePending_iff.mpr ⟨v, f₀, L ++ [π], hmem₀, hmsAll⟩

/-- Preservation of `RWInv` across any `AugStep (rwImpl v₀)`. -/
private theorem rwInv_step {Proc : Type u} {v₀ : Val}
    {c c' : AugConfig Proc RCASObj String RWObj.rwCell}
    {π : Proc} {l : Line Proc RWObj.rwCell}
    (hinv : RWInv c) (hstep : AugStep (rwImpl v₀) c π l c') :
    RWInv c' := by
  classical
  rcases hinv with ⟨hact, hwf, hcov⟩
  rcases augStep_iff.mp hstep with ⟨himpl, htrk⟩
  cases himpl with
  | invoke hout hupd hbase =>
    rename_i op arg
    refine ⟨active_step hact hupd, frameWF_step hwf hupd ?_, ?_⟩
    · intro f hf
      cases hf
      cases op <;> exact Or.inl rfl
    · intro f' hwant'
      have hπPend : f' π = .pending op arg := by
        have hπWant := hwant' π
        rw [hupd.apply_self] at hπWant
        cases op
        · simp only [WantedStatus, initialFrame_op, initialFrame_pc, initialFrame_arg] at hπWant
          rcases hπWant with ⟨_, hp⟩ | ⟨h1, _⟩
          · exact hp
          · simp at h1
        · simp only [WantedStatus, initialFrame_op, initialFrame_pc, initialFrame_arg] at hπWant
          rcases hπWant with ⟨_, hp⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
          · exact hp
          · simp at h1
          · simp at h2
      let f₀ : Proc → Status Proc RWObj.rwCell := fun q ↦ if q = π then .idle else f' q
      have hwant₀ : WantedConfig c.base f₀ := by
        intro q
        by_cases hqπ : q = π
        · subst hqπ
          simp [WantedStatus, hout, f₀]
        · have hqWant := hwant' q
          rw [hupd.apply_ne hqπ, hbase] at hqWant
          simpa [f₀, hqπ] using hqWant
      have hupdF : IsUpdate f₀ π (.pending op arg) f' :=
        isUpdate_iff.mpr ⟨hπPend, fun q hqne ↦ by simp [f₀, hqne]⟩
      rw [htrk, hbase]
      exact mem_linearizePending_of_mem
        (evolveInv_iff.mpr ⟨f₀, hcov f₀ hwant₀, by simp [f₀], hupdF⟩)
  | intermediate hout hfeval hupd =>
    rename_i fr fr'
    have hfrWF := hwf π fr hout
    cases hop : fr.op with
    | read =>
      rw [hop] at hfrWF
      rcases hfrWF with hpc0 | ⟨hpc1, _, _⟩
      · -- `Read` pc = 0: reads base cell into `x`, moves to `pc = 1`.
        rcases frameEval_read_pc0 hop hpc0 hfeval with ⟨hbaseEq, ψ', hregUpd, hsigEq⟩
        cases hsigEq
        refine ⟨active_step hact hupd, frameWF_step hwf hupd ?_, ?_⟩
        · intro g hg
          cases hg
          simp [hop, hregUpd.apply_self]
        · intro f' hwant'
          have hπLin : f' π = .linearized (c.base.baseStates .rcasCell) := by
            have hπWant := hwant' π
            rw [hupd.apply_self] at hπWant
            simp only [WantedStatus, hop] at hπWant
            rcases hπWant with ⟨h0, _⟩ | ⟨_, vr, hreg, hlin⟩
            · simp at h0
            · have hEq : vr = c.base.baseStates .rcasCell :=
                Option.some.inj (hreg.symm.trans hregUpd.apply_self)
              exact hEq ▸ hlin
          let f₀ : Proc → Status Proc RWObj.rwCell :=
            fun q ↦ if q = π then .pending .read fr.arg else f' q
          have hwant₀ : WantedConfig c.base f₀ := by
            intro q
            by_cases hqπ : q = π
            · subst hqπ
              simp [WantedStatus, hout, hop, hpc0, f₀]
            · have hqWant := hwant' q
              rw [hupd.apply_ne hqπ, hbaseEq] at hqWant
              simpa [f₀, hqπ] using hqWant
          have hupdF : IsUpdate f₀ π (.linearized (c.base.baseStates .rcasCell)) f' :=
            isUpdate_iff.mpr ⟨hπLin, fun q hqne ↦ by simp [f₀, hqne]⟩
          rw [htrk, hbaseEq]
          exact linearizePending_snoc (mem_linearizePending_of_mem (hcov f₀ hwant₀))
            (by simp [f₀]) (rwDelta.read (c.base.baseStates .rcasCell) π fr.arg) hupdF
      · -- `Read` pc = 1 cannot produce `.next` (it returns).
        rcases frameEval_read_pc1 hop hpc1 hfeval with ⟨_, _, _, hsig⟩
        cases hsig
    | write =>
      rw [hop] at hfrWF
      rcases hfrWF with hpc0 | ⟨hpc1, _, _⟩ | hpc2
      · -- `Write` pc = 0: reads base cell into `x`, moves to `pc = 1`.
        rcases frameEval_write_pc0 hop hpc0 hfeval with ⟨hbaseEq, ψ', hregUpd, hsigEq⟩
        cases hsigEq
        refine ⟨active_step hact hupd, frameWF_step hwf hupd ?_, ?_⟩
        · intro g hg
          cases hg
          simp [hop, hregUpd.apply_self]
        · intro f' hwant'
          have hπPend : f' π = .pending .write fr.arg := by
            have hπWant := hwant' π
            rw [hupd.apply_self, hbaseEq] at hπWant
            simp only [WantedStatus, hop] at hπWant
            rcases hπWant with ⟨h0, _⟩ | ⟨_, hp | ⟨hne, _⟩⟩ | ⟨h2, _⟩
            · simp at h0
            · exact hp
            · exact absurd hregUpd.apply_self hne
            · simp at h2
          have hwant₀ : WantedConfig c.base f' := by
            intro q
            by_cases hqπ : q = π
            · subst hqπ
              simp [WantedStatus, hout, hop, hpc0, hπPend]
            · have hqWant := hwant' q
              rw [hupd.apply_ne hqπ, hbaseEq] at hqWant
              exact hqWant
          rw [htrk, hbaseEq]
          exact mem_linearizePending_of_mem (hcov f' hwant₀)
      · -- `Write` pc = 1: executes `CAS(x, arg)` and moves to `pc = 2`.
        rcases frameEval_write_pc1 hop hpc1 hfeval with
          ⟨vOld, hregOld, hsigEq, ⟨_, hNewVal⟩ | ⟨hFailNe, hSameVal⟩⟩
        · -- Subcase A: `CAS` succeeds (`c.base.baseStates .rcasCell = vOld`).
          cases hsigEq
          refine ⟨active_step hact hupd, frameWF_step hwf hupd ?_, ?_⟩
          · intro g hg
            cases hg
            simp [hop]
          · intro f' hwant'
            exact rwInv_cas_success_step hact hcov hout hop hpc1 hupd hNewVal htrk f' hwant'
        · -- Subcase B: `CAS` fails (`c.base.baseStates .rcasCell ≠ vOld`); value unchanged.
          cases hsigEq
          refine ⟨active_step hact hupd, frameWF_step hwf hupd ?_, ?_⟩
          · intro g hg
            cases hg
            simp [hop]
          · intro f' hwant'
            have hπLin : f' π = .linearized .unit := by
              have hπWant := hwant' π
              rw [hupd.apply_self] at hπWant
              simp only [WantedStatus, hop] at hπWant
              rcases hπWant with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, hlin⟩
              · simp at h0
              · simp at h1
              · exact hlin
            have hwant₀ : WantedConfig c.base f' := by
              intro q
              by_cases hqπ : q = π
              · subst hqπ
                simp only [WantedStatus, hout, hop, hpc1]
                refine Or.inr (Or.inl ⟨trivial, Or.inr ⟨?_, hπLin⟩⟩)
                rw [hregOld]
                intro hEq
                exact hFailNe (Option.some.inj hEq).symm
              · have hqWant := hwant' q
                rw [hupd.apply_ne hqπ, hSameVal] at hqWant
                exact hqWant
            rw [htrk, hSameVal]
            exact mem_linearizePending_of_mem (hcov f' hwant₀)
      · -- `Write` pc = 2 cannot produce `.next` (it returns).
        rcases frameEval_write_pc2 hop hpc2 hfeval with ⟨_, hsig⟩
        cases hsig
  | response hout hfeval hupd =>
    rename_i fr val
    have hfrWF := hwf π fr hout
    cases hop : fr.op with
    | read =>
      rw [hop] at hfrWF
      rcases hfrWF with hpc0 | ⟨hpc1, _, _⟩
      · rcases frameEval_read_pc0 hop hpc0 hfeval with ⟨_, _, _, hsig⟩
        cases hsig
      · rcases frameEval_read_pc1 hop hpc1 hfeval with ⟨hbaseEq, vr, hreg, hsigEq⟩
        cases hsigEq
        refine ⟨active_step hact hupd, frameWF_step hwf hupd (by intro _ h; cases h), ?_⟩
        intro f' hwant'
        have hπIdle : f' π = .idle := by
          have hπWant := hwant' π
          rw [hupd.apply_self] at hπWant
          exact hπWant
        let f₀ : Proc → Status Proc RWObj.rwCell :=
          fun q ↦ if q = π then .linearized val else f' q
        have hwant₀ : WantedConfig c.base f₀ := by
          intro q
          by_cases hqπ : q = π
          · subst hqπ
            simp [WantedStatus, hout, hop, hpc1, f₀, hreg]
          · have hqWant := hwant' q
            rw [hupd.apply_ne hqπ, hbaseEq] at hqWant
            simpa [f₀, hqπ] using hqWant
        have hupdF : IsUpdate f₀ π .idle f' :=
          isUpdate_iff.mpr ⟨hπIdle, fun q hqne ↦ by simp [f₀, hqne]⟩
        rw [htrk, hbaseEq]
        exact mem_linearizePending_of_mem
          (evolveRet_iff.mpr ⟨f₀, hcov f₀ hwant₀, by simp [f₀], hupdF⟩)
    | write =>
      rw [hop] at hfrWF
      rcases hfrWF with hpc0 | ⟨hpc1, _, _⟩ | hpc2
      · rcases frameEval_write_pc0 hop hpc0 hfeval with ⟨_, _, _, hsig⟩
        cases hsig
      · rcases frameEval_write_pc1 hop hpc1 hfeval with ⟨_, _, hsig, _⟩
        cases hsig
      · rcases frameEval_write_pc2 hop hpc2 hfeval with ⟨hbaseEq, hsigEq⟩
        cases hsigEq
        refine ⟨active_step hact hupd, frameWF_step hwf hupd (by intro _ h; cases h), ?_⟩
        intro f' hwant'
        have hπIdle : f' π = .idle := by
          have hπWant := hwant' π
          rw [hupd.apply_self] at hπWant
          exact hπWant
        let f₀ : Proc → Status Proc RWObj.rwCell :=
          fun q ↦ if q = π then .linearized .unit else f' q
        have hwant₀ : WantedConfig c.base f₀ := by
          intro q
          by_cases hqπ : q = π
          · subst hqπ
            simp [WantedStatus, hout, hop, hpc2, f₀]
          · have hqWant := hwant' q
            rw [hupd.apply_ne hqπ, hbaseEq] at hqWant
            simpa [f₀, hqπ] using hqWant
        have hupdF : IsUpdate f₀ π .idle f' :=
          isUpdate_iff.mpr ⟨hπIdle, fun q hqne ↦ by simp [f₀, hqne]⟩
        rw [htrk, hbaseEq]
        exact mem_linearizePending_of_mem
          (evolveRet_iff.mpr ⟨f₀, hcov f₀ hwant₀, by simp [f₀], hupdF⟩)

/-- Every well-formed augmented run of `rwImpl v₀` maintains `RWInv`. -/
private theorem rwInv_of_wfAug {Proc : Type u} (v₀ : Val)
    {r : Run (AugConfig Proc RCASObj String RWObj.rwCell) Proc RWObj.rwCell}
    (hr : WFAug (rwImpl v₀) r) :
    RWInv r.final := by
  induction hr with
  | initial =>
    refine ⟨⟨[], fun π h ↦ absurd rfl h⟩, ?_, ?_⟩
    · intro π f hf
      simp only [Run.final_initial, initialAugConfig_base,
        Implementation.initialConfig_outstanding] at hf
      cases hf
    · intro f hwant
      have hfEq : f = fun _ ↦ .idle := by
        funext π
        exact hwant π
      rw [hfEq]
      exact initialTracker_self (Proc := Proc) (ω := RWObj.rwCell) v₀
  | step _ hstep ih =>
    exact rwInv_step ih hstep

/-- Every configuration satisfying `RWFrameWF` admits a canonical status map satisfying
`WantedConfig`. -/
private theorem exists_wantedConfig {Proc : Type u}
    {c : ImplConfig Proc RCASObj String RWObj.rwCell} (hwf : RWFrameWF c) :
    ∃ f, WantedConfig c f := by
  refine ⟨fun π ↦
    match c.outstanding π with
    | none => .idle
    | some fr =>
        match fr.op with
        | .read =>
            match fr.pc, fr.registers regX with
            | 0, _ => .pending .read fr.arg
            | _, some vr => .linearized vr
            | _, none => .pending .read fr.arg
        | .write =>
            match fr.pc with
            | 0 => .pending .write fr.arg
            | 1 => .pending .write fr.arg
            | _ => .linearized .unit, fun π ↦ ?_⟩
  cases hcq : c.outstanding π with
  | none =>
    simp [WantedStatus, hcq]
  | some fr =>
    have hfr := hwf π fr hcq
    cases hop : fr.op with
    | read =>
      rw [hop] at hfr
      rcases hfr with hpc0 | ⟨hpc1, vr, hvr⟩
      · simp [WantedStatus, hcq, hop, hpc0]
      · simp [WantedStatus, hcq, hop, hpc1, hvr]
    | write =>
      rw [hop] at hfr
      rcases hfr with hpc0 | ⟨hpc1, _, _⟩ | hpc2
      · simp [WantedStatus, hcq, hop, hpc0]
      · simp [WantedStatus, hcq, hop, hpc1]
      · simp [WantedStatus, hcq, hop, hpc2]

/-! ### Main Case Study Results (§5) -/

/-- Every well-formed augmented run of the concurrent Read/Write register `rwImpl v₀` has an
inhabited final tracker (`main.tex`, §5). -/
theorem rwImpl_tracker_nonempty {Proc : Type u} (v₀ : Val)
    (r : Run (AugConfig Proc RCASObj String RWObj.rwCell) Proc RWObj.rwCell)
    (hr : WFAug (rwImpl v₀) r) :
    ∃ σ f, r.final.tracker σ f := by
  rcases rwInv_of_wfAug v₀ hr with ⟨_, hwf, hcov⟩
  rcases exists_wantedConfig hwf with ⟨f, hwant⟩
  exact ⟨r.final.base.baseStates .rcasCell, f, hcov f hwant⟩

/-- **Case Study Theorem (`main.tex`, §5)**: the concurrent read/write register `rwImpl v₀`
implemented from a read/CAS base register is linearizable for any process type `Proc` and any
initial value `v₀ : Val`, proved end-to-end via `adequacy`. -/
theorem rwImpl_linearizable {Proc : Type u} (v₀ : Val) :
    Linearizable (rwImpl (Proc := Proc) v₀) :=
  linearizable_of_tracker_nonempty (rwImpl v₀) (rwImpl_tracker_nonempty v₀)

/-! ### Non-Vacuity & Sharpness Witnesses -/

/-- Concrete two-process (`Bool`) non-vacuity witness exercising the future-dependent failed-CAS
interleaving of `rwImpl (.int 0)`:
1. `false` invokes `Write(1)` and reads `0`;
2. `true` invokes `Write(2)`, reads `0`, succeeds `CAS(0, 2)` (cell becomes `2`), and returns;
3. `false` executes `CAS(0, 1)` (which **fails**, leaving cell at `2`) and returns;
4. `true` invokes `Read`, reads `2`, and returns `2`.

The resulting well-formed augmented run has final physical state `2` and an inhabited tracker
containing `(Val.int 2, fun _ ↦ Status.idle)`. -/
theorem rwImpl_failed_cas_run_witness :
    ∃ r : Run (AugConfig Bool RCASObj String RWObj.rwCell) Bool RWObj.rwCell,
      WFAug (rwImpl (.int 0)) r ∧
      r.final.base.baseStates .rcasCell = .int 2 ∧
      r.final.tracker (.int 2) (fun _ ↦ .idle) := by
  let reg0 : String → Option Val := fun x ↦ if x = regX then some (.int 0) else none
  let reg2 : String → Option Val := fun x ↦ if x = regX then some (.int 2) else none
  let fF0 : Frame Bool String RWObj.rwCell := initialFrame .write (.int 1)
  let fF1 : Frame Bool String RWObj.rwCell := { fF0 with pc := 1, registers := reg0 }
  let fF2 : Frame Bool String RWObj.rwCell := { fF1 with pc := 2 }
  let fT0 : Frame Bool String RWObj.rwCell := initialFrame .write (.int 2)
  let fT1 : Frame Bool String RWObj.rwCell := { fT0 with pc := 1, registers := reg0 }
  let fT2 : Frame Bool String RWObj.rwCell := { fT1 with pc := 2 }
  let fR0 : Frame Bool String RWObj.rwCell := initialFrame .read .unit
  let fR1 : Frame Bool String RWObj.rwCell := { fR0 with pc := 1, registers := reg2 }
  let b0 : ImplConfig Bool RCASObj String RWObj.rwCell := (rwImpl (.int 0)).initialConfig
  let b1 : ImplConfig Bool RCASObj String RWObj.rwCell :=
    ⟨fun p ↦ if p = false then some fF0 else none, fun _ ↦ .int 0⟩
  let b2 : ImplConfig Bool RCASObj String RWObj.rwCell :=
    ⟨fun p ↦ if p = false then some fF1 else none, fun _ ↦ .int 0⟩
  let b3 : ImplConfig Bool RCASObj String RWObj.rwCell :=
    ⟨fun p ↦ if p = false then some fF1 else some fT0, fun _ ↦ .int 0⟩
  let b4 : ImplConfig Bool RCASObj String RWObj.rwCell :=
    ⟨fun p ↦ if p = false then some fF1 else some fT1, fun _ ↦ .int 0⟩
  let b5 : ImplConfig Bool RCASObj String RWObj.rwCell :=
    ⟨fun p ↦ if p = false then some fF1 else some fT2, fun _ ↦ .int 2⟩
  let b6 : ImplConfig Bool RCASObj String RWObj.rwCell :=
    ⟨fun p ↦ if p = false then some fF1 else none, fun _ ↦ .int 2⟩
  let b7 : ImplConfig Bool RCASObj String RWObj.rwCell :=
    ⟨fun p ↦ if p = false then some fF2 else none, fun _ ↦ .int 2⟩
  let b8 : ImplConfig Bool RCASObj String RWObj.rwCell :=
    ⟨fun _ ↦ none, fun _ ↦ .int 2⟩
  let b9 : ImplConfig Bool RCASObj String RWObj.rwCell :=
    ⟨fun p ↦ if p = true then some fR0 else none, fun _ ↦ .int 2⟩
  let b10 : ImplConfig Bool RCASObj String RWObj.rwCell :=
    ⟨fun p ↦ if p = true then some fR1 else none, fun _ ↦ .int 2⟩
  let b11 : ImplConfig Bool RCASObj String RWObj.rwCell :=
    ⟨fun _ ↦ none, fun _ ↦ .int 2⟩
  let rImpl : Run (ImplConfig Bool RCASObj String RWObj.rwCell) Bool RWObj.rwCell :=
    .step (.step (.step (.step (.step (.step (.step (.step (.step (.step (.step
      (.initial b0)
      false (.invoke .write (.int 1)) b1)
      false .intermediate b2)
      true (.invoke .write (.int 2)) b3)
      true .intermediate b4)
      true .intermediate b5)
      true (.response .unit) b6)
      false .intermediate b7)
      false (.response .unit) b8)
      true (.invoke .read .unit) b9)
      true .intermediate b10)
      true (.response (.int 2)) b11
  have hwfImpl : WFImpl (rwImpl (.int 0)) rImpl := by
    refine .step (.step (.step (.step (.step (.step (.step (.step (.step (.step (.step
      .initial ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
    · exact .invoke rfl (isUpdate_iff.mpr ⟨rfl, fun x hx ↦ by cases x <;> simp_all [b0, b1]⟩) rfl
    · refine .intermediate rfl ?_
        (isUpdate_iff.mpr ⟨rfl, fun x hx ↦ by cases x <;> simp_all [b1, b2]⟩)
      exact .cont rfl (.assign (.invoke .unit (.read (.int 0) false .unit)
        (isDepUpdate_iff.mpr ⟨rfl, fun x hx ↦ by cases x; exact absurd rfl hx⟩))
        (isUpdate_iff.mpr ⟨rfl, fun x hx ↦ by simp [reg0, hx, fF0]⟩))
    · exact .invoke rfl (isUpdate_iff.mpr ⟨rfl, fun x hx ↦ by cases x <;> simp_all [b2, b3]⟩) rfl
    · refine .intermediate rfl ?_
        (isUpdate_iff.mpr ⟨rfl, fun x hx ↦ by cases x <;> simp_all [b3, b4]⟩)
      exact .cont rfl (.assign (.invoke .unit (.read (.int 0) true .unit)
        (isDepUpdate_iff.mpr ⟨rfl, fun x hx ↦ by cases x; exact absurd rfl hx⟩))
        (isUpdate_iff.mpr ⟨rfl, fun x hx ↦ by simp [reg0, hx, fT0]⟩))
    · refine .intermediate rfl ?_
        (isUpdate_iff.mpr ⟨rfl, fun x hx ↦ by cases x <;> simp_all [b4, b5]⟩)
      exact .cont rfl (.invoke (.pair (.var (by simp [fT1, reg0])) .arg)
        (.casSuccess (.int 0) (.int 2) true)
        (isDepUpdate_iff.mpr ⟨rfl, fun x hx ↦ by cases x; exact absurd rfl hx⟩))
    · refine .response rfl ?_
        (isUpdate_iff.mpr ⟨rfl, fun x hx ↦ by cases x <;> simp_all [b5, b6]⟩)
      exact .ret rfl (.ret .unit)
    · refine .intermediate rfl ?_
        (isUpdate_iff.mpr ⟨rfl, fun x hx ↦ by cases x <;> simp_all [b6, b7]⟩)
      exact .cont rfl (.invoke (.pair (.var (by simp [fF1, reg0])) .arg)
        (.casFail (.int 2) (.int 0) (.int 1) false (by simp))
        (isDepUpdate_iff.mpr ⟨rfl, fun x hx ↦ by cases x; exact absurd rfl hx⟩))
    · refine .response rfl ?_
        (isUpdate_iff.mpr ⟨rfl, fun x hx ↦ by cases x <;> simp_all [b7, b8]⟩)
      exact .ret rfl (.ret .unit)
    · exact .invoke rfl (isUpdate_iff.mpr ⟨rfl, fun x hx ↦ by cases x <;> simp_all [b8, b9]⟩) rfl
    · refine .intermediate rfl ?_
        (isUpdate_iff.mpr ⟨rfl, fun x hx ↦ by cases x <;> simp_all [b9, b10]⟩)
      exact .cont rfl (.assign (.invoke .unit (.read (.int 2) true .unit)
        (isDepUpdate_iff.mpr ⟨rfl, fun x hx ↦ by cases x; exact absurd rfl hx⟩))
        (isUpdate_iff.mpr ⟨rfl, fun x hx ↦ by simp [reg2, hx, fR0]⟩))
    · refine .response rfl ?_
        (isUpdate_iff.mpr ⟨rfl, fun x hx ↦ by cases x <;> simp_all [b10, b11]⟩)
      exact .ret rfl (.ret (.var (by simp [fR1, reg2])))
  have hwfAug : WFAug (rwImpl (.int 0)) (embed (rwImpl (.int 0)) rImpl) := wfAug_embed hwfImpl
  refine ⟨embed (rwImpl (.int 0)) rImpl, hwfAug, rfl, ?_⟩
  rcases rwInv_of_wfAug (.int 0) hwfAug with ⟨_, _, hcov⟩
  exact hcov (fun _ ↦ .idle) (fun _ ↦ rfl)

/-- Faulty register implementation whose `Read` always returns `0` and whose `Write` ignores its
argument, used as a sharpness counterexample to confirm `Linearizable` is non-trivial. -/
@[expose]
def badRegisterImpl {Proc : Type u} :
    Implementation Proc RCASObj String RWObj.rwCell where
  initialState := .int 0
  initialBaseStates := fun _ ↦ .int 0
  procedures
    | .read => [.ret (.int 0)]
    | .write => [.ret .unit]

/-- Sharpness counterexample: `badRegisterImpl` is not linearizable, proved by exhibiting a
well-formed augmented run whose final tracker becomes empty and applying the completeness
direction of `adequacy`. -/
theorem badRegisterImpl_not_linearizable :
    ¬ Linearizable (badRegisterImpl (Proc := Bool)) := by
  intro hlin
  let b0 : ImplConfig Bool RCASObj String RWObj.rwCell := badRegisterImpl.initialConfig
  let b1 : ImplConfig Bool RCASObj String RWObj.rwCell :=
    ⟨fun p ↦ if p = false then some (initialFrame .write (.int 1)) else none, fun _ ↦ .int 0⟩
  let b2 : ImplConfig Bool RCASObj String RWObj.rwCell := b0
  let b3 : ImplConfig Bool RCASObj String RWObj.rwCell :=
    ⟨fun p ↦ if p = false then some (initialFrame .read .unit) else none, fun _ ↦ .int 0⟩
  let b4 : ImplConfig Bool RCASObj String RWObj.rwCell := b0
  let rImpl : Run (ImplConfig Bool RCASObj String RWObj.rwCell) Bool RWObj.rwCell :=
    .step (.step (.step (.step (.initial b0)
      false (.invoke .write (.int 1)) b1)
      false (.response .unit) b2)
      false (.invoke .read .unit) b3)
      false (.response (.int 0)) b4
  have hwfImpl : WFImpl (badRegisterImpl (Proc := Bool)) rImpl := by
    refine .step (.step (.step (.step .initial ?_) ?_) ?_) ?_
    · exact .invoke rfl (isUpdate_iff.mpr ⟨rfl, fun x hx ↦ by cases x <;> simp_all [b0, b1]⟩) rfl
    · refine .response rfl (.ret rfl (.ret .unit))
        (isUpdate_iff.mpr ⟨rfl, fun x hx ↦ by cases x <;> simp_all [b1, b2, b0]⟩)
    · exact .invoke rfl
        (isUpdate_iff.mpr ⟨rfl, fun x hx ↦ by cases x <;> simp_all [b2, b3, b0]⟩) rfl
    · refine .response rfl (.ret rfl (.ret .int))
        (isUpdate_iff.mpr ⟨rfl, fun x hx ↦ by cases x <;> simp_all [b3, b4, b0]⟩)
  have hwfAug : WFAug (badRegisterImpl (Proc := Bool)) (embed badRegisterImpl rImpl) :=
    wfAug_embed hwfImpl
  rcases tracker_nonempty_of_linearizable badRegisterImpl hlin hwfAug with ⟨σ, f, hmem⟩
  have hms_inv : ∀ σ₁ σ₂ (f₁ f₂ : Bool → Status Bool RWObj.rwCell) πs,
      Multistep (ω := RWObj.rwCell) σ₁ f₁ πs σ₂ f₂ →
      (∀ p, f₁ p = .idle) → σ₂ = σ₁ ∧ ∀ p, f₂ p = .idle := by
    intro σ₁ σ₂ f₁ f₂ πs hms hidle
    induction hms with
    | nil => exact ⟨rfl, hidle⟩
    | snoc _ hpend _ _ ih =>
      rcases ih hidle with ⟨_, hid⟩
      have hcontra := (hid _).symm.trans hpend
      cases hcontra
  have hms_one_write : ∀ σ₁ σ₂ (f₁ f₂ : Bool → Status Bool RWObj.rwCell) πs,
      Multistep (ω := RWObj.rwCell) σ₁ f₁ πs σ₂ f₂ →
      f₁ false = .pending .write (.int 1) → f₁ true = .idle →
      (σ₂ = σ₁ ∧ f₂ false = .pending .write (.int 1) ∧ f₂ true = .idle) ∨
      (σ₂ = .int 1 ∧ f₂ false = .linearized .unit ∧ f₂ true = .idle) := by
    intro σ₁ σ₂ f₁ f₂ πs hms hF hT
    induction hms with
    | nil => exact Or.inl ⟨rfl, hF, hT⟩
    | snoc _ hpend hdelta hupd ih =>
      rename_i σa σb f0 fa fb _ π op arg res _
      rcases ih hF hT with ⟨_, hFa, hTa⟩ | ⟨_, hFa, hTa⟩
      · cases π
        · rw [hFa] at hpend
          cases hpend
          cases hdelta
          exact Or.inr ⟨rfl, hupd.apply_self, by rw [hupd.apply_ne (by decide), hTa]⟩
        · rw [hTa] at hpend
          cases hpend
      · cases π
        · rw [hFa] at hpend
          cases hpend
        · rw [hTa] at hpend
          cases hpend
  have hms_one_read : ∀ σ₁ σ₂ (f₁ f₂ : Bool → Status Bool RWObj.rwCell) πs,
      Multistep (ω := RWObj.rwCell) σ₁ f₁ πs σ₂ f₂ →
      f₁ false = .pending .read .unit → f₁ true = .idle →
      (σ₂ = σ₁ ∧ f₂ false = .pending .read .unit ∧ f₂ true = .idle) ∨
      (σ₂ = σ₁ ∧ f₂ false = .linearized σ₁ ∧ f₂ true = .idle) := by
    intro σ₁ σ₂ f₁ f₂ πs hms hF hT
    induction hms with
    | nil => exact Or.inl ⟨rfl, hF, hT⟩
    | snoc _ hpend hdelta hupd ih =>
      rename_i σa σb f0 fa fb _ π op arg res _
      rcases ih hF hT with ⟨hσ, hFa, hTa⟩ | ⟨_, hFa, hTa⟩
      · cases π
        · rw [hFa] at hpend
          cases hpend
          cases hdelta
          exact Or.inr ⟨hσ, hσ ▸ hupd.apply_self, by rw [hupd.apply_ne (by decide), hTa]⟩
        · rw [hTa] at hpend
          cases hpend
      · cases π
        · rw [hFa] at hpend
          cases hpend
        · rw [hTa] at hpend
          cases hpend
  simp only [rImpl, embed_step, embed_initial, Run.final_step, Run.final_initial,
    evolve_response] at hmem
  rcases linearizePending_iff.mp hmem with ⟨σ4, f4, πs4, hev4, _⟩
  rcases evolveRet_iff.mp hev4 with ⟨f3', hmem3, hlin3, _⟩
  rw [evolve_invoke] at hmem3
  rcases linearizePending_iff.mp hmem3 with ⟨σ3, f3, πs3, hev3, hms3⟩
  rcases evolveInv_iff.mp hev3 with ⟨f2', hmem2, _, hupd3⟩
  rcases linearizePending_iff.mp hmem2 with ⟨σ2, f2, πs2, hev2, hms2⟩
  rcases evolveRet_iff.mp hev2 with ⟨f1', hmem1, hlin1, hupd2⟩
  rw [evolve_invoke] at hmem1
  rcases linearizePending_iff.mp hmem1 with ⟨σ1, f1, πs1, hev1, hms1⟩
  rcases evolveInv_iff.mp hev1 with ⟨f0, hmem0, _, hupd1⟩
  rcases initialTracker_iff.mp hmem0 with ⟨rfl, rfl⟩
  have hf1F : f1 false = .pending .write (.int 1) := hupd1.apply_self
  have hf1T : f1 true = .idle := hupd1.apply_ne (by decide)
  rcases hms_one_write (.int 0) σ2 f1 f1' πs1 hms1 hf1F hf1T with
    ⟨_, hF1', _⟩ | ⟨hσ2, _, hT1'⟩
  · rw [hF1'] at hlin1
    cases hlin1
  have hf2Idle : ∀ p, f2 p = .idle := by
    intro p
    cases p
    · exact hupd2.apply_self
    · rw [hupd2.apply_ne (by decide), hT1']
  rcases hms_inv σ2 σ3 f2 f2' πs2 hms2 hf2Idle with ⟨hσ3, hf2'Idle⟩
  have hf3F : f3 false = .pending .read .unit := hupd3.apply_self
  have hf3T : f3 true = .idle := by rw [hupd3.apply_ne (by decide), hf2'Idle true]
  rcases hms_one_read σ3 σ4 f3 f3' πs3 hms3 hf3F hf3T with
    ⟨_, hF3', _⟩ | ⟨_, hF3', _⟩
  · rw [hF3'] at hlin3
    cases hlin3
  · rw [hF3', hσ3, hσ2] at hlin3
    cases hlin3

end Papers.arxiv_2509_06872

end

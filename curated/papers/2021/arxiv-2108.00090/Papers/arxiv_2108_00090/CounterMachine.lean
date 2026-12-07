module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Maderbacher, Roderick Bloem,
   "Reactive Synthesis Modulo Theories Using Abstraction Refinement", arXiv:2108.00090,
   https://arxiv.org/abs/2108.00090. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.Primrec.List
public import Mathlib.Computability.RE
public import Mathlib.Computability.StateTransition
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Minsky Two-Counter and Three-Counter Machines

This module defines Minsky two-counter machines (`TwoCounterProg`) and three-counter machines
(`ThreeCounterProg`) and formalizes the primitive-recursive Gödel-encoding compilation
`compileThreeToTwo` (`r₁ = 2^{c₀} · 3^{c₁} · 5^{c₂}`, `r₂ = 0`), establishing safety, target
bounds, and exact halting equivalence. It is used by `TwoCounterMachine.lean` to prove
undecidability of two-counter machine halting (supporting Theorem 3 of `arXiv:2108.00090`,
`main.tex:726-752`).

## Main definitions

* `CounterReg`, `TwoCounterInstr`, `TwoCounterProg`, `TwoCounterCfg`: Minsky two-counter
  programs and configurations.
* `TwoCounterProg.step`, `TwoCounterProg.safeStep`, `TwoCounterProg.Halts`,
  `TwoCounterProg.IsSafe`, `TwoCounterProg.AllTargetsBounded`: operational semantics and safety
  invariants.
* `ThreeCounterInstr`, `ThreeCounterProg`, `ThreeCounterCfg`, `ThreeCounterProg.step`,
  `ThreeCounterProg.AllTargetsBounded`: three-counter machines.
* `compileThreeToTwo`: Gödel-encoding compilation from three-counter to two-counter programs.

## Main results

* `compileThreeToTwo_safe_and_halts`: every bounded three-counter program compiles to a safe
  two-counter program with identical halting behavior.
* `compileThreeToTwo_allTargetsBounded`: target bounds are preserved by compilation.
* `primrec_compileThreeToTwo`: `compileThreeToTwo` is primitive recursive.
-/

public section

namespace Papers.arxiv_2108_00090

open StateTransition Relation

/-! ### Section 1: Two-Counter Machines -/

/-- Register identifier for a two-counter machine (`R1` or `R2`, `main.tex:731`). -/
inductive CounterReg where
  /-- First counter register `r1`. -/
  | r1
  /-- Second counter register `r2`. -/
  | r2
  deriving DecidableEq

/-- Instruction of a Minsky two-counter machine with explicit successor/jump labels
(`main.tex:731-739`). -/
inductive TwoCounterInstr where
  /-- Increment register `r` and jump to label `next`. -/
  | inc (r : CounterReg) (next : ℕ)
  /-- Decrement register `r` and jump to label `next`. -/
  | dec (r : CounterReg) (next : ℕ)
  /-- Jump to `zeroNext` if register `r` is `0`, otherwise jump to `nonZeroNext`. -/
  | jz (r : CounterReg) (zeroNext nonZeroNext : ℕ)
  deriving DecidableEq

/-- A two-counter machine program is a finite list of instructions indexed by labels
`0, ..., prog.length - 1`, with halting label `h = prog.length` (`main.tex:732`). -/
abbrev TwoCounterProg := List TwoCounterInstr

/-- Configuration `(ic, r1, r2)` of a two-counter machine (`main.tex:735`). -/
abbrev TwoCounterCfg := ℕ × ℕ × ℕ

/-- Equivalence between `CounterReg` and `Bool` for primitive-recursive encoding. -/
def CounterReg.equivBool : CounterReg ≃ Bool where
  toFun | .r1 => false | .r2 => true
  invFun | false => .r1 | true => .r2
  left_inv | .r1 => rfl | .r2 => rfl
  right_inv | false => rfl | true => rfl

instance CounterReg.instPrimcodable : Primcodable CounterReg :=
  Primcodable.ofEquiv Bool CounterReg.equivBool

/-- Equivalence between `TwoCounterInstr` and a nested sum/product for `Primcodable`. -/
def TwoCounterInstr.equivSum :
    TwoCounterInstr ≃ (CounterReg × ℕ) ⊕ ((CounterReg × ℕ) ⊕ (CounterReg × ℕ × ℕ)) where
  toFun
    | .inc r n => Sum.inl (r, n)
    | .dec r n => Sum.inr (Sum.inl (r, n))
    | .jz r z nz => Sum.inr (Sum.inr (r, z, nz))
  invFun
    | Sum.inl (r, n) => .inc r n
    | Sum.inr (Sum.inl (r, n)) => .dec r n
    | Sum.inr (Sum.inr (r, z, nz)) => .jz r z nz
  left_inv | .inc _ _ => rfl | .dec _ _ => rfl | .jz _ _ _ => rfl
  right_inv
    | Sum.inl (_, _) => rfl
    | Sum.inr (Sum.inl (_, _)) => rfl
    | Sum.inr (Sum.inr (_, _, _)) => rfl

@[simp] theorem TwoCounterInstr.equivSum_inc (r : CounterReg) (n : ℕ) :
    TwoCounterInstr.equivSum (.inc r n) = Sum.inl (r, n) := by rfl

@[simp] theorem TwoCounterInstr.equivSum_dec (r : CounterReg) (n : ℕ) :
    TwoCounterInstr.equivSum (.dec r n) = Sum.inr (Sum.inl (r, n)) := by rfl

@[simp] theorem TwoCounterInstr.equivSum_jz (r : CounterReg) (z nz : ℕ) :
    TwoCounterInstr.equivSum (.jz r z nz) = Sum.inr (Sum.inr (r, z, nz)) := by rfl

instance TwoCounterInstr.instPrimcodable : Primcodable TwoCounterInstr :=
  Primcodable.ofEquiv _ TwoCounterInstr.equivSum

namespace TwoCounterProg

/-- Single execution step of a two-counter program (truncated subtraction on `ℕ`, returning `none`
when `ic ≥ prog.length`). -/
def step (prog : TwoCounterProg) (cfg : TwoCounterCfg) : Option TwoCounterCfg :=
  match prog[cfg.1]? with
  | none => none
  | some (.inc .r1 next) => some (next, cfg.2.1 + 1, cfg.2.2)
  | some (.inc .r2 next) => some (next, cfg.2.1, cfg.2.2 + 1)
  | some (.dec .r1 next) => some (next, cfg.2.1 - 1, cfg.2.2)
  | some (.dec .r2 next) => some (next, cfg.2.1, cfg.2.2 - 1)
  | some (.jz .r1 z nz) => some (if cfg.2.1 = 0 then z else nz, cfg.2.1, cfg.2.2)
  | some (.jz .r2 z nz) => some (if cfg.2.2 = 0 then z else nz, cfg.2.1, cfg.2.2)

/-- Strict single step that additionally returns `none` if a `dec` instruction is executed on a
zero register. Any step returning `some` agrees identically with both `ℕ`- and `ℤ`-decrement. -/
def safeStep (prog : TwoCounterProg) (cfg : TwoCounterCfg) : Option TwoCounterCfg :=
  match prog[cfg.1]? with
  | none => none
  | some (.inc .r1 next) => some (next, cfg.2.1 + 1, cfg.2.2)
  | some (.inc .r2 next) => some (next, cfg.2.1, cfg.2.2 + 1)
  | some (.dec .r1 next) => if cfg.2.1 = 0 then none else some (next, cfg.2.1 - 1, cfg.2.2)
  | some (.dec .r2 next) => if cfg.2.2 = 0 then none else some (next, cfg.2.1, cfg.2.2 - 1)
  | some (.jz .r1 z nz) => some (if cfg.2.1 = 0 then z else nz, cfg.2.1, cfg.2.2)
  | some (.jz .r2 z nz) => some (if cfg.2.2 = 0 then z else nz, cfg.2.1, cfg.2.2)

theorem step_of_safeStep {prog : TwoCounterProg} {a b : TwoCounterCfg}
    (h : prog.safeStep a = some b) : prog.step a = some b := by
  unfold safeStep at h; unfold step
  cases hget : prog[a.1]? with
  | none => rw [hget] at h; cases h
  | some instr =>
    rw [hget] at h
    cases instr with
    | inc r _ | jz r _ _ => cases r <;> exact h
    | dec r _ =>
      cases r <;> dsimp only at h ⊢ <;> split_ifs at h with hz <;> cases h <;> rfl

theorem step_eq_of_getElem? {prog : TwoCounterProg} {ic r1 r2 : ℕ}
    {instr : TwoCounterInstr} (h : prog[ic]? = some instr) :
    prog.step (ic, r1, r2) =
      match instr with
      | .inc .r1 next => some (next, r1 + 1, r2)
      | .inc .r2 next => some (next, r1, r2 + 1)
      | .dec .r1 next => some (next, r1 - 1, r2)
      | .dec .r2 next => some (next, r1, r2 - 1)
      | .jz .r1 z nz => some (if r1 = 0 then z else nz, r1, r2)
      | .jz .r2 z nz => some (if r2 = 0 then z else nz, r1, r2) := by
  cases instr with
  | inc r _ => cases r <;> simp [step, h]
  | dec r _ => cases r <;> simp [step, h]
  | jz r _ _ => cases r <;> simp [step, h]

theorem step_eq_none_of_getElem? {prog : TwoCounterProg} {ic r1 r2 : ℕ}
    (h : prog[ic]? = none) : prog.step (ic, r1, r2) = none := by
  simp [step, h]

theorem safeStep_eq_of_getElem? {prog : TwoCounterProg} {ic r1 r2 : ℕ}
    {instr : TwoCounterInstr} (h : prog[ic]? = some instr) :
    prog.safeStep (ic, r1, r2) =
      match instr with
      | .inc .r1 next => some (next, r1 + 1, r2)
      | .inc .r2 next => some (next, r1, r2 + 1)
      | .dec .r1 next => if r1 = 0 then none else some (next, r1 - 1, r2)
      | .dec .r2 next => if r2 = 0 then none else some (next, r1, r2 - 1)
      | .jz .r1 z nz => some (if r1 = 0 then z else nz, r1, r2)
      | .jz .r2 z nz => some (if r2 = 0 then z else nz, r1, r2) := by
  cases instr with
  | inc r _ => cases r <;> simp [safeStep, h]
  | dec r _ => cases r <;> simp [safeStep, h]
  | jz r _ _ => cases r <;> simp [safeStep, h]

/-- A two-counter program halts from `(0, 0, 0)` iff `eval step (0, 0, 0)` terminates at halting
label `prog.length` (`main.tex:732, 747`). -/
def Halts (prog : TwoCounterProg) : Prop :=
  ∃ r1 r2 : ℕ, (prog.length, r1, r2) ∈ StateTransition.eval prog.step (0, 0, 0)

theorem halts_iff (prog : TwoCounterProg) :
    prog.Halts ↔
      ∃ r1 r2 : ℕ, (prog.length, r1, r2) ∈ StateTransition.eval prog.step (0, 0, 0) := by
  rfl

/-- Every target label mentioned in an instruction is bounded by `prog.length` (`main.tex:732`). -/
def AllTargetsBounded (prog : TwoCounterProg) : Prop :=
  ∀ instr ∈ prog,
    match instr with
    | .inc _ next => next ≤ prog.length
    | .dec _ next => next ≤ prog.length
    | .jz _ z nz => z ≤ prog.length ∧ nz ≤ prog.length

theorem allTargetsBounded_iff (prog : TwoCounterProg) :
    prog.AllTargetsBounded ↔
      ∀ instr ∈ prog,
        match instr with
        | .inc _ next => next ≤ prog.length
        | .dec _ next => next ≤ prog.length
        | .jz _ z nz => z ≤ prog.length ∧ nz ≤ prog.length := by
  rfl

/-- Along every reachable configuration from `(0, 0, 0)`, `ic ≤ prog.length` and `dec` is never
executed on a zero register (so `step` and `safeStep` coincide on all reachable configurations). -/
def IsSafe (prog : TwoCounterProg) : Prop :=
  ∀ cfg : TwoCounterCfg, StateTransition.Reaches prog.step (0, 0, 0) cfg →
    cfg.1 ≤ prog.length ∧ prog.safeStep cfg = prog.step cfg

theorem isSafe_iff (prog : TwoCounterProg) :
    prog.IsSafe ↔
      ∀ cfg : TwoCounterCfg, StateTransition.Reaches prog.step (0, 0, 0) cfg →
        cfg.1 ≤ prog.length ∧ prog.safeStep cfg = prog.step cfg := by
  rfl

end TwoCounterProg

/-! ### Helper Lemmas on Fixed-Length Block Flattening -/

/-- Indexing into `l.flatMap f` when every block `f x` has constant length `K`. -/
theorem getElem?_flatMap_fixed {α β : Type*} (K : ℕ) (l : List α) (f : α → List β)
    (hK : ∀ x ∈ l, (f x).length = K) {i j : ℕ} (hi : i < l.length) (hj : j < K) :
    (l.flatMap f)[i * K + j]? = (f l[i])[j]? := by
  induction l generalizing i with
  | nil => cases hi
  | cons a rest ih =>
    have ha : (f a).length = K := hK a (List.mem_cons_self ..)
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.flatMap_cons, List.getElem_cons_zero]
      rw [List.getElem?_append_left (by omega)]
    | succ i' =>
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      have hidx : (i' + 1) * K + j = (f a).length + (i' * K + j) := by
        rw [ha]; ring
      rw [hidx, List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left]
      exact ih (fun x hx ↦ hK x (List.mem_cons_of_mem _ hx)) (Nat.lt_of_succ_lt_succ hi)

/-- Length of `l.flatMap f` when every block `f x` has constant length `K`. -/
theorem length_flatMap_fixed {α β : Type*} (K : ℕ) (l : List α) (f : α → List β)
    (hK : ∀ x ∈ l, (f x).length = K) :
    (l.flatMap f).length = l.length * K := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    have ha : (f a).length = K := hK a (List.mem_cons_self ..)
    simp only [List.flatMap_cons, List.length_append, ha,
      ih (fun x hx ↦ hK x (List.mem_cons_of_mem _ hx)), List.length_cons]
    ring

/-! ### Section 2: Three-Counter Machines and Compilation to Two-Counter Machines -/

/-- Instruction of a three-counter machine with combined zero-test/decrement. -/
inductive ThreeCounterInstr where
  /-- Increment register `r ∈ Fin 3` and jump to `next`. -/
  | inc (r : Fin 3) (next : ℕ)
  /-- If register `r` is `0`, jump to `zeroNext`; otherwise decrement `r` and jump to `nonZeroNext`.
  -/
  | decJz (r : Fin 3) (zeroNext nonZeroNext : ℕ)
  /-- Unconditional jump to `next`. -/
  | goto (next : ℕ)
  deriving DecidableEq

/-- Program for a three-counter machine. -/
abbrev ThreeCounterProg := List ThreeCounterInstr

/-- Configuration `(ic, c0, c1, c2)` of a three-counter machine. -/
abbrev ThreeCounterCfg := ℕ × ℕ × ℕ × ℕ

/-- Sum/product encoding equivalence for `ThreeCounterInstr`. -/
def ThreeCounterInstr.equivSum :
    ThreeCounterInstr ≃ (Fin 3 × ℕ) ⊕ ((Fin 3 × ℕ × ℕ) ⊕ ℕ) where
  toFun
    | .inc r n => Sum.inl (r, n)
    | .decJz r z nz => Sum.inr (Sum.inl (r, z, nz))
    | .goto n => Sum.inr (Sum.inr n)
  invFun
    | Sum.inl (r, n) => .inc r n
    | Sum.inr (Sum.inl (r, z, nz)) => .decJz r z nz
    | Sum.inr (Sum.inr n) => .goto n
  left_inv | .inc _ _ => rfl | .decJz _ _ _ => rfl | .goto _ => rfl
  right_inv
    | Sum.inl (_, _) => rfl
    | Sum.inr (Sum.inl (_, _, _)) => rfl
    | Sum.inr (Sum.inr _) => rfl

instance ThreeCounterInstr.instPrimcodable : Primcodable ThreeCounterInstr :=
  Primcodable.ofEquiv _ ThreeCounterInstr.equivSum

@[simp]
theorem ThreeCounterInstr.equivSum_inc (r : Fin 3) (n : ℕ) :
    ThreeCounterInstr.equivSum (.inc r n) = Sum.inl (r, n) := by rfl

@[simp]
theorem ThreeCounterInstr.equivSum_decJz (r : Fin 3) (z nz : ℕ) :
    ThreeCounterInstr.equivSum (.decJz r z nz) = Sum.inr (Sum.inl (r, z, nz)) := by rfl

@[simp]
theorem ThreeCounterInstr.equivSum_goto (n : ℕ) :
    ThreeCounterInstr.equivSum (.goto n) = Sum.inr (Sum.inr n) := by rfl

/-- Single execution step of a three-counter program. -/
def ThreeCounterProg.step (prog : ThreeCounterProg) (cfg : ThreeCounterCfg) :
    Option ThreeCounterCfg :=
  match prog[cfg.1]? with
  | none => none
  | some (.inc 0 next) => some (next, cfg.2.1 + 1, cfg.2.2.1, cfg.2.2.2)
  | some (.inc 1 next) => some (next, cfg.2.1, cfg.2.2.1 + 1, cfg.2.2.2)
  | some (.inc 2 next) => some (next, cfg.2.1, cfg.2.2.1, cfg.2.2.2 + 1)
  | some (.decJz 0 z nz) =>
    if cfg.2.1 = 0 then some (z, 0, cfg.2.2.1, cfg.2.2.2)
    else some (nz, cfg.2.1 - 1, cfg.2.2.1, cfg.2.2.2)
  | some (.decJz 1 z nz) =>
    if cfg.2.2.1 = 0 then some (z, cfg.2.1, 0, cfg.2.2.2)
    else some (nz, cfg.2.1, cfg.2.2.1 - 1, cfg.2.2.2)
  | some (.decJz 2 z nz) =>
    if cfg.2.2.2 = 0 then some (z, cfg.2.1, cfg.2.2.1, 0)
    else some (nz, cfg.2.1, cfg.2.2.1, cfg.2.2.2 - 1)
  | some (.goto next) => some (next, cfg.2.1, cfg.2.2.1, cfg.2.2.2)

/-- Step reduction lemma when `prog[ic]? = none`. -/
theorem ThreeCounterProg.step_eq_none_of_getElem? {prog : ThreeCounterProg} {ic c0 c1 c2 : ℕ}
    (h : prog[ic]? = none) :
    prog.step (ic, c0, c1, c2) = none := by
  simp [step, h]

/-- Step reduction lemma when `prog[ic]? = some (.inc r next)`. -/
theorem ThreeCounterProg.step_inc_of_getElem? {prog : ThreeCounterProg} {ic c0 c1 c2 : ℕ}
    {r : Fin 3} {next : ℕ} (h : prog[ic]? = some (.inc r next)) :
    prog.step (ic, c0, c1, c2) =
      match r with
      | 0 => some (next, c0 + 1, c1, c2)
      | 1 => some (next, c0, c1 + 1, c2)
      | 2 => some (next, c0, c1, c2 + 1) := by
  fin_cases r <;> simp [step, h]

/-- Step reduction lemma when `prog[ic]? = some (.decJz r z nz)`. -/
theorem ThreeCounterProg.step_decJz_of_getElem? {prog : ThreeCounterProg} {ic c0 c1 c2 : ℕ}
    {r : Fin 3} {z nz : ℕ} (h : prog[ic]? = some (.decJz r z nz)) :
    prog.step (ic, c0, c1, c2) =
      match r with
      | 0 => if c0 = 0 then some (z, 0, c1, c2) else some (nz, c0 - 1, c1, c2)
      | 1 => if c1 = 0 then some (z, c0, 0, c2) else some (nz, c0, c1 - 1, c2)
      | 2 => if c2 = 0 then some (z, c0, c1, 0) else some (nz, c0, c1, c2 - 1) := by
  fin_cases r <;> simp [step, h]

/-- Step reduction lemma when `prog[ic]? = some (.goto next)`. -/
theorem ThreeCounterProg.step_goto_of_getElem? {prog : ThreeCounterProg} {ic c0 c1 c2 next : ℕ}
    (h : prog[ic]? = some (.goto next)) :
    prog.step (ic, c0, c1, c2) = some (next, c0, c1, c2) := by
  simp [step, h]

/-- Every target label in a three-counter program is bounded by `prog.length`. -/
def ThreeCounterProg.AllTargetsBounded (prog : ThreeCounterProg) : Prop :=
  ∀ instr ∈ prog,
    match instr with
    | .inc _ next => next ≤ prog.length
    | .decJz _ z nz => z ≤ prog.length ∧ nz ≤ prog.length
    | .goto next => next ≤ prog.length

theorem ThreeCounterProg.allTargetsBounded_iff (prog : ThreeCounterProg) :
    prog.AllTargetsBounded ↔
      ∀ instr ∈ prog,
        match instr with
        | .inc _ next => next ≤ prog.length
        | .decJz _ z nz => z ≤ prog.length ∧ nz ≤ prog.length
        | .goto next => next ≤ prog.length := by
  rfl

private def primeOf : Fin 3 → ℕ
  | 0 => 2
  | 1 => 3
  | 2 => 5

private def encodeThree (c0 c1 c2 : ℕ) : ℕ :=
  2 ^ c0 * 3 ^ c1 * 5 ^ c2

private theorem dvd_encodeThree_iff_0 (c0 c1 c2 : ℕ) :
    2 ∣ encodeThree c0 c1 c2 ↔ c0 ≠ 0 := by
  unfold encodeThree
  constructor
  · intro h hc0
    subst hc0
    simp only [pow_zero, one_mul] at h
    rcases Nat.Prime.dvd_mul Nat.prime_two |>.mp h with h3 | h5
    · have := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h3; omega
    · have := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h5; omega
  · intro hc0
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc0
    exact ⟨2 ^ k * 3 ^ c1 * 5 ^ c2, by simp only [pow_succ]; ring⟩

private theorem dvd_encodeThree_iff_1 (c0 c1 c2 : ℕ) :
    3 ∣ encodeThree c0 c1 c2 ↔ c1 ≠ 0 := by
  unfold encodeThree
  constructor
  · intro h hc1
    subst hc1
    simp only [pow_zero, mul_one] at h
    rcases Nat.Prime.dvd_mul Nat.prime_three |>.mp h with h2 | h5
    · have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h2; omega
    · have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h5; omega
  · intro hc1
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc1
    exact ⟨2 ^ c0 * 3 ^ k * 5 ^ c2, by simp only [pow_succ]; ring⟩

private theorem dvd_encodeThree_iff_2 (c0 c1 c2 : ℕ) :
    5 ∣ encodeThree c0 c1 c2 ↔ c2 ≠ 0 := by
  unfold encodeThree
  constructor
  · intro h hc2
    subst hc2
    simp only [pow_zero, mul_one] at h
    rcases Nat.Prime.dvd_mul Nat.prime_five |>.mp h with h2 | h3
    · have := Nat.Prime.dvd_of_dvd_pow Nat.prime_five h2; omega
    · have := Nat.Prime.dvd_of_dvd_pow Nat.prime_five h3; omega
  · intro hc2
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc2
    exact ⟨2 ^ c0 * 3 ^ c1 * 5 ^ k, by simp only [pow_succ]; ring⟩

private def blockSize2 : ℕ := 26

private def addr2 (l : ℕ) : ℕ := 1 + blockSize2 * l

private def incChain2 (r : CounterReg) (base n exit : ℕ) : List TwoCounterInstr :=
  (List.range n).map fun j ↦ .inc r (if j + 1 < n then base + j + 1 else exit)

private theorem incChain2_length (r : CounterReg) (base n exit : ℕ) :
    (incChain2 r base n exit).length = n := by
  simp [incChain2]

private def mulPrimeBlock (p base target : ℕ) : List TwoCounterInstr :=
  let sCopy := base + 2 + p
  [.jz .r1 sCopy (base + 1), .dec .r1 (base + 2)] ++
    incChain2 .r2 (base + 2) p base ++
    [.jz .r2 target (sCopy + 1), .dec .r2 (sCopy + 2), .inc .r1 sCopy]

private def decLoop2 (p base sDiv sCas : ℕ) : List TwoCounterInstr :=
  (List.range p).flatMap (fun k ↦
    [.jz .r1 (if k = 0 then sDiv else sCas + (p - 1 - k)) (base + 2 * k + 1),
     .dec .r1 (base + 2 * k + 2)]) ++
  [.inc .r2 base]

private def divOrRestoreBlock (p base zTarget nzTarget : ℕ) : List TwoCounterInstr :=
  let sDiv := base + 2 * p + 1
  let sCas := sDiv + 3
  let sRest := sCas + (p - 1)
  decLoop2 p base sDiv sCas ++
    [.jz .r2 nzTarget (sDiv + 1), .dec .r2 (sDiv + 2), .inc .r1 sDiv] ++
    incChain2 .r1 sCas (p - 1) sRest ++
    [.jz .r2 zTarget (sRest + 1), .dec .r2 (sRest + 2)] ++
    incChain2 .r1 (sRest + 2) p sRest

private def padBlock2 (b : List TwoCounterInstr) : List TwoCounterInstr :=
  b ++ List.replicate (blockSize2 - b.length) (.jz .r1 0 0)

private def compileThreeInstr (l : ℕ) (instr : ThreeCounterInstr) : List TwoCounterInstr :=
  let base := addr2 l
  padBlock2 <| match instr with
  | .inc r next => mulPrimeBlock (primeOf r) base (addr2 next)
  | .decJz r z nz => divOrRestoreBlock (primeOf r) base (addr2 z) (addr2 nz)
  | .goto next => [.jz .r1 (addr2 next) (addr2 next)]

private theorem mulPrimeBlock_length (p base target : ℕ) :
    (mulPrimeBlock p base target).length = p + 5 := by
  simp only [mulPrimeBlock, List.length_append, List.length_cons, List.length_nil, incChain2_length]
  omega

private theorem decLoop2_length (p base sDiv sCas : ℕ) :
    (decLoop2 p base sDiv sCas).length = 2 * p + 1 := by
  unfold decLoop2
  rw [List.length_append, length_flatMap_fixed 2 _ _ (fun _ _ ↦ rfl), List.length_range,
    List.length_singleton]
  omega

private theorem divOrRestoreBlock_length (p base z nz : ℕ) (hp : 1 ≤ p) :
    (divOrRestoreBlock p base z nz).length = 4 * p + 5 := by
  simp only [divOrRestoreBlock, List.length_append, decLoop2_length, List.length_cons,
    List.length_nil, incChain2_length]
  omega

private theorem compileThreeInstr_length (l : ℕ) (instr : ThreeCounterInstr) :
    (compileThreeInstr l instr).length = blockSize2 := by
  unfold compileThreeInstr padBlock2
  rw [List.length_append, List.length_replicate]
  cases instr with
  | inc r next =>
    rw [mulPrimeBlock_length]
    fin_cases r <;> simp [primeOf, blockSize2]
  | decJz r z nz =>
    fin_cases r <;> simp [primeOf, divOrRestoreBlock_length, blockSize2]
  | goto next =>
    simp [blockSize2]

/-- Compile a three-counter program into a two-counter program using the Gödel encoding
`r₁ = 2^{c₀} · 3^{c₁} · 5^{c₂}`, `r₂ = 0`. -/
def compileThreeToTwo (prog : ThreeCounterProg) : TwoCounterProg :=
  [.inc .r1 1] ++
    (List.range prog.length).flatMap fun l ↦
      match prog[l]? with
      | some instr => compileThreeInstr l instr
      | none => padBlock2 []

private theorem compileThreeToTwo_length (prog : ThreeCounterProg) :
    (compileThreeToTwo prog).length = addr2 prog.length := by
  unfold compileThreeToTwo addr2
  rw [List.length_append, List.length_singleton, length_flatMap_fixed blockSize2]
  · simp [Nat.mul_comm]
  · intro l hl
    have hlt : l < prog.length := List.mem_range.mp hl
    rw [List.getElem?_eq_getElem hlt]
    exact compileThreeInstr_length l _

private theorem compileThreeToTwo_getElem?_zero (prog : ThreeCounterProg) :
    (compileThreeToTwo prog)[0]? = some (.inc .r1 1) := by
  simp [compileThreeToTwo]

private theorem compileThreeToTwo_getElem?_block (prog : ThreeCounterProg) {l j : ℕ}
    (hl : l < prog.length) (hj : j < blockSize2) :
    (compileThreeToTwo prog)[addr2 l + j]? = (compileThreeInstr l prog[l])[j]? := by
  unfold compileThreeToTwo addr2
  have hidx : 1 + blockSize2 * l + j = 1 + (l * blockSize2 + j) := by ring
  rw [hidx, List.getElem?_append_right (by simp), List.length_singleton, Nat.add_sub_cancel_left]
  have hfm := getElem?_flatMap_fixed blockSize2 (List.range prog.length)
    (fun idx ↦ match prog[idx]? with
      | some instr => compileThreeInstr idx instr
      | none => padBlock2 [])
    (fun idx hidx ↦ by
      have hlt : idx < prog.length := List.mem_range.mp hidx
      rw [List.getElem?_eq_getElem hlt]
      exact compileThreeInstr_length idx _)
    (by simpa using hl) hj
  rw [hfm]
  simp [List.getElem_range, List.getElem?_eq_getElem hl]

private theorem incChain2_r1_reaches₁ (prog : TwoCounterProg) (base n exit : ℕ)
    (hget : ∀ j < n, prog[base + j]? =
      some (.inc .r1 (if j + 1 < n then base + j + 1 else exit))) :
    ∀ k, 1 ≤ k → k ≤ n → ∀ r1 r2,
      Reaches₁ prog.safeStep (base + (n - k), r1, r2) (exit, r1 + k, r2) := by
  intro k hk1 hkn
  induction k with
  | zero => omega
  | succ k ih =>
    intro r1 r2
    have hstep : prog.safeStep (base + (n - (k + 1)), r1, r2) =
        some (if n - (k + 1) + 1 < n then base + (n - (k + 1)) + 1 else exit, r1 + 1, r2) :=
      TwoCounterProg.safeStep_eq_of_getElem? (hget _ (by omega))
    cases k with
    | zero =>
      simp only [Nat.zero_add, show ¬ (n - 1 + 1 < n) by omega, ↓reduceIte] at hstep
      exact TransGen.single hstep
    | succ k' =>
      simp only [show n - (k' + 2) + 1 < n by omega, ↓reduceIte,
        show base + (n - (k' + 2)) + 1 = base + (n - (k' + 1)) by omega] at hstep
      have htail := ih (by omega) (by omega) (r1 + 1) r2
      rw [show r1 + 1 + (k' + 1) = r1 + (k' + 2) by omega] at htail
      exact TransGen.head hstep htail

private theorem incChain2_r2_reaches₁ (prog : TwoCounterProg) (base n exit : ℕ)
    (hget : ∀ j < n, prog[base + j]? =
      some (.inc .r2 (if j + 1 < n then base + j + 1 else exit))) :
    ∀ k, 1 ≤ k → k ≤ n → ∀ r1 r2,
      Reaches₁ prog.safeStep (base + (n - k), r1, r2) (exit, r1, r2 + k) := by
  intro k hk1 hkn
  induction k with
  | zero => omega
  | succ k ih =>
    intro r1 r2
    have hstep : prog.safeStep (base + (n - (k + 1)), r1, r2) =
        some (if n - (k + 1) + 1 < n then base + (n - (k + 1)) + 1 else exit, r1, r2 + 1) :=
      TwoCounterProg.safeStep_eq_of_getElem? (hget _ (by omega))
    cases k with
    | zero =>
      simp only [Nat.zero_add, show ¬ (n - 1 + 1 < n) by omega, ↓reduceIte] at hstep
      exact TransGen.single hstep
    | succ k' =>
      simp only [show n - (k' + 2) + 1 < n by omega, ↓reduceIte,
        show base + (n - (k' + 2)) + 1 = base + (n - (k' + 1)) by omega] at hstep
      have htail := ih (by omega) (by omega) r1 (r2 + 1)
      rw [show r2 + 1 + (k' + 1) = r2 + (k' + 2) by omega] at htail
      exact TransGen.head hstep htail

private theorem copyLoop_r2_to_r1_reaches₁ (prog : TwoCounterProg) (s target : ℕ)
    (h0 : prog[s]? = some (.jz .r2 target (s + 1)))
    (h1 : prog[s + 1]? = some (.dec .r2 (s + 2)))
    (h2 : prog[s + 2]? = some (.inc .r1 s)) :
    ∀ b a, Reaches₁ prog.safeStep (s, a, b) (target, a + b, 0) := by
  intro b
  induction b with
  | zero =>
    intro a
    exact TransGen.single (by rw [TwoCounterProg.safeStep_eq_of_getElem? h0]; simp)
  | succ b ih =>
    intro a
    have s0 : prog.safeStep (s, a, b + 1) = some (s + 1, a, b + 1) := by
      rw [TwoCounterProg.safeStep_eq_of_getElem? h0]; simp
    have s1 : prog.safeStep (s + 1, a, b + 1) = some (s + 2, a, b) := by
      rw [TwoCounterProg.safeStep_eq_of_getElem? h1]; simp
    have s2 : prog.safeStep (s + 2, a, b) = some (s, a + 1, b) := by
      rw [TwoCounterProg.safeStep_eq_of_getElem? h2]
    have htail := ih (a + 1)
    have hadd : a + 1 + b = a + (b + 1) := by omega
    rw [hadd] at htail
    exact TransGen.head s0 (TransGen.head s1 (TransGen.head s2 htail))

private theorem mulLoop_r1_to_r2_reaches₁ (prog : TwoCounterProg) (p base sCopy : ℕ) (hp : 1 ≤ p)
    (h0 : prog[base]? = some (.jz .r1 sCopy (base + 1)))
    (h1 : prog[base + 1]? = some (.dec .r1 (base + 2)))
    (hinc : ∀ j < p, prog[base + 2 + j]? =
      some (.inc .r2 (if j + 1 < p then base + 2 + j + 1 else base))) :
    ∀ a b, Reaches₁ prog.safeStep (base, a, b) (sCopy, 0, b + p * a) := by
  intro a; induction a with
  | zero => intro b; exact TransGen.single (by rw [TwoCounterProg.safeStep_eq_of_getElem? h0]; simp)
  | succ a ih =>
    intro b
    have s0 : prog.safeStep (base, a + 1, b) = some (base + 1, a + 1, b) := by
      rw [TwoCounterProg.safeStep_eq_of_getElem? h0]; simp
    have s1 : prog.safeStep (base + 1, a + 1, b) = some (base + 2, a, b) := by
      rw [TwoCounterProg.safeStep_eq_of_getElem? h1]; simp
    have hchain := incChain2_r2_reaches₁ prog (base + 2) p base hinc p hp (le_refl p) a b
    simp only [Nat.sub_self, Nat.add_zero] at hchain
    have htail := ih (b + p)
    rw [show b + p + p * a = b + p * (a + 1) by ring] at htail
    exact TransGen.head s0 (TransGen.head s1 (TransGen.trans hchain htail))

private theorem mulLoop_r2_to_r1_reaches₁ (prog : TwoCounterProg) (p base target : ℕ) (hp : 1 ≤ p)
    (h0 : prog[base]? = some (.jz .r2 target (base + 1)))
    (h1 : prog[base + 1]? = some (.dec .r2 (base + 2)))
    (hinc : ∀ j < p, prog[base + 2 + j]? =
      some (.inc .r1 (if j + 1 < p then base + 2 + j + 1 else base))) :
    ∀ b a, Reaches₁ prog.safeStep (base, a, b) (target, a + p * b, 0) := by
  intro b; induction b with
  | zero => intro a; exact TransGen.single (by rw [TwoCounterProg.safeStep_eq_of_getElem? h0]; simp)
  | succ b ih =>
    intro a
    have s0 : prog.safeStep (base, a, b + 1) = some (base + 1, a, b + 1) := by
      rw [TwoCounterProg.safeStep_eq_of_getElem? h0]; simp
    have s1 : prog.safeStep (base + 1, a, b + 1) = some (base + 2, a, b) := by
      rw [TwoCounterProg.safeStep_eq_of_getElem? h1]; simp
    have hchain := incChain2_r1_reaches₁ prog (base + 2) p base hinc p hp (le_refl p) a b
    simp only [Nat.sub_self, Nat.add_zero] at hchain
    have htail := ih (a + p)
    rw [show a + p + p * b = a + p * (b + 1) by ring] at htail
    exact TransGen.head s0 (TransGen.head s1 (TransGen.trans hchain htail))

private theorem decLoop2_step (prog : TwoCounterProg) (p base sDiv sCas : ℕ)
    (hjz : ∀ k < p, prog[base + 2 * k]? =
      some (.jz .r1 (if k = 0 then sDiv else sCas + (p - 1 - k)) (base + 2 * k + 1)))
    (hdec : ∀ k < p, prog[base + 2 * k + 1]? = some (.dec .r1 (base + 2 * k + 2)))
    (hinc : prog[base + 2 * p]? = some (.inc .r2 base)) :
    ∀ rem ≤ p, ∀ a b,
      (rem ≤ a → Reaches₁ prog.safeStep (base + 2 * (p - rem), a, b) (base, a - rem, b + 1)) ∧
      (a < rem → Reaches₁ prog.safeStep (base + 2 * (p - rem), a, b)
        (if p - rem + a = 0 then sDiv else sCas + (p - 1 - (p - rem + a)), 0, b)) := by
  intro rem hrem; induction rem with
  | zero =>
    intro a b
    exact ⟨fun _ ↦ TransGen.single (TwoCounterProg.safeStep_eq_of_getElem? hinc), fun _ ↦ by omega⟩
  | succ rem ih =>
    intro a b
    have hk : p - (rem + 1) < p := by omega
    have hnext : base + 2 * (p - (rem + 1)) + 2 = base + 2 * (p - rem) := by omega
    constructor
    · intro ha
      have ha_ne : a ≠ 0 := by omega
      have s0 : prog.safeStep (base + 2 * (p - (rem + 1)), a, b) =
          some (base + 2 * (p - (rem + 1)) + 1, a, b) := by
        rw [TwoCounterProg.safeStep_eq_of_getElem? (hjz _ hk)]; simp [ha_ne]
      have s1 : prog.safeStep (base + 2 * (p - (rem + 1)) + 1, a, b) =
          some (base + 2 * (p - rem), a - 1, b) := by
        rw [TwoCounterProg.safeStep_eq_of_getElem? (hdec _ hk)]; simp [ha_ne, hnext]
      have htail := (ih (by omega) (a - 1) b).1 (by omega)
      rw [show a - 1 - rem = a - (rem + 1) by omega] at htail
      exact TransGen.head s0 (TransGen.head s1 htail)
    · intro ha; cases a with
      | zero =>
        exact TransGen.single (by rw [TwoCounterProg.safeStep_eq_of_getElem? (hjz _ hk)]; simp)
      | succ a' =>
        have s0 : prog.safeStep (base + 2 * (p - (rem + 1)), a' + 1, b) =
            some (base + 2 * (p - (rem + 1)) + 1, a' + 1, b) := by
          rw [TwoCounterProg.safeStep_eq_of_getElem? (hjz _ hk)]; simp
        have s1 : prog.safeStep (base + 2 * (p - (rem + 1)) + 1, a' + 1, b) =
            some (base + 2 * (p - rem), a', b) := by
          rw [TwoCounterProg.safeStep_eq_of_getElem? (hdec _ hk)]; simp [hnext]
        have htail := (ih (by omega) a' b).2 (by omega)
        rw [show p - rem + a' = p - (rem + 1) + (a' + 1) by omega] at htail
        exact TransGen.head s0 (TransGen.head s1 htail)

private theorem decLoop2_reaches₁ (prog : TwoCounterProg) (p base sDiv sCas : ℕ) (hp : 1 ≤ p)
    (hjz : ∀ k < p, prog[base + 2 * k]? =
      some (.jz .r1 (if k = 0 then sDiv else sCas + (p - 1 - k)) (base + 2 * k + 1)))
    (hdec : ∀ k < p, prog[base + 2 * k + 1]? = some (.dec .r1 (base + 2 * k + 2)))
    (hinc : prog[base + 2 * p]? = some (.inc .r2 base)) :
    ∀ a b, Reaches₁ prog.safeStep (base, a, b)
      (if a % p = 0 then sDiv else sCas + (p - 1 - a % p), 0, b + a / p) := by
  intro a; induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b
    have hstep := decLoop2_step prog p base sDiv sCas hjz hdec hinc p (le_refl p) a b
    simp only [Nat.sub_self, Nat.mul_zero, Nat.add_zero, Nat.zero_add] at hstep
    by_cases hpa : p ≤ a
    · have h2 := ih (a - p) (by omega) (b + 1)
      rw [show (a - p) % p = a % p by rw [← Nat.add_mod_left p (a - p), Nat.add_sub_of_le hpa],
        show b + 1 + (a - p) / p = b + a / p by
          have := Nat.div_eq_sub_div (by omega : 0 < p) hpa; omega] at h2
      exact TransGen.trans (hstep.1 hpa) h2
    · have hlt : a < p := by omega
      simpa [Nat.mod_eq_of_lt hlt, Nat.div_eq_of_lt hlt] using hstep.2 hlt

private theorem getElem?_mulPrimeBlock (p base target : ℕ) :
    let b := padBlock2 (mulPrimeBlock p base target)
    b[0]? = some (.jz .r1 (base + 2 + p) (base + 1)) ∧
    b[1]? = some (.dec .r1 (base + 2)) ∧
    (∀ j < p, b[2 + j]? = some (.inc .r2 (if j + 1 < p then base + 2 + j + 1 else base))) ∧
    b[2 + p]? = some (.jz .r2 target (base + 2 + p + 1)) ∧
    b[2 + p + 1]? = some (.dec .r2 (base + 2 + p + 2)) ∧
    b[2 + p + 2]? = some (.inc .r1 (base + 2 + p)) := by
  intro b
  have hlen : (mulPrimeBlock p base target).length = p + 5 := mulPrimeBlock_length p base target
  have hpad : ∀ i < p + 5, b[i]? = (mulPrimeBlock p base target)[i]? := fun i hi ↦
    List.getElem?_append_left (by rw [hlen]; exact hi)
  have hpre : ([TwoCounterInstr.jz .r1 (base + 2 + p) (base + 1),
      TwoCounterInstr.dec .r1 (base + 2)] ++ incChain2 .r2 (base + 2) p base).length = 2 + p := by
    simp [incChain2_length]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpad 0 (by omega)]; simp [mulPrimeBlock]
  · rw [hpad 1 (by omega)]; simp [mulPrimeBlock]
  · intro j hj
    rw [hpad (2 + j) (by omega)]
    unfold mulPrimeBlock
    rw [List.getElem?_append_left (by rw [hpre]; omega)]
    rw [List.getElem?_append_right (by simp)]
    simp [incChain2, hj]
  · rw [hpad (2 + p) (by omega)]
    unfold mulPrimeBlock
    rw [List.getElem?_append_right (by rw [hpre]), hpre, Nat.sub_self]; rfl
  · rw [hpad (2 + p + 1) (by omega)]
    unfold mulPrimeBlock
    rw [List.getElem?_append_right (by rw [hpre]; omega), hpre,
      show 2 + p + 1 - (2 + p) = 1 by omega]; rfl
  · rw [hpad (2 + p + 2) (by omega)]
    unfold mulPrimeBlock
    rw [List.getElem?_append_right (by rw [hpre]; omega), hpre,
      show 2 + p + 2 - (2 + p) = 2 by omega]; rfl

private theorem getElem?_divOrRestoreBlock (p base zTarget nzTarget : ℕ) (hp1 : 2 ≤ p) :
    let b := padBlock2 (divOrRestoreBlock p base zTarget nzTarget)
    let sDiv := base + 2 * p + 1
    let sCas := sDiv + 3
    let sRest := sCas + (p - 1)
    (∀ k < p, b[2 * k]? =
      some (.jz .r1 (if k = 0 then sDiv else sCas + (p - 1 - k)) (base + 2 * k + 1))) ∧
    (∀ k < p, b[2 * k + 1]? = some (.dec .r1 (base + 2 * k + 2))) ∧
    b[2 * p]? = some (.inc .r2 base) ∧
    b[2 * p + 1]? = some (.jz .r2 nzTarget (sDiv + 1)) ∧
    b[2 * p + 2]? = some (.dec .r2 (sDiv + 2)) ∧
    b[2 * p + 3]? = some (.inc .r1 sDiv) ∧
    (∀ j < p - 1, b[2 * p + 4 + j]? =
      some (.inc .r1 (if j + 1 < p - 1 then sCas + j + 1 else sRest))) ∧
    b[3 * p + 3]? = some (.jz .r2 zTarget (sRest + 1)) ∧
    b[3 * p + 4]? = some (.dec .r2 (sRest + 2)) ∧
    (∀ j < p, b[3 * p + 5 + j]? =
      some (.inc .r1 (if j + 1 < p then sRest + 2 + j + 1 else sRest))) := by
  intro b sDiv sCas sRest
  have hlen : (divOrRestoreBlock p base zTarget nzTarget).length = 4 * p + 5 :=
    divOrRestoreBlock_length p base zTarget nzTarget (by omega)
  have hpad : ∀ i < 4 * p + 5, b[i]? = (divOrRestoreBlock p base zTarget nzTarget)[i]? :=
    fun i hi ↦ List.getElem?_append_left (by rw [hlen]; exact hi)
  have hdl : (decLoop2 p base sDiv sCas).length = 2 * p + 1 := decLoop2_length p base sDiv sCas
  have hdl_get : ∀ i < 2 * p + 1, b[i]? = (decLoop2 p base sDiv sCas)[i]? := by
    intro i hi
    rw [hpad i (by omega)]
    unfold divOrRestoreBlock
    simp only [List.append_assoc]
    rw [List.getElem?_append_left (by rw [hdl]; exact hi)]
  have hfm_len : ((List.range p).flatMap (fun k ↦
      [TwoCounterInstr.jz .r1 (if k = 0 then sDiv else sCas + (p - 1 - k)) (base + 2 * k + 1),
       TwoCounterInstr.dec .r1 (base + 2 * k + 2)])).length = 2 * p := by
    rw [length_flatMap_fixed 2 _ _ (fun _ _ ↦ rfl), List.length_range]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    rw [hdl_get (2 * k) (by omega)]
    unfold decLoop2
    rw [List.getElem?_append_left (by rw [hfm_len]; omega)]
    have hfm := getElem?_flatMap_fixed 2 (List.range p)
      (fun k ↦ [TwoCounterInstr.jz .r1 (if k = 0 then sDiv else sCas + (p - 1 - k))
          (base + 2 * k + 1),
        TwoCounterInstr.dec .r1 (base + 2 * k + 2)])
      (fun _ _ ↦ rfl) (by simpa using hk) (by omega : 0 < 2)
    conv_lhs => rw [show 2 * k = k * 2 + 0 by omega]
    rw [hfm]; simp [List.getElem_range]
  · intro k hk
    rw [hdl_get (2 * k + 1) (by omega)]
    unfold decLoop2
    rw [List.getElem?_append_left (by rw [hfm_len]; omega)]
    have hfm := getElem?_flatMap_fixed 2 (List.range p)
      (fun k ↦ [TwoCounterInstr.jz .r1 (if k = 0 then sDiv else sCas + (p - 1 - k))
          (base + 2 * k + 1),
        TwoCounterInstr.dec .r1 (base + 2 * k + 2)])
      (fun _ _ ↦ rfl) (by simpa using hk) (by omega : 1 < 2)
    conv_lhs => rw [show 2 * k + 1 = k * 2 + 1 by omega]
    rw [hfm]; simp [List.getElem_range]
  · rw [hdl_get (2 * p) (by omega)]
    unfold decLoop2
    rw [List.getElem?_append_right (by rw [hfm_len]), hfm_len, Nat.sub_self]; rfl
  · rw [hpad (2 * p + 1) (by omega)]
    unfold divOrRestoreBlock; simp only [List.append_assoc]
    rw [List.getElem?_append_right (by rw [hdl]), hdl, Nat.sub_self]; rfl
  · rw [hpad (2 * p + 2) (by omega)]
    unfold divOrRestoreBlock; simp only [List.append_assoc]
    rw [List.getElem?_append_right (by rw [hdl]; omega), hdl,
      show 2 * p + 2 - (2 * p + 1) = 1 by omega]; rfl
  · rw [hpad (2 * p + 3) (by omega)]
    unfold divOrRestoreBlock; simp only [List.append_assoc]
    rw [List.getElem?_append_right (by rw [hdl]; omega), hdl,
      show 2 * p + 3 - (2 * p + 1) = 2 by omega]; rfl
  · intro j hj
    rw [hpad (2 * p + 4 + j) (by omega)]
    unfold divOrRestoreBlock; simp only [List.append_assoc]
    rw [List.getElem?_append_right (by rw [hdl]; omega), hdl,
      show 2 * p + 4 + j - (2 * p + 1) = 3 + j by omega,
      List.getElem?_append_right (by simp)]
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by rw [incChain2_length]; exact hj)]
    simp [incChain2, hj, sDiv, sCas, sRest]
  · rw [hpad (3 * p + 3) (by omega)]
    unfold divOrRestoreBlock; simp only [List.append_assoc]
    rw [List.getElem?_append_right (by rw [hdl]; omega), hdl,
      show 3 * p + 3 - (2 * p + 1) = 3 + (p - 1) by omega,
      List.getElem?_append_right (by simp)]
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.add_sub_cancel_left]
    rw [List.getElem?_append_right (by rw [incChain2_length]), incChain2_length, Nat.sub_self]; rfl
  · rw [hpad (3 * p + 4) (by omega)]
    unfold divOrRestoreBlock; simp only [List.append_assoc]
    rw [List.getElem?_append_right (by rw [hdl]; omega), hdl,
      show 3 * p + 4 - (2 * p + 1) = 3 + p by omega,
      List.getElem?_append_right (by simp)]
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.add_sub_cancel_left]
    rw [List.getElem?_append_right (by rw [incChain2_length]; omega), incChain2_length,
      show p - (p - 1) = 1 by omega]; rfl
  · intro j hj
    rw [hpad (3 * p + 5 + j) (by omega)]
    unfold divOrRestoreBlock; simp only [List.append_assoc]
    rw [List.getElem?_append_right (by rw [hdl]; omega), hdl,
      show 3 * p + 5 + j - (2 * p + 1) = 3 + (p + 1 + j) by omega,
      List.getElem?_append_right (by simp)]
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.add_sub_cancel_left]
    rw [List.getElem?_append_right (by rw [incChain2_length]; omega), incChain2_length,
      show p + 1 + j - (p - 1) = 2 + j by omega,
      List.getElem?_append_right (by simp)]
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.add_sub_cancel_left]
    simp [incChain2, hj, sDiv, sCas, sRest]

private theorem compileThreeToTwo_respects (prog : ThreeCounterProg)
    (hBnd : prog.AllTargetsBounded) :
    Respects prog.step (compileThreeToTwo prog).safeStep
      (fun (s : ThreeCounterCfg) (t : TwoCounterCfg) ↦
        s.1 ≤ prog.length ∧ t = (addr2 s.1, encodeThree s.2.1 s.2.2.1 s.2.2.2, 0)) := by
  intro ⟨l, c0, c1, c2⟩ t ⟨hl_le, ht⟩
  subst ht
  by_cases hlt : l < prog.length
  · have hget_l : prog[l]? = some prog[l] := List.getElem?_eq_getElem hlt
    have hmem : prog[l] ∈ prog := List.getElem_mem hlt
    have hbt := hBnd prog[l] hmem
    have hblk : ∀ j < blockSize2,
        (compileThreeToTwo prog)[addr2 l + j]? = (compileThreeInstr l prog[l])[j]? :=
      fun j hj ↦ compileThreeToTwo_getElem?_block prog hlt hj
    cases hinstr : prog[l] with
    | goto next =>
      rw [hinstr] at hget_l hbt
      simp only [ThreeCounterProg.step, hget_l]
      refine ⟨(addr2 next, encodeThree c0 c1 c2, 0), ⟨hbt, rfl⟩, TransGen.single ?_⟩
      have h0 : (compileThreeToTwo prog)[addr2 l]? =
          some (.jz .r1 (addr2 next) (addr2 next)) := by
        simpa [compileThreeInstr, hinstr, padBlock2] using hblk 0 (by decide)
      rw [TwoCounterProg.safeStep_eq_of_getElem? h0]
      simp
    | inc r next =>
      rw [hinstr] at hget_l hbt hblk
      dsimp only [compileThreeInstr] at hblk
      have hp_le : primeOf r ≤ 5 := by fin_cases r <;> decide
      have hp_ge : 1 ≤ primeOf r := by fin_cases r <;> decide
      have hmp := getElem?_mulPrimeBlock (primeOf r) (addr2 l) (addr2 next)
      have h0 : (compileThreeToTwo prog)[addr2 l]? =
          some (.jz .r1 (addr2 l + 2 + primeOf r) (addr2 l + 1)) :=
        (hblk 0 (by decide)).trans hmp.1
      have h1 : (compileThreeToTwo prog)[addr2 l + 1]? = some (.dec .r1 (addr2 l + 2)) :=
        (hblk 1 (by decide)).trans hmp.2.1
      have hinc : ∀ j < primeOf r, (compileThreeToTwo prog)[addr2 l + 2 + j]? =
          some (.inc .r2 (if j + 1 < primeOf r then addr2 l + 2 + j + 1 else addr2 l)) := by
        intro j hj
        have hltj : 2 + j < blockSize2 := by simp [blockSize2]; omega
        simpa only [Nat.add_assoc] using (hblk (2 + j) hltj).trans (hmp.2.2.1 j hj)
      have hc0 : (compileThreeToTwo prog)[addr2 l + 2 + primeOf r]? =
          some (.jz .r2 (addr2 next) (addr2 l + 2 + primeOf r + 1)) := by
        have hltp : 2 + primeOf r < blockSize2 := by simp [blockSize2]; omega
        simpa only [Nat.add_assoc] using (hblk (2 + primeOf r) hltp).trans hmp.2.2.2.1
      have hc1 : (compileThreeToTwo prog)[addr2 l + 2 + primeOf r + 1]? =
          some (.dec .r2 (addr2 l + 2 + primeOf r + 2)) := by
        have hltp : 2 + primeOf r + 1 < blockSize2 := by simp [blockSize2]; omega
        simpa only [Nat.add_assoc] using (hblk (2 + primeOf r + 1) hltp).trans hmp.2.2.2.2.1
      have hc2 : (compileThreeToTwo prog)[addr2 l + 2 + primeOf r + 2]? =
          some (.inc .r1 (addr2 l + 2 + primeOf r)) := by
        have hltp : 2 + primeOf r + 2 < blockSize2 := by simp [blockSize2]; omega
        simpa only [Nat.add_assoc] using (hblk (2 + primeOf r + 2) hltp).trans hmp.2.2.2.2.2
      have hmul := mulLoop_r1_to_r2_reaches₁ (compileThreeToTwo prog) (primeOf r) (addr2 l)
        (addr2 l + 2 + primeOf r) hp_ge h0 h1 hinc (encodeThree c0 c1 c2) 0
      have hcopy := copyLoop_r2_to_r1_reaches₁ (compileThreeToTwo prog)
        (addr2 l + 2 + primeOf r) (addr2 next) hc0 hc1 hc2 (0 + primeOf r * encodeThree c0 c1 c2) 0
      have hreach : Reaches₁ (compileThreeToTwo prog).safeStep
          (addr2 l, encodeThree c0 c1 c2, 0) (addr2 next, primeOf r * encodeThree c0 c1 c2, 0) := by
        have htr : Reaches₁ (compileThreeToTwo prog).safeStep
            (addr2 l, encodeThree c0 c1 c2, 0)
            (addr2 next, 0 + (0 + primeOf r * encodeThree c0 c1 c2), 0) :=
          TransGen.trans hmul hcopy
        rw [Nat.zero_add, Nat.zero_add] at htr
        exact htr
      fin_cases r
      · simp only [ThreeCounterProg.step, hget_l]
        refine ⟨(addr2 next, encodeThree (c0 + 1) c1 c2, 0), ⟨hbt, rfl⟩, ?_⟩
        convert hreach using 2; simp [primeOf, encodeThree]; ring
      · simp only [ThreeCounterProg.step, hget_l]
        refine ⟨(addr2 next, encodeThree c0 (c1 + 1) c2, 0), ⟨hbt, rfl⟩, ?_⟩
        convert hreach using 2; simp [primeOf, encodeThree]; ring
      · simp only [ThreeCounterProg.step, hget_l]
        refine ⟨(addr2 next, encodeThree c0 c1 (c2 + 1), 0), ⟨hbt, rfl⟩, ?_⟩
        convert hreach using 2; simp [primeOf, encodeThree]; ring
    | decJz r z nz =>
      rw [hinstr] at hget_l hbt hblk
      dsimp only [compileThreeInstr] at hblk
      have hp_ge : 2 ≤ primeOf r := by fin_cases r <;> decide
      have hp_le : primeOf r ≤ 5 := by fin_cases r <;> decide
      set p := primeOf r
      set base := addr2 l
      set sDiv := base + 2 * p + 1
      set sCas := sDiv + 3
      set sRest := sCas + (p - 1)
      have hdr := getElem?_divOrRestoreBlock p base (addr2 z) (addr2 nz) hp_ge
      have hjz : ∀ k < p, (compileThreeToTwo prog)[base + 2 * k]? =
          some (.jz .r1 (if k = 0 then sDiv else sCas + (p - 1 - k)) (base + 2 * k + 1)) :=
        fun k hk ↦ (hblk (2 * k) (by simp [blockSize2]; omega)).trans (hdr.1 k hk)
      have hdec : ∀ k < p, (compileThreeToTwo prog)[base + 2 * k + 1]? =
          some (.dec .r1 (base + 2 * k + 2)) := fun k hk ↦ by
        simpa only [Nat.add_assoc] using
          (hblk (2 * k + 1) (by simp [blockSize2]; omega)).trans (hdr.2.1 k hk)
      have hinc : (compileThreeToTwo prog)[base + 2 * p]? = some (.inc .r2 base) :=
        (hblk (2 * p) (by simp [blockSize2]; omega)).trans hdr.2.2.1
      have hdiv0 : (compileThreeToTwo prog)[sDiv]? = some (.jz .r2 (addr2 nz) (sDiv + 1)) := by
        simpa only [sDiv, Nat.add_assoc] using
          (hblk (2 * p + 1) (by simp [blockSize2]; omega)).trans hdr.2.2.2.1
      have hdiv1 : (compileThreeToTwo prog)[sDiv + 1]? = some (.dec .r2 (sDiv + 2)) := by
        simpa only [sDiv, Nat.add_assoc] using
          (hblk (2 * p + 2) (by simp [blockSize2]; omega)).trans hdr.2.2.2.2.1
      have hdiv2 : (compileThreeToTwo prog)[sDiv + 2]? = some (.inc .r1 sDiv) := by
        simpa only [sDiv, Nat.add_assoc] using
          (hblk (2 * p + 3) (by simp [blockSize2]; omega)).trans hdr.2.2.2.2.2.1
      have hcas : ∀ j < p - 1, (compileThreeToTwo prog)[sCas + j]? =
          some (.inc .r1 (if j + 1 < p - 1 then sCas + j + 1 else sRest)) := fun j hj ↦ by
        conv_lhs => rw [show sCas + j = base + (2 * p + 4 + j) by omega]
        exact (hblk (2 * p + 4 + j) (by simp [blockSize2]; omega)).trans (hdr.2.2.2.2.2.2.1 j hj)
      have hrest0 : (compileThreeToTwo prog)[sRest]? = some (.jz .r2 (addr2 z) (sRest + 1)) := by
        conv_lhs => rw [show sRest = base + (3 * p + 3) by omega]
        exact (hblk (3 * p + 3) (by simp [blockSize2]; omega)).trans hdr.2.2.2.2.2.2.2.1
      have hrest1 : (compileThreeToTwo prog)[sRest + 1]? = some (.dec .r2 (sRest + 2)) := by
        conv_lhs => rw [show sRest + 1 = base + (3 * p + 4) by omega]
        exact (hblk (3 * p + 4) (by simp [blockSize2]; omega)).trans hdr.2.2.2.2.2.2.2.2.1
      have hrestInc : ∀ j < p, (compileThreeToTwo prog)[sRest + 2 + j]? =
          some (.inc .r1 (if j + 1 < p then sRest + 2 + j + 1 else sRest)) := fun j hj ↦ by
        conv_lhs => rw [show sRest + 2 + j = base + (3 * p + 5 + j) by omega]
        exact (hblk (3 * p + 5 + j) (by simp [blockSize2]; omega)).trans
          (hdr.2.2.2.2.2.2.2.2.2 j hj)
      have hloop := decLoop2_reaches₁ (compileThreeToTwo prog) p base sDiv sCas (by omega)
        hjz hdec hinc (encodeThree c0 c1 c2) 0
      simp only [Nat.zero_add] at hloop
      have hdivBranch : p ∣ encodeThree c0 c1 c2 →
          Reaches₁ (compileThreeToTwo prog).safeStep
            (base, encodeThree c0 c1 c2, 0) (addr2 nz, encodeThree c0 c1 c2 / p, 0) := by
        intro hdvd
        have hmod : encodeThree c0 c1 c2 % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
        simp only [hmod, ↓reduceIte] at hloop
        have hcopy := copyLoop_r2_to_r1_reaches₁ (compileThreeToTwo prog) sDiv (addr2 nz)
          hdiv0 hdiv1 hdiv2 (encodeThree c0 c1 c2 / p) 0
        have htr : Reaches₁ (compileThreeToTwo prog).safeStep
            (base, encodeThree c0 c1 c2, 0) (addr2 nz, 0 + encodeThree c0 c1 c2 / p, 0) :=
          TransGen.trans hloop hcopy
        rw [Nat.zero_add] at htr
        exact htr
      have hndivBranch : ¬ p ∣ encodeThree c0 c1 c2 →
          Reaches₁ (compileThreeToTwo prog).safeStep
            (base, encodeThree c0 c1 c2, 0) (addr2 z, encodeThree c0 c1 c2, 0) := by
        intro hndvd
        have hmod_ne : encodeThree c0 c1 c2 % p ≠ 0 :=
          fun hm ↦ hndvd (Nat.dvd_of_mod_eq_zero hm)
        have hmod_lt : encodeThree c0 c1 c2 % p < p := Nat.mod_lt _ (by omega)
        simp only [hmod_ne, ↓reduceIte] at hloop
        have hcas_run := incChain2_r1_reaches₁ (compileThreeToTwo prog) sCas (p - 1) sRest
          hcas (encodeThree c0 c1 c2 % p) (by omega) (by omega) 0 (encodeThree c0 c1 c2 / p)
        have hrest_run := mulLoop_r2_to_r1_reaches₁ (compileThreeToTwo prog) p sRest (addr2 z)
          (by omega) hrest0 hrest1 hrestInc (encodeThree c0 c1 c2 / p)
          (0 + encodeThree c0 c1 c2 % p)
        have heq_val : 0 + encodeThree c0 c1 c2 % p + p * (encodeThree c0 c1 c2 / p) =
            encodeThree c0 c1 c2 := by
          rw [Nat.zero_add, Nat.add_comm]; exact Nat.div_add_mod (encodeThree c0 c1 c2) p
        rw [heq_val] at hrest_run
        exact TransGen.trans (TransGen.trans hloop hcas_run) hrest_run
      fin_cases r
      · simp only [ThreeCounterProg.step, hget_l]
        by_cases hc0 : c0 = 0
        · subst hc0; simp only [↓reduceIte]
          exact ⟨(addr2 z, encodeThree 0 c1 c2, 0), ⟨hbt.1, rfl⟩,
            hndivBranch (by rw [show p = 2 from rfl, dvd_encodeThree_iff_0]; simp)⟩
        · simp only [hc0, ↓reduceIte]
          refine ⟨(addr2 nz, encodeThree (c0 - 1) c1 c2, 0), ⟨hbt.2, rfl⟩, ?_⟩
          have hdvd : p ∣ encodeThree c0 c1 c2 := by
            rw [show p = 2 from rfl, dvd_encodeThree_iff_0]; exact hc0
          have hq : encodeThree c0 c1 c2 / p = encodeThree (c0 - 1) c1 c2 := by
            obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc0
            simp only [p, primeOf, encodeThree, Nat.succ_sub_one]
            rw [show 2 ^ k.succ * 3 ^ c1 * 5 ^ c2 = 2 * (2 ^ k * 3 ^ c1 * 5 ^ c2) by
              simp only [pow_succ]; ring, Nat.mul_div_right _ (by decide)]
          rw [← hq]; exact hdivBranch hdvd
      · simp only [ThreeCounterProg.step, hget_l]
        by_cases hc1 : c1 = 0
        · subst hc1; simp only [↓reduceIte]
          exact ⟨(addr2 z, encodeThree c0 0 c2, 0), ⟨hbt.1, rfl⟩,
            hndivBranch (by rw [show p = 3 from rfl, dvd_encodeThree_iff_1]; simp)⟩
        · simp only [hc1, ↓reduceIte]
          refine ⟨(addr2 nz, encodeThree c0 (c1 - 1) c2, 0), ⟨hbt.2, rfl⟩, ?_⟩
          have hdvd : p ∣ encodeThree c0 c1 c2 := by
            rw [show p = 3 from rfl, dvd_encodeThree_iff_1]; exact hc1
          have hq : encodeThree c0 c1 c2 / p = encodeThree c0 (c1 - 1) c2 := by
            obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc1
            simp only [p, primeOf, encodeThree, Nat.succ_sub_one]
            rw [show 2 ^ c0 * 3 ^ k.succ * 5 ^ c2 = 3 * (2 ^ c0 * 3 ^ k * 5 ^ c2) by
              simp only [pow_succ]; ring, Nat.mul_div_right _ (by decide)]
          rw [← hq]; exact hdivBranch hdvd
      · simp only [ThreeCounterProg.step, hget_l]
        by_cases hc2 : c2 = 0
        · subst hc2; simp only [↓reduceIte]
          exact ⟨(addr2 z, encodeThree c0 c1 0, 0), ⟨hbt.1, rfl⟩,
            hndivBranch (by rw [show p = 5 from rfl, dvd_encodeThree_iff_2]; simp)⟩
        · simp only [hc2, ↓reduceIte]
          refine ⟨(addr2 nz, encodeThree c0 c1 (c2 - 1), 0), ⟨hbt.2, rfl⟩, ?_⟩
          have hdvd : p ∣ encodeThree c0 c1 c2 := by
            rw [show p = 5 from rfl, dvd_encodeThree_iff_2]; exact hc2
          have hq : encodeThree c0 c1 c2 / p = encodeThree c0 c1 (c2 - 1) := by
            obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc2
            simp only [p, primeOf, encodeThree, Nat.succ_sub_one]
            rw [show 2 ^ c0 * 3 ^ c1 * 5 ^ k.succ = 5 * (2 ^ c0 * 3 ^ c1 * 5 ^ k) by
              simp only [pow_succ]; ring, Nat.mul_div_right _ (by decide)]
          rw [← hq]; exact hdivBranch hdvd
  · have hnone : prog[l]? = none := List.getElem?_eq_none (by omega)
    have hge : (compileThreeToTwo prog).length ≤ addr2 l := by
      rw [compileThreeToTwo_length]
      have hl_eq : l = prog.length := by omega
      rw [hl_eq]
    simp [ThreeCounterProg.step, hnone, TwoCounterProg.safeStep, List.getElem?_eq_none hge]

/-- Every jump target in `compileThreeToTwo prog` is bounded when `prog` has bounded targets. -/
theorem compileThreeToTwo_allTargetsBounded (prog : ThreeCounterProg)
    (hBnd : prog.AllTargetsBounded) :
    (compileThreeToTwo prog).AllTargetsBounded := by
  rw [TwoCounterProg.allTargetsBounded_iff, compileThreeToTwo_length]
  intro instr hinstr
  unfold compileThreeToTwo at hinstr
  rcases List.mem_append.mp hinstr with hinit | hbody
  · simp only [List.mem_singleton] at hinit
    subst hinit
    simp [addr2]
  · rcases List.mem_flatMap.mp hbody with ⟨l, hl_mem, hinstr_l⟩
    have hl : l < prog.length := List.mem_range.mp hl_mem
    rw [List.getElem?_eq_getElem hl] at hinstr_l
    have hbt := hBnd prog[l] (List.getElem_mem hl)
    have haddr_mono : ∀ k ≤ prog.length, addr2 k ≤ addr2 prog.length := by
      intro k hk; unfold addr2 blockSize2; omega
    have hbase_le : addr2 l + 26 ≤ addr2 prog.length := by
      unfold addr2 blockSize2; omega
    unfold compileThreeInstr padBlock2 at hinstr_l
    rcases List.mem_append.mp hinstr_l with hcore | hpad
    · cases hcur : prog[l] with
      | goto next =>
        rw [hcur] at hcore hbt
        simp only [List.mem_singleton] at hcore
        subst hcore
        exact ⟨haddr_mono next hbt, haddr_mono next hbt⟩
      | inc r next =>
        rw [hcur] at hcore hbt
        have hp : primeOf r ≤ 5 := by fin_cases r <;> decide
        unfold mulPrimeBlock incChain2 at hcore
        simp only [List.append_assoc, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_map, List.mem_range] at hcore
        rcases hcore with (rfl | rfl) | ⟨j, hj, rfl⟩ | rfl | rfl | rfl
        · exact ⟨by omega, by omega⟩
        · omega
        · split_ifs <;> omega
        · exact ⟨haddr_mono next hbt, by omega⟩
        · omega
        · omega
      | decJz r z nz =>
        rw [hcur] at hcore hbt
        have hp : primeOf r ≤ 5 := by fin_cases r <;> decide
        unfold divOrRestoreBlock decLoop2 incChain2 at hcore
        simp only [List.append_assoc, List.mem_append, List.mem_flatMap, List.mem_cons,
          List.not_mem_nil, or_false, List.mem_map, List.mem_range] at hcore
        rcases hcore with ⟨k, hk, rfl | rfl⟩ | rfl | (rfl | rfl | rfl) |
            ⟨j, hj, rfl⟩ | (rfl | rfl) | ⟨j, hj, rfl⟩
        · split_ifs <;> exact ⟨by omega, by omega⟩
        · omega
        · omega
        · exact ⟨haddr_mono nz hbt.2, by omega⟩
        · omega
        · omega
        · split_ifs <;> omega
        · exact ⟨haddr_mono z hbt.1, by omega⟩
        · omega
        · split_ifs <;> omega
    · rcases List.mem_replicate.mp hpad with ⟨_, rfl⟩
      exact ⟨by simp [addr2], by simp [addr2]⟩

/-- Compiling a bounded three-counter program produces a safe two-counter program whose halting
from `(0, 0, 0)` is equivalent to termination of the three-counter program from `(0, 0, 0, 0)`. -/
theorem compileThreeToTwo_safe_and_halts (prog : ThreeCounterProg)
    (hBnd : prog.AllTargetsBounded) :
    (compileThreeToTwo prog).IsSafe ∧
    ((compileThreeToTwo prog).Halts ↔ (StateTransition.eval prog.step (0, 0, 0, 0)).Dom) := by
  let tr : ThreeCounterCfg → TwoCounterCfg → Prop := fun s t ↦
    s.1 ≤ prog.length ∧ t = (addr2 s.1, encodeThree s.2.1 s.2.2.1 s.2.2.2, 0)
  have hResp : Respects prog.step (compileThreeToTwo prog).safeStep tr :=
    compileThreeToTwo_respects prog hBnd
  have hInitStep : (compileThreeToTwo prog).safeStep (0, 0, 0) =
      some (addr2 0, encodeThree 0 0 0, 0) := by
    rw [TwoCounterProg.safeStep_eq_of_getElem? (compileThreeToTwo_getElem?_zero prog)]
    rfl
  have hInitTr : tr (0, 0, 0, 0) (addr2 0, encodeThree 0 0 0, 0) := ⟨Nat.zero_le _, rfl⟩
  have hBnd2 := compileThreeToTwo_allTargetsBounded prog hBnd
  have hSafe : (compileThreeToTwo prog).IsSafe := by
    rw [TwoCounterProg.isSafe_iff]
    intro cfg hreach
    have hIcLe : cfg.1 ≤ (compileThreeToTwo prog).length := by
      induction hreach with
      | refl => exact Nat.zero_le _
      | @tail a b _ hab ih =>
        unfold TwoCounterProg.step at hab
        cases hget : (compileThreeToTwo prog)[a.1]? with
        | none => rw [hget] at hab; cases hab
        | some instr =>
          rw [hget] at hab
          have hmem : instr ∈ compileThreeToTwo prog := List.mem_of_getElem? hget
          have hb := (TwoCounterProg.allTargetsBounded_iff _).mp hBnd2 instr hmem
          cases instr with
          | inc r next => cases r <;> (injection hab with h; rw [← h]; exact hb)
          | dec r next => cases r <;> (injection hab with h; rw [← h]; exact hb)
          | jz r z nz =>
            cases r <;> (injection hab with h; rw [← h]; dsimp only; split_ifs <;>
              [exact hb.1; exact hb.2])
    have hSafeEq : (compileThreeToTwo prog).safeStep cfg = (compileThreeToTwo prog).step cfg := by
      clear hIcLe
      have hstep_safe : ∀ x, Reaches (compileThreeToTwo prog).safeStep (0, 0, 0) x →
          (compileThreeToTwo prog).safeStep x = (compileThreeToTwo prog).step x := by
        intro x hrx
        rcases ReflTransGen.cases_head hrx with rfl | ⟨y, h0y, hyx⟩
        · rw [hInitStep, TwoCounterProg.step_of_safeStep hInitStep]
        · have hy : y = (addr2 0, encodeThree 0 0 0, 0) :=
            Option.some.inj (h0y.symm.trans hInitStep)
          subst hy
          obtain ⟨c₁, c₂, hxc₂, htrc, _⟩ := tr_reaches_rev hResp hInitTr hyx
          rcases ReflTransGen.cases_head hxc₂ with rfl | ⟨z, hxz, _⟩
          · obtain ⟨hc1_le, rfl⟩ := htrc
            by_cases hlt : c₁.1 < prog.length
            · have hstep_ne : prog.step c₁ ≠ none := by
                unfold ThreeCounterProg.step
                rw [List.getElem?_eq_getElem hlt]
                cases prog[c₁.1] with
                | inc r _ => fin_cases r <;> simp
                | decJz r _ _ => fin_cases r <;> (dsimp only; split_ifs <;> simp)
                | goto _ => simp
              obtain ⟨b₁, hb₁⟩ := Option.ne_none_iff_exists'.mp hstep_ne
              have hR := hResp ⟨hc1_le, rfl⟩
              rw [hb₁] at hR
              obtain ⟨_, _, h1⟩ := hR
              rcases TransGen.head'_iff.mp h1 with ⟨w, hw, _⟩
              rw [hw, TwoCounterProg.step_of_safeStep hw]
            · have hc1_eq : c₁.1 = prog.length := by omega
              have hge : (compileThreeToTwo prog).length ≤ addr2 c₁.1 := by
                rw [hc1_eq, compileThreeToTwo_length]
              simp [TwoCounterProg.safeStep, TwoCounterProg.step, List.getElem?_eq_none hge]
          · rw [hxz, TwoCounterProg.step_of_safeStep hxz]
      have hBoth : Reaches (compileThreeToTwo prog).safeStep (0, 0, 0) cfg ∧
          (compileThreeToTwo prog).safeStep cfg = (compileThreeToTwo prog).step cfg := by
        induction hreach with
        | refl => exact ⟨ReflTransGen.refl, hstep_safe _ ReflTransGen.refl⟩
        | @tail a b _ hab ih =>
          have hsafe_ab : (compileThreeToTwo prog).safeStep a = some b := ih.2.trans hab
          have hrb : Reaches (compileThreeToTwo prog).safeStep (0, 0, 0) b := ih.1.tail hsafe_ab
          exact ⟨hrb, hstep_safe b hrb⟩
      exact hBoth.2
    exact ⟨hIcLe, hSafeEq⟩
  refine ⟨hSafe, ?_⟩
  have heval_eq : StateTransition.eval (compileThreeToTwo prog).step (0, 0, 0) =
      StateTransition.eval (compileThreeToTwo prog).safeStep (0, 0, 0) := by
    have hR1 : Respects (compileThreeToTwo prog).step (compileThreeToTwo prog).safeStep
        (fun a b ↦ a = b ∧ Reaches (compileThreeToTwo prog).step (0, 0, 0) a) := by
      intro a _ ⟨rfl, hra⟩
      have hEq := ((TwoCounterProg.isSafe_iff _).mp hSafe a hra).2
      cases hs : (compileThreeToTwo prog).step a with
      | none => exact hEq.trans hs
      | some b => exact ⟨b, ⟨rfl, hra.tail hs⟩, TransGen.single (hEq.trans hs)⟩
    ext x
    constructor
    · intro hx; obtain ⟨y, ⟨rfl, _⟩, hy⟩ := tr_eval hR1 ⟨rfl, ReflTransGen.refl⟩ hx; exact hy
    · intro hx; obtain ⟨y, ⟨rfl, _⟩, hy⟩ := tr_eval_rev hR1 ⟨rfl, ReflTransGen.refl⟩ hx; exact hy
  have hDom : (StateTransition.eval (compileThreeToTwo prog).safeStep (0, 0, 0)).Dom ↔
      (StateTransition.eval prog.step (0, 0, 0, 0)).Dom := by
    rw [reaches_eval (ReflTransGen.single hInitStep)]
    exact tr_eval_dom hResp hInitTr
  rw [TwoCounterProg.halts_iff]
  constructor
  · rintro ⟨r1, r2, hmem⟩
    rw [heval_eq] at hmem
    exact hDom.mp (Part.dom_iff_mem.mpr ⟨((compileThreeToTwo prog).length, r1, r2), hmem⟩)
  · intro hdom
    obtain ⟨⟨ic, r1, r2⟩, hcfg⟩ := Part.dom_iff_mem.mp (hDom.mpr hdom)
    have hcfg' : (ic, r1, r2) ∈ StateTransition.eval (compileThreeToTwo prog).step (0, 0, 0) := by
      rwa [heval_eq]
    obtain ⟨hreach, hnone⟩ := mem_eval.mp hcfg'
    have hle := ((TwoCounterProg.isSafe_iff _).mp hSafe _ hreach).1
    have hge : (compileThreeToTwo prog).length ≤ ic := by
      by_contra hlt
      have hlt' : ic < (compileThreeToTwo prog).length := by omega
      unfold TwoCounterProg.step at hnone
      rw [List.getElem?_eq_getElem hlt'] at hnone
      cases hcur : (compileThreeToTwo prog)[ic]'hlt' with
      | inc r _ => rw [hcur] at hnone; cases r <;> cases hnone
      | dec r _ => rw [hcur] at hnone; cases r <;> cases hnone
      | jz r _ _ => rw [hcur] at hnone; cases r <;> cases hnone
    have hic : ic = (compileThreeToTwo prog).length := by omega
    subst hic; exact ⟨r1, r2, hcfg'⟩

private theorem primrec_list_replicate {α : Type*} [Primcodable α] :
    Primrec₂ (@List.replicate α) :=
  (Primrec.list_map (Primrec.list_range.comp Primrec.fst)
    (Primrec.snd.comp Primrec.fst).to₂).of_eq fun ⟨n, a⟩ ↦ by simp [List.map_const']

private theorem primrec_mkTwoInc :
    Primrec₂ fun (r : CounterReg) (n : ℕ) ↦ TwoCounterInstr.inc r n :=
  ((Primrec.of_equiv_symm (e := TwoCounterInstr.equivSum)).comp Primrec.sumInl).to₂

private theorem primrec_mkTwoDec :
    Primrec₂ fun (r : CounterReg) (n : ℕ) ↦ TwoCounterInstr.dec r n :=
  ((Primrec.of_equiv_symm (e := TwoCounterInstr.equivSum)).comp
    (Primrec.sumInr.comp Primrec.sumInl)).to₂

private theorem primrec_mkTwoJz :
    Primrec fun p : CounterReg × ℕ × ℕ ↦ TwoCounterInstr.jz p.1 p.2.1 p.2.2 :=
  (Primrec.of_equiv_symm (e := TwoCounterInstr.equivSum)).comp
    (Primrec.sumInr.comp Primrec.sumInr)

private theorem primrec_incChain2 (r : CounterReg) :
    Primrec fun p : (ℕ × ℕ) × ℕ ↦ incChain2 r p.1.1 p.1.2 p.2 := by
  unfold incChain2
  refine Primrec.list_map (Primrec.list_range.comp (Primrec.snd.comp Primrec.fst)) ?_
  change Primrec fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦
    TwoCounterInstr.inc r (if q.2 + 1 < q.1.1.2 then q.1.1.1 + q.2 + 1 else q.1.2)
  have hcond : PrimrecPred fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ q.2 + 1 < q.1.1.2 :=
    PrimrecRel.comp Primrec.nat_lt (Primrec.succ.comp Primrec.snd)
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hnext : Primrec fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦
      if q.2 + 1 < q.1.1.2 then q.1.1.1 + q.2 + 1 else q.1.2 :=
    Primrec.ite hcond
      (Primrec.succ.comp (Primrec.nat_add.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        Primrec.snd))
      (Primrec.snd.comp Primrec.fst)
  exact primrec_mkTwoInc.comp (Primrec.const r) hnext

private theorem primrec_mulPrimeBlock :
    Primrec fun q : (ℕ × ℕ) × ℕ ↦ mulPrimeBlock q.1.1 q.1.2 q.2 := by
  unfold mulPrimeBlock
  have hsCopy : Primrec fun q : (ℕ × ℕ) × ℕ ↦ q.1.2 + 2 + q.1.1 :=
    Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst)
      (Primrec.const 2)) (Primrec.fst.comp Primrec.fst)
  have hp1 : Primrec fun q : (ℕ × ℕ) × ℕ ↦
      [TwoCounterInstr.jz .r1 (q.1.2 + 2 + q.1.1) (q.1.2 + 1),
       TwoCounterInstr.dec .r1 (q.1.2 + 2)] :=
    Primrec.list_cons.comp
      (primrec_mkTwoJz.comp (Primrec.pair (Primrec.const CounterReg.r1)
        (Primrec.pair hsCopy (Primrec.succ.comp (Primrec.snd.comp Primrec.fst)))))
      (Primrec.list_cons.comp
        (primrec_mkTwoDec.comp (Primrec.const CounterReg.r1)
          (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 2)))
        (Primrec.const []))
  have hp2 : Primrec fun q : (ℕ × ℕ) × ℕ ↦ incChain2 .r2 (q.1.2 + 2) q.1.1 q.1.2 :=
    (primrec_incChain2 .r2).comp (Primrec.pair
      (Primrec.pair (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 2))
        (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp Primrec.fst))
  have hp3 : Primrec fun q : (ℕ × ℕ) × ℕ ↦
      [TwoCounterInstr.jz .r2 q.2 (q.1.2 + 2 + q.1.1 + 1),
       TwoCounterInstr.dec .r2 (q.1.2 + 2 + q.1.1 + 2),
       TwoCounterInstr.inc .r1 (q.1.2 + 2 + q.1.1)] :=
    Primrec.list_cons.comp
      (primrec_mkTwoJz.comp (Primrec.pair (Primrec.const CounterReg.r2)
        (Primrec.pair Primrec.snd (Primrec.succ.comp hsCopy))))
      (Primrec.list_cons.comp
        (primrec_mkTwoDec.comp (Primrec.const CounterReg.r2)
          (Primrec.nat_add.comp hsCopy (Primrec.const 2)))
        (Primrec.list_cons.comp
          (primrec_mkTwoInc.comp (Primrec.const CounterReg.r1) hsCopy) (Primrec.const [])))
  exact Primrec.list_append.comp (Primrec.list_append.comp hp1 hp2) hp3

private theorem primrec_primeOf : Primrec primeOf :=
  (Primrec.ite (PrimrecRel.comp Primrec.eq Primrec.fin_val (Primrec.const 0)) (Primrec.const 2)
    (Primrec.ite (PrimrecRel.comp Primrec.eq Primrec.fin_val (Primrec.const 1)) (Primrec.const 3)
      (Primrec.const 5))).of_eq fun r ↦ by fin_cases r <;> rfl

private theorem primrec_addr2 : Primrec addr2 :=
  Primrec.nat_add.comp (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.const blockSize2) Primrec.id)

private theorem primrec_compileThree_br2 :
    Primrec₂ fun (l : ℕ) (x : Fin 3 × ℕ × ℕ) ↦
      divOrRestoreBlock (primeOf x.1) (addr2 l) (addr2 x.2.1) (addr2 x.2.2) := by
  change Primrec fun q : ℕ × (Fin 3 × ℕ × ℕ) ↦
    divOrRestoreBlock (primeOf q.2.1) (addr2 q.1) (addr2 q.2.2.1) (addr2 q.2.2.2)
  unfold divOrRestoreBlock
  have hp : Primrec fun q : ℕ × (Fin 3 × ℕ × ℕ) ↦ primeOf q.2.1 :=
    primrec_primeOf.comp (Primrec.fst.comp Primrec.snd)
  have hbase : Primrec fun q : ℕ × (Fin 3 × ℕ × ℕ) ↦ addr2 q.1 :=
    primrec_addr2.comp Primrec.fst
  have hz : Primrec fun q : ℕ × (Fin 3 × ℕ × ℕ) ↦ addr2 q.2.2.1 :=
    primrec_addr2.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  have hnz : Primrec fun q : ℕ × (Fin 3 × ℕ × ℕ) ↦ addr2 q.2.2.2 :=
    primrec_addr2.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hsDiv : Primrec fun q : ℕ × (Fin 3 × ℕ × ℕ) ↦ addr2 q.1 + 2 * primeOf q.2.1 + 1 :=
    Primrec.succ.comp (Primrec.nat_add.comp hbase (Primrec.nat_mul.comp (Primrec.const 2) hp))
  have hsCas : Primrec fun q : ℕ × (Fin 3 × ℕ × ℕ) ↦ addr2 q.1 + 2 * primeOf q.2.1 + 1 + 3 :=
    Primrec.nat_add.comp hsDiv (Primrec.const 3)
  have hsRest : Primrec fun q : ℕ × (Fin 3 × ℕ × ℕ) ↦
      addr2 q.1 + 2 * primeOf q.2.1 + 1 + 3 + (primeOf q.2.1 - 1) :=
    Primrec.nat_add.comp hsCas (Primrec.nat_sub.comp hp (Primrec.const 1))
  have hloop : Primrec fun q : ℕ × (Fin 3 × ℕ × ℕ) ↦
      decLoop2 (primeOf q.2.1) (addr2 q.1) (addr2 q.1 + 2 * primeOf q.2.1 + 1)
        (addr2 q.1 + 2 * primeOf q.2.1 + 1 + 3) := by
    unfold decLoop2
    refine Primrec.list_append.comp ?_
      (Primrec.list_cons.comp (primrec_mkTwoInc.comp (Primrec.const CounterReg.r2) hbase)
        (Primrec.const []))
    refine Primrec.list_flatMap (Primrec.list_range.comp hp) ?_
    change Primrec fun x : (ℕ × (Fin 3 × ℕ × ℕ)) × ℕ ↦
      [TwoCounterInstr.jz .r1 (if x.2 = 0 then addr2 x.1.1 + 2 * primeOf x.1.2.1 + 1
          else addr2 x.1.1 + 2 * primeOf x.1.2.1 + 1 + 3 + (primeOf x.1.2.1 - 1 - x.2))
        (addr2 x.1.1 + 2 * x.2 + 1),
       TwoCounterInstr.dec .r1 (addr2 x.1.1 + 2 * x.2 + 2)]
    have hkz : PrimrecPred fun x : (ℕ × (Fin 3 × ℕ × ℕ)) × ℕ ↦ x.2 = 0 :=
      PrimrecRel.comp Primrec.eq Primrec.snd (Primrec.const 0)
    have hzt : Primrec fun x : (ℕ × (Fin 3 × ℕ × ℕ)) × ℕ ↦
        if x.2 = 0 then addr2 x.1.1 + 2 * primeOf x.1.2.1 + 1
        else addr2 x.1.1 + 2 * primeOf x.1.2.1 + 1 + 3 + (primeOf x.1.2.1 - 1 - x.2) :=
      Primrec.ite hkz (hsDiv.comp Primrec.fst)
        (Primrec.nat_add.comp (hsCas.comp Primrec.fst)
          (Primrec.nat_sub.comp (Primrec.nat_sub.comp (hp.comp Primrec.fst) (Primrec.const 1))
            Primrec.snd))
    have h2k : Primrec fun x : (ℕ × (Fin 3 × ℕ × ℕ)) × ℕ ↦ addr2 x.1.1 + 2 * x.2 :=
      Primrec.nat_add.comp (hbase.comp Primrec.fst)
        (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)
    exact Primrec.list_cons.comp
      (primrec_mkTwoJz.comp (Primrec.pair (Primrec.const CounterReg.r1)
        (Primrec.pair hzt (Primrec.succ.comp h2k))))
      (Primrec.list_cons.comp
        (primrec_mkTwoDec.comp (Primrec.const CounterReg.r1)
          (Primrec.nat_add.comp h2k (Primrec.const 2)))
        (Primrec.const []))
  have hcopyDiv : Primrec fun q : ℕ × (Fin 3 × ℕ × ℕ) ↦
      [TwoCounterInstr.jz .r2 (addr2 q.2.2.2) (addr2 q.1 + 2 * primeOf q.2.1 + 1 + 1),
       TwoCounterInstr.dec .r2 (addr2 q.1 + 2 * primeOf q.2.1 + 1 + 2),
       TwoCounterInstr.inc .r1 (addr2 q.1 + 2 * primeOf q.2.1 + 1)] :=
    Primrec.list_cons.comp
      (primrec_mkTwoJz.comp (Primrec.pair (Primrec.const CounterReg.r2)
        (Primrec.pair hnz (Primrec.succ.comp hsDiv))))
      (Primrec.list_cons.comp
        (primrec_mkTwoDec.comp (Primrec.const CounterReg.r2)
          (Primrec.nat_add.comp hsDiv (Primrec.const 2)))
        (Primrec.list_cons.comp
          (primrec_mkTwoInc.comp (Primrec.const CounterReg.r1) hsDiv) (Primrec.const [])))
  have hcas : Primrec fun q : ℕ × (Fin 3 × ℕ × ℕ) ↦
      incChain2 .r1 (addr2 q.1 + 2 * primeOf q.2.1 + 1 + 3) (primeOf q.2.1 - 1)
        (addr2 q.1 + 2 * primeOf q.2.1 + 1 + 3 + (primeOf q.2.1 - 1)) :=
    (primrec_incChain2 .r1).comp (Primrec.pair
      (Primrec.pair hsCas (Primrec.nat_sub.comp hp (Primrec.const 1))) hsRest)
  have hrestHead : Primrec fun q : ℕ × (Fin 3 × ℕ × ℕ) ↦
      [TwoCounterInstr.jz .r2 (addr2 q.2.2.1)
        (addr2 q.1 + 2 * primeOf q.2.1 + 1 + 3 + (primeOf q.2.1 - 1) + 1),
       TwoCounterInstr.dec .r2
        (addr2 q.1 + 2 * primeOf q.2.1 + 1 + 3 + (primeOf q.2.1 - 1) + 2)] :=
    Primrec.list_cons.comp
      (primrec_mkTwoJz.comp (Primrec.pair (Primrec.const CounterReg.r2)
        (Primrec.pair hz (Primrec.succ.comp hsRest))))
      (Primrec.list_cons.comp
        (primrec_mkTwoDec.comp (Primrec.const CounterReg.r2)
          (Primrec.nat_add.comp hsRest (Primrec.const 2)))
        (Primrec.const []))
  have hrestTail : Primrec fun q : ℕ × (Fin 3 × ℕ × ℕ) ↦
      incChain2 .r1 (addr2 q.1 + 2 * primeOf q.2.1 + 1 + 3 + (primeOf q.2.1 - 1) + 2)
        (primeOf q.2.1)
        (addr2 q.1 + 2 * primeOf q.2.1 + 1 + 3 + (primeOf q.2.1 - 1)) :=
    (primrec_incChain2 .r1).comp (Primrec.pair
      (Primrec.pair (Primrec.nat_add.comp hsRest (Primrec.const 2)) hp) hsRest)
  exact Primrec.list_append.comp
    (Primrec.list_append.comp
      (Primrec.list_append.comp (Primrec.list_append.comp hloop hcopyDiv) hcas)
      hrestHead)
    hrestTail

private theorem primrec_padBlock2 : Primrec padBlock2 :=
  Primrec.list_append.comp Primrec.id
    (primrec_list_replicate.comp (Primrec.nat_sub.comp (Primrec.const blockSize2)
      Primrec.list_length) (Primrec.const (TwoCounterInstr.jz .r1 0 0)))

private theorem primrec_compileThree_br3 :
    Primrec fun n : ℕ ↦ [TwoCounterInstr.jz .r1 (addr2 n) (addr2 n)] :=
  Primrec.list_cons.comp
    (primrec_mkTwoJz.comp (Primrec.pair (Primrec.const CounterReg.r1)
      (Primrec.pair primrec_addr2 primrec_addr2)))
    (Primrec.const [])

private theorem primrec_compileThree_br23 :
    Primrec₂ fun (l : ℕ) (y : (Fin 3 × ℕ × ℕ) ⊕ ℕ) ↦
      Sum.elim
        (fun x : Fin 3 × ℕ × ℕ ↦
          divOrRestoreBlock (primeOf x.1) (addr2 l) (addr2 x.2.1) (addr2 x.2.2))
        (fun n : ℕ ↦ [TwoCounterInstr.jz .r1 (addr2 n) (addr2 n)]) y := by
  have hsc := Primrec.sumCasesOn (f := fun p : ℕ × ((Fin 3 × ℕ × ℕ) ⊕ ℕ) ↦ p.2) Primrec.snd
    (primrec_compileThree_br2.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
    (primrec_compileThree_br3.comp Primrec.snd).to₂
  exact hsc.of_eq fun ⟨l, y⟩ ↦ by cases y <;> rfl

private theorem primrec_compileThreeInstr : Primrec₂ compileThreeInstr := by
  have harg1 : Primrec fun p : ℕ × (Fin 3 × ℕ) ↦
      ((primeOf p.2.1, addr2 p.1), addr2 p.2.2) :=
    Primrec.pair
      (Primrec.pair (primrec_primeOf.comp (Primrec.fst.comp Primrec.snd))
        (primrec_addr2.comp Primrec.fst))
      (primrec_addr2.comp (Primrec.snd.comp Primrec.snd))
  have hbr1 : Primrec₂ fun (l : ℕ) (x : Fin 3 × ℕ) ↦
      mulPrimeBlock (primeOf x.1) (addr2 l) (addr2 x.2) :=
    primrec_mulPrimeBlock.comp harg1
  have hcases : Primrec fun p : ℕ × ((Fin 3 × ℕ) ⊕ ((Fin 3 × ℕ × ℕ) ⊕ ℕ)) ↦
      Sum.elim
        (fun x : Fin 3 × ℕ ↦ mulPrimeBlock (primeOf x.1) (addr2 p.1) (addr2 x.2))
        (fun y : (Fin 3 × ℕ × ℕ) ⊕ ℕ ↦ Sum.elim
          (fun x : Fin 3 × ℕ × ℕ ↦
            divOrRestoreBlock (primeOf x.1) (addr2 p.1) (addr2 x.2.1) (addr2 x.2.2))
          (fun n : ℕ ↦ [TwoCounterInstr.jz .r1 (addr2 n) (addr2 n)]) y)
        p.2 := by
    have hsc := Primrec.sumCasesOn
      (f := fun p : ℕ × ((Fin 3 × ℕ) ⊕ ((Fin 3 × ℕ × ℕ) ⊕ ℕ)) ↦ p.2) Primrec.snd
      (hbr1.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
      (primrec_compileThree_br23.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
    exact hsc.of_eq fun ⟨l, z⟩ ↦ by cases z <;> rfl
  have hsum : Primrec fun p : ℕ × ThreeCounterInstr ↦ (p.1, ThreeCounterInstr.equivSum p.2) :=
    Primrec.pair Primrec.fst
      ((Primrec.of_equiv (e := ThreeCounterInstr.equivSum)).comp Primrec.snd)
  exact (primrec_padBlock2.comp (hcases.comp hsum)).of_eq fun ⟨l, instr⟩ ↦ by
    cases instr <;> rfl

/-- The compilation `compileThreeToTwo` is primitive recursive. -/
theorem primrec_compileThreeToTwo : Primrec compileThreeToTwo := by
  unfold compileThreeToTwo
  refine Primrec.list_append.comp (Primrec.const [TwoCounterInstr.inc .r1 1]) ?_
  refine Primrec.list_flatMap (Primrec.list_range.comp Primrec.list_length) ?_
  have hget : Primrec fun p : ThreeCounterProg × ℕ ↦ p.1[p.2]? :=
    Primrec.list_getElem?.comp Primrec.fst Primrec.snd
  have hopt := Primrec.option_casesOn hget (Primrec.const (padBlock2 []))
    (primrec_compileThreeInstr.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
  exact hopt.of_eq fun ⟨p, l⟩ ↦ by dsimp only; cases p[l]? <;> rfl

end Papers.arxiv_2108_00090

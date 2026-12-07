module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vrunda Dave, Taylor Dohmen, Shankara
   Narayana Krishna, Ashutosh Trivedi, "Regular Model Checking with Regular Relations",
   arXiv:1910.09072, https://arxiv.org/abs/1910.09072. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Computability.Halting
public import Mathlib.Computability.StateTransition

import Mathlib.Computability.Primrec.List
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

/-!
# Two-Counter and Three-Counter (Minsky) Machines

This module formalizes the two-counter machine model from Appendix B (`main.tex:1106-1149`),
generic `stepN` deterministic simulation (`det_sim_halts_iff`), and the Gödel-encoded compilation
`compile3to2` from three-counter machines (`ThreeCounterMachine`) to two-counter machines
(`TwoCounterMachine`) via `c₁ = 2^r₀ · 3^r₁ · 5^r₂` with scratch counter `c₂ = 0`.
`TM0ToCounterMachine.lean` completes the reduction from `Turing.TM0.Universal.M₀'` to establish
undecidability of `TwoCounterMachine.Halts`.

## Main definitions
- `Papers.arxiv_1910_09072.CounterId`: the two counters `c₁`, `c₂`.
- `Papers.arxiv_1910_09072.TwoCounterInstr`, `TwoCounterMachine`: Appendix B Minsky machine.
- `Papers.arxiv_1910_09072.TwoCounterMachine.step`, `TwoCounterMachine.Halts`.
- `Papers.arxiv_1910_09072.ThreeCounterMachine`, `compile3to2`: 3-counter to 2-counter compiler.

## Main results
- `Papers.arxiv_1910_09072.det_sim_halts_iff`: deterministic halting-simulation equivalence.
- `Papers.arxiv_1910_09072.compile3to2_stepN`: exact multi-step simulation of 3CM by 2CM.
-/

namespace Papers.arxiv_1910_09072

open StateTransition

public section

/-! ### Two-Counter (Minsky) Machine Definitions (`main.tex:1106-1149`) -/

/-- Identifier for the two counters `c₁` and `c₂` of a two-counter machine. -/
inductive CounterId : Type
  | c₁
  | c₂
  deriving DecidableEq, Repr

/-- Non-halting instructions of a two-counter machine (`main.tex:1114-1119`). -/
inductive TwoCounterInstr : Type
  | inc (c : CounterId) (next : ℕ)
  | dec (c : CounterId) (next : ℕ)
  | zeroTest (c : CounterId) (posNext zeroNext : ℕ)
  deriving DecidableEq, Repr

/-- A two-counter (Minsky) machine (`main.tex:1107-1124`). Instructions are indexed
`0, 1, ..., body.length - 1`, and `haltPC := body.length` is the distinguished terminal `HALT`
instruction `ℓ_halt`. The initial configuration is `(0, 0, 0)`. -/
@[ext]
structure TwoCounterMachine : Type where
  /-- List of non-halting instructions indexed `0, ..., body.length - 1`. -/
  body : List TwoCounterInstr
  deriving DecidableEq, Repr

/-- Index of the terminal `HALT` instruction `ℓ_halt`. -/
@[expose] def TwoCounterMachine.haltPC (M : TwoCounterMachine) : ℕ :=
  M.body.length

theorem TwoCounterMachine.haltPC_eq (M : TwoCounterMachine) : M.haltPC = M.body.length := rfl

/-- Single-step deterministic transition semantics of a two-counter machine on configurations
`(pc, c₁, c₂)`. Returns `none` at `HALT` (or on counter underflow / out-of-range PC). -/
@[expose] def TwoCounterMachine.step (M : TwoCounterMachine) :
    ℕ × ℕ × ℕ → Option (ℕ × ℕ × ℕ)
  | (pc, c, d) =>
      match M.body[pc]? with
      | none => none
      | some (.inc .c₁ k) => some (k, c + 1, d)
      | some (.inc .c₂ k) => some (k, c, d + 1)
      | some (.dec .c₁ k) => match c with | 0 => none | c' + 1 => some (k, c', d)
      | some (.dec .c₂ k) => match d with | 0 => none | d' + 1 => some (k, c, d')
      | some (.zeroTest .c₁ k m) => some (if c > 0 then k else m, c, d)
      | some (.zeroTest .c₂ k m) => some (if d > 0 then k else m, c, d)

theorem TwoCounterMachine.step_eq_match (M : TwoCounterMachine) (pc c d : ℕ) :
    M.step (pc, c, d) =
      match M.body[pc]? with
      | none => none
      | some (.inc .c₁ k) => some (k, c + 1, d)
      | some (.inc .c₂ k) => some (k, c, d + 1)
      | some (.dec .c₁ k) => match c with | 0 => none | c' + 1 => some (k, c', d)
      | some (.dec .c₂ k) => match d with | 0 => none | d' + 1 => some (k, c, d')
      | some (.zeroTest .c₁ k m) => some (if c > 0 then k else m, c, d)
      | some (.zeroTest .c₂ k m) => some (if d > 0 then k else m, c, d) := rfl

theorem TwoCounterMachine.step_at_haltPC (M : TwoCounterMachine) (c d : ℕ) :
    M.step (M.haltPC, c, d) = none := by
  simp [TwoCounterMachine.step, TwoCounterMachine.haltPC]

/-- Halting predicate for a two-counter machine (`main.tex:1146-1147`): its unique run from
`(0, 0, 0)` reaches the terminal instruction `ℓ_halt`. -/
@[expose] def TwoCounterMachine.Halts (M : TwoCounterMachine) : Prop :=
  ∃ c d : ℕ, StateTransition.Reaches M.step (0, 0, 0) (M.haltPC, c, d)

/-- Equivalence `CounterId ≃ Bool` for `Primcodable`. -/
@[expose] def counterIdEquivBool : CounterId ≃ Bool where
  toFun | .c₁ => false | .c₂ => true
  invFun | false => .c₁ | true => .c₂
  left_inv c := by cases c <;> rfl
  right_inv b := by cases b <;> rfl

theorem counterIdEquivBool_c₁ : counterIdEquivBool .c₁ = false := rfl
theorem counterIdEquivBool_c₂ : counterIdEquivBool .c₂ = true := rfl

/-- Equivalence for `TwoCounterInstr` into standard `Primcodable` types. -/
@[expose] def twoCounterInstrEquiv :
    TwoCounterInstr ≃ (Bool × ℕ) ⊕ (Bool × ℕ) ⊕ (Bool × ℕ × ℕ) where
  toFun
    | .inc c k => Sum.inl (counterIdEquivBool c, k)
    | .dec c k => Sum.inr (Sum.inl (counterIdEquivBool c, k))
    | .zeroTest c k m => Sum.inr (Sum.inr (counterIdEquivBool c, k, m))
  invFun
    | Sum.inl (b, k) => .inc (counterIdEquivBool.symm b) k
    | Sum.inr (Sum.inl (b, k)) => .dec (counterIdEquivBool.symm b) k
    | Sum.inr (Sum.inr (b, k, m)) => .zeroTest (counterIdEquivBool.symm b) k m
  left_inv i := by cases i <;> simp
  right_inv x := by
    rcases x with ⟨b, k⟩ | (⟨b, k⟩ | ⟨b, k, m⟩) <;> simp

theorem twoCounterInstrEquiv_inc (c : CounterId) (k : ℕ) :
    twoCounterInstrEquiv (.inc c k) = Sum.inl (counterIdEquivBool c, k) := rfl

theorem twoCounterInstrEquiv_dec (c : CounterId) (k : ℕ) :
    twoCounterInstrEquiv (.dec c k) = Sum.inr (Sum.inl (counterIdEquivBool c, k)) := rfl

theorem twoCounterInstrEquiv_zeroTest (c : CounterId) (k m : ℕ) :
    twoCounterInstrEquiv (.zeroTest c k m) = Sum.inr (Sum.inr (counterIdEquivBool c, k, m)) := rfl

/-- Equivalence `TwoCounterMachine ≃ List TwoCounterInstr`. -/
@[expose] def twoCounterMachineEquiv : TwoCounterMachine ≃ List TwoCounterInstr where
  toFun M := M.body
  invFun l := ⟨l⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodableCounterId : Primcodable CounterId :=
  Primcodable.ofEquiv Bool counterIdEquivBool

instance instPrimcodableTwoCounterInstr : Primcodable TwoCounterInstr :=
  Primcodable.ofEquiv _ twoCounterInstrEquiv

instance instPrimcodableTwoCounterMachine : Primcodable TwoCounterMachine :=
  Primcodable.ofEquiv _ twoCounterMachineEquiv

/-! ### Generic `stepN` and Deterministic Simulation Infrastructure -/

/-- `n`-step partial iteration of a deterministic step function `f`. -/
@[expose] def stepN {α : Type*} (f : α → Option α) : ℕ → α → Option α
  | 0, x => some x
  | n + 1, x => (f x).bind (stepN f n)

theorem stepN_zero {α : Type*} (f : α → Option α) (x : α) :
    stepN f 0 x = some x := rfl

theorem stepN_succ {α : Type*} (f : α → Option α) (n : ℕ) (x : α) :
    stepN f (n + 1) x = (f x).bind (stepN f n) := rfl

theorem stepN_one {α : Type*} (f : α → Option α) (x : α) :
    stepN f 1 x = f x := by
  cases h : f x <;> simp [stepN, h]

theorem stepN_add {α : Type*} (f : α → Option α) (m n : ℕ) (x : α) :
    stepN f (m + n) x = (stepN f m x).bind (stepN f n) := by
  induction m generalizing x with
  | zero => simp [stepN]
  | succ m ih =>
    rw [Nat.succ_add, stepN_succ, stepN_succ]
    cases h : f x with
    | none => rfl
    | some y => exact ih y

theorem stepN_trans {α : Type*} {f : α → Option α} {m n : ℕ} {x y z : α}
    (h1 : stepN f m x = some y) (h2 : stepN f n y = some z) :
    stepN f (m + n) x = some z := by
  rw [stepN_add, h1]; exact h2

theorem reaches_iff_exists_stepN {α : Type*} (f : α → Option α) (a b : α) :
    StateTransition.Reaches f a b ↔ ∃ n, stepN f n a = some b := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | tail _ hstep ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, stepN_trans hn (by simpa [stepN_one] using hstep)⟩
  · rintro ⟨n, hn⟩
    induction n generalizing a with
    | zero =>
      simp only [stepN_zero, Option.some.injEq] at hn
      rw [hn]
      exact Relation.ReflTransGen.refl
    | succ n ih =>
      rw [stepN_succ] at hn
      cases hf : f a with
      | none => rw [hf] at hn; cases hn
      | some a' =>
        rw [hf] at hn
        exact Relation.ReflTransGen.head hf (ih a' hn)

/-- Deterministic halting-simulation equivalence between transition systems `f₁` and `f₂`. -/
theorem det_sim_halts_iff {α β : Type*} (f₁ : α → Option α) (f₂ : β → Option β)
    (enc : α → β) (isHalt : β → Prop)
    (hhalt_stuck : ∀ b, isHalt b → f₂ b = none)
    (hstep : ∀ a a', f₁ a = some a' → ∃ k > 0, stepN f₂ k (enc a) = some (enc a'))
    (hhalt : ∀ a, f₁ a = none → ∃ k b, stepN f₂ k (enc a) = some b ∧ isHalt b)
    (a₀ : α) :
    (StateTransition.eval f₁ a₀).Dom ↔ ∃ n b, stepN f₂ n (enc a₀) = some b ∧ isHalt b := by
  constructor
  · intro hdom
    obtain ⟨a_f, haf⟩ := Part.dom_iff_mem.mp hdom
    obtain ⟨hr, hnone⟩ := StateTransition.mem_eval.mp haf
    obtain ⟨m, hm⟩ := (reaches_iff_exists_stepN f₁ a₀ a_f).mp hr
    clear hdom haf hr
    induction m generalizing a₀ with
    | zero =>
      simp only [stepN_zero, Option.some.injEq] at hm
      subst hm
      exact hhalt a₀ hnone
    | succ m ih =>
      rw [stepN_succ] at hm
      cases hf : f₁ a₀ with
      | none => rw [hf] at hm; cases hm
      | some a' =>
        rw [hf] at hm
        obtain ⟨k, _, hk⟩ := hstep a₀ a' hf
        obtain ⟨n, b, hn, hb⟩ := ih a' hm
        exact ⟨k + n, b, stepN_trans hk hn, hb⟩
  · rintro ⟨n, b, hn, hb⟩
    induction n using Nat.strong_induction_on generalizing a₀ with
    | ind n ih =>
      cases hf : f₁ a₀ with
      | none =>
        exact Part.dom_iff_mem.mpr ⟨a₀, StateTransition.mem_eval.mpr ⟨.refl, hf⟩⟩
      | some a' =>
        obtain ⟨k, hkpos, hk⟩ := hstep a₀ a' hf
        have hle : k ≤ n := by
          by_contra hlt
          have hlt' : n < k := Nat.not_le.mp hlt
          have heq : k = n + ((k - n - 1) + 1) := by omega
          rw [heq, stepN_add, hn] at hk
          simp only [Option.bind_some, stepN_succ, hhalt_stuck b hb, Option.bind_none] at hk
          cases hk
        have heq : n = k + (n - k) := by omega
        rw [heq, stepN_add, hk] at hn
        have hdom' : (StateTransition.eval f₁ a').Dom := ih (n - k) (by omega) a' hn
        rwa [StateTransition.reaches_eval (Relation.ReflTransGen.single hf)]

/-- Indexing into a `List.flatMap` of fixed-length blocks. -/
theorem getElem?_flatMap_const_len {α β : Type*} (l : List α) (f : α → List β)
    (stride : ℕ) (hlen : ∀ a ∈ l, (f a).length = stride) (i off : ℕ)
    (hi : i < l.length) (hoff : off < stride) :
    (l.flatMap f)[i * stride + off]? = (f l[i])[off]? := by
  induction l generalizing i with
  | nil => simp at hi
  | cons hd tl ih =>
    simp only [List.flatMap_cons]
    have hhd : (f hd).length = stride := hlen hd (by simp)
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      rw [List.getElem?_append_left (by omega)]
    | succ i =>
      have hi' : i < tl.length := by simp at hi; omega
      have heq : (i + 1) * stride + off = (f hd).length + (i * stride + off) := by
        rw [hhd, Nat.succ_mul]; omega
      rw [heq, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
      exact ih (fun a ha => hlen a (by simp [ha])) i hi'

/-- Length of a `List.flatMap` of fixed-length blocks. -/
theorem length_flatMap_const_len {α β : Type*} (l : List α) (f : α → List β)
    (stride : ℕ) (hlen : ∀ a ∈ l, (f a).length = stride) :
    (l.flatMap f).length = l.length * stride := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      hlen hd (by simp), ih (fun a ha => hlen a (by simp [ha]))]
    rw [Nat.succ_mul]; omega

/-! ### Stage 2: Three-Counter Machines Compiled to Two-Counter Machines -/

/-- Counter identifier for a three-counter machine. -/
inductive Counter3 : Type
  | r₀
  | r₁
  | r₂
  deriving DecidableEq

/-- Non-halting instructions of a three-counter machine. -/
inductive ThreeCounterInstr : Type
  | inc (r : Counter3) (next : ℕ)
  | dec (r : Counter3) (next : ℕ)
  | zeroTest (r : Counter3) (posNext zeroNext : ℕ)

/-- A three-counter machine with implicit terminal `haltPC := body.length`. -/
structure ThreeCounterMachine : Type where
  /-- List of non-halting instructions indexed `0, ..., body.length - 1`. -/
  body : List ThreeCounterInstr

/-- Terminal `HALT` program counter of a three-counter machine. -/
@[expose] def ThreeCounterMachine.haltPC (M : ThreeCounterMachine) : ℕ :=
  M.body.length

theorem ThreeCounterMachine.haltPC_eq (M : ThreeCounterMachine) :
    M.haltPC = M.body.length := rfl

/-- Single-step deterministic transition semantics of a three-counter machine. -/
@[expose] def ThreeCounterMachine.step (M : ThreeCounterMachine) :
    ℕ × ℕ × ℕ × ℕ → Option (ℕ × ℕ × ℕ × ℕ)
  | (pc, r₀, r₁, r₂) =>
      match M.body[pc]? with
      | none => none
      | some (.inc .r₀ k) => some (k, r₀ + 1, r₁, r₂)
      | some (.inc .r₁ k) => some (k, r₀, r₁ + 1, r₂)
      | some (.inc .r₂ k) => some (k, r₀, r₁, r₂ + 1)
      | some (.dec .r₀ k) => match r₀ with | 0 => none | r' + 1 => some (k, r', r₁, r₂)
      | some (.dec .r₁ k) => match r₁ with | 0 => none | r' + 1 => some (k, r₀, r', r₂)
      | some (.dec .r₂ k) => match r₂ with | 0 => none | r' + 1 => some (k, r₀, r₁, r')
      | some (.zeroTest .r₀ k m) => some (if r₀ > 0 then k else m, r₀, r₁, r₂)
      | some (.zeroTest .r₁ k m) => some (if r₁ > 0 then k else m, r₀, r₁, r₂)
      | some (.zeroTest .r₂ k m) => some (if r₂ > 0 then k else m, r₀, r₁, r₂)

theorem ThreeCounterMachine.step_eq_match (M : ThreeCounterMachine) (pc r₀ r₁ r₂ : ℕ) :
    M.step (pc, r₀, r₁, r₂) =
      match M.body[pc]? with
      | none => none
      | some (.inc .r₀ k) => some (k, r₀ + 1, r₁, r₂)
      | some (.inc .r₁ k) => some (k, r₀, r₁ + 1, r₂)
      | some (.inc .r₂ k) => some (k, r₀, r₁, r₂ + 1)
      | some (.dec .r₀ k) => match r₀ with | 0 => none | r' + 1 => some (k, r', r₁, r₂)
      | some (.dec .r₁ k) => match r₁ with | 0 => none | r' + 1 => some (k, r₀, r', r₂)
      | some (.dec .r₂ k) => match r₂ with | 0 => none | r' + 1 => some (k, r₀, r₁, r')
      | some (.zeroTest .r₀ k m) => some (if r₀ > 0 then k else m, r₀, r₁, r₂)
      | some (.zeroTest .r₁ k m) => some (if r₁ > 0 then k else m, r₀, r₁, r₂)
      | some (.zeroTest .r₂ k m) => some (if r₂ > 0 then k else m, r₀, r₁, r₂) := rfl

private def prime3 : Counter3 → ℕ
  | .r₀ => 2
  | .r₁ => 3
  | .r₂ => 5

/-- Fixed block size in the 3-counter to 2-counter compilation. -/
@[expose] def stride32 : ℕ := 30

private def padTo30 (l : List TwoCounterInstr) : List TwoCounterInstr :=
  l ++ List.replicate (stride32 - l.length) (.inc .c₁ 0)

private def mulBlock32 (B p target : ℕ) : List TwoCounterInstr :=
  padTo30 ([.zeroTest .c₁ (B + 1) (B + p + 2), .dec .c₁ (B + 2)] ++
    ((List.range p).map fun j => .inc .c₂ (if j + 1 < p then B + 2 + j + 1 else B)) ++
    [.zeroTest .c₂ (B + p + 3) target, .dec .c₂ (B + p + 4), .inc .c₁ (B + p + 2)])

private def divExactBlock32 (B p target : ℕ) : List TwoCounterInstr :=
  padTo30 ([.zeroTest .c₁ (B + 1) (B + p + 2)] ++
    ((List.range p).map fun j => .dec .c₁ (B + 2 + j)) ++
    [.inc .c₂ B, .zeroTest .c₂ (B + p + 3) target, .dec .c₂ (B + p + 4), .inc .c₁ (B + p + 2)])

private def testDivBlock32 (B p posTarget zeroTarget : ℕ) : List TwoCounterInstr :=
  let rest0 := B + 2 * p + 1
  let chain := B + 3 * p + 3
  let restNZ := B + 4 * p + 2
  let divLoop : List TwoCounterInstr :=
    [.zeroTest .c₁ (B + 1) rest0] ++
    ((List.range p).flatMap fun j =>
      if j + 1 < p then
        [.dec .c₁ (B + 2 * j + 2), .zeroTest .c₁ (B + 2 * j + 3) (chain + (p - 2 - j))]
      else
        [.dec .c₁ (B + 2 * p), .inc .c₂ B])
  let restore0 : List TwoCounterInstr :=
    [.zeroTest .c₂ (rest0 + 1) posTarget, .dec .c₂ (rest0 + 2)] ++
    ((List.range p).map fun j => .inc .c₁ (if j + 1 < p then rest0 + 2 + j + 1 else rest0))
  let remChain : List TwoCounterInstr :=
    (List.range (p - 1)).map fun j => .inc .c₁ (chain + j + 1)
  let restoreNZ : List TwoCounterInstr :=
    [.zeroTest .c₂ (restNZ + 1) zeroTarget, .dec .c₂ (restNZ + 2)] ++
    ((List.range p).map fun j => .inc .c₁ (if j + 1 < p then restNZ + 2 + j + 1 else restNZ))
  padTo30 (divLoop ++ restore0 ++ remChain ++ restoreNZ)

private def compileInstr32 (B : ℕ) : ThreeCounterInstr → List TwoCounterInstr
  | .inc r k => mulBlock32 B (prime3 r) (k * stride32)
  | .dec r k => divExactBlock32 B (prime3 r) (k * stride32)
  | .zeroTest r k m => testDivBlock32 B (prime3 r) (k * stride32) (m * stride32)

/-- Compile a three-counter machine to a two-counter machine using `2^r₀ · 3^r₁ · 5^r₂`. -/
def compile3to2 (M3 : ThreeCounterMachine) : TwoCounterMachine :=
  ⟨(List.range M3.body.length).flatMap fun i =>
    compileInstr32 (i * stride32) (M3.body.getD i (.inc .r₀ 0))⟩

/-- Gödel configuration encoding from 3-counter to 2-counter machine states. -/
@[expose] def encCfg32 (cfg : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (cfg.1 * stride32, 2 ^ cfg.2.1 * 3 ^ cfg.2.2.1 * 5 ^ cfg.2.2.2, 0)

theorem encCfg32_mk (pc r₀ r₁ r₂ : ℕ) :
    encCfg32 (pc, r₀, r₁, r₂) = (pc * stride32, 2 ^ r₀ * 3 ^ r₁ * 5 ^ r₂, 0) := rfl

private theorem padTo30_length (l : List TwoCounterInstr) (h : l.length ≤ stride32) :
    (padTo30 l).length = stride32 := by
  simp [padTo30]; omega

private theorem compileInstr32_length (B : ℕ) (ins : ThreeCounterInstr) :
    (compileInstr32 B ins).length = stride32 := by
  cases ins with
  | inc r k =>
    apply padTo30_length
    cases r <;> simp [prime3, stride32]
  | dec r k =>
    apply padTo30_length
    cases r <;> simp [prime3, stride32]
  | zeroTest r k m =>
    apply padTo30_length
    have hflat : ∀ p, ((List.range p).flatMap fun j =>
        if j + 1 < p then
          [TwoCounterInstr.dec .c₁ (B + 2 * j + 2),
            .zeroTest .c₁ (B + 2 * j + 3) (B + 3 * p + 3 + (p - 2 - j))]
        else [.dec .c₁ (B + 2 * p), .inc .c₂ B]).length = 2 * p := by
      intro p
      have h2 := length_flatMap_const_len (List.range p) (fun j =>
        if j + 1 < p then
          [TwoCounterInstr.dec .c₁ (B + 2 * j + 2),
            .zeroTest .c₁ (B + 2 * j + 3) (B + 3 * p + 3 + (p - 2 - j))]
        else [.dec .c₁ (B + 2 * p), .inc .c₂ B]) 2 (fun j _ => by split_ifs <;> rfl)
      rw [h2, List.length_range]; omega
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
      List.length_range, hflat]
    cases r <;> simp [prime3, stride32]

/-- Halt PC of `compile3to2 M3`. -/
theorem compile3to2_haltPC (M3 : ThreeCounterMachine) :
    (compile3to2 M3).haltPC = M3.haltPC * stride32 := by
  simp only [TwoCounterMachine.haltPC, ThreeCounterMachine.haltPC, compile3to2]
  rw [length_flatMap_const_len _ _ stride32 (fun _ _ => compileInstr32_length _ _),
    List.length_range]

private theorem compile3to2_getElem? (M3 : ThreeCounterMachine) (i off : ℕ)
    (hi : i < M3.body.length) (hoff : off < stride32) :
    (compile3to2 M3).body[i * stride32 + off]? =
      (compileInstr32 (i * stride32) M3.body[i])[off]? := by
  unfold compile3to2
  have hget := getElem?_flatMap_const_len (List.range M3.body.length)
    (fun j => compileInstr32 (j * stride32) (M3.body.getD j (.inc .r₀ 0)))
    stride32 (fun _ _ => compileInstr32_length _ _) i off (by simpa using hi) hoff
  rw [hget]
  have hri : (List.range M3.body.length)[i]'(by simpa using hi) = i := List.getElem_range _
  rw [hri, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

private theorem incChain_c2 (M : TwoCounterMachine) (base back : ℕ) (p : ℕ) (hp : 0 < p)
    (hfetch : ∀ j < p,
      M.body[base + j]? = some (.inc .c₂ (if j + 1 < p then base + j + 1 else back)))
    (c d : ℕ) :
    stepN M.step p (base, c, d) = some (back, c, d + p) := by
  suffices h : ∀ k ≤ p, 0 < k →
      stepN M.step k (base + (p - k), c, d) = some (back, c, d + k) by
    simpa using h p le_rfl hp
  intro k
  induction k generalizing d with
  | zero => intro _ h0; omega
  | succ k ih =>
    intro hle _
    rw [stepN_succ]
    have hidx : p - (k + 1) < p := by omega
    have hstep : M.step (base + (p - (k + 1)), c, d) =
        some (if p - (k + 1) + 1 < p then base + (p - (k + 1)) + 1 else back, c, d + 1) := by
      simp [TwoCounterMachine.step, hfetch _ hidx]
    rw [hstep]
    cases k with
    | zero =>
      have hnot : ¬ (p - 1 + 1 < p) := by omega
      simp [hnot, stepN_zero]
    | succ k' =>
      have hlt : p - (k' + 2) + 1 < p := by omega
      have hadd : base + (p - (k' + 2)) + 1 = base + (p - (k' + 1)) := by omega
      simp only [Option.bind_some, hlt, ↓reduceIte, hadd]
      rw [ih (d + 1) (by omega) (by omega)]
      simp only [Option.some.injEq, Prod.mk.injEq, true_and]
      omega

private theorem incChain_c1 (M : TwoCounterMachine) (base back : ℕ) (p : ℕ) (hp : 0 < p)
    (hfetch : ∀ j < p,
      M.body[base + j]? = some (.inc .c₁ (if j + 1 < p then base + j + 1 else back)))
    (c d : ℕ) :
    stepN M.step p (base, c, d) = some (back, c + p, d) := by
  suffices h : ∀ k ≤ p, 0 < k →
      stepN M.step k (base + (p - k), c, d) = some (back, c + k, d) by
    simpa using h p le_rfl hp
  intro k
  induction k generalizing c with
  | zero => intro _ h0; omega
  | succ k ih =>
    intro hle _
    rw [stepN_succ]
    have hidx : p - (k + 1) < p := by omega
    have hstep : M.step (base + (p - (k + 1)), c, d) =
        some (if p - (k + 1) + 1 < p then base + (p - (k + 1)) + 1 else back, c + 1, d) := by
      simp [TwoCounterMachine.step, hfetch _ hidx]
    rw [hstep]
    cases k with
    | zero =>
      have hnot : ¬ (p - 1 + 1 < p) := by omega
      simp [hnot, stepN_zero]
    | succ k' =>
      have hlt : p - (k' + 2) + 1 < p := by omega
      have hadd : base + (p - (k' + 2)) + 1 = base + (p - (k' + 1)) := by omega
      simp only [Option.bind_some, hlt, ↓reduceIte, hadd]
      rw [ih (c + 1) (by omega) (by omega)]
      simp only [Option.some.injEq, Prod.mk.injEq, true_and, and_true]
      omega

/-- Copy loop transferring counter `c₂` into counter `c₁`. -/
theorem copyBack_c2_to_c1 (M : TwoCounterMachine) (L target : ℕ)
    (h0 : M.body[L]? = some (.zeroTest .c₂ (L + 1) target))
    (h1 : M.body[L + 1]? = some (.dec .c₂ (L + 2)))
    (h2 : M.body[L + 2]? = some (.inc .c₁ L))
    (c d : ℕ) :
    stepN M.step (3 * d + 1) (L, c, d) = some (target, c + d, 0) := by
  induction d generalizing c with
  | zero =>
    rw [Nat.mul_zero, Nat.zero_add, stepN_one]
    simp [TwoCounterMachine.step, h0]
  | succ d ih =>
    have h3 : stepN M.step 3 (L, c, d + 1) = some (L, c + 1, d) := by
      simp [stepN, TwoCounterMachine.step, h0, h1, h2]
    have hadd : 3 * (d + 1) + 1 = 3 + (3 * d + 1) := by omega
    rw [hadd, stepN_trans h3 (ih (c + 1))]
    simp only [Option.some.injEq, Prod.mk.injEq, true_and, and_true]
    omega

private theorem mulBack_c2_to_c1 (M : TwoCounterMachine) (L target p : ℕ) (hp : 0 < p)
    (h0 : M.body[L]? = some (.zeroTest .c₂ (L + 1) target))
    (h1 : M.body[L + 1]? = some (.dec .c₂ (L + 2)))
    (h2 : ∀ j < p,
      M.body[L + 2 + j]? = some (.inc .c₁ (if j + 1 < p then L + 2 + j + 1 else L)))
    (c d : ℕ) :
    stepN M.step ((p + 2) * d + 1) (L, c, d) = some (target, c + p * d, 0) := by
  induction d generalizing c with
  | zero =>
    simp [stepN_one, TwoCounterMachine.step, h0]
  | succ d ih =>
    have h2step : stepN M.step 2 (L, c, d + 1) = some (L + 2, c, d) := by
      simp [stepN, TwoCounterMachine.step, h0, h1]
    have hchain := incChain_c1 M (L + 2) L p hp h2 c d
    have hloop : stepN M.step (2 + p) (L, c, d + 1) = some (L, c + p, d) :=
      stepN_trans h2step hchain
    have hadd : (p + 2) * (d + 1) + 1 = (2 + p) + ((p + 2) * d + 1) := by ring
    rw [hadd, stepN_trans hloop (ih (c + p))]
    simp only [Option.some.injEq, Prod.mk.injEq, true_and, and_true]
    ring

private theorem decChain_c1 (M : TwoCounterMachine) (base : ℕ) (p : ℕ)
    (hfetch : ∀ j < p, M.body[base + j]? = some (.dec .c₁ (base + j + 1)))
    (c d : ℕ) :
    stepN M.step p (base, c + p, d) = some (base + p, c, d) := by
  suffices h : ∀ k ≤ p,
      stepN M.step k (base + (p - k), c + k, d) = some (base + p, c, d) by
    simpa using h p le_rfl
  intro k
  induction k with
  | zero => intro _; simp [stepN_zero]
  | succ k ih =>
    intro hle
    rw [stepN_succ]
    have hidx : p - (k + 1) < p := by omega
    have hstep : M.step (base + (p - (k + 1)), c + (k + 1), d) =
        some (base + (p - (k + 1)) + 1, c + k, d) := by
      have : c + (k + 1) = (c + k) + 1 := by omega
      rw [this]
      simp [TwoCounterMachine.step, hfetch _ hidx]
    rw [hstep, Option.bind_some]
    have hadd : base + (p - (k + 1)) + 1 = base + (p - k) := by omega
    rw [hadd]
    exact ih (by omega)

private theorem run_mulBlock32 (M : TwoCounterMachine) (B p target : ℕ) (hp : 0 < p) (hp5 : p ≤ 5)
    (hfetch : ∀ off < stride32, M.body[B + off]? = (mulBlock32 B p target)[off]?)
    (c : ℕ) :
    ∃ k > 0, stepN M.step k (B, c, 0) = some (target, p * c, 0) := by
  have h0 : M.body[B]? = some (.zeroTest .c₁ (B + 1) (B + p + 2)) := by
    have := hfetch 0 (by decide); simpa [mulBlock32, padTo30] using this
  have h1 : M.body[B + 1]? = some (.dec .c₁ (B + 2)) := by
    have := hfetch 1 (by decide); simpa [mulBlock32, padTo30] using this
  have hinc : ∀ j < p,
      M.body[B + 2 + j]? = some (.inc .c₂ (if j + 1 < p then B + 2 + j + 1 else B)) := by
    intro j hj
    have := hfetch (2 + j) (by simp [stride32]; omega)
    rw [show B + (2 + j) = B + 2 + j by omega] at this
    rw [this]
    unfold mulBlock32 padTo30
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
      List.getElem?_append_right (by simp)]
    simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel_left, List.getElem?_map,
      List.getElem?_range hj, Option.map_some]
  have hback0 : M.body[B + p + 2]? = some (.zeroTest .c₂ (B + p + 3) target) := by
    have := hfetch (p + 2) (by simp [stride32]; omega)
    rw [show B + (p + 2) = B + p + 2 by omega] at this
    rw [this]
    unfold mulBlock32 padTo30
    rw [List.getElem?_append_left (by simp), List.getElem?_append_right (by simp)]
    simp
  have hback1 : M.body[B + p + 3]? = some (.dec .c₂ (B + p + 4)) := by
    have := hfetch (p + 3) (by simp [stride32]; omega)
    rw [show B + (p + 3) = B + p + 3 by omega] at this
    rw [this]
    unfold mulBlock32 padTo30
    rw [List.getElem?_append_left (by simp), List.getElem?_append_right (by simp)]
    simp
  have hback2 : M.body[B + p + 4]? = some (.inc .c₁ (B + p + 2)) := by
    have := hfetch (p + 4) (by simp [stride32]; omega)
    rw [show B + (p + 4) = B + p + 4 by omega] at this
    rw [this]
    unfold mulBlock32 padTo30
    rw [List.getElem?_append_left (by simp), List.getElem?_append_right (by simp)]
    simp
  have hloop : ∀ c d, stepN M.step ((p + 2) * c + 1) (B, c, d) =
      some (B + p + 2, 0, d + p * c) := by
    intro c
    induction c with
    | zero => intro d; simp [stepN_one, TwoCounterMachine.step, h0]
    | succ c ih =>
      intro d
      have h2 : stepN M.step 2 (B, c + 1, d) = some (B + 2, c, d) := by
        simp [stepN, TwoCounterMachine.step, h0, h1]
      have hstep := stepN_trans h2 (incChain_c2 M (B + 2) B p hp hinc c d)
      have hadd : (p + 2) * (c + 1) + 1 = (2 + p) + ((p + 2) * c + 1) := by ring
      rw [hadd, stepN_trans hstep (ih (d + p))]
      simp only [Option.some.injEq, Prod.mk.injEq, true_and]
      ring
  have h1' := hloop c 0
  simp only [Nat.zero_add] at h1'
  have h2' := copyBack_c2_to_c1 M (B + p + 2) target hback0 hback1 hback2 0 (p * c)
  simp only [Nat.zero_add] at h2'
  exact ⟨((p + 2) * c + 1) + (3 * (p * c) + 1), by omega, stepN_trans h1' h2'⟩

private theorem run_divExactBlock32 (M : TwoCounterMachine) (B p target : ℕ)
    (hp : 0 < p) (hp5 : p ≤ 5)
    (hfetch : ∀ off < stride32, M.body[B + off]? = (divExactBlock32 B p target)[off]?)
    (q : ℕ) :
    ∃ k > 0, stepN M.step k (B, p * q, 0) = some (target, q, 0) := by
  have h0 : M.body[B]? = some (.zeroTest .c₁ (B + 1) (B + p + 2)) := by
    have := hfetch 0 (by decide); simpa [divExactBlock32, padTo30] using this
  have hdec : ∀ j < p, M.body[B + 1 + j]? = some (.dec .c₁ (B + 1 + j + 1)) := by
    intro j hj
    have := hfetch (1 + j) (by simp [stride32]; omega)
    rw [show B + (1 + j) = B + 1 + j by omega] at this
    rw [this]
    unfold divExactBlock32 padTo30
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
      List.getElem?_append_right (by simp)]
    simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel_left, List.getElem?_map,
      List.getElem?_range hj, Option.map_some, show B + 2 + j = B + 1 + j + 1 by omega]
  have hinc2 : M.body[B + p + 1]? = some (.inc .c₂ B) := by
    have := hfetch (p + 1) (by simp [stride32]; omega)
    rw [show B + (p + 1) = B + p + 1 by omega] at this
    rw [this]
    unfold divExactBlock32 padTo30
    rw [List.getElem?_append_left (by simp), List.getElem?_append_right (by simp)]
    simp
  have hback0 : M.body[B + p + 2]? = some (.zeroTest .c₂ (B + p + 3) target) := by
    have := hfetch (p + 2) (by simp [stride32]; omega)
    rw [show B + (p + 2) = B + p + 2 by omega] at this
    rw [this]
    unfold divExactBlock32 padTo30
    rw [List.getElem?_append_left (by simp), List.getElem?_append_right (by simp)]
    simp
  have hback1 : M.body[B + p + 3]? = some (.dec .c₂ (B + p + 4)) := by
    have := hfetch (p + 3) (by simp [stride32]; omega)
    rw [show B + (p + 3) = B + p + 3 by omega] at this
    rw [this]
    unfold divExactBlock32 padTo30
    rw [List.getElem?_append_left (by simp), List.getElem?_append_right (by simp)]
    simp
  have hback2 : M.body[B + p + 4]? = some (.inc .c₁ (B + p + 2)) := by
    have := hfetch (p + 4) (by simp [stride32]; omega)
    rw [show B + (p + 4) = B + p + 4 by omega] at this
    rw [this]
    unfold divExactBlock32 padTo30
    rw [List.getElem?_append_left (by simp), List.getElem?_append_right (by simp)]
    simp
  have hloop : ∀ q d, stepN M.step ((p + 2) * q + 1) (B, p * q, d) =
      some (B + p + 2, 0, d + q) := by
    intro q
    induction q with
    | zero => intro d; simp [stepN_one, TwoCounterMachine.step, h0]
    | succ q ih =>
      intro d
      have hpos : p * q + p > 0 := by omega
      have hs0 : stepN M.step 1 (B, p * (q + 1), d) = some (B + 1, p * q + p, d) := by
        rw [stepN_one, Nat.mul_succ]
        simp only [TwoCounterMachine.step, h0, hpos, ↓reduceIte]
      have hchain := decChain_c1 M (B + 1) p hdec (p * q) d
      rw [show B + 1 + p = B + p + 1 by omega] at hchain
      have hsinc : stepN M.step 1 (B + p + 1, p * q, d) = some (B, p * q, d + 1) := by
        rw [stepN_one]; simp [TwoCounterMachine.step, hinc2]
      have hstep := stepN_trans (stepN_trans hs0 hchain) hsinc
      have hadd : (p + 2) * (q + 1) + 1 = (1 + p + 1) + ((p + 2) * q + 1) := by ring
      rw [hadd, stepN_trans hstep (ih (d + 1))]
      simp only [Option.some.injEq, Prod.mk.injEq, true_and]
      omega
  have h1' := hloop q 0
  simp only [Nat.zero_add] at h1'
  have h2' := copyBack_c2_to_c1 M (B + p + 2) target hback0 hback1 hback2 0 q
  simp only [Nat.zero_add] at h2'
  exact ⟨((p + 2) * q + 1) + (3 * q + 1), by omega, stepN_trans h1' h2'⟩

private theorem run_testDivBlock32 (M : TwoCounterMachine) (B p posTarget zeroTarget : ℕ)
    (hp2 : 2 ≤ p) (hp5 : p ≤ 5)
    (hfetch : ∀ off < stride32,
      M.body[B + off]? = (testDivBlock32 B p posTarget zeroTarget)[off]?)
    (c : ℕ) :
    ∃ k > 0, stepN M.step k (B, c, 0) =
      some (if p ∣ c then posTarget else zeroTarget, c, 0) := by
  let rest0 := B + 2 * p + 1
  let chain := B + 3 * p + 3
  let restNZ := B + 4 * p + 2
  let divBody : ℕ → List TwoCounterInstr := fun j =>
    if j + 1 < p then
      [.dec .c₁ (B + 2 * j + 2), .zeroTest .c₁ (B + 2 * j + 3) (chain + (p - 2 - j))]
    else [.dec .c₁ (B + 2 * p), .inc .c₂ B]
  let divLoop : List TwoCounterInstr :=
    [.zeroTest .c₁ (B + 1) rest0] ++ (List.range p).flatMap divBody
  let restore0 : List TwoCounterInstr :=
    [.zeroTest .c₂ (rest0 + 1) posTarget, .dec .c₂ (rest0 + 2)] ++
    ((List.range p).map fun j => .inc .c₁ (if j + 1 < p then rest0 + 2 + j + 1 else rest0))
  let remChain : List TwoCounterInstr :=
    (List.range (p - 1)).map fun j => .inc .c₁ (chain + j + 1)
  let restoreNZ : List TwoCounterInstr :=
    [.zeroTest .c₂ (restNZ + 1) zeroTarget, .dec .c₂ (restNZ + 2)] ++
    ((List.range p).map fun j => .inc .c₁ (if j + 1 < p then restNZ + 2 + j + 1 else restNZ))
  have hdivLen : ((List.range p).flatMap divBody).length = 2 * p := by
    rw [length_flatMap_const_len _ _ 2 (fun _ _ => by simp only [divBody]; split_ifs <;> rfl),
      List.length_range]; omega
  have hdl : divLoop.length = 2 * p + 1 := by simp only [divLoop, List.length_append,
    List.length_cons, List.length_nil, hdivLen]; omega
  have hr0l : restore0.length = p + 2 := by simp only [restore0, List.length_append,
    List.length_cons, List.length_nil, List.length_map, List.length_range]; omega
  have hcl : remChain.length = p - 1 := by simp only [remChain, List.length_map, List.length_range]
  have hrnzl : restoreNZ.length = p + 2 := by simp only [restoreNZ, List.length_append,
    List.length_cons, List.length_nil, List.length_map, List.length_range]; omega
  have hblk_eq : testDivBlock32 B p posTarget zeroTarget =
      padTo30 (divLoop ++ restore0 ++ remChain ++ restoreNZ) := rfl
  have hget_blk : ∀ off < 5 * p + 4,
      M.body[B + off]? = (divLoop ++ restore0 ++ remChain ++ restoreNZ)[off]? := by
    intro off hoff
    rw [hfetch off (by simp [stride32]; omega), hblk_eq, padTo30,
      List.getElem?_append_left (by simp only [List.length_append, hdl, hr0l, hcl, hrnzl]; omega)]
  have h0 : M.body[B]? = some (.zeroTest .c₁ (B + 1) rest0) := by
    have := hget_blk 0 (by omega)
    rw [Nat.add_zero] at this; rw [this]
    rw [List.getElem?_append_left (by simp only [List.length_append, hdl, hr0l, hcl]; omega),
      List.getElem?_append_left (by simp only [List.length_append, hdl, hr0l]; omega),
      List.getElem?_append_left (by omega)]
    rfl
  have hdiv_even : ∀ j < p,
      M.body[B + 2 * j + 1]? =
        some (.dec .c₁ (if j + 1 < p then B + 2 * j + 2 else B + 2 * p)) := by
    intro j hj
    have := hget_blk (2 * j + 1) (by omega)
    rw [show B + (2 * j + 1) = B + 2 * j + 1 by omega] at this
    rw [this,
      List.getElem?_append_left (by simp only [List.length_append, hdl, hr0l, hcl]; omega),
      List.getElem?_append_left (by simp only [List.length_append, hdl, hr0l]; omega),
      List.getElem?_append_left (by omega)]
    simp only [divLoop]
    rw [List.getElem?_append_right (by simp)]
    simp only [List.length_cons, List.length_nil]
    have hsub : 2 * j + 1 - (0 + 1) = j * 2 + 0 := by omega
    rw [hsub, getElem?_flatMap_const_len (List.range p) divBody 2
      (fun _ _ => by simp only [divBody]; split_ifs <;> rfl) j 0 (by simpa using hj) (by omega),
      List.getElem_range]
    simp only [divBody]; split_ifs <;> rfl
  have hdiv_odd : ∀ j < p,
      M.body[B + 2 * j + 2]? =
        some (if j + 1 < p then .zeroTest .c₁ (B + 2 * j + 3) (chain + (p - 2 - j))
              else .inc .c₂ B) := by
    intro j hj
    have := hget_blk (2 * j + 2) (by omega)
    rw [show B + (2 * j + 2) = B + 2 * j + 2 by omega] at this
    rw [this,
      List.getElem?_append_left (by simp only [List.length_append, hdl, hr0l, hcl]; omega),
      List.getElem?_append_left (by simp only [List.length_append, hdl, hr0l]; omega),
      List.getElem?_append_left (by omega)]
    simp only [divLoop]
    rw [List.getElem?_append_right (by simp)]
    simp only [List.length_cons, List.length_nil]
    have hsub : 2 * j + 2 - (0 + 1) = j * 2 + 1 := by omega
    rw [hsub, getElem?_flatMap_const_len (List.range p) divBody 2
      (fun _ _ => by simp only [divBody]; split_ifs <;> rfl) j 1 (by simpa using hj) (by omega),
      List.getElem_range]
    simp only [divBody]; split_ifs <;> rfl
  have hr0_get : ∀ off < p + 2, M.body[rest0 + off]? = restore0[off]? := by
    intro off hoff
    have := hget_blk (2 * p + 1 + off) (by omega)
    rw [show B + (2 * p + 1 + off) = rest0 + off by omega] at this
    rw [this,
      List.getElem?_append_left (by simp only [List.length_append, hdl, hr0l, hcl]; omega),
      List.getElem?_append_left (by simp only [List.length_append, hdl, hr0l]; omega),
      List.getElem?_append_right (by omega), hdl, Nat.add_sub_cancel_left]
  have hr0_0 : M.body[rest0]? = some (.zeroTest .c₂ (rest0 + 1) posTarget) := by
    simpa [restore0] using hr0_get 0 (by omega)
  have hr0_1 : M.body[rest0 + 1]? = some (.dec .c₂ (rest0 + 2)) := by
    simpa [restore0] using hr0_get 1 (by omega)
  have hr0_inc : ∀ j < p,
      M.body[rest0 + 2 + j]? =
        some (.inc .c₁ (if j + 1 < p then rest0 + 2 + j + 1 else rest0)) := by
    intro j hj
    have := hr0_get (2 + j) (by omega)
    rw [show rest0 + (2 + j) = rest0 + 2 + j by omega] at this
    rw [this]; simp only [restore0]
    rw [List.getElem?_append_right (by simp)]
    simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel_left, List.getElem?_map,
      List.getElem?_range hj, Option.map_some]
  have hchain_fetch : ∀ j < p - 1, M.body[chain + j]? = some (.inc .c₁ (chain + j + 1)) := by
    intro j hj
    have := hget_blk (3 * p + 3 + j) (by omega)
    rw [show B + (3 * p + 3 + j) = chain + j by omega] at this
    rw [this,
      List.getElem?_append_left (by simp only [List.length_append, hdl, hr0l, hcl]; omega),
      List.getElem?_append_right (by simp only [List.length_append, hdl, hr0l]; omega)]
    simp only [List.length_append, hdl, hr0l,
      show 3 * p + 3 + j - (2 * p + 1 + (p + 2)) = j by omega,
      remChain, List.getElem?_map, List.getElem?_range hj, Option.map_some]
  have hrnz_get : ∀ off < p + 2, M.body[restNZ + off]? = restoreNZ[off]? := by
    intro off hoff
    have := hget_blk (4 * p + 2 + off) (by omega)
    rw [show B + (4 * p + 2 + off) = restNZ + off by omega] at this
    rw [this,
      List.getElem?_append_right (by simp only [List.length_append, hdl, hr0l, hcl]; omega)]
    simp only [List.length_append, hdl, hr0l, hcl,
      show 4 * p + 2 + off - (2 * p + 1 + (p + 2) + (p - 1)) = off by omega]
  have hrnz_0 : M.body[restNZ]? = some (.zeroTest .c₂ (restNZ + 1) zeroTarget) := by
    simpa [restoreNZ] using hrnz_get 0 (by omega)
  have hrnz_1 : M.body[restNZ + 1]? = some (.dec .c₂ (restNZ + 2)) := by
    simpa [restoreNZ] using hrnz_get 1 (by omega)
  have hrnz_inc : ∀ j < p,
      M.body[restNZ + 2 + j]? =
        some (.inc .c₁ (if j + 1 < p then restNZ + 2 + j + 1 else restNZ)) := by
    intro j hj
    have := hrnz_get (2 + j) (by omega)
    rw [show restNZ + (2 + j) = restNZ + 2 + j by omega] at this
    rw [this]; simp only [restoreNZ]
    rw [List.getElem?_append_right (by simp)]
    simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel_left, List.getElem?_map,
      List.getElem?_range hj, Option.map_some]
  have hfull_round : ∀ c' d, stepN M.step (2 * p + 1) (B, c' + p, d) = some (B, c', d + 1) := by
    intro c' d
    have hstep_pass : ∀ k ≤ p - 1,
        stepN M.step (2 * k) (B + 1, c' + p, d) = some (B + 2 * k + 1, c' + p - k, d) := by
      intro k
      induction k with
      | zero => intro _; simp [stepN_zero]
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have hlt : k + 1 < p := by omega
        have h2 : stepN M.step 2 (B + 2 * k + 1, c' + p - k, d) =
            some (B + 2 * (k + 1) + 1, c' + p - (k + 1), d) := by
          have heq : c' + p - k = (c' + p - (k + 1)) + 1 := by omega
          have hpos2 : c' + p - (k + 1) > 0 := by omega
          rw [heq]
          simp [stepN, TwoCounterMachine.step, hdiv_even k (by omega), hdiv_odd k (by omega),
            hlt, hpos2]
          omega
        rw [show 2 * (k + 1) = 2 * k + 2 by omega]
        exact stepN_trans h1 h2
    have hs0 : stepN M.step 1 (B, c' + p, d) = some (B + 1, c' + p, d) := by
      rw [stepN_one]; simp [TwoCounterMachine.step, h0, show c' + p > 0 by omega]
    have hmid := hstep_pass (p - 1) le_rfl
    have hlast : stepN M.step 2 (B + 2 * (p - 1) + 1, c' + p - (p - 1), d) =
        some (B, c', d + 1) := by
      have heq : c' + p - (p - 1) = c' + 1 := by omega
      have hnot : ¬ ((p - 1) + 1 < p) := by omega
      have hodd := hdiv_odd (p - 1) (by omega)
      rw [show B + 2 * (p - 1) + 2 = B + 2 * p by omega] at hodd
      rw [heq]
      simp [stepN, TwoCounterMachine.step, hdiv_even (p - 1) (by omega), hodd, hnot]
    have htot := stepN_trans (stepN_trans hs0 hmid) hlast
    rw [show 1 + 2 * (p - 1) + 2 = 2 * p + 1 by omega] at htot
    exact htot
  have hdiv_all : ∀ q r d, r < p →
      stepN M.step ((2 * p + 1) * q) (B, p * q + r, d) = some (B, r, d + q) := by
    intro q
    induction q with
    | zero => intro r d _; simp [stepN_zero]
    | succ q ih =>
      intro r d hr
      have h1 : stepN M.step (2 * p + 1) (B, p * (q + 1) + r, d) = some (B, p * q + r, d + 1) := by
        rw [show p * (q + 1) + r = (p * q + r) + p by ring]
        exact hfull_round (p * q + r) d
      rw [show (2 * p + 1) * (q + 1) = (2 * p + 1) + (2 * p + 1) * q by ring]
      rw [stepN_trans h1 (ih r (d + 1) hr)]
      simp only [Option.some.injEq, Prod.mk.injEq, true_and]
      omega
  have hrem_chain : ∀ r (hr1 : 1 ≤ r) (hrp : r < p) (d : ℕ),
      stepN M.step r (chain + (p - 1 - r), 0, d) = some (restNZ, r, d) := by
    suffices h : ∀ k ≤ p - 1, ∀ (a d : ℕ),
        stepN M.step k (chain + (p - 1 - k), a, d) = some (restNZ, a + k, d) by
      intro r _ hrp d
      simpa using h r (by omega) 0 d
    intro k
    induction k with
    | zero =>
      intro _ a d
      have : chain + (p - 1) = restNZ := by omega
      simp [stepN_zero, this]
    | succ k ih =>
      intro hk a d
      rw [stepN_succ]
      have hstep : M.step (chain + (p - 1 - (k + 1)), a, d) =
          some (chain + (p - 1 - (k + 1)) + 1, a + 1, d) := by
        simp [TwoCounterMachine.step, hchain_fetch (p - 1 - (k + 1)) (by omega)]
      rw [hstep, Option.bind_some,
        show chain + (p - 1 - (k + 1)) + 1 = chain + (p - 1 - k) by omega]
      rw [ih (by omega) (a + 1) d]
      simp only [Option.some.injEq, Prod.mk.injEq, true_and, and_true]
      omega
  let q := c / p
  let r := c % p
  have hc_eq : c = p * q + r := (Nat.div_add_mod c p).symm
  have hr_lt : r < p := Nat.mod_lt c (by omega)
  have hloop := hdiv_all q r 0 hr_lt
  rw [← hc_eq, Nat.zero_add] at hloop
  by_cases hdvd : p ∣ c
  · have hr0 : r = 0 := Nat.mod_eq_zero_of_dvd hdvd
    rw [hr0] at hloop
    have hgo : stepN M.step 1 (B, 0, q) = some (rest0, 0, q) := by
      rw [stepN_one]; simp [TwoCounterMachine.step, h0]
    have hrest := mulBack_c2_to_c1 M rest0 posTarget p (by omega) hr0_0 hr0_1 hr0_inc 0 q
    rw [Nat.zero_add, show p * q = c by omega] at hrest
    refine ⟨(2 * p + 1) * q + 1 + ((p + 2) * q + 1), by omega, ?_⟩
    simp only [hdvd, ↓reduceIte]
    exact stepN_trans (stepN_trans hloop hgo) hrest
  · have hr_pos : 1 ≤ r := by
      have : r ≠ 0 := fun h0' => hdvd (Nat.dvd_of_mod_eq_zero h0')
      omega
    have hrem_pass : ∀ k < r,
        stepN M.step (2 * k) (B + 1, r, q) = some (B + 2 * k + 1, r - k, q) := by
      intro k
      induction k with
      | zero => intro _; simp [stepN_zero]
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have hlt : k + 1 < p := by omega
        have h2 : stepN M.step 2 (B + 2 * k + 1, r - k, q) =
            some (B + 2 * (k + 1) + 1, r - (k + 1), q) := by
          have heq : r - k = (r - (k + 1)) + 1 := by omega
          have hpos2 : r - (k + 1) > 0 := by omega
          rw [heq]
          simp [stepN, TwoCounterMachine.step, hdiv_even k (by omega), hdiv_odd k (by omega),
            hlt, hpos2]
          omega
        rw [show 2 * (k + 1) = 2 * k + 2 by omega]
        exact stepN_trans h1 h2
    have hs0 : stepN M.step 1 (B, r, q) = some (B + 1, r, q) := by
      rw [stepN_one]; simp [TwoCounterMachine.step, h0, show r > 0 by omega]
    have hmid := hrem_pass (r - 1) (by omega)
    have hhit : stepN M.step 2 (B + 2 * (r - 1) + 1, r - (r - 1), q) =
        some (chain + (p - 1 - r), 0, q) := by
      have heq : r - (r - 1) = 1 := by omega
      have hlt : (r - 1) + 1 < p := by omega
      rw [heq]
      simp [stepN, TwoCounterMachine.step, hdiv_even (r - 1) (by omega),
        hdiv_odd (r - 1) (by omega), hlt, show p - 2 - (r - 1) = p - 1 - r by omega]
    have hch := hrem_chain r hr_pos hr_lt q
    have hrest := mulBack_c2_to_c1 M restNZ zeroTarget p (by omega) hrnz_0 hrnz_1 hrnz_inc r q
    rw [show r + p * q = c by omega] at hrest
    refine ⟨((((2 * p + 1) * q + 1) + 2 * (r - 1)) + 2 + r) + ((p + 2) * q + 1), by omega, ?_⟩
    simp only [hdvd, ↓reduceIte]
    exact stepN_trans
      (stepN_trans (stepN_trans (stepN_trans (stepN_trans hloop hs0) hmid) hhit) hch) hrest

private theorem prime_dvd_pow_prod {r₀ r₁ r₂ : ℕ} :
    (2 ∣ 2 ^ r₀ * 3 ^ r₁ * 5 ^ r₂ ↔ 0 < r₀) ∧
    (3 ∣ 2 ^ r₀ * 3 ^ r₁ * 5 ^ r₂ ↔ 0 < r₁) ∧
    (5 ∣ 2 ^ r₀ * 3 ^ r₁ * 5 ^ r₂ ↔ 0 < r₂) := by
  have hp2 : Nat.Prime 2 := by decide
  have hp3 : Nat.Prime 3 := by decide
  have hp5 : Nat.Prime 5 := by decide
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h
      rcases hp2.dvd_mul.mp h with h1 | h5
      · rcases hp2.dvd_mul.mp h1 with h2 | h3
        · by_contra h0; simp only [Nat.not_lt, Nat.le_zero] at h0; rw [h0] at h2; omega
        · have := hp2.dvd_of_dvd_pow h3; omega
      · have := hp2.dvd_of_dvd_pow h5; omega
    · intro h; obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp h)
      exact ⟨2 ^ k * 3 ^ r₁ * 5 ^ r₂, by rw [Nat.pow_succ]; ring⟩
  · constructor
    · intro h
      rcases hp3.dvd_mul.mp h with h1 | h5
      · rcases hp3.dvd_mul.mp h1 with h2 | h3
        · have := hp3.dvd_of_dvd_pow h2; omega
        · by_contra h0; simp only [Nat.not_lt, Nat.le_zero] at h0; rw [h0] at h3; omega
      · have := hp3.dvd_of_dvd_pow h5; omega
    · intro h; obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp h)
      exact ⟨2 ^ r₀ * 3 ^ k * 5 ^ r₂, by rw [Nat.pow_succ]; ring⟩
  · constructor
    · intro h
      rcases hp5.dvd_mul.mp h with h1 | h5
      · rcases hp5.dvd_mul.mp h1 with h2 | h3
        · have := hp5.dvd_of_dvd_pow h2; omega
        · have := hp5.dvd_of_dvd_pow h3; omega
      · by_contra h0; simp only [Nat.not_lt, Nat.le_zero] at h0; rw [h0] at h5; omega
    · intro h; obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp h)
      exact ⟨2 ^ r₀ * 3 ^ r₁ * 5 ^ k, by rw [Nat.pow_succ]; ring⟩

private theorem compile3to2_step (M3 : ThreeCounterMachine)
    {cfg cfg' : ℕ × ℕ × ℕ × ℕ} (h : M3.step cfg = some cfg') :
    ∃ k > 0, stepN (compile3to2 M3).step k (encCfg32 cfg) = some (encCfg32 cfg') := by
  rcases cfg with ⟨pc, r₀, r₁, r₂⟩
  simp only [ThreeCounterMachine.step] at h
  cases hget : M3.body[pc]? with
  | none => rw [hget] at h; cases h
  | some ins =>
    rw [hget] at h
    have hpc : pc < M3.body.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.not_lt.mp hge)] at hget; cases hget
    have hins : M3.body[pc] = ins := by
      rw [List.getElem?_eq_getElem hpc] at hget; exact Option.some.inj hget
    have hfetch : ∀ off < stride32,
        (compile3to2 M3).body[pc * stride32 + off]? =
          (compileInstr32 (pc * stride32) ins)[off]? := fun off hoff => by
      rw [compile3to2_getElem? M3 pc off hpc hoff, hins]
    cases ins with
    | inc r k =>
      cases r
      · simp only [Option.some.injEq] at h; subst h
        obtain ⟨m, hm, hstep⟩ := run_mulBlock32 (compile3to2 M3) (pc * stride32) 2 (k * stride32)
          (by omega) (by omega) hfetch (2 ^ r₀ * 3 ^ r₁ * 5 ^ r₂)
        refine ⟨m, hm, ?_⟩
        simpa [encCfg32, Nat.pow_succ, mul_comm, mul_left_comm, mul_assoc] using hstep
      · simp only [Option.some.injEq] at h; subst h
        obtain ⟨m, hm, hstep⟩ := run_mulBlock32 (compile3to2 M3) (pc * stride32) 3 (k * stride32)
          (by omega) (by omega) hfetch (2 ^ r₀ * 3 ^ r₁ * 5 ^ r₂)
        refine ⟨m, hm, ?_⟩
        simpa [encCfg32, Nat.pow_succ, mul_comm, mul_left_comm, mul_assoc] using hstep
      · simp only [Option.some.injEq] at h; subst h
        obtain ⟨m, hm, hstep⟩ := run_mulBlock32 (compile3to2 M3) (pc * stride32) 5 (k * stride32)
          (by omega) (by omega) hfetch (2 ^ r₀ * 3 ^ r₁ * 5 ^ r₂)
        refine ⟨m, hm, ?_⟩
        simpa [encCfg32, Nat.pow_succ, mul_comm, mul_left_comm, mul_assoc] using hstep
    | dec r k =>
      cases r
      · cases r₀ with
        | zero => simp at h
        | succ r₀' =>
          simp only [Option.some.injEq] at h; subst h
          obtain ⟨m, hm, hstep⟩ := run_divExactBlock32 (compile3to2 M3) (pc * stride32) 2
            (k * stride32) (by omega) (by omega) hfetch (2 ^ r₀' * 3 ^ r₁ * 5 ^ r₂)
          refine ⟨m, hm, ?_⟩
          simpa [encCfg32, Nat.pow_succ, mul_comm, mul_left_comm, mul_assoc] using hstep
      · cases r₁ with
        | zero => simp at h
        | succ r₁' =>
          simp only [Option.some.injEq] at h; subst h
          obtain ⟨m, hm, hstep⟩ := run_divExactBlock32 (compile3to2 M3) (pc * stride32) 3
            (k * stride32) (by omega) (by omega) hfetch (2 ^ r₀ * 3 ^ r₁' * 5 ^ r₂)
          refine ⟨m, hm, ?_⟩
          simpa [encCfg32, Nat.pow_succ, mul_comm, mul_left_comm, mul_assoc] using hstep
      · cases r₂ with
        | zero => simp at h
        | succ r₂' =>
          simp only [Option.some.injEq] at h; subst h
          obtain ⟨m, hm, hstep⟩ := run_divExactBlock32 (compile3to2 M3) (pc * stride32) 5
            (k * stride32) (by omega) (by omega) hfetch (2 ^ r₀ * 3 ^ r₁ * 5 ^ r₂')
          refine ⟨m, hm, ?_⟩
          simpa [encCfg32, Nat.pow_succ, mul_comm, mul_left_comm, mul_assoc] using hstep
    | zeroTest r k m =>
      cases r
      · simp only [Option.some.injEq] at h; subst h
        obtain ⟨n, hn, hstep⟩ := run_testDivBlock32 (compile3to2 M3) (pc * stride32) 2
          (k * stride32) (m * stride32) (by omega) (by omega) hfetch (2 ^ r₀ * 3 ^ r₁ * 5 ^ r₂)
        refine ⟨n, hn, ?_⟩
        simp only [prime_dvd_pow_prod.1] at hstep
        by_cases hr : r₀ > 0 <;> simpa [encCfg32, hr] using hstep
      · simp only [Option.some.injEq] at h; subst h
        obtain ⟨n, hn, hstep⟩ := run_testDivBlock32 (compile3to2 M3) (pc * stride32) 3
          (k * stride32) (m * stride32) (by omega) (by omega) hfetch (2 ^ r₀ * 3 ^ r₁ * 5 ^ r₂)
        refine ⟨n, hn, ?_⟩
        simp only [prime_dvd_pow_prod.2.1] at hstep
        by_cases hr : r₁ > 0 <;> simpa [encCfg32, hr] using hstep
      · simp only [Option.some.injEq] at h; subst h
        obtain ⟨n, hn, hstep⟩ := run_testDivBlock32 (compile3to2 M3) (pc * stride32) 5
          (k * stride32) (m * stride32) (by omega) (by omega) hfetch (2 ^ r₀ * 3 ^ r₁ * 5 ^ r₂)
        refine ⟨n, hn, ?_⟩
        simp only [prime_dvd_pow_prod.2.2] at hstep
        by_cases hr : r₂ > 0 <;> simpa [encCfg32, hr] using hstep

/-- Multi-step simulation of `M3` by `compile3to2 M3`. -/
theorem compile3to2_stepN (M3 : ThreeCounterMachine) {n : ℕ}
    {cfg cfg' : ℕ × ℕ × ℕ × ℕ} (hn : 0 < n) (h : stepN M3.step n cfg = some cfg') :
    ∃ k > 0, stepN (compile3to2 M3).step k (encCfg32 cfg) = some (encCfg32 cfg') := by
  induction n generalizing cfg with
  | zero => omega
  | succ n ih =>
    rw [stepN_succ] at h
    cases hs : M3.step cfg with
    | none => rw [hs] at h; cases h
    | some mid =>
      rw [hs] at h
      obtain ⟨k₁, hk₁, h1⟩ := compile3to2_step M3 hs
      cases n with
      | zero =>
        simp only [Option.bind_some, stepN_zero, Option.some.injEq] at h; subst h
        exact ⟨k₁, hk₁, h1⟩
      | succ n' =>
        obtain ⟨k₂, hk₂, h2⟩ := ih (by omega) h
        exact ⟨k₁ + k₂, by omega, stepN_trans h1 h2⟩

end

end Papers.arxiv_1910_09072

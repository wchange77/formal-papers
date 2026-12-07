module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shun Honda, Kimio Kuramitsu, "Implementing
   a Small Parsing Virtual Machine on Embedded Systems", arXiv:1511.03406,
   https://arxiv.org/abs/1511.03406. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
public import Cslib.Foundations.Semantics.LTS.Relation
public import Cslib.Foundations.Relation.RelatesInSteps

/-!
# Core Parsing Virtual Machine (12-Instruction ISA & Operational Semantics)

Formalizes the 12 core parsing instructions from Table `table:core` (`main.tex:232-266`) and
their small-step operational semantics from Figure `fig:semantics` (`main.tex:268-321`) of
Honda and Kuramitsu, *Implementing a Small Parsing Virtual Machine on Embedded Systems*
(`arXiv:1511.03406`), built directly on `Cslib.LTS`.

## Main definitions

- `CoreInstr`: The 12 core parsing instructions (`nop`, `succ`, `fail`, `char`, `any`, `jump`,
  `iffail`, `call`, `ret`, `push`, `pop`, `peek`).
- `VMState`: The 4-component parser runtime state `(pc, pos, stack, result)` (`main.tex:323-330`).
- `CoreStep` and `coreLTS`: Small-step operational semantics packaged as a `Cslib.LTS`.
- `CoreMTrWithin`: Multistep execution with every intermediate state bounded in stack depth.
- `CodeContains`: Predicate stating that a flat bytecode list `code` contains a subprogram
  `seg` starting at address `base`.

## Main results

- `coreStep_unlabelled_det` and `coreLTS_deterministic`: Determinism of the core parsing VM.
- `coreLTS_isTerminal_of_pc_ge`: States with `code.length ≤ s.pc` are terminal halt states.
- `coreMTr_peel_step`: Deterministic step peeling toward any terminal state.
- `coreMTr_iff_relatesInSteps`: Correspondence between `Cslib.LTS.MTr` traces and
  `Relation.RelatesInSteps` step counts.
-/

public section

namespace Papers.arxiv_1511_03406

universe u

/-- The 12 core parsing virtual machine instructions (`table:core`, `main.tex:232-266`). -/
inductive CoreInstr (α : Type u) : Type u
  /-- Do nothing (`nop`). -/
  | nop : CoreInstr α
  /-- Always succeed (`succ`), setting `result := true`. -/
  | succ : CoreInstr α
  /-- Always fail (`fail`), setting `result := false`. -/
  | fail : CoreInstr α
  /-- Match character `c` (`char c`). -/
  | char (c : α) : CoreInstr α
  /-- Match any single character (`any`). -/
  | any : CoreInstr α
  /-- Unconditional branch to label `L` (`jump L`). -/
  | jump (L : ℕ) : CoreInstr α
  /-- Conditional branch to label `L` if `result = false` (`iffail L`). -/
  | iffail (L : ℕ) : CoreInstr α
  /-- Call nonterminal compiled at label `L`, pushing `pc + 1` (`call L`). -/
  | call (L : ℕ) : CoreInstr α
  /-- Return from nonterminal call to the address popped from the stack (`ret`). -/
  | ret : CoreInstr α
  /-- Push current input position `pos` onto the operand stack (`push`). -/
  | push : CoreInstr α
  /-- Pop the top value from the operand stack (`pop`). -/
  | pop : CoreInstr α
  /-- Restore `pos` from the top value of the operand stack without popping (`peek`). -/
  | peek : CoreInstr α
  deriving DecidableEq, Repr

/-- Runtime state `(pc, pos, stack, result)` of the parsing virtual machine
(`main.tex:323-330`), where `stack.length` models the stack pointer `sp` and `result : Bool`
models `⊤` (`true`, success) and `•` (`false`, failure). -/
@[ext]
structure VMState : Type where
  /-- Program counter (`pc`). -/
  pc : ℕ
  /-- Current input stream position (`pos`). -/
  pos : ℕ
  /-- Operand/call stack (head is top of stack `stack[sp]`). -/
  stack : List ℕ
  /-- Boolean match status (`true` = `⊤` success, `false` = `•` failure). -/
  result : Bool
  deriving DecidableEq, Repr

/-- Stack pointer `sp`, equal to the current number of entries on the VM stack. -/
def VMState.sp (s : VMState) : ℕ := s.stack.length

@[simp]
theorem VMState.sp_eq_length (s : VMState) : s.sp = s.stack.length := by rfl

/-- Predicate stating that bytecode array `code` contains instruction segment `seg`
contiguously starting at address `base`. -/
def CodeContains {Instr : Type u} (code : List Instr) (base : ℕ) (seg : List Instr) : Prop :=
  ∀ i : ℕ, i < seg.length → code[base + i]? = seg[i]?

section CodeContainsLemmas

variable {Instr : Type u}

/-- Every list contains itself at address `0`. -/
theorem codeContains_self (code : List Instr) : CodeContains code 0 code := by
  intro i hi
  simp

/-- Extracting the `i`-th instruction from `CodeContains`. -/
theorem CodeContains.getElem?_eq {code seg : List Instr} {base i : ℕ}
    (h : CodeContains code base seg) (hi : i < seg.length) :
    code[base + i]? = some seg[i] := by
  rw [h i hi, List.getElem?_eq_getElem hi]

/-- Extracting the first instruction (`i = 0`) from a `cons` segment. -/
theorem CodeContains.head {code seg : List Instr} {base : ℕ} {x : Instr}
    (h : CodeContains code base (x :: seg)) :
    code[base]? = some x := by
  simpa using h.getElem?_eq (i := 0) (Nat.zero_lt_succ _)

/-- Extracting the left half of an appended segment. -/
theorem CodeContains.left {code s₁ s₂ : List Instr} {base : ℕ}
    (h : CodeContains code base (s₁ ++ s₂)) :
    CodeContains code base s₁ := by
  intro i hi
  have h1 := h i (by simp; omega)
  rw [List.getElem?_append_left hi] at h1
  exact h1

/-- Extracting the right half of an appended segment at shifted address `base + s₁.length`. -/
theorem CodeContains.right {code s₁ s₂ : List Instr} {base : ℕ}
    (h : CodeContains code base (s₁ ++ s₂)) :
    CodeContains code (base + s₁.length) s₂ := by
  intro i hi
  have h1 := h (s₁.length + i) (by simp; omega)
  rw [← Nat.add_assoc] at h1
  rw [List.getElem?_append_right (Nat.le_add_right _ _)] at h1
  simpa [Nat.add_sub_cancel_left] using h1

/-- Extracting the tail of a `cons` segment at address `base + 1`. -/
theorem CodeContains.tail {code seg : List Instr} {base : ℕ} {x : Instr}
    (h : CodeContains code base (x :: seg)) :
    CodeContains code (base + 1) seg := by
  have h' : CodeContains code base ([x] ++ seg) := h
  simpa using h'.right

/-- A segment placed inside `pre ++ seg ++ post` sits at address `pre.length`. -/
theorem codeContains_append_middle (pre seg post : List Instr) :
    CodeContains (pre ++ seg ++ post) pre.length seg := by
  intro i hi
  rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _)]
  simp only [Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left hi]

/-- Extending `code` on the right preserves `CodeContains`. -/
theorem CodeContains.append_right {code seg ext : List Instr} {base : ℕ}
    (h : CodeContains code base seg) :
    CodeContains (code ++ ext) base seg := by
  intro i hi
  have hget := h.getElem?_eq hi
  have hlt : base + i < code.length := (List.getElem?_eq_some_iff.mp hget).1
  rw [List.getElem?_append_left hlt, h i hi]

/-- Extending `code` on the left shifts `CodeContains` by `pre.length`. -/
theorem CodeContains.append_left {code seg : List Instr} {base : ℕ} (pre : List Instr)
    (h : CodeContains code base seg) :
    CodeContains (pre ++ code) (pre.length + base) seg := by
  intro i hi
  rw [Nat.add_assoc, List.getElem?_append_right (Nat.le_add_right _ _)]
  simp only [Nat.add_sub_cancel_left]
  exact h i hi

end CodeContainsLemmas

/-- Small-step operational semantics of the 12 core parsing instructions, matching
Figure `fig:semantics` (`main.tex:268-321`) and Table `table:core` (`main.tex:232-266`).
In accordance with `fig:semantics`, `char`, `any`, and `call` execute when `result = true`,
while `ret`, `pop`, and `peek` require a nonempty stack. -/
inductive CoreStep {α : Type u} (code : List (CoreInstr α)) (input : List α) :
    VMState → CoreInstr α → VMState → Prop
  /-- `[Inop]` (`main.tex:271-272`). -/
  | nop {pc pos : ℕ} {stk : List ℕ} {r : Bool}
      (hcode : code[pc]? = some .nop) :
      CoreStep code input ⟨pc, pos, stk, r⟩ .nop ⟨pc + 1, pos, stk, r⟩
  /-- `[Isucc]` (`main.tex:300-301`). -/
  | succ {pc pos : ℕ} {stk : List ℕ} {r : Bool}
      (hcode : code[pc]? = some .succ) :
      CoreStep code input ⟨pc, pos, stk, r⟩ .succ ⟨pc + 1, pos, stk, true⟩
  /-- `[Ifail]` (`main.tex:302-303`). -/
  | fail {pc pos : ℕ} {stk : List ℕ} {r : Bool}
      (hcode : code[pc]? = some .fail) :
      CoreStep code input ⟨pc, pos, stk, r⟩ .fail ⟨pc + 1, pos, stk, false⟩
  /-- `[Ichar]` success branch (`main.tex:276-277`). -/
  | char_ok {c : α} {pc pos : ℕ} {stk : List ℕ}
      (hcode : code[pc]? = some (.char c)) (hchar : input[pos]? = some c) :
      CoreStep code input ⟨pc, pos, stk, true⟩ (.char c) ⟨pc + 1, pos + 1, stk, true⟩
  /-- `[Ichar]` failure branch (`main.tex:278-279`). -/
  | char_fail {c : α} {pc pos : ℕ} {stk : List ℕ}
      (hcode : code[pc]? = some (.char c)) (hchar : input[pos]? ≠ some c) :
      CoreStep code input ⟨pc, pos, stk, true⟩ (.char c) ⟨pc + 1, pos, stk, false⟩
  /-- `any` success branch (`table:core`, `main.tex:246-247`). -/
  | any_ok {c : α} {pc pos : ℕ} {stk : List ℕ}
      (hcode : code[pc]? = some .any) (hchar : input[pos]? = some c) :
      CoreStep code input ⟨pc, pos, stk, true⟩ .any ⟨pc + 1, pos + 1, stk, true⟩
  /-- `any` failure branch (`table:core`, `main.tex:246-247`). -/
  | any_fail {pc pos : ℕ} {stk : List ℕ}
      (hcode : code[pc]? = some .any) (hchar : input[pos]? = none) :
      CoreStep code input ⟨pc, pos, stk, true⟩ .any ⟨pc + 1, pos, stk, false⟩
  /-- `jump L` unconditional branch (`table:core`, `main.tex:248-249`). -/
  | jump {L pc pos : ℕ} {stk : List ℕ} {r : Bool}
      (hcode : code[pc]? = some (.jump L)) :
      CoreStep code input ⟨pc, pos, stk, r⟩ (.jump L) ⟨L, pos, stk, r⟩
  /-- `[Iiffail]` success fall-through (`main.tex:292-293`). -/
  | iffail_ok {L pc pos : ℕ} {stk : List ℕ}
      (hcode : code[pc]? = some (.iffail L)) :
      CoreStep code input ⟨pc, pos, stk, true⟩ (.iffail L) ⟨pc + 1, pos, stk, true⟩
  /-- `[Iiffail]` failure branch (`main.tex:294-295`). -/
  | iffail_fail {L pc pos : ℕ} {stk : List ℕ}
      (hcode : code[pc]? = some (.iffail L)) :
      CoreStep code input ⟨pc, pos, stk, false⟩ (.iffail L) ⟨L, pos, stk, false⟩
  /-- `[Icall]` (`main.tex:283-284`). -/
  | call {L pc pos : ℕ} {stk : List ℕ}
      (hcode : code[pc]? = some (.call L)) :
      CoreStep code input ⟨pc, pos, stk, true⟩ (.call L) ⟨L, pos, (pc + 1) :: stk, true⟩
  /-- `[Iret]` (`main.tex:286-287`). -/
  | ret {pc pos retPC : ℕ} {stk : List ℕ} {r : Bool}
      (hcode : code[pc]? = some .ret) :
      CoreStep code input ⟨pc, pos, retPC :: stk, r⟩ .ret ⟨retPC, pos, stk, r⟩
  /-- `[Ipush]` (`main.tex:308-309`). -/
  | push {pc pos : ℕ} {stk : List ℕ} {r : Bool}
      (hcode : code[pc]? = some .push) :
      CoreStep code input ⟨pc, pos, stk, r⟩ .push ⟨pc + 1, pos, pos :: stk, r⟩
  /-- `[Ipop]` (`main.tex:310-311`). -/
  | pop {pc pos top : ℕ} {stk : List ℕ} {r : Bool}
      (hcode : code[pc]? = some .pop) :
      CoreStep code input ⟨pc, pos, top :: stk, r⟩ .pop ⟨pc + 1, pos, stk, r⟩
  /-- `[Ipeek]` (`main.tex:314-315`). -/
  | peek {pc pos top : ℕ} {stk : List ℕ} {r : Bool}
      (hcode : code[pc]? = some .peek) :
      CoreStep code input ⟨pc, pos, top :: stk, r⟩ .peek ⟨pc + 1, top, top :: stk, r⟩

/-- The `Cslib.LTS` induced by `CoreStep` for a given program `code` and input stream `input`. -/
def coreLTS {α : Type u} (code : List (CoreInstr α)) (input : List α) :
    Cslib.LTS VMState (CoreInstr α) where
  Tr := CoreStep code input

/-- Single-step transitions of `coreLTS` coincide with `CoreStep`. -/
theorem coreLTS_tr_iff {α : Type u} {code : List (CoreInstr α)} {input : List α}
    {s s' : VMState} {μ : CoreInstr α} :
    (coreLTS code input).Tr s μ s' ↔ CoreStep code input s μ s' := Iff.rfl

/-- Lift a `CoreStep` into `(coreLTS code input).Tr`. -/
theorem CoreStep.toTr {α : Type u} {code : List (CoreInstr α)} {input : List α}
    {s s' : VMState} {μ : CoreInstr α} (h : CoreStep code input s μ s') :
    (coreLTS code input).Tr s μ s' := h

/-- Lift a single `CoreStep` to a 1-step `Cslib.LTS.MTr` execution. -/
theorem CoreStep.single_mtr {α : Type u} {code : List (CoreInstr α)} {input : List α}
    {s s' : VMState} {μ : CoreInstr α} (h : CoreStep code input s μ s') :
    (coreLTS code input).MTr s [μ] s' :=
  .single _ h

/-- Prepend a single `CoreStep` to a `Cslib.LTS.MTr` execution. -/
theorem CoreStep.stepL {α : Type u} {code : List (CoreInstr α)} {input : List α}
    {s₁ s₂ s₃ : VMState} {μ : CoreInstr α} {μs : List (CoreInstr α)}
    (h : CoreStep code input s₁ μ s₂) (hrest : (coreLTS code input).MTr s₂ μs s₃) :
    (coreLTS code input).MTr s₁ (μ :: μs) s₃ :=
  .stepL h hrest

section CoreLTSProps

variable {α : Type u} {code : List (CoreInstr α)} {input : List α}

/-- Every `CoreStep` uniquely determines both the executed instruction and the successor state. -/
theorem coreStep_unlabelled_det {s s₁ s₂ : VMState} {μ₁ μ₂ : CoreInstr α}
    (h₁ : CoreStep code input s μ₁ s₁) (h₂ : CoreStep code input s μ₂ s₂) :
    μ₁ = μ₂ ∧ s₁ = s₂ := by
  cases h₁ <;> cases h₂ <;> simp_all

/-- The core parsing VM LTS is deterministic (`Cslib.LTS.Deterministic`). -/
instance coreLTS_deterministic : (coreLTS code input).Deterministic where
  deterministic _ _ _ _ h₁ h₂ := (coreStep_unlabelled_det h₁ h₂).2

/-- Any state whose `pc` has no instruction in `code` is terminal (`Cslib.LTS.IsTerminal`). -/
theorem coreLTS_isTerminal_of_none {s : VMState} (h : code[s.pc]? = none) :
    (coreLTS code input).IsTerminal s := by
  intro μ s' htr
  cases htr <;> simp_all

/-- Any state with `code.length ≤ s.pc` is terminal (`Cslib.LTS.IsTerminal`). -/
theorem coreLTS_isTerminal_of_pc_ge {s : VMState} (h : code.length ≤ s.pc) :
    (coreLTS code input).IsTerminal s :=
  coreLTS_isTerminal_of_none (List.getElem?_eq_none h)

/-- A state executing `peek` with an empty stack is terminal (stuck due to stack underflow). -/
theorem coreLTS_isTerminal_of_peek_empty {pc pos : ℕ} {r : Bool}
    (h : code[pc]? = some .peek) :
    (coreLTS code input).IsTerminal ⟨pc, pos, [], r⟩ := by
  intro μ s' htr
  cases htr <;> simp_all

/-- Deterministic step peeling: if `s` reaches terminal `s_halt` along trace `μs` and can
step via `(μ, s₁)`, then `μs = μ :: rest` and `s₁` reaches `s_halt` along `rest`. -/
theorem coreMTr_peel_step {s s₁ s_halt : VMState} {μ : CoreInstr α} {μs : List (CoreInstr α)}
    (hmtr : (coreLTS code input).MTr s μs s_halt)
    (hterm : (coreLTS code input).IsTerminal s_halt)
    (hstep : CoreStep code input s μ s₁) :
    ∃ rest, μs = μ :: rest ∧ (coreLTS code input).MTr s₁ rest s_halt := by
  cases hmtr with
  | refl => exact absurd hstep (hterm μ s₁)
  | stepL htr' hrest =>
    obtain ⟨rfl, rfl⟩ := coreStep_unlabelled_det hstep htr'
    exact ⟨_, rfl, hrest⟩

/-- A `Cslib.LTS.MTr` execution of length `n` gives an `n`-step `Relation.RelatesInSteps` path
in the unlabelled transition relation. -/
theorem coreMTr_to_relatesInSteps {s₁ s₂ : VMState} {μs : List (CoreInstr α)}
    (h : (coreLTS code input).MTr s₁ μs s₂) :
    Relation.RelatesInSteps (coreLTS code input).UnlabelledTr s₁ s₂ μs.length := by
  induction h with
  | refl => exact .refl _
  | stepL htr _ ih => exact ih.head _ _ _ _ ⟨_, htr⟩

/-- Conversely, an `n`-step `Relation.RelatesInSteps` path lifts to a `Cslib.LTS.MTr` trace of
exact length `n`. -/
theorem coreMTr_of_relatesInSteps {s₁ s₂ : VMState} {n : ℕ}
    (h : Relation.RelatesInSteps (coreLTS code input).UnlabelledTr s₁ s₂ n) :
    ∃ μs, μs.length = n ∧ (coreLTS code input).MTr s₁ μs s₂ := by
  induction h using Relation.RelatesInSteps.head_induction_on with
  | hrefl => exact ⟨[], rfl, .refl⟩
  | hhead htr _ ih =>
    obtain ⟨μ, hstep⟩ := htr
    obtain ⟨μs, hlen, hmtr⟩ := ih
    exact ⟨μ :: μs, by simp [hlen], .stepL hstep hmtr⟩

/-- Equivalence between `Relation.RelatesInSteps` and `Cslib.LTS.MTr` trace length. -/
theorem coreMTr_iff_relatesInSteps {s₁ s₂ : VMState} {n : ℕ} :
    Relation.RelatesInSteps (coreLTS code input).UnlabelledTr s₁ s₂ n ↔
      ∃ μs, μs.length = n ∧ (coreLTS code input).MTr s₁ μs s₂ :=
  ⟨coreMTr_of_relatesInSteps, fun ⟨_, hlen, hmtr⟩ => hlen ▸ coreMTr_to_relatesInSteps hmtr⟩

/-- Multistep execution in `coreLTS` where every visited state has stack depth `≤ bound`. -/
inductive CoreMTrWithin (code : List (CoreInstr α)) (input : List α) (bound : ℕ) :
    VMState → List (CoreInstr α) → VMState → Prop
  /-- Zero-step execution at a state within the stack bound. -/
  | refl {s : VMState} (hb : s.stack.length ≤ bound) :
      CoreMTrWithin code input bound s [] s
  /-- One bounded transition followed by a bounded multistep execution. -/
  | stepL {s₁ s₂ s₃ : VMState} {μ : CoreInstr α} {μs : List (CoreInstr α)}
      (hb : s₁.stack.length ≤ bound)
      (hstep : (coreLTS code input).Tr s₁ μ s₂)
      (hrest : CoreMTrWithin code input bound s₂ μs s₃) :
      CoreMTrWithin code input bound s₁ (μ :: μs) s₃

/-- Forgetting the stack bound yields a standard `Cslib.LTS.MTr` execution. -/
theorem CoreMTrWithin.toMTr {bound : ℕ} {s₁ s₂ : VMState} {μs : List (CoreInstr α)}
    (h : CoreMTrWithin code input bound s₁ μs s₂) :
    (coreLTS code input).MTr s₁ μs s₂ := by
  induction h with
  | refl _ => exact .refl
  | stepL _ hstep _ ih => exact .stepL hstep ih

/-- Monotonicity of `CoreMTrWithin` in the stack bound. -/
theorem CoreMTrWithin.mono {b₁ b₂ : ℕ} {s₁ s₂ : VMState} {μs : List (CoreInstr α)}
    (h : CoreMTrWithin code input b₁ s₁ μs s₂) (hle : b₁ ≤ b₂) :
    CoreMTrWithin code input b₂ s₁ μs s₂ := by
  induction h with
  | refl hb => exact .refl (le_trans hb hle)
  | stepL hb hstep _ ih => exact .stepL (le_trans hb hle) hstep ih

/-- Single-step bounded execution. -/
theorem CoreMTrWithin.single {bound : ℕ} {s₁ s₂ : VMState} {μ : CoreInstr α}
    (hb₁ : s₁.stack.length ≤ bound) (hb₂ : s₂.stack.length ≤ bound)
    (hstep : CoreStep code input s₁ μ s₂) :
    CoreMTrWithin code input bound s₁ [μ] s₂ :=
  .stepL hb₁ hstep (.refl hb₂)

/-- Prepend a single `CoreStep` to a bounded multistep execution. -/
theorem CoreMTrWithin.cons {bound : ℕ} {s₁ s₂ s₃ : VMState} {μ : CoreInstr α}
    {μs : List (CoreInstr α)} (hb : s₁.stack.length ≤ bound)
    (hstep : CoreStep code input s₁ μ s₂)
    (hrest : CoreMTrWithin code input bound s₂ μs s₃) :
    CoreMTrWithin code input bound s₁ (μ :: μs) s₃ :=
  .stepL hb hstep hrest

/-- Composition of two bounded multistep executions. -/
theorem CoreMTrWithin.comp {bound : ℕ} {s₁ s₂ s₃ : VMState} {μs₁ μs₂ : List (CoreInstr α)}
    (h₁ : CoreMTrWithin code input bound s₁ μs₁ s₂)
    (h₂ : CoreMTrWithin code input bound s₂ μs₂ s₃) :
    CoreMTrWithin code input bound s₁ (μs₁ ++ μs₂) s₃ := by
  induction h₁ with
  | refl _ => exact h₂
  | stepL hb hstep _ ih => exact .stepL hb hstep (ih h₂)

/-- Every state reachable along a `CoreMTrWithin` trace satisfies `stack.length ≤ bound`. -/
theorem CoreMTrWithin.end_le {bound : ℕ} {s₁ s₂ : VMState} {μs : List (CoreInstr α)}
    (h : CoreMTrWithin code input bound s₁ μs s₂) : s₂.stack.length ≤ bound := by
  induction h with
  | refl hb => exact hb
  | stepL _ _ _ ih => exact ih

end CoreLTSProps

end Papers.arxiv_1511_03406

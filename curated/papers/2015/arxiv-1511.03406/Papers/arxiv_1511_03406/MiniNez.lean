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

public import Papers.arxiv_1511_03406.Compiler
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Card

import Mathlib.Tactic.Linarith

/-!
# MiniNez 20-Instruction Virtual Machine, Specialization & 2-Byte Encoding

Formalizes the full 20-instruction MiniNez virtual machine from Section 4.2.1 and Section 4.3
(`table:unary`, `table:full_instrucsions`, `fig:specialization_sample`, `main.tex:445-496`,
`main.tex:535-599`) of Honda and Kuramitsu, *Implementing a Small Parsing Virtual Machine on
Embedded Systems* (`arXiv:1511.03406`).

## Main definitions

- `MiniNezInstr`: Full 20-instruction ISA (`table:full_instrucsions`, `main.tex:541-591`),
  extending the 12 core instructions with `str`, `cmap`, `nchar`, `nstr`, `ostr`, `ocmap`,
  `rcmap`, and `peekpop`.
- `CoreInstr.toMiniNez`: Faithful embedding of core bytecode into MiniNez bytecode.
- `IsMaxClassRun`: Greedy maximal character-class match relation for `rcmap`.
- `MiniNezStep` and `miniNezLTS`: Small-step operational semantics packaged as a `Cslib.LTS`.
- `literalSpecSampleLHS`: Verbatim left-hand instruction sequence of Figure
  `fig:specialization_sample` (`main.tex:450-468`).
- `MiniNezOpcode`, `encodeWord`, `decodeWord`: 5-bit opcode + 11-bit argument = 16-bit
  (2-byte) fixed-length instruction encoding (`main.tex:537-539`).

## Main results

- `miniNezLTS_deterministic`: Determinism of the 20-instruction MiniNez VM.
- `core_toMiniNez_step_iff` and `core_toMiniNez_mtr`: Exact preservation of core VM execution
  under embedding into MiniNez.
- `peekpop_equiv_peek_pop`, `str_iffail_correct`, `cmap_iffail_correct`,
  `nchar_iffail_correct`, `nstr_iffail_correct`, `ostr_correct`, `ocmap_correct`,
  `rcmap_correct`: Semantic soundness, completeness, and instruction-count reduction for all
  8 specialized MiniNez instructions.
- `specialization_sample_literal_lhs_leaks_stack`: Compiling counterexample showing that the
  literal unspecialized LHS of `fig:specialization_sample` (`main.tex:454-463`, omitting `pop`
  before `fail`) leaks one stack entry when `input[pos]? = some c`.
- `card_miniNezOpcode` and `decodeWord_encodeWord`: All 20 opcodes fit in 5 bits and encode
  losslessly with an 11-bit argument into 16 bits (2 bytes).
-/

public section

namespace Papers.arxiv_1511_03406

universe u v

/-- The full 20-instruction MiniNez ISA (`table:full_instrucsions`, `main.tex:541-591`):
12 core instructions plus 8 specialized instructions (`str`, `cmap`, `nchar`, `nstr`, `ostr`,
`ocmap`, `rcmap`, `peekpop`). -/
inductive MiniNezInstr (α : Type u) : Type u
  /-- Core `nop`. -/
  | nop : MiniNezInstr α
  /-- Core `succ`. -/
  | succ : MiniNezInstr α
  /-- Core `fail`. -/
  | fail : MiniNezInstr α
  /-- Core `char c`. -/
  | char (c : α) : MiniNezInstr α
  /-- Core `any`. -/
  | any : MiniNezInstr α
  /-- Core `jump L`. -/
  | jump (L : ℕ) : MiniNezInstr α
  /-- Core `iffail L`. -/
  | iffail (L : ℕ) : MiniNezInstr α
  /-- Core `call L`. -/
  | call (L : ℕ) : MiniNezInstr α
  /-- Core `ret`. -/
  | ret : MiniNezInstr α
  /-- Core `push`. -/
  | push : MiniNezInstr α
  /-- Core `pop`. -/
  | pop : MiniNezInstr α
  /-- Core `peek`. -/
  | peek : MiniNezInstr α
  /-- Lexical specialization: match string `s` (`main.tex:477`, `main.tex:571`). -/
  | str (s : List α) : MiniNezInstr α
  /-- Lexical specialization: match character in bitmap `m` (`main.tex:478`, `main.tex:573`). -/
  | cmap (m : Finset α) : MiniNezInstr α
  /-- Unary specialization: not-character `!c` (`table:unary`, `main.tex:575`). -/
  | nchar (c : α) : MiniNezInstr α
  /-- Unary specialization: not-string `!s` (`table:unary`, `main.tex:577`). -/
  | nstr (s : List α) : MiniNezInstr α
  /-- Unary specialization: optional string `s?` (`table:unary`, `main.tex:579`). -/
  | ostr (s : List α) : MiniNezInstr α
  /-- Unary specialization: optional character map `[m]?` (`table:unary`, `main.tex:581`). -/
  | ocmap (m : Finset α) : MiniNezInstr α
  /-- Unary specialization: greedy repetition of character map `[m]*` (`table:unary`,
  `main.tex:583`). -/
  | rcmap (m : Finset α) : MiniNezInstr α
  /-- Peephole specialization: fused `peek` and `pop` (`main.tex:472`, `main.tex:585`). -/
  | peekpop : MiniNezInstr α

/-- Faithful embedding of the 12 core instructions into the 20-instruction MiniNez ISA. -/
def CoreInstr.toMiniNez {α : Type u} : CoreInstr α → MiniNezInstr α
  | .nop => .nop
  | .succ => .succ
  | .fail => .fail
  | .char c => .char c
  | .any => .any
  | .jump L => .jump L
  | .iffail L => .iffail L
  | .call L => .call L
  | .ret => .ret
  | .push => .push
  | .pop => .pop
  | .peek => .peek

/-- `CoreInstr.toMiniNez` is injective. -/
theorem CoreInstr.toMiniNez_injective {α : Type u} :
    Function.Injective (CoreInstr.toMiniNez (α := α)) := by
  intro a b h
  cases a <;> cases b <;> cases h <;> rfl

/-- Maximal greedy character-class run: every position in `[pos, pos')` holds a character in `m`,
and `pos'` does not hold any character in `m`. -/
def IsMaxClassRun {α : Type u} (m : Finset α) (input : List α) (pos pos' : ℕ) : Prop :=
  pos ≤ pos' ∧
  (∀ i, pos ≤ i → i < pos' → ∃ c ∈ m, input[i]? = some c) ∧
  (∀ c ∈ m, input[pos']? ≠ some c)

/-- Uniqueness of the greedy maximal character-class run endpoint. -/
theorem IsMaxClassRun.unique {α : Type u} {m : Finset α} {input : List α} {pos p₁ p₂ : ℕ}
    (h₁ : IsMaxClassRun m input pos p₁) (h₂ : IsMaxClassRun m input pos p₂) : p₁ = p₂ := by
  rcases lt_trichotomy p₁ p₂ with hlt | heq | hgt
  · obtain ⟨c, hc, hget⟩ := h₂.2.1 p₁ h₁.1 hlt
    exact absurd hget (h₁.2.2 c hc)
  · exact heq
  · obtain ⟨c, hc, hget⟩ := h₁.2.1 p₂ h₂.1 hgt
    exact absurd hget (h₂.2.2 c hc)

/-- Existence of the greedy maximal character-class run from any starting position. -/
theorem exists_isMaxClassRun {α : Type u} (m : Finset α) (input : List α) (pos : ℕ) :
    ∃ pos', IsMaxClassRun m input pos pos' := by
  induction hk : input.length - pos generalizing pos with
  | zero =>
    refine ⟨pos, le_rfl, fun i h1 h2 => by omega, fun c _ hget => ?_⟩
    have hlt : pos < input.length := (List.getElem?_eq_some_iff.mp hget).1
    omega
  | succ k ih =>
    classical
    by_cases hex : ∃ c ∈ m, input[pos]? = some c
    · obtain ⟨pos', hle, hall, hstop⟩ := ih (pos + 1) (by omega)
      refine ⟨pos', by omega, fun i h1 h2 => ?_, hstop⟩
      rcases eq_or_lt_of_le h1 with rfl | hlt
      · exact hex
      · exact hall i hlt h2
    · push Not at hex
      exact ⟨pos, le_rfl, fun i h1 h2 => by omega, hex⟩

/-- Equivalence between `IsMaxClassRun cs.toFinset` and greedy PEG star evaluation
`PEGStarEval G input (PEGExpr.charClass cs)`. -/
theorem isMaxClassRun_iff_pegStarEval_charClass {α : Type u} {NT : Type v} [DecidableEq α]
    (G : PEGGrammar α NT) (input cs : List α) (pos pos' : ℕ) :
    IsMaxClassRun cs.toFinset input pos pos' ↔
      PEGStarEval G input (PEGExpr.charClass cs) pos pos' := by
  constructor
  · intro hrun
    induction hk : pos' - pos generalizing pos with
    | zero =>
      have hle := hrun.1
      have heq : pos = pos' := by omega
      subst heq
      refine .done (pegEval_charClass_none_iff.mpr fun c hc => ?_)
      exact hrun.2.2 c (List.mem_toFinset.mpr hc)
    | succ k ih =>
      have hle := hrun.1
      have hlt : pos < pos' := by omega
      obtain ⟨c, hcm, hget⟩ := hrun.2.1 pos le_rfl hlt
      have hc : c ∈ cs := List.mem_toFinset.mp hcm
      have hstep : PEGEval G input (PEGExpr.charClass cs) pos (some (pos + 1)) :=
        pegEval_charClass_some_iff.mpr ⟨⟨c, hc, hget⟩, rfl⟩
      have hrun' : IsMaxClassRun cs.toFinset input (pos + 1) pos' :=
        ⟨by omega, fun i h1 h2 => hrun.2.1 i (by omega) h2, hrun.2.2⟩
      exact .step hstep (ih (pos + 1) hrun' (by omega))
  · intro hstar
    induction hstar with
    | @done p hf =>
      have hnone := pegEval_charClass_none_iff.mp hf
      exact ⟨le_rfl, fun i h1 h2 => by omega, fun c hc => hnone c (List.mem_toFinset.mp hc)⟩
    | @step p p1 p2 hs _ ih =>
      obtain ⟨⟨c, hc, hget⟩, rfl⟩ := pegEval_charClass_some_iff.mp hs
      have hle := ih.1
      refine ⟨by omega, fun i h1 h2 => ?_, ih.2.2⟩
      rcases eq_or_lt_of_le h1 with rfl | hlt
      · exact ⟨c, List.mem_toFinset.mpr hc, hget⟩
      · exact ih.2.1 i hlt h2

/-- Small-step operational semantics of the full 20-instruction MiniNez virtual machine
(`table:full_instrucsions`, `main.tex:541-591`). -/
inductive MiniNezStep {α : Type u} (code : List (MiniNezInstr α)) (input : List α) :
    VMState → MiniNezInstr α → VMState → Prop
  /-- Core `nop`. -/
  | nop {pc pos : ℕ} {stk : List ℕ} {r : Bool} (hcode : code[pc]? = some .nop) :
      MiniNezStep code input ⟨pc, pos, stk, r⟩ .nop ⟨pc + 1, pos, stk, r⟩
  /-- Core `succ`. -/
  | succ {pc pos : ℕ} {stk : List ℕ} {r : Bool} (hcode : code[pc]? = some .succ) :
      MiniNezStep code input ⟨pc, pos, stk, r⟩ .succ ⟨pc + 1, pos, stk, true⟩
  /-- Core `fail`. -/
  | fail {pc pos : ℕ} {stk : List ℕ} {r : Bool} (hcode : code[pc]? = some .fail) :
      MiniNezStep code input ⟨pc, pos, stk, r⟩ .fail ⟨pc + 1, pos, stk, false⟩
  /-- Core `char` success. -/
  | char_ok {c : α} {pc pos : ℕ} {stk : List ℕ}
      (hcode : code[pc]? = some (.char c)) (hchar : input[pos]? = some c) :
      MiniNezStep code input ⟨pc, pos, stk, true⟩ (.char c) ⟨pc + 1, pos + 1, stk, true⟩
  /-- Core `char` failure. -/
  | char_fail {c : α} {pc pos : ℕ} {stk : List ℕ}
      (hcode : code[pc]? = some (.char c)) (hchar : input[pos]? ≠ some c) :
      MiniNezStep code input ⟨pc, pos, stk, true⟩ (.char c) ⟨pc + 1, pos, stk, false⟩
  /-- Core `any` success. -/
  | any_ok {c : α} {pc pos : ℕ} {stk : List ℕ}
      (hcode : code[pc]? = some .any) (hchar : input[pos]? = some c) :
      MiniNezStep code input ⟨pc, pos, stk, true⟩ .any ⟨pc + 1, pos + 1, stk, true⟩
  /-- Core `any` failure. -/
  | any_fail {pc pos : ℕ} {stk : List ℕ}
      (hcode : code[pc]? = some .any) (hchar : input[pos]? = none) :
      MiniNezStep code input ⟨pc, pos, stk, true⟩ .any ⟨pc + 1, pos, stk, false⟩
  /-- Core `jump`. -/
  | jump {L pc pos : ℕ} {stk : List ℕ} {r : Bool} (hcode : code[pc]? = some (.jump L)) :
      MiniNezStep code input ⟨pc, pos, stk, r⟩ (.jump L) ⟨L, pos, stk, r⟩
  /-- Core `iffail` success fall-through. -/
  | iffail_ok {L pc pos : ℕ} {stk : List ℕ} (hcode : code[pc]? = some (.iffail L)) :
      MiniNezStep code input ⟨pc, pos, stk, true⟩ (.iffail L) ⟨pc + 1, pos, stk, true⟩
  /-- Core `iffail` failure jump. -/
  | iffail_fail {L pc pos : ℕ} {stk : List ℕ} (hcode : code[pc]? = some (.iffail L)) :
      MiniNezStep code input ⟨pc, pos, stk, false⟩ (.iffail L) ⟨L, pos, stk, false⟩
  /-- Core `call`. -/
  | call {L pc pos : ℕ} {stk : List ℕ} (hcode : code[pc]? = some (.call L)) :
      MiniNezStep code input ⟨pc, pos, stk, true⟩ (.call L) ⟨L, pos, (pc + 1) :: stk, true⟩
  /-- Core `ret`. -/
  | ret {pc pos retPC : ℕ} {stk : List ℕ} {r : Bool} (hcode : code[pc]? = some .ret) :
      MiniNezStep code input ⟨pc, pos, retPC :: stk, r⟩ .ret ⟨retPC, pos, stk, r⟩
  /-- Core `push`. -/
  | push {pc pos : ℕ} {stk : List ℕ} {r : Bool} (hcode : code[pc]? = some .push) :
      MiniNezStep code input ⟨pc, pos, stk, r⟩ .push ⟨pc + 1, pos, pos :: stk, r⟩
  /-- Core `pop`. -/
  | pop {pc pos top : ℕ} {stk : List ℕ} {r : Bool} (hcode : code[pc]? = some .pop) :
      MiniNezStep code input ⟨pc, pos, top :: stk, r⟩ .pop ⟨pc + 1, pos, stk, r⟩
  /-- Core `peek`. -/
  | peek {pc pos top : ℕ} {stk : List ℕ} {r : Bool} (hcode : code[pc]? = some .peek) :
      MiniNezStep code input ⟨pc, pos, top :: stk, r⟩ .peek ⟨pc + 1, top, top :: stk, r⟩
  /-- Specialized `str s` success. -/
  | str_ok {s : List α} {pc pos : ℕ} {stk : List ℕ}
      (hcode : code[pc]? = some (.str s)) (hpref : s <+: input.drop pos) :
      MiniNezStep code input ⟨pc, pos, stk, true⟩ (.str s) ⟨pc + 1, pos + s.length, stk, true⟩
  /-- Specialized `str s` failure. -/
  | str_fail {s : List α} {pc pos : ℕ} {stk : List ℕ}
      (hcode : code[pc]? = some (.str s)) (hpref : ¬ (s <+: input.drop pos)) :
      MiniNezStep code input ⟨pc, pos, stk, true⟩ (.str s) ⟨pc + 1, pos, stk, false⟩
  /-- Specialized `cmap m` success. -/
  | cmap_ok {m : Finset α} {c : α} {pc pos : ℕ} {stk : List ℕ}
      (hcode : code[pc]? = some (.cmap m)) (hc : c ∈ m) (hchar : input[pos]? = some c) :
      MiniNezStep code input ⟨pc, pos, stk, true⟩ (.cmap m) ⟨pc + 1, pos + 1, stk, true⟩
  /-- Specialized `cmap m` failure. -/
  | cmap_fail {m : Finset α} {pc pos : ℕ} {stk : List ℕ}
      (hcode : code[pc]? = some (.cmap m)) (hchar : ∀ c ∈ m, input[pos]? ≠ some c) :
      MiniNezStep code input ⟨pc, pos, stk, true⟩ (.cmap m) ⟨pc + 1, pos, stk, false⟩
  /-- Specialized `nchar c` success (input does not match `c`; consumes 0 chars). -/
  | nchar_ok {c : α} {pc pos : ℕ} {stk : List ℕ}
      (hcode : code[pc]? = some (.nchar c)) (hchar : input[pos]? ≠ some c) :
      MiniNezStep code input ⟨pc, pos, stk, true⟩ (.nchar c) ⟨pc + 1, pos, stk, true⟩
  /-- Specialized `nchar c` failure (input matches `c`; consumes 0 chars). -/
  | nchar_fail {c : α} {pc pos : ℕ} {stk : List ℕ}
      (hcode : code[pc]? = some (.nchar c)) (hchar : input[pos]? = some c) :
      MiniNezStep code input ⟨pc, pos, stk, true⟩ (.nchar c) ⟨pc + 1, pos, stk, false⟩
  /-- Specialized `nstr s` success (input does not start with `s`; consumes 0 chars). -/
  | nstr_ok {s : List α} {pc pos : ℕ} {stk : List ℕ}
      (hcode : code[pc]? = some (.nstr s)) (hpref : ¬ (s <+: input.drop pos)) :
      MiniNezStep code input ⟨pc, pos, stk, true⟩ (.nstr s) ⟨pc + 1, pos, stk, true⟩
  /-- Specialized `nstr s` failure (input starts with `s`; consumes 0 chars). -/
  | nstr_fail {s : List α} {pc pos : ℕ} {stk : List ℕ}
      (hcode : code[pc]? = some (.nstr s)) (hpref : s <+: input.drop pos) :
      MiniNezStep code input ⟨pc, pos, stk, true⟩ (.nstr s) ⟨pc + 1, pos, stk, false⟩
  /-- Specialized `ostr s` matched branch. -/
  | ostr_match {s : List α} {pc pos : ℕ} {stk : List ℕ}
      (hcode : code[pc]? = some (.ostr s)) (hpref : s <+: input.drop pos) :
      MiniNezStep code input ⟨pc, pos, stk, true⟩ (.ostr s) ⟨pc + 1, pos + s.length, stk, true⟩
  /-- Specialized `ostr s` unmatched branch (always succeeds without advancing). -/
  | ostr_skip {s : List α} {pc pos : ℕ} {stk : List ℕ}
      (hcode : code[pc]? = some (.ostr s)) (hpref : ¬ (s <+: input.drop pos)) :
      MiniNezStep code input ⟨pc, pos, stk, true⟩ (.ostr s) ⟨pc + 1, pos, stk, true⟩
  /-- Specialized `ocmap m` matched branch. -/
  | ocmap_match {m : Finset α} {c : α} {pc pos : ℕ} {stk : List ℕ}
      (hcode : code[pc]? = some (.ocmap m)) (hc : c ∈ m) (hchar : input[pos]? = some c) :
      MiniNezStep code input ⟨pc, pos, stk, true⟩ (.ocmap m) ⟨pc + 1, pos + 1, stk, true⟩
  /-- Specialized `ocmap m` unmatched branch (always succeeds without advancing). -/
  | ocmap_skip {m : Finset α} {pc pos : ℕ} {stk : List ℕ}
      (hcode : code[pc]? = some (.ocmap m)) (hchar : ∀ c ∈ m, input[pos]? ≠ some c) :
      MiniNezStep code input ⟨pc, pos, stk, true⟩ (.ocmap m) ⟨pc + 1, pos, stk, true⟩
  /-- Specialized `rcmap m` (greedy repetition of character bitmap `m`; always succeeds). -/
  | rcmap {m : Finset α} {pc pos pos' : ℕ} {stk : List ℕ}
      (hcode : code[pc]? = some (.rcmap m)) (hrun : IsMaxClassRun m input pos pos') :
      MiniNezStep code input ⟨pc, pos, stk, true⟩ (.rcmap m) ⟨pc + 1, pos', stk, true⟩
  /-- Peephole specialized `peekpop` (`peek` followed by `pop`). -/
  | peekpop {pc pos top : ℕ} {stk : List ℕ} {r : Bool} (hcode : code[pc]? = some .peekpop) :
      MiniNezStep code input ⟨pc, pos, top :: stk, r⟩ .peekpop ⟨pc + 1, top, stk, r⟩

/-- The `Cslib.LTS` of the full 20-instruction MiniNez virtual machine. -/
def miniNezLTS {α : Type u} (code : List (MiniNezInstr α)) (input : List α) :
    Cslib.LTS VMState (MiniNezInstr α) where
  Tr := MiniNezStep code input

/-- Lift a `MiniNezStep` into `(miniNezLTS code input).Tr`. -/
theorem MiniNezStep.toTr {α : Type u} {code : List (MiniNezInstr α)} {input : List α}
    {s s' : VMState} {μ : MiniNezInstr α} (h : MiniNezStep code input s μ s') :
    (miniNezLTS code input).Tr s μ s' := h

section MiniNezProps

variable {α : Type u} {code : List (MiniNezInstr α)} {input : List α}

/-- Every `MiniNezStep` uniquely determines both instruction label and successor state. -/
theorem miniNezStep_unlabelled_det {s s₁ s₂ : VMState} {μ₁ μ₂ : MiniNezInstr α}
    (h₁ : MiniNezStep code input s μ₁ s₁) (h₂ : MiniNezStep code input s μ₂ s₂) :
    μ₁ = μ₂ ∧ s₁ = s₂ := by
  cases h₁ <;> cases h₂ <;> first
    | (simp_all; done)
    | (simp_all only [Option.some.injEq, MiniNezInstr.rcmap.injEq, VMState.mk.injEq,
        and_self, and_true, true_and]
       exact IsMaxClassRun.unique ‹_› ‹_›)

/-- The MiniNez 20-instruction VM LTS is deterministic (`Cslib.LTS.Deterministic`). -/
instance miniNezLTS_deterministic : (miniNezLTS code input).Deterministic where
  deterministic _ _ _ _ h₁ h₂ := (miniNezStep_unlabelled_det h₁ h₂).2

private theorem getElem?_map_toMiniNez_eq {ccode : List (CoreInstr α)} {pc : ℕ}
    {μ : CoreInstr α} (h : (ccode.map CoreInstr.toMiniNez)[pc]? = some μ.toMiniNez) :
    ccode[pc]? = some μ := by
  rw [List.getElem?_map] at h
  cases h0 : ccode[pc]? with
  | none => simp [h0] at h
  | some i =>
    simp only [h0, Option.map_some, Option.some.injEq] at h
    rw [CoreInstr.toMiniNez_injective h]

/-- Exact single-step preservation when embedding core bytecode into MiniNez bytecode. -/
theorem core_toMiniNez_step_iff {ccode : List (CoreInstr α)} {s s' : VMState} {μ : CoreInstr α} :
    MiniNezStep (ccode.map CoreInstr.toMiniNez) input s μ.toMiniNez s' ↔
      CoreStep ccode input s μ s' := by
  constructor
  · intro h
    cases μ with
    | nop => cases h with | nop hc => exact .nop (getElem?_map_toMiniNez_eq (μ := .nop) hc)
    | succ => cases h with | succ hc => exact .succ (getElem?_map_toMiniNez_eq (μ := .succ) hc)
    | fail => cases h with | fail hc => exact .fail (getElem?_map_toMiniNez_eq (μ := .fail) hc)
    | char c =>
      cases h with
      | char_ok hc hch => exact .char_ok (getElem?_map_toMiniNez_eq (μ := .char c) hc) hch
      | char_fail hc hch => exact .char_fail (getElem?_map_toMiniNez_eq (μ := .char c) hc) hch
    | any =>
      cases h with
      | any_ok hc hch => exact .any_ok (getElem?_map_toMiniNez_eq (μ := .any) hc) hch
      | any_fail hc hch => exact .any_fail (getElem?_map_toMiniNez_eq (μ := .any) hc) hch
    | jump L =>
      cases h with | jump hc => exact .jump (getElem?_map_toMiniNez_eq (μ := .jump L) hc)
    | iffail L =>
      cases h with
      | iffail_ok hc => exact .iffail_ok (getElem?_map_toMiniNez_eq (μ := .iffail L) hc)
      | iffail_fail hc => exact .iffail_fail (getElem?_map_toMiniNez_eq (μ := .iffail L) hc)
    | call L =>
      cases h with | call hc => exact .call (getElem?_map_toMiniNez_eq (μ := .call L) hc)
    | ret => cases h with | ret hc => exact .ret (getElem?_map_toMiniNez_eq (μ := .ret) hc)
    | push => cases h with | push hc => exact .push (getElem?_map_toMiniNez_eq (μ := .push) hc)
    | pop => cases h with | pop hc => exact .pop (getElem?_map_toMiniNez_eq (μ := .pop) hc)
    | peek => cases h with | peek hc => exact .peek (getElem?_map_toMiniNez_eq (μ := .peek) hc)
  · intro h
    cases h with
    | nop hc => exact .nop (by simp [List.getElem?_map, hc, CoreInstr.toMiniNez])
    | succ hc => exact .succ (by simp [List.getElem?_map, hc, CoreInstr.toMiniNez])
    | fail hc => exact .fail (by simp [List.getElem?_map, hc, CoreInstr.toMiniNez])
    | char_ok hc hch => exact .char_ok (by simp [List.getElem?_map, hc, CoreInstr.toMiniNez]) hch
    | char_fail hc hch =>
      exact .char_fail (by simp [List.getElem?_map, hc, CoreInstr.toMiniNez]) hch
    | any_ok hc hch => exact .any_ok (by simp [List.getElem?_map, hc, CoreInstr.toMiniNez]) hch
    | any_fail hc hch => exact .any_fail (by simp [List.getElem?_map, hc, CoreInstr.toMiniNez]) hch
    | jump hc => exact .jump (by simp [List.getElem?_map, hc, CoreInstr.toMiniNez])
    | iffail_ok hc => exact .iffail_ok (by simp [List.getElem?_map, hc, CoreInstr.toMiniNez])
    | iffail_fail hc => exact .iffail_fail (by simp [List.getElem?_map, hc, CoreInstr.toMiniNez])
    | call hc => exact .call (by simp [List.getElem?_map, hc, CoreInstr.toMiniNez])
    | ret hc => exact .ret (by simp [List.getElem?_map, hc, CoreInstr.toMiniNez])
    | push hc => exact .push (by simp [List.getElem?_map, hc, CoreInstr.toMiniNez])
    | pop hc => exact .pop (by simp [List.getElem?_map, hc, CoreInstr.toMiniNez])
    | peek hc => exact .peek (by simp [List.getElem?_map, hc, CoreInstr.toMiniNez])

/-- Multistep core VM execution lifts faithfully into `miniNezLTS`. -/
theorem core_toMiniNez_mtr {ccode : List (CoreInstr α)} {s₁ s₂ : VMState}
    {μs : List (CoreInstr α)} (h : (coreLTS ccode input).MTr s₁ μs s₂) :
    (miniNezLTS (ccode.map CoreInstr.toMiniNez) input).MTr s₁ (μs.map CoreInstr.toMiniNez) s₂ := by
  induction h with
  | refl => exact .refl
  | stepL hstep _ ih => exact .stepL (core_toMiniNez_step_iff.mpr (coreLTS_tr_iff.mp hstep)) ih

/-! ### Soundness & Equivalence of All 8 Specialized Instructions (Section 4.2.1) -/

/-- Peephole specialization (`main.tex:472`): `[peekpop]` (1 instruction) produces the exact
same position, stack, and result state transition as `[peek, pop]` (2 instructions). -/
theorem peekpop_equiv_peek_pop {code₁ code₂ : List (MiniNezInstr α)} {b₁ b₂ pos top : ℕ}
    {stk : List ℕ} {r : Bool}
    (h₁ : CodeContains code₁ b₁ [.peek, .pop])
    (h₂ : CodeContains code₂ b₂ [.peekpop]) :
    (miniNezLTS code₁ input).MTr ⟨b₁, pos, top :: stk, r⟩ [.peek, .pop] ⟨b₁ + 2, top, stk, r⟩ ∧
    (miniNezLTS code₂ input).MTr ⟨b₂, pos, top :: stk, r⟩ [.peekpop] ⟨b₂ + 1, top, stk, r⟩ :=
  ⟨.stepL (.peek h₁.head) (.single _ (.pop h₁.tail.head)), .single _ (.peekpop h₂.head)⟩

/-- Lexical specialization `str s` (`main.tex:477`): `[str s, iffail L]` (2 instructions,
reducing `2 * s.length + 1` instructions for `s ≠ []`) exactly realizes `PEGEval` for
`PEGExpr.str s`. -/
theorem str_iffail_correct {NT : Type v} (G : PEGGrammar α NT) {base L pos : ℕ} {stk : List ℕ}
    {s : List α} (hcode : CodeContains code base [.str s, .iffail L]) :
    (∀ pos', PEGEval G input (PEGExpr.str s) pos (some pos') →
      (miniNezLTS code input).MTr ⟨base, pos, stk, true⟩ [.str s, .iffail L]
        ⟨base + 2, pos', stk, true⟩) ∧
    (PEGEval G input (PEGExpr.str s) pos none →
      (miniNezLTS code input).MTr ⟨base, pos, stk, true⟩ [.str s, .iffail L]
        ⟨L, pos, stk, false⟩) := by
  refine ⟨fun pos' h => ?_, fun h => ?_⟩
  · obtain ⟨hpref, rfl⟩ := pegEval_str_some_iff.mp h
    exact .stepL (.str_ok hcode.head hpref) (.single _ (.iffail_ok hcode.tail.head))
  · have hnot := pegEval_str_none_iff.mp h
    exact .stepL (.str_fail hcode.head hnot) (.single _ (.iffail_fail hcode.tail.head))

/-- Lexical specialization `cmap m` (`main.tex:478`): `[cmap cs.toFinset, iffail L]`
(2 instructions, reducing `9 * cs.length + 2` for `cs.length ≥ 2`) exactly realizes `PEGEval`
for `PEGExpr.charClass cs`. -/
theorem cmap_iffail_correct {NT : Type v} [DecidableEq α] (G : PEGGrammar α NT)
    {base L pos : ℕ} {stk : List ℕ} {cs : List α}
    (hcode : CodeContains code base [.cmap cs.toFinset, .iffail L]) :
    (∀ pos', PEGEval G input (PEGExpr.charClass cs) pos (some pos') →
      (miniNezLTS code input).MTr ⟨base, pos, stk, true⟩ [.cmap cs.toFinset, .iffail L]
        ⟨base + 2, pos', stk, true⟩) ∧
    (PEGEval G input (PEGExpr.charClass cs) pos none →
      (miniNezLTS code input).MTr ⟨base, pos, stk, true⟩ [.cmap cs.toFinset, .iffail L]
        ⟨L, pos, stk, false⟩) := by
  refine ⟨fun pos' h => ?_, fun h => ?_⟩
  · obtain ⟨⟨c, hc, hget⟩, rfl⟩ := pegEval_charClass_some_iff.mp h
    exact .stepL (.cmap_ok hcode.head (List.mem_toFinset.mpr hc) hget)
      (.single _ (.iffail_ok hcode.tail.head))
  · have hnone := pegEval_charClass_none_iff.mp h
    exact .stepL (.cmap_fail hcode.head fun c hc => hnone c (List.mem_toFinset.mp hc))
      (.single _ (.iffail_fail hcode.tail.head))

/-- Unary specialization `nchar c` (`table:unary`, `table:full_instrucsions:575`):
`[nchar c, iffail L]` (2 instructions, reducing the 10 instructions of `τ(!c, L)`) exactly
realizes `PEGEval` for `PEGExpr.notPred (.char c)`. -/
theorem nchar_iffail_correct {NT : Type v} (G : PEGGrammar α NT) {base L pos : ℕ} {stk : List ℕ}
    {c : α} (hcode : CodeContains code base [.nchar c, .iffail L]) :
    (∀ pos', PEGEval G input (.notPred (.char c)) pos (some pos') →
      (miniNezLTS code input).MTr ⟨base, pos, stk, true⟩ [.nchar c, .iffail L]
        ⟨base + 2, pos', stk, true⟩) ∧
    (PEGEval G input (.notPred (.char c)) pos none →
      (miniNezLTS code input).MTr ⟨base, pos, stk, true⟩ [.nchar c, .iffail L]
        ⟨L, pos, stk, false⟩) := by
  refine ⟨fun pos' h => ?_, fun h => ?_⟩
  · cases h with
    | notPred_ok hf =>
      cases hf with
      | char_fail hne =>
        exact .stepL (.nchar_ok hcode.head hne) (.single _ (.iffail_ok hcode.tail.head))
  · cases h with
    | notPred_fail hs =>
      cases hs with
      | char_ok hget =>
        exact .stepL (.nchar_fail hcode.head hget) (.single _ (.iffail_fail hcode.tail.head))

/-- Unary specialization `nstr s` (`table:unary`, `table:full_instrucsions:577`):
`[nstr s, iffail L]` (2 instructions) exactly realizes `PEGEval` for `!(str s)`. -/
theorem nstr_iffail_correct {NT : Type v} (G : PEGGrammar α NT) {base L pos : ℕ} {stk : List ℕ}
    {s : List α} (hcode : CodeContains code base [.nstr s, .iffail L]) :
    (∀ pos', PEGEval G input (.notPred (.str s)) pos (some pos') →
      (miniNezLTS code input).MTr ⟨base, pos, stk, true⟩ [.nstr s, .iffail L]
        ⟨base + 2, pos', stk, true⟩) ∧
    (PEGEval G input (.notPred (.str s)) pos none →
      (miniNezLTS code input).MTr ⟨base, pos, stk, true⟩ [.nstr s, .iffail L]
        ⟨L, pos, stk, false⟩) := by
  refine ⟨fun pos' h => ?_, fun h => ?_⟩
  · cases h with
    | notPred_ok hf =>
      exact .stepL (.nstr_ok hcode.head (pegEval_str_none_iff.mp hf))
        (.single _ (.iffail_ok hcode.tail.head))
  · cases h with
    | notPred_fail hs =>
      obtain ⟨hpref, _⟩ := pegEval_str_some_iff.mp hs
      exact .stepL (.nstr_fail hcode.head hpref) (.single _ (.iffail_fail hcode.tail.head))

/-- Unary specialization `ostr s` (`table:unary`, `table:full_instrucsions:579`):
the single instruction `[ostr s]` (0 stack usage) exactly realizes `PEGEval` for `(str s)?`. -/
theorem ostr_correct {NT : Type v} (G : PEGGrammar α NT) {base pos pos' : ℕ} {stk : List ℕ}
    {s : List α} (hcode : CodeContains code base [.ostr s]) :
    PEGEval G input (PEGExpr.opt (.str s)) pos (some pos') ↔
      (miniNezLTS code input).Tr ⟨base, pos, stk, true⟩ (.ostr s) ⟨base + 1, pos', stk, true⟩ := by
  constructor
  · intro h
    rcases pegEval_opt_iff.mp h with ⟨p₁, hs, hopt⟩ | ⟨hf, hopt⟩
    · cases hopt
      obtain ⟨hpref, rfl⟩ := pegEval_str_some_iff.mp hs
      exact .ostr_match hcode.head hpref
    · cases hopt
      exact .ostr_skip hcode.head (pegEval_str_none_iff.mp hf)
  · intro h
    cases h with
    | ostr_match _ hpref =>
      exact pegEval_opt_iff.mpr (Or.inl ⟨_, pegEval_str_some_iff.mpr ⟨hpref, rfl⟩, rfl⟩)
    | ostr_skip _ hnot =>
      exact pegEval_opt_iff.mpr (Or.inr ⟨pegEval_str_none_iff.mpr hnot, rfl⟩)

/-- Unary specialization `ocmap m` (`table:unary`, `table:full_instrucsions:581`):
the single instruction `[ocmap cs.toFinset]` (0 stack usage) exactly realizes `PEGEval` for
`(charClass cs)?`. -/
theorem ocmap_correct {NT : Type v} [DecidableEq α] (G : PEGGrammar α NT) {base pos pos' : ℕ}
    {stk : List ℕ} {cs : List α} (hcode : CodeContains code base [.ocmap cs.toFinset]) :
    PEGEval G input (PEGExpr.opt (.charClass cs)) pos (some pos') ↔
      (miniNezLTS code input).Tr ⟨base, pos, stk, true⟩ (.ocmap cs.toFinset)
        ⟨base + 1, pos', stk, true⟩ := by
  constructor
  · intro h
    rcases pegEval_opt_iff.mp h with ⟨p₁, hs, hopt⟩ | ⟨hf, hopt⟩
    · cases hopt
      obtain ⟨⟨c, hc, hget⟩, rfl⟩ := pegEval_charClass_some_iff.mp hs
      exact .ocmap_match hcode.head (List.mem_toFinset.mpr hc) hget
    · cases hopt
      have hnone := pegEval_charClass_none_iff.mp hf
      exact .ocmap_skip hcode.head fun c hc => hnone c (List.mem_toFinset.mp hc)
  · intro h
    cases h with
    | ocmap_match _ hc hget =>
      exact pegEval_opt_iff.mpr
        (Or.inl ⟨_, pegEval_charClass_some_iff.mpr ⟨⟨_, List.mem_toFinset.mp hc, hget⟩, rfl⟩, rfl⟩)
    | ocmap_skip _ hnone =>
      exact pegEval_opt_iff.mpr
        (Or.inr ⟨pegEval_charClass_none_iff.mpr fun c hc => hnone c (List.mem_toFinset.mpr hc),
          rfl⟩)

/-- Unary specialization `rcmap m` (`table:unary`, `table:full_instrucsions:583`):
the single instruction `[rcmap cs.toFinset]` (0 stack usage regardless of input length!)
exactly realizes greedy zero-or-more repetition `PEGStarEval G input (charClass cs)`. -/
theorem rcmap_correct {NT : Type v} [DecidableEq α] (G : PEGGrammar α NT) {base pos pos' : ℕ}
    {stk : List ℕ} {cs : List α} (hcode : CodeContains code base [.rcmap cs.toFinset]) :
    PEGStarEval G input (PEGExpr.charClass cs) pos pos' ↔
      (miniNezLTS code input).Tr ⟨base, pos, stk, true⟩ (.rcmap cs.toFinset)
        ⟨base + 1, pos', stk, true⟩ := by
  constructor
  · intro h
    exact .rcmap hcode.head ((isMaxClassRun_iff_pegStarEval_charClass G input cs pos pos').mpr h)
  · intro h
    cases h with
    | rcmap _ hrun => exact (isMaxClassRun_iff_pegStarEval_charClass G input cs pos pos').mp hrun

end MiniNezProps

/-! ### Formalization Note Counterexample for Figure `fig:specialization_sample` -/

/-- Verbatim unspecialized left-hand instruction sequence from Figure `fig:specialization_sample`
(`main.tex:450-468`), which omits `pop()` between `peek()` (line 457) and `fail()` (line 458)
and appends a trailing `nop()` (line 463). -/
def literalSpecSampleLHS {α : Type u} (c : α) (failLabel : ℕ) : List (CoreInstr α) :=
  [.push, .char c, .iffail 6, .peek, .fail, .jump failLabel, .peek, .pop, .succ, .nop]

/-- Counterexample for Figure `fig:specialization_sample` (`main.tex:450-468`): because `pop()`
is omitted before `fail()` on `main.tex:457-458`, whenever `input[pos]? = some c` the literal
unspecialized LHS jumps to `failLabel` with stack `pos :: stk` (leaking 1 stack word,
`stack.length = stk.length + 1 ≠ stk.length`), unlike the sound `compileExpr` output of
Figure `fig:convert` (`main.tex:394-402`) and `[nchar c, iffail failLabel]`. -/
theorem specialization_sample_literal_lhs_leaks_stack {α : Type u} (c : α) (failLabel pos : ℕ)
    (stk : List ℕ) (input : List α) (hmatch : input[pos]? = some c) :
    (coreLTS (literalSpecSampleLHS c failLabel) input).MTr
      ⟨0, pos, stk, true⟩
      [.push, .char c, .iffail 6, .peek, .fail, .jump failLabel]
      ⟨failLabel, pos, pos :: stk, false⟩ ∧
    (pos :: stk).length = stk.length + 1 := by
  refine ⟨?_, by simp⟩
  exact (CoreStep.push rfl).stepL
    ((CoreStep.char_ok rfl hmatch).stepL
      ((CoreStep.iffail_ok rfl).stepL
        ((CoreStep.peek rfl).stepL
          ((CoreStep.fail rfl).stepL
            (CoreStep.jump rfl).single_mtr))))

/-! ### Fixed-Length 2-Byte Instruction Layout (Section 4.3, `main.tex:537-539`) -/

/-- All 20 opcodes of MiniNez (`table:full_instrucsions`, `main.tex:541-591`). -/
inductive MiniNezOpcode : Type
  /-- Opcode 0: `nop`. -/
  | nop
  /-- Opcode 1: `succ`. -/
  | succ
  /-- Opcode 2: `fail`. -/
  | fail
  /-- Opcode 3: `char`. -/
  | char
  /-- Opcode 4: `any`. -/
  | any
  /-- Opcode 5: `jump`. -/
  | jump
  /-- Opcode 6: `iffail`. -/
  | iffail
  /-- Opcode 7: `call`. -/
  | call
  /-- Opcode 8: `ret`. -/
  | ret
  /-- Opcode 9: `push`. -/
  | push
  /-- Opcode 10: `pop`. -/
  | pop
  /-- Opcode 11: `peek`. -/
  | peek
  /-- Opcode 12: `str`. -/
  | str
  /-- Opcode 13: `cmap`. -/
  | cmap
  /-- Opcode 14: `nchar`. -/
  | nchar
  /-- Opcode 15: `nstr`. -/
  | nstr
  /-- Opcode 16: `ostr`. -/
  | ostr
  /-- Opcode 17: `ocmap`. -/
  | ocmap
  /-- Opcode 18: `rcmap`. -/
  | rcmap
  /-- Opcode 19: `peekpop`. -/
  | peekpop
  deriving DecidableEq, Repr

/-- Exact finite enumeration of all 20 MiniNez opcodes. -/
def MiniNezOpcode.allList : List MiniNezOpcode :=
  [.nop, .succ, .fail, .char, .any, .jump, .iffail, .call, .ret, .push,
   .pop, .peek, .str, .cmap, .nchar, .nstr, .ostr, .ocmap, .rcmap, .peekpop]

instance : Fintype MiniNezOpcode where
  elems := MiniNezOpcode.allList.toFinset
  complete x := by cases x <;> decide

/-- MiniNez has exactly 20 opcodes (`main.tex:537`, `table:full_instrucsions`). -/
theorem card_miniNezOpcode : Fintype.card MiniNezOpcode = 20 := by decide

/-- 5-bit opcode encoding (`main.tex:539`). -/
def MiniNezOpcode.toBitVec5 : MiniNezOpcode → BitVec 5
  | .nop => 0#5
  | .succ => 1#5
  | .fail => 2#5
  | .char => 3#5
  | .any => 4#5
  | .jump => 5#5
  | .iffail => 6#5
  | .call => 7#5
  | .ret => 8#5
  | .push => 9#5
  | .pop => 10#5
  | .peek => 11#5
  | .str => 12#5
  | .cmap => 13#5
  | .nchar => 14#5
  | .nstr => 15#5
  | .ostr => 16#5
  | .ocmap => 17#5
  | .rcmap => 18#5
  | .peekpop => 19#5

/-- Decoder from a 5-bit opcode field back to `Option MiniNezOpcode`. -/
def MiniNezOpcode.ofBitVec5 (b : BitVec 5) : Option MiniNezOpcode :=
  match b.toNat with
  | 0 => some .nop
  | 1 => some .succ
  | 2 => some .fail
  | 3 => some .char
  | 4 => some .any
  | 5 => some .jump
  | 6 => some .iffail
  | 7 => some .call
  | 8 => some .ret
  | 9 => some .push
  | 10 => some .pop
  | 11 => some .peek
  | 12 => some .str
  | 13 => some .cmap
  | 14 => some .nchar
  | 15 => some .nstr
  | 16 => some .ostr
  | 17 => some .ocmap
  | 18 => some .rcmap
  | 19 => some .peekpop
  | _ => none

/-- 5-bit opcode encoding round-trips losslessly. -/
theorem MiniNezOpcode.ofBitVec5_toBitVec5 (op : MiniNezOpcode) :
    MiniNezOpcode.ofBitVec5 op.toBitVec5 = some op := by
  cases op <;> rfl

/-- Fixed-length 2-byte (16-bit) MiniNez instruction encoding combining a 5-bit opcode in the
high 5 bits and an 11-bit argument in the low 11 bits (`main.tex:539`). -/
def encodeWord (op : MiniNezOpcode) (arg : BitVec 11) : BitVec 16 :=
  BitVec.ofNat 16 (op.toBitVec5.toNat * 2 ^ 11 + arg.toNat)

/-- Decoder splitting a 2-byte (16-bit) MiniNez instruction word into its 5-bit opcode and
11-bit argument (`main.tex:539`). -/
def decodeWord (w : BitVec 16) : Option (MiniNezOpcode × BitVec 11) :=
  let opBits : BitVec 5 := BitVec.ofNat 5 (w.toNat / 2 ^ 11)
  let argBits : BitVec 11 := BitVec.ofNat 11 (w.toNat % 2 ^ 11)
  (MiniNezOpcode.ofBitVec5 opBits).map fun op => (op, argBits)

/-- Every `(MiniNezOpcode, BitVec 11)` instruction packs losslessly into 2 bytes (`BitVec 16`)
(`main.tex:539`). -/
theorem decodeWord_encodeWord (op : MiniNezOpcode) (arg : BitVec 11) :
    decodeWord (encodeWord op arg) = some (op, arg) := by
  have hop_lt : op.toBitVec5.toNat < 2 ^ 5 := op.toBitVec5.isLt
  have harg_lt : arg.toNat < 2 ^ 11 := arg.isLt
  have hbound : op.toBitVec5.toNat * 2 ^ 11 + arg.toNat < 2 ^ 16 := by omega
  have hw : (encodeWord op arg).toNat = op.toBitVec5.toNat * 2 ^ 11 + arg.toNat := by
    simp only [encodeWord, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hbound
  have hdiv : (encodeWord op arg).toNat / 2 ^ 11 = op.toBitVec5.toNat := by
    rw [hw]
    omega
  have hmod : (encodeWord op arg).toNat % 2 ^ 11 = arg.toNat := by
    rw [hw]
    omega
  have hop_eq : BitVec.ofNat 5 ((encodeWord op arg).toNat / 2 ^ 11) = op.toBitVec5 := by
    apply BitVec.eq_of_toNat_eq
    rw [hdiv, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hop_lt
  have harg_eq : BitVec.ofNat 11 ((encodeWord op arg).toNat % 2 ^ 11) = arg := by
    apply BitVec.eq_of_toNat_eq
    rw [hmod, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt harg_lt
  simp only [decodeWord, hop_eq, harg_eq, MiniNezOpcode.ofBitVec5_toBitVec5, Option.map_some]

end Papers.arxiv_1511_03406

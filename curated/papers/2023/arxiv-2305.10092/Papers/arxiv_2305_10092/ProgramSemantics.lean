module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joachim Bard, Swen Jacobs, Yakir Vizel,
   "Automatic and Incremental Repair for Speculative Information Leaks", arXiv:2305.10092,
   https://arxiv.org/abs/2305.10092. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_10092.TransitionSystem

/-!
# Standard Program Semantics and Constant-Time Security

This module formalizes Section 2.2 (`sec:program_semantics`, `main.tex:539-604`) and
Section 3.1 (`main.tex:622-678`) of Bard, Jacobs, and Vizel, "Automatic and Incremental
Repair for Speculative Information Leaks" (`arXiv:2305.10092`).

## Main definitions

- `PC`: program counter domain `Loc ∪ {⊥}` (`main.tex:549-550`).
- `Instruction`: low-level program instructions (`condBranch`, `uncond`, `assume`, `assert`,
  `main.tex:541-580`).
- `ProgramState`, `Program`: dependent variable valuations with a distinguished program counter,
  and symbolic programs assigning an instruction to every program location.
- `Program.tau`, `Program.tauBot`, `Program.tr`, `Program.toTransitionSystem`, `Program.bad`:
  standard transition system semantics `M = ⟨X, Init, Tr⟩` and bad states `pc = ⊥`
  (`main.tex:552-594`).
- `ThreatModel`, `LowEquiv`, `StateIndistinguishable`, `Program.IsConstantTimeSecure`:
  threat models parameterized by vulnerable instructions `VInst ⊆ P` and Constant-Time Security
  (Definition 1, `def:security`, `main.tex:651-658`).

## Main results

- `Program.tr_total`, `Program.tr_deterministic`: totality and determinism of standard program
  semantics (`main.tex:397, 414-416, 585`).
- `Program.remark_tr_inst_step`, `Program.remark_tr_inst_assertion_violation`: Remark 1
  (`cor:tr_inst`, `main.tex:596-604`).
- `Program.IsConstantTimeSecure.omega`, `Program.IsConstantTimeSecure.mono_vinst`:
  infinite-execution consequence and threat-model monotonicity of Constant-Time Security.
-/

public section

namespace Papers.arxiv_2305_10092

universe u v w z

/-- Program counter values `Loc ∪ {⊥}` (`main.tex:549-550`). -/
inductive PC (Loc : Type w) : Type w where
  /-- Program counter pointing to instruction `i ∈ P`. -/
  | inst (i : Loc)
  /-- Error / assertion-failure sentinel `⊥`. -/
  | bot
  deriving DecidableEq

/-- A dependent valuation of program variables `X \ {pc}` (`main.tex:385-388`). -/
abbrev Valuation (Var : Type u) (SortOf : Var → Type v) : Type (max u v) :=
  (x : Var) → SortOf x

/-- Low-level program instructions (`main.tex:541-580`). Every instruction induces a deterministic
state update function in standard semantics. -/
inductive Instruction (Var : Type u) (SortOf : Var → Type v) (Loc : Type w) :
    Type (max u v w) where
  /-- Conditional branch `i ∈ C`: tests `cond`, sets `pc'` to `thenTarget` or `elseTarget`,
      and leaves all other variables unchanged (`main.tex:552-557`). -/
  | condBranch
      (cond : Valuation Var SortOf → Prop)
      (thenTarget elseTarget : Valuation Var SortOf → Loc)
  /-- Unconditional instruction (arithmetic, load, store, unconditional jump): updates variables
      via `update` and program counter via `next` (`main.tex:559-564`). -/
  | uncond
      (update : Valuation Var SortOf → Valuation Var SortOf)
      (next : Valuation Var SortOf → Loc)
  /-- Verification `assume(cond)`: advances to `next` if `cond` holds, otherwise stutters at `pc`
      (`main.tex:569-576`). -/
  | assume
      (cond : Valuation Var SortOf → Prop)
      (next : Valuation Var SortOf → Loc)
  /-- Verification `assert(cond)`: advances to `next` if `cond` holds, otherwise sets `pc' = ⊥`
      (`main.tex:576-584`). -/
  | assert
      (cond : Valuation Var SortOf → Prop)
      (next : Valuation Var SortOf → Loc)

namespace Instruction

variable {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}

/-- True iff the instruction is a conditional branch (`i ∈ C`, `main.tex:566-567`). -/
@[expose]
def isCondBranch : Instruction Var SortOf Loc → Prop
  | .condBranch _ _ _ => True
  | _ => False

/-- True iff the instruction is an explicit `assert` verification instruction. -/
@[expose]
def isAssert : Instruction Var SortOf Loc → Prop
  | .assert _ _ => True
  | _ => False

/-- A conditional branch is not an `assert` instruction. -/
@[simp]
theorem isAssert_condBranch (c : Valuation Var SortOf → Prop)
    (t e : Valuation Var SortOf → Loc) : ¬ (Instruction.condBranch c t e).isAssert :=
  not_false

/-- An unconditional instruction is not an `assert` instruction. -/
@[simp]
theorem isAssert_uncond (u : Valuation Var SortOf → Valuation Var SortOf)
    (n : Valuation Var SortOf → Loc) : ¬ (Instruction.uncond u n).isAssert :=
  not_false

/-- An `assume` instruction is not an `assert` instruction. -/
@[simp]
theorem isAssert_assume (c : Valuation Var SortOf → Prop)
    (n : Valuation Var SortOf → Loc) : ¬ (Instruction.assume c n).isAssert :=
  not_false

/-- An `assert` instruction satisfies `isAssert`. -/
@[simp]
theorem isAssert_assert (c : Valuation Var SortOf → Prop)
    (n : Valuation Var SortOf → Loc) : (Instruction.assert c n).isAssert :=
  trivial

end Instruction

/-- A state of a standard program transition system `M`: a valuation of non-`pc` program variables
together with the program counter `pc ∈ Loc ∪ {⊥}`. -/
@[ext]
structure ProgramState (Var : Type u) (SortOf : Var → Type v) (Loc : Type w) :
    Type (max u v w) where
  /-- Valuation of all program variables other than `pc`. -/
  vars : Valuation Var SortOf
  /-- Program counter `pc`. -/
  pc : PC Loc

/-- A low-level program `P` with initial states `init` and an instruction assigned to each location
`i : Loc`. -/
@[ext]
structure Program (Var : Type u) (SortOf : Var → Type v) (Loc : Type w) :
    Type (max u v w) where
  /-- Initial-state predicate `Init(X)`. -/
  init : Set (ProgramState Var SortOf Loc)
  /-- Instruction map associating each location `i ∈ P` to its instruction. -/
  instr : Loc → Instruction Var SortOf Loc

namespace Program

variable {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}

/-- The set `C ⊆ P` of conditional branch instructions (`main.tex:566-567`). -/
def condSet (P : Program Var SortOf Loc) : Set Loc :=
  { i | (P.instr i).isCondBranch }

/-- The post-state relation induced by executing instruction `i` from a state at `pc = i`. -/
@[expose]
def instStep (P : Program Var SortOf Loc) (i : Loc)
    (s s' : ProgramState Var SortOf Loc) : Prop :=
  match P.instr i with
  | .condBranch cond thenTarget elseTarget =>
      s'.vars = s.vars ∧
        ((cond s.vars ∧ s'.pc = .inst (thenTarget s.vars)) ∨
          (¬ cond s.vars ∧ s'.pc = .inst (elseTarget s.vars)))
  | .uncond update next =>
      s'.vars = update s.vars ∧ s'.pc = .inst (next s.vars)
  | .assume cond next =>
      s'.vars = s.vars ∧
        ((cond s.vars ∧ s'.pc = .inst (next s.vars)) ∨
          (¬ cond s.vars ∧ s'.pc = .inst i))
  | .assert cond next =>
      s'.vars = s.vars ∧
        ((cond s.vars ∧ s'.pc = .inst (next s.vars)) ∨
          (¬ cond s.vars ∧ s'.pc = .bot))

/-- Symbolic transition formula `τ_i(X, X') := pc = i → φ_i(X, X')` for instruction `i ∈ P`
(`main.tex:554, 560, 572, 579`). -/
@[expose]
def tau (P : Program Var SortOf Loc) (i : Loc)
    (s s' : ProgramState Var SortOf Loc) : Prop :=
  s.pc = .inst i → P.instStep i s s'

/-- Stuttering formula `τ_⊥(X, X') := pc = ⊥ → id(X)` (`main.tex:588`). -/
@[expose]
def tauBot (s s' : ProgramState Var SortOf Loc) : Prop :=
  s.pc = .bot → s' = s

/-- Standard transition relation `Tr(X, X') := (⋀_{i ∈ P} τ_i(X, X')) ∧ τ_⊥(X, X')`
(`main.tex:593`). -/
@[expose]
def tr (P : Program Var SortOf Loc) (s s' : ProgramState Var SortOf Loc) : Prop :=
  (∀ i : Loc, P.tau i s s') ∧ tauBot s s'

/-- Standard transition system `M = ⟨X, Init, Tr⟩` of a program `P` (`main.tex:594`). -/
@[expose]
def toTransitionSystem (P : Program Var SortOf Loc) :
    TransitionSystem (ProgramState Var SortOf Loc) :=
  TransitionSystem.ofRel P.init P.tr

/-- Initial states of `P.toTransitionSystem` are `P.init`. -/
@[simp]
theorem init_toTransitionSystem (P : Program Var SortOf Loc) :
    P.toTransitionSystem.init = P.init := rfl

/-- Transitions of `P.toTransitionSystem` coincide with `P.tr`. -/
@[simp]
theorem tr_toTransitionSystem (P : Program Var SortOf Loc)
    (s s' : ProgramState Var SortOf Loc) :
    P.toTransitionSystem.tr s s' ↔ P.tr s s' :=
  TransitionSystem.tr_ofRel P.init P.tr s s'

/-- Bad-state predicate `Bad(X) := (pc = ⊥)` (`main.tex:594`). -/
@[expose]
def bad (s : ProgramState Var SortOf Loc) : Prop :=
  s.pc = .bot

/-- A standard program state is bad iff its program counter is `⊥`. -/
@[simp]
theorem bad_iff {s : ProgramState Var SortOf Loc} : Program.bad s ↔ s.pc = .bot :=
  Iff.rfl

/-- Characterization of `Program.instStep` for a conditional branch instruction. -/
theorem instStep_condBranch {P : Program Var SortOf Loc} {i : Loc}
    {cond : Valuation Var SortOf → Prop} {t e : Valuation Var SortOf → Loc}
    (hi : P.instr i = .condBranch cond t e) {s s' : ProgramState Var SortOf Loc} :
    P.instStep i s s' ↔
      s'.vars = s.vars ∧
        ((cond s.vars ∧ s'.pc = .inst (t s.vars)) ∨
          (¬ cond s.vars ∧ s'.pc = .inst (e s.vars))) := by
  simp [instStep, hi]

/-- Characterization of `Program.instStep` for an unconditional instruction. -/
theorem instStep_uncond {P : Program Var SortOf Loc} {i : Loc}
    {upd : Valuation Var SortOf → Valuation Var SortOf} {nxt : Valuation Var SortOf → Loc}
    (hi : P.instr i = .uncond upd nxt) {s s' : ProgramState Var SortOf Loc} :
    P.instStep i s s' ↔ s'.vars = upd s.vars ∧ s'.pc = .inst (nxt s.vars) := by
  simp [instStep, hi]

/-- Characterization of `Program.instStep` for an `assume` instruction. -/
theorem instStep_assume {P : Program Var SortOf Loc} {i : Loc}
    {cond : Valuation Var SortOf → Prop} {nxt : Valuation Var SortOf → Loc}
    (hi : P.instr i = .assume cond nxt) {s s' : ProgramState Var SortOf Loc} :
    P.instStep i s s' ↔
      s'.vars = s.vars ∧
        ((cond s.vars ∧ s'.pc = .inst (nxt s.vars)) ∨
          (¬ cond s.vars ∧ s'.pc = .inst i)) := by
  simp [instStep, hi]

/-- Characterization of `Program.instStep` for an `assert` instruction. -/
theorem instStep_assert {P : Program Var SortOf Loc} {i : Loc}
    {cond : Valuation Var SortOf → Prop} {nxt : Valuation Var SortOf → Loc}
    (hi : P.instr i = .assert cond nxt) {s s' : ProgramState Var SortOf Loc} :
    P.instStep i s s' ↔
      s'.vars = s.vars ∧
        ((cond s.vars ∧ s'.pc = .inst (nxt s.vars)) ∨
          (¬ cond s.vars ∧ s'.pc = .bot)) := by
  simp [instStep, hi]

/-- When `s.pc = .inst i`, `P.tr s s'` holds iff `P.instStep i s s'`. -/
theorem tr_iff_instStep {P : Program Var SortOf Loc} {i : Loc}
    {s s' : ProgramState Var SortOf Loc} (hpc : s.pc = .inst i) :
    P.tr s s' ↔ P.instStep i s s' := by
  constructor
  · intro h
    exact h.1 i hpc
  · intro h
    refine ⟨fun j hj ↦ ?_, fun hbot ↦ by rw [hpc] at hbot; cases hbot⟩
    rw [hpc] at hj
    cases hj
    exact h

/-- When `s.pc = .bot`, `P.tr s s'` holds iff `s' = s`. -/
theorem tr_iff_eq_of_bot {P : Program Var SortOf Loc}
    {s s' : ProgramState Var SortOf Loc} (hpc : s.pc = .bot) :
    P.tr s s' ↔ s' = s := by
  constructor
  · intro h
    exact h.2 hpc
  · rintro rfl
    exact ⟨fun j hj ↦ (by rw [hpc] at hj; cases hj), fun _ ↦ rfl⟩

/-- Every `instStep` is total. -/
theorem instStep_total (P : Program Var SortOf Loc) (i : Loc)
    (s : ProgramState Var SortOf Loc) : ∃ s', P.instStep i s s' := by
  classical
  cases h : P.instr i with
  | condBranch cond t e =>
    by_cases hc : cond s.vars
    · exact ⟨⟨s.vars, .inst (t s.vars)⟩, by simp [instStep, h, hc]⟩
    · exact ⟨⟨s.vars, .inst (e s.vars)⟩, by simp [instStep, h, hc]⟩
  | uncond upd nxt =>
    exact ⟨⟨upd s.vars, .inst (nxt s.vars)⟩, by simp [instStep, h]⟩
  | assume cond nxt =>
    by_cases hc : cond s.vars
    · exact ⟨⟨s.vars, .inst (nxt s.vars)⟩, by simp [instStep, h, hc]⟩
    · exact ⟨⟨s.vars, .inst i⟩, by simp [instStep, h, hc]⟩
  | assert cond nxt =>
    by_cases hc : cond s.vars
    · exact ⟨⟨s.vars, .inst (nxt s.vars)⟩, by simp [instStep, h, hc]⟩
    · exact ⟨⟨s.vars, .bot⟩, by simp [instStep, h, hc]⟩

/-- Every `instStep` is deterministic (a state update function, `main.tex:414-416`). -/
theorem instStep_deterministic {P : Program Var SortOf Loc} {i : Loc}
    {s s₁ s₂ : ProgramState Var SortOf Loc}
    (h₁ : P.instStep i s s₁) (h₂ : P.instStep i s s₂) : s₁ = s₂ := by
  cases h : P.instr i with
  | condBranch cond t e =>
    simp only [instStep, h] at h₁ h₂
    ext
    · rw [h₁.1, h₂.1]
    · rcases h₁.2 with ⟨hc₁, hp₁⟩ | ⟨hnc₁, hp₁⟩ <;>
        rcases h₂.2 with ⟨hc₂, hp₂⟩ | ⟨hnc₂, hp₂⟩
      · rw [hp₁, hp₂]
      · exact absurd hc₁ hnc₂
      · exact absurd hc₂ hnc₁
      · rw [hp₁, hp₂]
  | uncond upd nxt =>
    simp only [instStep, h] at h₁ h₂
    ext
    · rw [h₁.1, h₂.1]
    · rw [h₁.2, h₂.2]
  | assume cond nxt =>
    simp only [instStep, h] at h₁ h₂
    ext
    · rw [h₁.1, h₂.1]
    · rcases h₁.2 with ⟨hc₁, hp₁⟩ | ⟨hnc₁, hp₁⟩ <;>
        rcases h₂.2 with ⟨hc₂, hp₂⟩ | ⟨hnc₂, hp₂⟩
      · rw [hp₁, hp₂]
      · exact absurd hc₁ hnc₂
      · exact absurd hc₂ hnc₁
      · rw [hp₁, hp₂]
  | assert cond nxt =>
    simp only [instStep, h] at h₁ h₂
    ext
    · rw [h₁.1, h₂.1]
    · rcases h₁.2 with ⟨hc₁, hp₁⟩ | ⟨hnc₁, hp₁⟩ <;>
        rcases h₂.2 with ⟨hc₂, hp₂⟩ | ⟨hnc₂, hp₂⟩
      · rw [hp₁, hp₂]
      · exact absurd hc₁ hnc₂
      · exact absurd hc₂ hnc₁
      · rw [hp₁, hp₂]

/-- The standard program transition relation `Tr` is total (`main.tex:397, 585`). -/
theorem tr_total (P : Program Var SortOf Loc) (s : ProgramState Var SortOf Loc) :
    ∃ s', P.tr s s' := by
  cases hpc : s.pc with
  | inst i =>
    obtain ⟨s', hs'⟩ := P.instStep_total i s
    exact ⟨s', (P.tr_iff_instStep hpc).mpr hs'⟩
  | bot =>
    exact ⟨s, (P.tr_iff_eq_of_bot hpc).mpr rfl⟩

/-- The standard program transition relation `Tr` is deterministic. -/
theorem tr_deterministic {P : Program Var SortOf Loc}
    {s s₁ s₂ : ProgramState Var SortOf Loc} (h₁ : P.tr s s₁) (h₂ : P.tr s s₂) :
    s₁ = s₂ := by
  cases hpc : s.pc with
  | inst i =>
    exact P.instStep_deterministic
      ((P.tr_iff_instStep hpc).mp h₁) ((P.tr_iff_instStep hpc).mp h₂)
  | bot =>
    rw [(P.tr_iff_eq_of_bot hpc).mp h₁, (P.tr_iff_eq_of_bot hpc).mp h₂]

/-- An instruction `i ∈ P` is actively executed in a finite path `π` (`i ∈ π`,
Remark 1, `cor:tr_inst`, `main.tex:600-602`). -/
def ExecutesIn (P : Program Var SortOf Loc) (i : Loc)
    (π : List (ProgramState Var SortOf Loc)) : Prop :=
  ∃ (j : ℕ) (hj : j + 1 < π.length), π[j].pc = .inst i ∧ P.tau i π[j] π[j + 1]

/-- An assertion violation occurs at instruction `i` in state `s`: `P.instr i` is an `assert`
instruction whose condition fails at `s`. -/
def IsAssertionViolationAt (P : Program Var SortOf Loc) (i : Loc)
    (s : ProgramState Var SortOf Loc) : Prop :=
  ∃ cond next, P.instr i = .assert cond next ∧ s.pc = .inst i ∧ ¬ cond s.vars

/-- Remark 1 (`cor:tr_inst`, `main.tex:596-602`), step decomposition: at every transition step
`j` of an execution of `M`, either a unique instruction `i ∈ P` is actively executed (when
`pc ≠ ⊥`), or `pc = ⊥` and the transition stutters via `τ_⊥`. -/
theorem remark_tr_inst_step {P : Program Var SortOf Loc}
    {π : List (ProgramState Var SortOf Loc)} (hex : P.toTransitionSystem.IsExecution π)
    {j : ℕ} (hj : j + 1 < π.length) :
    (π[j].pc ≠ .bot → ∃! i : Loc, π[j].pc = .inst i ∧ P.tau i π[j] π[j + 1]) ∧
    (π[j].pc = .bot → π[j + 1] = π[j]) := by
  have hpath := (TransitionSystem.isPath_iff_index.mp hex.isPath).2 j hj
  rw [toTransitionSystem, TransitionSystem.tr_ofRel] at hpath
  constructor
  · intro hne
    cases hpc : π[j].pc with
    | bot => exact absurd hpc hne
    | inst i =>
      refine ⟨i, ⟨rfl, hpath.1 i⟩, fun i' ⟨hi', _⟩ ↦ ?_⟩
      cases hi'
      rfl
  · intro hbot
    exact hpath.2 hbot

/-- Remark 1 (`cor:tr_inst`, `main.tex:602-603`), assertion violation: if an execution starts at
a non-`⊥` state and ends in `Bad` (`pc = ⊥`), then some step executes a failing `assert`
instruction in `P`. -/
theorem remark_tr_inst_assertion_violation {P : Program Var SortOf Loc}
    {π : List (ProgramState Var SortOf Loc)} (hex : P.toTransitionSystem.IsExecution π)
    (hinit : (π.head hex.ne_nil).pc ≠ .bot) (hbad : bad (π.getLast hex.ne_nil)) :
    ∃ (j : ℕ) (hj : j + 1 < π.length) (i : Loc),
      P.IsAssertionViolationAt i π[j] ∧ π[j + 1].pc = .bot := by
  have hpath := TransitionSystem.isPath_iff_index.mp hex.isPath
  have h0 : π[0].pc ≠ .bot := by
    rwa [← List.head_eq_getElem hex.ne_nil]
  have hlast : π[π.length - 1].pc = .bot := by
    rw [← List.getLast_eq_getElem hex.ne_nil]
    exact hbad
  classical
  have hex_bot : ∃ k : ℕ, ∃ hk : k < π.length, π[k].pc = .bot :=
    ⟨π.length - 1, by omega, hlast⟩
  let r := Nat.find hex_bot
  have hr_spec : ∃ hr : r < π.length, π[r].pc = .bot := Nat.find_spec hex_bot
  rcases hr_spec with ⟨hr_lt, hr_bot⟩
  have hr_pos : 0 < r := by
    by_contra h0r
    have hr0 : r = 0 := by omega
    simp only [hr0] at hr_bot
    exact h0 hr_bot
  have hprev_ne : π[r - 1].pc ≠ .bot := by
    intro hprev
    have hlt : r - 1 < r := by omega
    exact Nat.find_min hex_bot hlt ⟨by omega, hprev⟩
  have htr_step : P.tr π[r - 1] π[r] := by
    have hstep := hpath.2 (r - 1) (by omega)
    rw [toTransitionSystem, TransitionSystem.tr_ofRel] at hstep
    have hidx : r - 1 + 1 = r := by omega
    simpa only [hidx] using hstep
  cases hpc : π[r - 1].pc with
  | bot => exact absurd hpc hprev_ne
  | inst i =>
    have hstep_i := (P.tr_iff_instStep hpc).mp htr_step
    cases hinstr : P.instr i with
    | condBranch cond t e =>
      simp only [instStep, hinstr] at hstep_i
      rcases hstep_i.2 with ⟨_, hp⟩ | ⟨_, hp⟩ <;> rw [hr_bot] at hp <;> cases hp
    | uncond upd nxt =>
      simp only [instStep, hinstr] at hstep_i
      have hp := hstep_i.2
      rw [hr_bot] at hp
      cases hp
    | assume cond nxt =>
      simp only [instStep, hinstr] at hstep_i
      rcases hstep_i.2 with ⟨_, hp⟩ | ⟨_, hp⟩ <;> rw [hr_bot] at hp <;> cases hp
    | assert cond nxt =>
      simp only [instStep, hinstr] at hstep_i
      rcases hstep_i.2 with ⟨_, hp⟩ | ⟨hnc, _⟩
      · rw [hr_bot] at hp
        cases hp
      · refine ⟨r - 1, by omega, i, ⟨cond, nxt, hinstr, hpc, hnc⟩, ?_⟩
        have hidx : r - 1 + 1 = r := by omega
        simpa only [hidx] using hr_bot

end Program

/-!
## Threat Models and Constant-Time Security (Section 3.1, Definition 1, `def:security`)
-/

/-- A threat model specifying the set `vinst ⊆ P` of vulnerable memory instructions (`VInst`) and
the attacker-observable memory-access value `memObs i vars` leaked when instruction `i ∈ vinst`
executes (`main.tex:660-677`). -/
@[ext]
structure ThreatModel (Var : Type u) (SortOf : Var → Type v) (Loc : Type w) (Obs : Type z) :
    Type (max u v w z) where
  /-- Set `VInst ⊆ P` of vulnerable memory instructions. -/
  vinst : Set Loc
  /-- Attacker-observable side-channel output (e.g., accessed memory address) at instruction `i`. -/
  memObs : Loc → Valuation Var SortOf → Obs

/-- Low-security equivalence with respect to high-security variables `H ⊆ X` (`L = X \ H`,
`main.tex:652-657`): two variable valuations agree on every low-security variable `x ∉ H`. -/
def LowEquiv {Var : Type u} {SortOf : Var → Type v} (H : Set Var)
    (v₁ v₂ : Valuation Var SortOf) : Prop :=
  ∀ x, x ∉ H → v₁ x = v₂ x

/-- Pointwise characterization of `LowEquiv`. -/
theorem lowEquiv_iff {Var : Type u} {SortOf : Var → Type v} {H : Set Var}
    {v₁ v₂ : Valuation Var SortOf} :
    LowEquiv H v₁ v₂ ↔ ∀ x, x ∉ H → v₁ x = v₂ x :=
  Iff.rfl

/-- Two standard program states are indistinguishable to an attacker under threat model `tm` if
they agree on control flow (`pc`) and on memory-access observations at every vulnerable
instruction `i ∈ tm.vinst` (`main.tex:660-663`). -/
def StateIndistinguishable {Var : Type u} {SortOf : Var → Type v} {Loc : Type w} {Obs : Type z}
    (tm : ThreatModel Var SortOf Loc Obs) (s₁ s₂ : ProgramState Var SortOf Loc) : Prop :=
  s₁.pc = s₂.pc ∧
    ∀ i, s₁.pc = .inst i → i ∈ tm.vinst → tm.memObs i s₁.vars = tm.memObs i s₂.vars

/-- Characterization of `StateIndistinguishable` in terms of `pc` and `memObs`. -/
theorem stateIndistinguishable_iff {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
    {Obs : Type z} {tm : ThreatModel Var SortOf Loc Obs}
    {s₁ s₂ : ProgramState Var SortOf Loc} :
    StateIndistinguishable tm s₁ s₂ ↔
      s₁.pc = s₂.pc ∧
        ∀ i, s₁.pc = .inst i → i ∈ tm.vinst → tm.memObs i s₁.vars = tm.memObs i s₂.vars :=
  Iff.rfl

/-- Indistinguishable states have equal program counters. -/
theorem StateIndistinguishable.pc_eq {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
    {Obs : Type z} {tm : ThreatModel Var SortOf Loc Obs}
    {s₁ s₂ : ProgramState Var SortOf Loc} (h : StateIndistinguishable tm s₁ s₂) :
    s₁.pc = s₂.pc := h.1

/-- Indistinguishable states at a vulnerable instruction `i ∈ tm.vinst` emit equal memory
observations. -/
theorem StateIndistinguishable.memObs_eq {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
    {Obs : Type z} {tm : ThreatModel Var SortOf Loc Obs}
    {s₁ s₂ : ProgramState Var SortOf Loc} (h : StateIndistinguishable tm s₁ s₂)
    {i : Loc} (hpc : s₁.pc = .inst i) (hi : i ∈ tm.vinst) :
    tm.memObs i s₁.vars = tm.memObs i s₂.vars := h.2 i hpc hi

/-- `StateIndistinguishable` is reflexive. -/
theorem StateIndistinguishable.refl {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
    {Obs : Type z} (tm : ThreatModel Var SortOf Loc Obs) (s : ProgramState Var SortOf Loc) :
    StateIndistinguishable tm s s :=
  ⟨rfl, fun _ _ _ ↦ rfl⟩

/-- `StateIndistinguishable` is symmetric. -/
theorem StateIndistinguishable.symm {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
    {Obs : Type z} {tm : ThreatModel Var SortOf Loc Obs}
    {s₁ s₂ : ProgramState Var SortOf Loc} (h : StateIndistinguishable tm s₁ s₂) :
    StateIndistinguishable tm s₂ s₁ :=
  ⟨h.1.symm, fun i hpc hi ↦ (h.2 i (h.1.trans hpc) hi).symm⟩

/-- `StateIndistinguishable` is transitive. -/
theorem StateIndistinguishable.trans {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
    {Obs : Type z} {tm : ThreatModel Var SortOf Loc Obs}
    {s₁ s₂ s₃ : ProgramState Var SortOf Loc}
    (h₁₂ : StateIndistinguishable tm s₁ s₂) (h₂₃ : StateIndistinguishable tm s₂ s₃) :
    StateIndistinguishable tm s₁ s₃ :=
  ⟨h₁₂.1.trans h₂₃.1, fun i hpc hi ↦
    (h₁₂.2 i hpc hi).trans (h₂₃.2 i (h₁₂.1.symm.trans hpc) hi)⟩

/-- Definition 1 (`def:security`, `main.tex:651-658`): a program's transition system `M` is
*Constant-Time Secure* with respect to high-security variables `H ⊆ X` and threat model `tm`
if any two equal-length executions of `M` that agree on all low-security variables `L = X \ H`
at every step are indistinguishable at every step. -/
def Program.IsConstantTimeSecure {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
    {Obs : Type z} (P : Program Var SortOf Loc) (H : Set Var)
    (tm : ThreatModel Var SortOf Loc Obs) : Prop :=
  ∀ (π₁ π₂ : List (ProgramState Var SortOf Loc)),
    P.toTransitionSystem.IsExecution π₁ →
    P.toTransitionSystem.IsExecution π₂ →
    π₁.length = π₂.length →
    (∀ (k : ℕ) (hk₁ : k < π₁.length) (hk₂ : k < π₂.length),
      LowEquiv H π₁[k].vars π₂[k].vars) →
    ∀ (k : ℕ) (hk₁ : k < π₁.length) (hk₂ : k < π₂.length),
      StateIndistinguishable tm π₁[k] π₂[k]

/-- Apply Constant-Time Security to two equal-length low-equivalent finite executions. -/
theorem Program.IsConstantTimeSecure.apply {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
    {Obs : Type z} {P : Program Var SortOf Loc} {H : Set Var}
    {tm : ThreatModel Var SortOf Loc Obs} (hct : P.IsConstantTimeSecure H tm)
    {π₁ π₂ : List (ProgramState Var SortOf Loc)}
    (h₁ : P.toTransitionSystem.IsExecution π₁) (h₂ : P.toTransitionSystem.IsExecution π₂)
    (hlen : π₁.length = π₂.length)
    (hlow : ∀ (k : ℕ) (hk₁ : k < π₁.length) (hk₂ : k < π₂.length),
      LowEquiv H π₁[k].vars π₂[k].vars)
    {k : ℕ} (hk₁ : k < π₁.length) (hk₂ : k < π₂.length) :
    StateIndistinguishable tm π₁[k] π₂[k] :=
  hct π₁ π₂ h₁ h₂ hlen hlow k hk₁ hk₂

/-- Characterization of `Program.IsConstantTimeSecure` via pairs of low-equivalent executions. -/
theorem Program.isConstantTimeSecure_iff {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
    {Obs : Type z} {P : Program Var SortOf Loc} {H : Set Var}
    {tm : ThreatModel Var SortOf Loc Obs} :
    P.IsConstantTimeSecure H tm ↔
      ∀ (π₁ π₂ : List (ProgramState Var SortOf Loc)),
        P.toTransitionSystem.IsExecution π₁ →
        P.toTransitionSystem.IsExecution π₂ →
        π₁.length = π₂.length →
        (∀ (k : ℕ) (hk₁ : k < π₁.length) (hk₂ : k < π₂.length),
          LowEquiv H π₁[k].vars π₂[k].vars) →
        ∀ (k : ℕ) (hk₁ : k < π₁.length) (hk₂ : k < π₂.length),
          StateIndistinguishable tm π₁[k] π₂[k] :=
  Iff.rfl

/-- Constant-Time Security implies indistinguishability of any two low-equivalent infinite
executions (`main.tex:656-657`). -/
theorem Program.IsConstantTimeSecure.omega {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
    {Obs : Type z} {P : Program Var SortOf Loc} {H : Set Var}
    {tm : ThreatModel Var SortOf Loc Obs}
    (hct : P.IsConstantTimeSecure H tm)
    {π₁ π₂ : Cslib.ωSequence (ProgramState Var SortOf Loc)}
    (h₁ : P.toTransitionSystem.IsOmegaExecution π₁)
    (h₂ : P.toTransitionSystem.IsOmegaExecution π₂)
    (hlow : ∀ k, LowEquiv H (π₁ k).vars (π₂ k).vars) (k : ℕ) :
    StateIndistinguishable tm (π₁ k) (π₂ k) := by
  have hex₁ := h₁.take_isExecution k
  have hex₂ := h₂.take_isExecution k
  have hlen₁ : (π₁.extract 0 (k + 1)).length = k + 1 := by simp
  have hlen₂ : (π₂.extract 0 (k + 1)).length = k + 1 := by simp
  have hres := hct (π₁.extract 0 (k + 1)) (π₂.extract 0 (k + 1)) hex₁ hex₂ (by omega)
    (fun j hj₁ hj₂ ↦ by
      rw [Cslib.ωSequence.get_extract (by omega), Cslib.ωSequence.get_extract (by omega)]
      simpa only [Nat.zero_add] using hlow j)
    k (by omega) (by omega)
  rw [Cslib.ωSequence.get_extract (by omega), Cslib.ωSequence.get_extract (by omega)] at hres
  simpa only [Nat.zero_add] using hres

/-- Monotonicity of Constant-Time Security under shrinking the set of vulnerable instructions
(e.g., from the strong Spectre model to the classical Spectre model, `main.tex:668-676`). -/
theorem Program.IsConstantTimeSecure.mono_vinst {Var : Type u} {SortOf : Var → Type v}
    {Loc : Type w} {Obs : Type z} {P : Program Var SortOf Loc} {H : Set Var}
    {tm₁ tm₂ : ThreatModel Var SortOf Loc Obs}
    (hv : tm₁.vinst ⊆ tm₂.vinst) (hobs : tm₁.memObs = tm₂.memObs)
    (hct : P.IsConstantTimeSecure H tm₂) : P.IsConstantTimeSecure H tm₁ := by
  intro π₁ π₂ hex₁ hex₂ hlen hlow k hk₁ hk₂
  obtain ⟨hpc, hmem⟩ := hct π₁ π₂ hex₁ hex₂ hlen hlow k hk₁ hk₂
  exact ⟨hpc, fun i hi hv₁ ↦ by rw [hobs]; exact hmem i hi (hv hv₁)⟩

end Papers.arxiv_2305_10092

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

public import Mathlib.Order.WithBot
public import Papers.arxiv_2305_10092.ProgramSemantics

/-!
# Speculative Execution Semantics and Soundness

This module formalizes Section 3.2 (`sec:fm_spec`, `main.tex:681-818`) of Bard, Jacobs, and
Vizel, "Automatic and Incremental Repair for Speculative Information Leaks" (`arXiv:2305.10092`).

## Main definitions

- `SpecPC`: extended program counter domain `Loc ∪ {a_i | i ∈ VInst} ∪ {⊥}` (`main.tex:771-780`).
- `SpecPC.IsRedirect`: redirection of target location `i` to `a_i` when `i ∈ VInst` and to `i`
  otherwise (`main.tex:778-780`).
- `SpecState`: speculative state valuations over `X̂ = X ∪ {spec} ∪ ℱ` (`main.tex:691-698`).
- `specInit`, `specLTS`, `specTS`, `specBad`: speculative execution transition system `M̂`
  parameterized by a set of vulnerable instructions `VInst`, speculation bound `k : WithTop ℕ`
  (covering both bounded windows `k ∈ ℕ_{>0}` and unbounded speculation `k = ⊤`), and initial
  fenced set `B ⊆ P` (`main.tex:696-785`).
- `specLTSUnfenced`, `specTSUnfenced`: literal variant of `main.tex:773` without the fence guard
  on `τ̂_{a_i}`, used to exhibit the formalization-note counterexample.
- `SpecMemIndistinguishable`, `IsSpecConstantTimeSecure`: speculative constant-time security
  with respect to `VInst`-observations.

## Main results

- `lemma_simulation` (Lemma 1, `lemma:simulation`, `main.tex:792-797`): weak simulation
  `M ≤_sim M̂` via `Cslib.LTS.IsSimulation` into `(specLTS P vinst k).saturate` (plus strong
  one-step simulation `lemma_simulation_strong_of_empty` when `vinst = ∅`).
- `lemma_gspec` (Lemma 2, `lemma:gspec`, `main.tex:799-809`): every execution of `M̂` reaching
  `Bad̂` starts at `spec = 0`, ends at `spec > 0`, and has a unique transition from `spec = 0`
  to `spec > 0`.
- `lemma_soundness` (Lemma 3, `lemma:soundness`, `main.tex:811-818`): if `M` is constant-time
  secure and `M̂` is SAFE with respect to `Bad̂`, then `M̂` is speculative constant-time secure.
-/

public section

namespace Papers.arxiv_2305_10092

universe u v w z

/-- Extended program counter domain for speculative semantics: regular instruction locations
`inst i`, pre-instruction assertions `check i` (`a_i` for `i ∈ VInst`), and bad sentinel `bot`
(`main.tex:771-780`). -/
inductive SpecPC (Loc : Type w) : Type w where
  /-- Instruction location `i ∈ P`. -/
  | inst (i : Loc)
  /-- Inserted assertion `a_i` preceding vulnerable instruction `i ∈ VInst`. -/
  | check (i : Loc)
  /-- Error sentinel `⊥`. -/
  | bot
  deriving DecidableEq

/-- Embed a standard `PC` into `SpecPC`. -/
@[expose]
def PC.toSpecPC {Loc : Type w} : PC Loc → SpecPC Loc
  | .inst i => .inst i
  | .bot => .bot

/-- Project a `SpecPC` back to a standard `PC`, collapsing `check i` onto `inst i`. -/
@[expose]
def SpecPC.toPC {Loc : Type w} : SpecPC Loc → PC Loc
  | .inst i => .inst i
  | .check i => .inst i
  | .bot => .bot

/-- Projection of `SpecPC.inst i` is `PC.inst i`. -/
@[simp]
theorem SpecPC.toPC_inst {Loc : Type w} (i : Loc) : (SpecPC.inst i).toPC = .inst i := rfl

/-- Projection of `SpecPC.check i` is `PC.inst i`. -/
@[simp]
theorem SpecPC.toPC_check {Loc : Type w} (i : Loc) : (SpecPC.check i).toPC = .inst i := rfl

/-- Projection of `SpecPC.bot` is `PC.bot`. -/
@[simp]
theorem SpecPC.toPC_bot {Loc : Type w} : (SpecPC.bot : SpecPC Loc).toPC = .bot := rfl

/-- Redirection relation (`main.tex:778-780`, `♣`): a jump targeting `i ∈ P` enters `check i`
(`a_i`) when `i ∈ vinst`, and `inst i` otherwise. -/
@[expose]
def SpecPC.IsRedirect {Loc : Type w} (vinst : Set Loc) (i : Loc) (pc' : SpecPC Loc) : Prop :=
  (i ∈ vinst ∧ pc' = .check i) ∨ (i ∉ vinst ∧ pc' = .inst i)

/-- A target `i ∈ vinst` redirects to `SpecPC.check i`. -/
theorem SpecPC.isRedirect_check_of_mem {Loc : Type w} {vinst : Set Loc} {i : Loc}
    (hi : i ∈ vinst) : SpecPC.IsRedirect vinst i (.check i) :=
  Or.inl ⟨hi, rfl⟩

/-- A target `i ∉ vinst` redirects to `SpecPC.inst i`. -/
theorem SpecPC.isRedirect_inst_of_notMem {Loc : Type w} {vinst : Set Loc} {i : Loc}
    (hi : i ∉ vinst) : SpecPC.IsRedirect vinst i (.inst i) :=
  Or.inr ⟨hi, rfl⟩

/-- `SpecPC.IsRedirect` is total. -/
theorem SpecPC.exists_isRedirect {Loc : Type w} (vinst : Set Loc) (i : Loc) :
    ∃ pc', SpecPC.IsRedirect vinst i pc' := by
  classical
  by_cases hi : i ∈ vinst
  · exact ⟨.check i, Or.inl ⟨hi, rfl⟩⟩
  · exact ⟨.inst i, Or.inr ⟨hi, rfl⟩⟩

/-- `SpecPC.IsRedirect` is deterministic. -/
theorem SpecPC.isRedirect_unique {Loc : Type w} {vinst : Set Loc} {i : Loc}
    {pc₁ pc₂ : SpecPC Loc} (h₁ : SpecPC.IsRedirect vinst i pc₁)
    (h₂ : SpecPC.IsRedirect vinst i pc₂) : pc₁ = pc₂ := by
  rcases h₁ with ⟨hi₁, rfl⟩ | ⟨hni₁, rfl⟩ <;> rcases h₂ with ⟨hi₂, rfl⟩ | ⟨hni₂, rfl⟩
  · rfl
  · exact absurd hi₁ hni₂
  · exact absurd hi₂ hni₁
  · rfl

/-- Projecting a redirected target back to `PC` always recovers `.inst i`. -/
theorem SpecPC.toPC_of_isRedirect {Loc : Type w} {vinst : Set Loc} {i : Loc} {pc' : SpecPC Loc}
    (h : SpecPC.IsRedirect vinst i pc') : pc'.toPC = .inst i := by
  rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl

/-- A redirected target is never `.bot`. -/
theorem SpecPC.ne_bot_of_isRedirect {Loc : Type w} {vinst : Set Loc} {i : Loc} {pc' : SpecPC Loc}
    (h : SpecPC.IsRedirect vinst i pc') : pc' ≠ .bot := by
  rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> intro hbot <;> cases hbot

/-- A redirected target is never `.inst j` for `j ∈ vinst`. -/
theorem SpecPC.ne_inst_vinst_of_isRedirect {Loc : Type w} {vinst : Set Loc} {i j : Loc}
    {pc' : SpecPC Loc} (h : SpecPC.IsRedirect vinst i pc') (hj : j ∈ vinst) :
    pc' ≠ .inst j := by
  rcases h with ⟨_, rfl⟩ | ⟨hni, rfl⟩
  · intro heq; cases heq
  · intro heq; cases heq; exact hni hj

/-- A state of the speculative execution transition system `M̂`: variable valuation `vars`,
extended program counter `pc`, speculation counter `spec ∈ ℕ`, and Boolean fence valuation
`fences : Loc → Bool` (`main.tex:691-698`). -/
@[ext]
structure SpecState (Var : Type u) (SortOf : Var → Type v) (Loc : Type w) :
    Type (max u v w) where
  /-- Valuation of program variables `X \ {pc}`. -/
  vars : Valuation Var SortOf
  /-- Extended program counter `pc`. -/
  pc : SpecPC Loc
  /-- Speculation depth counter `spec ∈ ℕ_0`. -/
  spec : ℕ
  /-- Fence configuration `ℱ = {fence_i | i ∈ P}`. -/
  fences : Loc → Bool

/-- Project a speculative state to a standard program state. -/
@[expose]
def SpecState.toProgramState {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
    (s : SpecState Var SortOf Loc) : ProgramState Var SortOf Loc :=
  ⟨s.vars, s.pc.toPC⟩

/-- Variable valuation of `s.toProgramState`. -/
@[simp]
theorem SpecState.toProgramState_vars {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
    (s : SpecState Var SortOf Loc) : s.toProgramState.vars = s.vars := rfl

/-- Program counter of `s.toProgramState`. -/
@[simp]
theorem SpecState.toProgramState_pc {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
    (s : SpecState Var SortOf Loc) : s.toProgramState.pc = s.pc.toPC := rfl

/-- Replace the fence valuation of a speculative state. -/
@[expose]
def SpecState.withFences {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
    (f : Loc → Bool) (s : SpecState Var SortOf Loc) : SpecState Var SortOf Loc :=
  { s with fences := f }

/-- Variable valuation of `s.withFences f`. -/
@[simp]
theorem SpecState.withFences_vars {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
    (f : Loc → Bool) (s : SpecState Var SortOf Loc) : (s.withFences f).vars = s.vars := rfl

/-- Program counter of `s.withFences f`. -/
@[simp]
theorem SpecState.withFences_pc {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
    (f : Loc → Bool) (s : SpecState Var SortOf Loc) : (s.withFences f).pc = s.pc := rfl

/-- Speculation counter of `s.withFences f`. -/
@[simp]
theorem SpecState.withFences_spec {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
    (f : Loc → Bool) (s : SpecState Var SortOf Loc) : (s.withFences f).spec = s.spec := rfl

/-- Fence valuation of `s.withFences f`. -/
@[simp]
theorem SpecState.withFences_fences {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
    (f : Loc → Bool) (s : SpecState Var SortOf Loc) : (s.withFences f).fences = f := rfl

/-- Initial-state predicate `Init̂(X̂)` of the speculative transition system with fenced set
`B ⊆ P` (`main.tex:700`): `Init(X) ∧ (spec = 0) ∧ (⋀_{i ∈ B} fence_i) ∧ (⋀_{i ∉ B} ¬fence_i)`. -/
@[expose]
def specInit {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
    (P : Program Var SortOf Loc) (B : Set Loc) (s : SpecState Var SortOf Loc) : Prop :=
  ∃ s₀ : ProgramState Var SortOf Loc,
    s₀ ∈ P.init ∧ s.vars = s₀.vars ∧ s.pc = s₀.pc.toSpecPC ∧ s.spec = 0 ∧
      ∀ i : Loc, s.fences i = true ↔ i ∈ B

/-- Bad-state predicate `Bad̂(X̂) := (pc = ⊥)` (`main.tex:784`). -/
@[expose]
def specBad {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
    (s : SpecState Var SortOf Loc) : Prop :=
  s.pc = .bot

/-- Speculative execution step for a non-fenced instruction `i ∈ P` when `s.pc = .inst i` and
`s.spec < k` (`main.tex:715-739`). -/
@[expose]
def specInstStep {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
    (P : Program Var SortOf Loc) (vinst : Set Loc) (i : Loc)
    (s s' : SpecState Var SortOf Loc) : Prop :=
  match P.instr i with
  | .condBranch cond thenTarget elseTarget =>
      s'.vars = s.vars ∧ s'.fences = s.fences ∧
        ((SpecPC.IsRedirect vinst (thenTarget s.vars) s'.pc ∧
          ((cond s.vars ∧ s.spec = 0 ∧ s'.spec = 0) ∨
            ((¬ cond s.vars ∨ 0 < s.spec) ∧ s'.spec = s.spec + 1))) ∨
         (SpecPC.IsRedirect vinst (elseTarget s.vars) s'.pc ∧
          ((¬ cond s.vars ∧ s.spec = 0 ∧ s'.spec = 0) ∨
            ((cond s.vars ∨ 0 < s.spec) ∧ s'.spec = s.spec + 1))))
  | .uncond update next =>
      s'.vars = update s.vars ∧ s'.fences = s.fences ∧
        SpecPC.IsRedirect vinst (next s.vars) s'.pc ∧
        s'.spec = (if 0 < s.spec then s.spec + 1 else 0)
  | .assume cond next =>
      s'.vars = s.vars ∧ s'.fences = s.fences ∧
        s'.spec = (if 0 < s.spec then s.spec + 1 else 0) ∧
        ((cond s.vars ∧ SpecPC.IsRedirect vinst (next s.vars) s'.pc) ∨
          (¬ cond s.vars ∧ SpecPC.IsRedirect vinst i s'.pc))
  | .assert cond next =>
      s'.vars = s.vars ∧ s'.fences = s.fences ∧
        s'.spec = (if 0 < s.spec then s.spec + 1 else 0) ∧
        ((cond s.vars ∧ SpecPC.IsRedirect vinst (next s.vars) s'.pc) ∨
          (¬ cond s.vars ∧ s'.pc = .bot))

/-- Characterization of `specInstStep` for a conditional branch instruction. -/
theorem specInstStep_condBranch {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
    {P : Program Var SortOf Loc} {vinst : Set Loc} {i : Loc}
    {cond : Valuation Var SortOf → Prop} {t e : Valuation Var SortOf → Loc}
    (hi : P.instr i = .condBranch cond t e) {s s' : SpecState Var SortOf Loc} :
    specInstStep P vinst i s s' ↔
      s'.vars = s.vars ∧ s'.fences = s.fences ∧
        ((SpecPC.IsRedirect vinst (t s.vars) s'.pc ∧
          ((cond s.vars ∧ s.spec = 0 ∧ s'.spec = 0) ∨
            ((¬ cond s.vars ∨ 0 < s.spec) ∧ s'.spec = s.spec + 1))) ∨
         (SpecPC.IsRedirect vinst (e s.vars) s'.pc ∧
          ((¬ cond s.vars ∧ s.spec = 0 ∧ s'.spec = 0) ∨
            ((cond s.vars ∨ 0 < s.spec) ∧ s'.spec = s.spec + 1)))) := by
  simp [specInstStep, hi]

/-- Characterization of `specInstStep` for an unconditional instruction. -/
theorem specInstStep_uncond {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
    {P : Program Var SortOf Loc} {vinst : Set Loc} {i : Loc}
    {upd : Valuation Var SortOf → Valuation Var SortOf} {nxt : Valuation Var SortOf → Loc}
    (hi : P.instr i = .uncond upd nxt) {s s' : SpecState Var SortOf Loc} :
    specInstStep P vinst i s s' ↔
      s'.vars = upd s.vars ∧ s'.fences = s.fences ∧
        SpecPC.IsRedirect vinst (nxt s.vars) s'.pc ∧
        s'.spec = (if 0 < s.spec then s.spec + 1 else 0) := by
  simp [specInstStep, hi]

/-- Characterization of `specInstStep` for an `assume` instruction. -/
theorem specInstStep_assume {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
    {P : Program Var SortOf Loc} {vinst : Set Loc} {i : Loc}
    {cond : Valuation Var SortOf → Prop} {nxt : Valuation Var SortOf → Loc}
    (hi : P.instr i = .assume cond nxt) {s s' : SpecState Var SortOf Loc} :
    specInstStep P vinst i s s' ↔
      s'.vars = s.vars ∧ s'.fences = s.fences ∧
        s'.spec = (if 0 < s.spec then s.spec + 1 else 0) ∧
        ((cond s.vars ∧ SpecPC.IsRedirect vinst (nxt s.vars) s'.pc) ∨
          (¬ cond s.vars ∧ SpecPC.IsRedirect vinst i s'.pc)) := by
  simp [specInstStep, hi]

/-- Characterization of `specInstStep` for an `assert` instruction. -/
theorem specInstStep_assert {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
    {P : Program Var SortOf Loc} {vinst : Set Loc} {i : Loc}
    {cond : Valuation Var SortOf → Prop} {nxt : Valuation Var SortOf → Loc}
    (hi : P.instr i = .assert cond nxt) {s s' : SpecState Var SortOf Loc} :
    specInstStep P vinst i s s' ↔
      s'.vars = s.vars ∧ s'.fences = s.fences ∧
        s'.spec = (if 0 < s.spec then s.spec + 1 else 0) ∧
        ((cond s.vars ∧ SpecPC.IsRedirect vinst (nxt s.vars) s'.pc) ∨
          (¬ cond s.vars ∧ s'.pc = .bot)) := by
  simp [specInstStep, hi]

/-- Labelled transition system for speculative execution semantics (`main.tex:711-777`), with
the fence guard `fence_i ∧ spec > 0` enforced before the assertion `a_i` as in Figure 1(c)
(`main.tex:279-280`) and Section 4.2 (`main.tex:1049-1050`).

The speculation bound `k : WithTop ℕ` supports both bounded speculation windows (`k = (n : ℕ)`)
and unbounded speculation (`k = ⊤`, `main.tex:1092`). -/
@[expose]
def specLTS {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
    (P : Program Var SortOf Loc) (vinst : Set Loc) (k : WithTop ℕ) :
    Cslib.LTS (SpecState Var SortOf Loc) StepLabel where
  Tr s μ s' :=
    (k ≤ (s.spec : WithTop ℕ) ∧ μ = .step ∧ s' = s) ∨
    ((s.spec : WithTop ℕ) < k ∧
      match s.pc with
      | .bot => μ = .step ∧ s' = s
      | .check i =>
          (s.fences i = true ∧ 0 < s.spec ∧ μ = .tau ∧ s' = s) ∨
          (s.spec = 0 ∧ μ = .tau ∧ s' = { s with pc := .inst i }) ∨
          (s.fences i = false ∧ 0 < s.spec ∧ μ = .step ∧ s' = { s with pc := .bot })
      | .inst i =>
          (s.fences i = true ∧ 0 < s.spec ∧ μ = .tau ∧ s' = s) ∨
          (¬ (s.fences i = true ∧ 0 < s.spec) ∧ μ = .step ∧ specInstStep P vinst i s s'))

/-- Speculative execution transition system `M̂ = ⟨X̂, Init̂, Tr̂⟩` with fence set `B ⊆ P`
(`main.tex:696-785`). -/
@[expose]
def specTS {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
    (P : Program Var SortOf Loc) (vinst : Set Loc) (k : WithTop ℕ) (B : Set Loc) :
    TransitionSystem (SpecState Var SortOf Loc) where
  init := { s | specInit P B s }
  lts := specLTS P vinst k

/-- Literal unfenced-assertion variant of `specLTS` matching the verbatim formula `main.tex:773`
where `τ̂_{a_i}` omits the `fence_i ∧ spec > 0` check; used in `Examples.lean` to document the
formalization-note counterexample to `thm:correctness`. -/
@[expose]
def specLTSUnfenced {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
    (P : Program Var SortOf Loc) (vinst : Set Loc) (k : WithTop ℕ) :
    Cslib.LTS (SpecState Var SortOf Loc) StepLabel where
  Tr s μ s' :=
    (k ≤ (s.spec : WithTop ℕ) ∧ μ = .step ∧ s' = s) ∨
    ((s.spec : WithTop ℕ) < k ∧
      match s.pc with
      | .bot => μ = .step ∧ s' = s
      | .check i =>
          (s.spec = 0 ∧ μ = .tau ∧ s' = { s with pc := .inst i }) ∨
          (0 < s.spec ∧ μ = .step ∧ s' = { s with pc := .bot })
      | .inst i =>
          (s.fences i = true ∧ 0 < s.spec ∧ μ = .tau ∧ s' = s) ∨
          (¬ (s.fences i = true ∧ 0 < s.spec) ∧ μ = .step ∧ specInstStep P vinst i s s'))

/-- Transition system for the literal unfenced-assertion variant `main.tex:773`. -/
@[expose]
def specTSUnfenced {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
    (P : Program Var SortOf Loc) (vinst : Set Loc) (k : WithTop ℕ) (B : Set Loc) :
    TransitionSystem (SpecState Var SortOf Loc) where
  init := { s | specInit P B s }
  lts := specLTSUnfenced P vinst k

/-!
## Fundamental Invariants of Speculative Execution Semantics
-/

section BasicProperties

variable {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
variable {P : Program Var SortOf Loc} {vinst : Set Loc} {k : WithTop ℕ} {B : Set Loc}

/-- `specInstStep` preserves `fences` and never decreases `spec`. -/
theorem specInstStep_fences_and_spec {i : Loc} {s s' : SpecState Var SortOf Loc}
    (h : specInstStep P vinst i s s') : s'.fences = s.fences ∧ s.spec ≤ s'.spec := by
  cases hi : P.instr i with
  | condBranch cond t e =>
    simp only [specInstStep, hi] at h
    refine ⟨h.2.1, ?_⟩
    rcases h.2.2 with ⟨_, ⟨_, h0, h0'⟩ | ⟨_, hinc⟩⟩ | ⟨_, ⟨_, h0, h0'⟩ | ⟨_, hinc⟩⟩ <;> omega
  | uncond upd nxt =>
    simp only [specInstStep, hi] at h
    refine ⟨h.2.1, ?_⟩
    have hsp := h.2.2.2
    split at hsp <;> omega
  | assume cond nxt =>
    simp only [specInstStep, hi] at h
    refine ⟨h.2.1, ?_⟩
    have hsp := h.2.2.1
    split at hsp <;> omega
  | assert cond nxt =>
    simp only [specInstStep, hi] at h
    refine ⟨h.2.1, ?_⟩
    have hsp := h.2.2.1
    split at hsp <;> omega

/-- Every speculative transition preserves the fence valuation `ℱ` (`main.tex:1287`). -/
theorem specLTS_fences_eq {s s' : SpecState Var SortOf Loc} {μ : StepLabel}
    (h : (specLTS P vinst k).Tr s μ s') : s'.fences = s.fences := by
  rcases h with ⟨_, _, rfl⟩ | ⟨_, hbody⟩
  · rfl
  · cases hpc : s.pc with
    | bot =>
      simp only [hpc] at hbody
      exact congrArg SpecState.fences hbody.2
    | check i =>
      simp only [hpc] at hbody
      rcases hbody with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
    | inst i =>
      simp only [hpc] at hbody
      rcases hbody with ⟨_, _, _, rfl⟩ | ⟨_, _, hstep⟩
      · rfl
      · exact (specInstStep_fences_and_spec hstep).1

/-- Every speculative transition leaves `spec` non-decreasing (`main.tex:1273`). -/
theorem specLTS_spec_le {s s' : SpecState Var SortOf Loc} {μ : StepLabel}
    (h : (specLTS P vinst k).Tr s μ s') : s.spec ≤ s'.spec := by
  rcases h with ⟨_, _, rfl⟩ | ⟨_, hbody⟩
  · exact le_rfl
  · cases hpc : s.pc with
    | bot =>
      simp only [hpc] at hbody
      rw [hbody.2]
    | check i =>
      simp only [hpc] at hbody
      rcases hbody with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> exact le_rfl
    | inst i =>
      simp only [hpc] at hbody
      rcases hbody with ⟨_, _, _, rfl⟩ | ⟨_, _, hstep⟩
      · exact le_rfl
      · exact (specInstStep_fences_and_spec hstep).2

/-- Once `spec > 0`, it remains strictly positive across every speculative transition. -/
theorem specTS_spec_pos_preserved {s s' : SpecState Var SortOf Loc}
    (h : (specTS P vinst k B).tr s s') (hpos : 0 < s.spec) : 0 < s'.spec := by
  rcases h with ⟨μ, hμ⟩
  exact lt_of_lt_of_le hpos (specLTS_spec_le hμ)

/-- Once `pc = ⊥`, the speculative transition relation stutters (`τ_⊥`, `main.tex:588, 1274`). -/
theorem specTS_bot_stutters {s s' : SpecState Var SortOf Loc}
    (h : (specTS P vinst k B).tr s s') (hbot : s.pc = .bot) : s' = s := by
  rcases h with ⟨μ, hμ⟩
  rcases hμ with ⟨_, _, rfl⟩ | ⟨_, hbody⟩
  · rfl
  · simp only [hbot] at hbody
    exact hbody.2

/-- Whenever `fence_i = true` and `spec > 0`, a state at `inst i` or `check i` stutters
(`main.tex:720, 740, 1288`). -/
theorem specTS_fenced_stutters {s s' : SpecState Var SortOf Loc} {i : Loc}
    (h : (specTS P vinst k B).tr s s') (hpc : s.pc = .inst i ∨ s.pc = .check i)
    (hf : s.fences i = true) (hpos : 0 < s.spec) : s' = s := by
  rcases h with ⟨μ, hμ⟩
  rcases hμ with ⟨_, _, rfl⟩ | ⟨_, hbody⟩
  · rfl
  · rcases hpc with hpc | hpc
    · simp only [hpc] at hbody
      rcases hbody with ⟨_, _, _, rfl⟩ | ⟨hnot, _, _⟩
      · rfl
      · exact absurd ⟨hf, hpos⟩ hnot
    · simp only [hpc] at hbody
      rcases hbody with ⟨_, _, _, rfl⟩ | ⟨h0, _, _⟩ | ⟨hff, _, _, _⟩
      · rfl
      · omega
      · rw [hf] at hff
        cases hff

/-- Along any execution of `specTS P vinst k B`, every state preserves the initial fence
configuration `B`. -/
theorem specTS_fences_of_execution {π : List (SpecState Var SortOf Loc)}
    (hex : (specTS P vinst k B).IsExecution π) {t : ℕ} (ht : t < π.length) :
    ∀ i : Loc, π[t].fences i = true ↔ i ∈ B := by
  have hpath := (TransitionSystem.isPath_iff_index.mp hex.isPath).2
  induction t with
  | zero =>
    have hi := hex.head_init
    rw [List.head_eq_getElem] at hi
    change specInit P B _ at hi
    rcases hi with ⟨_, _, _, _, _, hf⟩
    exact hf
  | succ t ih =>
    rcases hpath t ht with ⟨μ, hμ⟩
    have hfeq := specLTS_fences_eq hμ
    intro i
    rw [hfeq]
    exact ih (by omega) i

/-- Along any path in `specTS`, `spec` is monotonic non-decreasing in the time index. -/
theorem specTS_spec_mono_index {π : List (SpecState Var SortOf Loc)}
    (hp : (specTS P vinst k B).IsPath π) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) (ht₂ : t₂ < π.length) :
    π[t₁].spec ≤ π[t₂].spec := by
  have hstep := (TransitionSystem.isPath_iff_index.mp hp).2
  induction hle with
  | refl => exact le_rfl
  | @step m hle ih =>
    rcases hstep m ht₂ with ⟨μ, hμ⟩
    exact le_trans (ih (by omega)) (specLTS_spec_le hμ)

/-- Every transition in `specTS` is total (`main.tex:397, 754-776`). -/
theorem specTS_tr_total (P : Program Var SortOf Loc) (vinst : Set Loc) (k : WithTop ℕ)
    (B : Set Loc) (s : SpecState Var SortOf Loc) : ∃ s', (specTS P vinst k B).tr s s' := by
  classical
  by_cases hbound : k ≤ (s.spec : WithTop ℕ)
  · exact ⟨s, .step, Or.inl ⟨hbound, rfl, rfl⟩⟩
  · have hlt : (s.spec : WithTop ℕ) < k := lt_of_not_ge hbound
    cases hpc : s.pc with
    | bot => exact ⟨s, .step, Or.inr ⟨hlt, by simp [hpc]⟩⟩
    | check i =>
      by_cases h0 : s.spec = 0
      · exact ⟨{ s with pc := .inst i }, .tau, Or.inr ⟨hlt, by simp [hpc, h0]⟩⟩
      · have hpos : 0 < s.spec := Nat.pos_of_ne_zero h0
        cases hf : s.fences i with
        | true => exact ⟨s, .tau, Or.inr ⟨hlt, by simp [hpc, hf, hpos]⟩⟩
        | false => exact ⟨{ s with pc := .bot }, .step, Or.inr ⟨hlt, by simp [hpc, hf, hpos]⟩⟩
    | inst i =>
      by_cases hfg : s.fences i = true ∧ 0 < s.spec
      · exact ⟨s, .tau, Or.inr ⟨hlt, by simp [hpc, hfg]⟩⟩
      · cases hi : P.instr i with
        | condBranch cond t e =>
          obtain ⟨pc', hpc'⟩ := SpecPC.exists_isRedirect vinst (t s.vars)
          by_cases hc : cond s.vars ∧ s.spec = 0
          · refine ⟨{ s with pc := pc', spec := 0 }, .step, Or.inr ⟨hlt, ?_⟩⟩
            simp only [hpc]
            exact Or.inr ⟨hfg, trivial, by simp [specInstStep, hi, hpc', hc]⟩
          · refine ⟨{ s with pc := pc', spec := s.spec + 1 }, .step, Or.inr ⟨hlt, ?_⟩⟩
            simp only [hpc]
            have hdisj : ¬ cond s.vars ∨ 0 < s.spec := by
              by_cases hc' : cond s.vars
              · exact Or.inr (Nat.pos_of_ne_zero fun h0 ↦ hc ⟨hc', h0⟩)
              · exact Or.inl hc'
            exact Or.inr ⟨hfg, trivial, by simp [specInstStep, hi, hpc', hdisj]⟩
        | uncond upd nxt =>
          obtain ⟨pc', hpc'⟩ := SpecPC.exists_isRedirect vinst (nxt s.vars)
          refine ⟨{ s with
              vars := upd s.vars, pc := pc',
              spec := if 0 < s.spec then s.spec + 1 else 0 }, .step, Or.inr ⟨hlt, ?_⟩⟩
          simp only [hpc]
          exact Or.inr ⟨hfg, trivial, by simp [specInstStep, hi, hpc']⟩
        | assume cond nxt =>
          by_cases hc : cond s.vars
          · obtain ⟨pc', hpc'⟩ := SpecPC.exists_isRedirect vinst (nxt s.vars)
            refine ⟨{ s with pc := pc', spec := if 0 < s.spec then s.spec + 1 else 0 },
              .step, Or.inr ⟨hlt, ?_⟩⟩
            simp only [hpc]
            exact Or.inr ⟨hfg, trivial, by simp [specInstStep, hi, hc, hpc']⟩
          · obtain ⟨pc', hpc'⟩ := SpecPC.exists_isRedirect vinst i
            refine ⟨{ s with pc := pc', spec := if 0 < s.spec then s.spec + 1 else 0 },
              .step, Or.inr ⟨hlt, ?_⟩⟩
            simp only [hpc]
            exact Or.inr ⟨hfg, trivial, by simp [specInstStep, hi, hc, hpc']⟩
        | assert cond nxt =>
          by_cases hc : cond s.vars
          · obtain ⟨pc', hpc'⟩ := SpecPC.exists_isRedirect vinst (nxt s.vars)
            refine ⟨{ s with pc := pc', spec := if 0 < s.spec then s.spec + 1 else 0 },
              .step, Or.inr ⟨hlt, ?_⟩⟩
            simp only [hpc]
            exact Or.inr ⟨hfg, trivial, by simp [specInstStep, hi, hc, hpc']⟩
          · refine ⟨{ s with pc := .bot, spec := if 0 < s.spec then s.spec + 1 else 0 },
              .step, Or.inr ⟨hlt, ?_⟩⟩
            simp only [hpc]
            exact Or.inr ⟨hfg, trivial, by simp [specInstStep, hi, hc]⟩

/-- Any transition of `specInstStep` never lands directly at `.inst j` for `j ∈ vinst`. -/
theorem specInstStep_ne_inst_vinst {i j : Loc} {s s' : SpecState Var SortOf Loc}
    (h : specInstStep P vinst i s s') (hj : j ∈ vinst) : s'.pc ≠ .inst j := by
  cases hi : P.instr i with
  | condBranch cond t e =>
    simp only [specInstStep, hi] at h
    rcases h.2.2 with ⟨hr, _⟩ | ⟨hr, _⟩ <;> exact SpecPC.ne_inst_vinst_of_isRedirect hr hj
  | uncond upd nxt =>
    simp only [specInstStep, hi] at h
    exact SpecPC.ne_inst_vinst_of_isRedirect h.2.2.1 hj
  | assume cond nxt =>
    simp only [specInstStep, hi] at h
    rcases h.2.2.2 with ⟨_, hr⟩ | ⟨_, hr⟩ <;> exact SpecPC.ne_inst_vinst_of_isRedirect hr hj
  | assert cond nxt =>
    simp only [specInstStep, hi] at h
    rcases h.2.2.2 with ⟨_, hr⟩ | ⟨_, hbot⟩
    · exact SpecPC.ne_inst_vinst_of_isRedirect hr hj
    · rw [hbot]; intro heq; cases heq

/-- Invariant: in every reachable state of `specTS`, a vulnerable instruction `i ∈ vinst` can
only be reached at `pc = .inst i` when `spec = 0`. -/
theorem specTS_spec_eq_zero_of_vinst_reachable {s : SpecState Var SortOf Loc}
    (hr : (specTS P vinst k B).Reachable s) {i : Loc} (hi : i ∈ vinst) (hpc : s.pc = .inst i) :
    s.spec = 0 := by
  rw [TransitionSystem.reachable_iff_exists_reachableIn] at hr
  rcases hr with ⟨n, hn⟩
  induction hn with
  | init hinit =>
    change specInit P B _ at hinit
    rcases hinit with ⟨_, _, _, _, hsp, _⟩
    exact hsp
  | mono _ ih => exact ih hpc
  | @step _ s₁ _ _ htr ih =>
    rcases htr with ⟨μ, hμ⟩
    rcases hμ with ⟨_, _, rfl⟩ | ⟨_, hbody⟩
    · exact ih hpc
    · cases hpc0 : s₁.pc with
      | bot =>
        simp only [hpc0] at hbody
        rw [hbody.2] at hpc
        rw [hpc0] at hpc
        cases hpc
      | check m =>
        simp only [hpc0] at hbody
        rcases hbody with ⟨_, _, _, rfl⟩ | ⟨h0, _, hupd⟩ | ⟨_, _, _, hupd⟩
        · rw [hpc0] at hpc; cases hpc
        · rw [hupd]; exact h0
        · rw [hupd] at hpc; cases hpc
      | inst m =>
        simp only [hpc0] at hbody
        rcases hbody with ⟨_, _, _, rfl⟩ | ⟨_, _, hstep⟩
        · exact ih hpc
        · exact absurd hpc (specInstStep_ne_inst_vinst hstep hi)

/-- Invariant: in every reachable state of `specTS`, `pc = .check i` implies `i ∈ vinst`. -/
theorem specTS_mem_vinst_of_check_reachable {s : SpecState Var SortOf Loc}
    (hr : (specTS P vinst k B).Reachable s) {i : Loc} (hpc : s.pc = .check i) :
    i ∈ vinst := by
  rw [TransitionSystem.reachable_iff_exists_reachableIn] at hr
  rcases hr with ⟨n, hn⟩
  induction hn with
  | init hinit =>
    change specInit P B _ at hinit
    rcases hinit with ⟨s₀, _, _, hpc0, _, _⟩
    cases h : s₀.pc <;> simp only [h, PC.toSpecPC] at hpc0 <;> rw [hpc0] at hpc <;> cases hpc
  | mono _ ih => exact ih hpc
  | @step _ s₁ _ _ htr ih =>
    rcases htr with ⟨μ, hμ⟩
    rcases hμ with ⟨_, _, rfl⟩ | ⟨_, hbody⟩
    · exact ih hpc
    · cases hpc0 : s₁.pc with
      | bot =>
        simp only [hpc0] at hbody
        rw [hbody.2, hpc0] at hpc
        cases hpc
      | check m =>
        simp only [hpc0] at hbody
        rcases hbody with ⟨_, _, _, rfl⟩ | ⟨_, _, hupd⟩ | ⟨_, _, _, hupd⟩
        · exact ih hpc
        · rw [hupd] at hpc; cases hpc
        · rw [hupd] at hpc; cases hpc
      | inst m =>
        simp only [hpc0] at hbody
        rcases hbody with ⟨_, _, _, rfl⟩ | ⟨_, _, hstep⟩
        · exact ih hpc
        · have hcheck : ∀ {t : Loc} {pc' : SpecPC Loc},
              SpecPC.IsRedirect vinst t pc' → pc' = .check i → i ∈ vinst := by
            intro t pc' hr' heq
            rcases hr' with ⟨ht, rfl⟩ | ⟨_, rfl⟩
            · cases heq; exact ht
            · cases heq
          cases hm : P.instr m with
          | condBranch cond t e =>
            simp only [specInstStep, hm] at hstep
            rcases hstep.2.2 with ⟨hr', _⟩ | ⟨hr', _⟩ <;> exact hcheck hr' hpc
          | uncond upd nxt =>
            simp only [specInstStep, hm] at hstep
            exact hcheck hstep.2.2.1 hpc
          | assume cond nxt =>
            simp only [specInstStep, hm] at hstep
            rcases hstep.2.2.2 with ⟨_, hr'⟩ | ⟨_, hr'⟩ <;> exact hcheck hr' hpc
          | assert cond nxt =>
            simp only [specInstStep, hm] at hstep
            rcases hstep.2.2.2 with ⟨_, hr'⟩ | ⟨_, hbot⟩
            · exact hcheck hr' hpc
            · rw [hbot] at hpc; cases hpc

end BasicProperties

/-!
## Lemma 1 (`lemma:simulation`, `main.tex:792-797`): `M ≤_sim M̂`
-/

/-- Simulation relation relating a standard state `s` of `M` to its corresponding non-speculative
state `shat` of `M̂` with fence set `B` (`spec = 0`, matching `vars` and `pc`, and `fences = B`). -/
@[expose]
def simRel {Var : Type u} {SortOf : Var → Type v} {Loc : Type w} (B : Set Loc)
    (s : ProgramState Var SortOf Loc) (shat : SpecState Var SortOf Loc) : Prop :=
  shat.vars = s.vars ∧ shat.pc = s.pc.toSpecPC ∧ shat.spec = 0 ∧
    ∀ i : Loc, shat.fences i = true ↔ i ∈ B

/-- Every initial state of `M` is related by `simRel B` to an initial state of
`specTS P vinst k B`. -/
theorem simRel_init {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
    (P : Program Var SortOf Loc) (B : Set Loc) {s₀ : ProgramState Var SortOf Loc}
    (hinit : s₀ ∈ P.init) :
    ∃ shat₀, specInit P B shat₀ ∧ simRel B s₀ shat₀ := by
  classical
  refine ⟨⟨s₀.vars, s₀.pc.toSpecPC, 0, fun i ↦ decide (i ∈ B)⟩, ?_, ?_⟩
  · exact ⟨s₀, hinit, rfl, rfl, rfl, fun i ↦ by simp⟩
  · exact ⟨rfl, rfl, rfl, fun i ↦ by simp⟩

/-- **Lemma 1 (`lemma:simulation`, `main.tex:792-797`)**: for any positive speculation bound
`0 < k` and fence set `B`, `simRel B` is a weak simulation from `M` to `M̂` (via
`Cslib.LTS.IsSimulation` into `(specLTS P vinst k).saturate`, absorbing the auxiliary `.tau`
assertion checks `a_i` for `i ∈ vinst`). -/
theorem lemma_simulation {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
    (P : Program Var SortOf Loc) (vinst : Set Loc) {k : WithTop ℕ} (hk : 0 < k) (B : Set Loc) :
    Cslib.LTS.IsSimulation P.toTransitionSystem.lts (specLTS P vinst k).saturate (simRel B) := by
  intro s shat hrel μ s' htr
  rcases htr with ⟨rfl, htr⟩
  rcases hrel with ⟨hvars, hpc, hsp, hf⟩
  have hlt : (shat.spec : WithTop ℕ) < k := by
    simpa [hsp] using hk
  have hnf : ∀ i : Loc, ¬ (shat.fences i = true ∧ 0 < shat.spec) := fun i h ↦ by omega
  have hfinish : ∀ (shatMid : SpecState Var SortOf Loc) (j : Loc),
      (specLTS P vinst k).Tr shat .step shatMid →
      SpecPC.IsRedirect vinst j shatMid.pc →
      shatMid.vars = s'.vars → s'.pc = .inst j → shatMid.spec = 0 → shatMid.fences = shat.fences →
      ∃ shat', (specLTS P vinst k).saturate.Tr shat .step shat' ∧ simRel B s' shat' := by
    intro shatMid j hstep hr hvm hpm hspm hfm
    rcases hr with ⟨_, hchk⟩ | ⟨_, hinst⟩
    · let shat' : SpecState Var SortOf Loc := { shatMid with pc := .inst j }
      have htau : (specLTS P vinst k).Tr shatMid .tau shat' := by
        refine Or.inr ⟨by simpa [hspm] using hk, ?_⟩
        simp only [hchk]
        exact Or.inr (Or.inl ⟨hspm, trivial, rfl⟩)
      refine ⟨shat', ?_, ?_⟩
      · rw [Cslib.LTS.saturate_tr_sTr]
        exact Cslib.LTS.STr.comp Cslib.LTS.STr.refl (Cslib.LTS.STr.single hstep)
          (Cslib.LTS.STr.single htau)
      · exact ⟨hvm, by simp [shat', hpm, PC.toSpecPC], hspm, fun l ↦ by simp [shat', hfm, hf]⟩
    · refine ⟨shatMid, ?_, ?_⟩
      · rw [Cslib.LTS.saturate_tr_sTr]
        exact Cslib.LTS.STr.single hstep
      · exact ⟨hvm, by simp [hinst, hpm, PC.toSpecPC], hspm, fun l ↦ by simp [hfm, hf]⟩
  cases hspc : s.pc with
  | bot =>
    have heq : s' = s := (P.tr_iff_eq_of_bot hspc).mp htr
    subst heq
    have hstep : (specLTS P vinst k).Tr shat .step shat :=
      Or.inr ⟨hlt, by simp [hpc, hspc, PC.toSpecPC]⟩
    exact ⟨shat, by rw [Cslib.LTS.saturate_tr_sTr]; exact .single hstep,
      ⟨hvars, hpc, hsp, hf⟩⟩
  | inst i =>
    have histep := (P.tr_iff_instStep hspc).mp htr
    have hshatPc : shat.pc = .inst i := by simp [hpc, hspc, PC.toSpecPC]
    cases hi : P.instr i with
    | condBranch cond t e =>
      rw [P.instStep_condBranch hi] at histep
      rcases histep.2 with ⟨hc, hp'⟩ | ⟨hnc, hp'⟩
      · obtain ⟨pc', hpc'⟩ := SpecPC.exists_isRedirect vinst (t s.vars)
        let shatMid : SpecState Var SortOf Loc := { shat with pc := pc', spec := 0 }
        have hstep : (specLTS P vinst k).Tr shat .step shatMid := by
          refine Or.inr ⟨hlt, ?_⟩
          simp only [hshatPc]
          exact Or.inr ⟨hnf i, trivial, by simp [specInstStep, hi, shatMid, hvars, hpc', hc, hsp]⟩
        exact hfinish shatMid (t s.vars) hstep hpc' (by simp [shatMid, hvars, histep.1]) hp' rfl rfl
      · obtain ⟨pc', hpc'⟩ := SpecPC.exists_isRedirect vinst (e s.vars)
        let shatMid : SpecState Var SortOf Loc := { shat with pc := pc', spec := 0 }
        have hstep : (specLTS P vinst k).Tr shat .step shatMid := by
          refine Or.inr ⟨hlt, ?_⟩
          simp only [hshatPc]
          exact Or.inr ⟨hnf i, trivial, by simp [specInstStep, hi, shatMid, hvars, hpc', hnc, hsp]⟩
        exact hfinish shatMid (e s.vars) hstep hpc' (by simp [shatMid, hvars, histep.1]) hp' rfl rfl
    | uncond upd nxt =>
      rw [P.instStep_uncond hi] at histep
      obtain ⟨pc', hpc'⟩ := SpecPC.exists_isRedirect vinst (nxt s.vars)
      let shatMid : SpecState Var SortOf Loc :=
        { shat with vars := upd s.vars, pc := pc', spec := 0 }
      have hstep : (specLTS P vinst k).Tr shat .step shatMid := by
        refine Or.inr ⟨hlt, ?_⟩
        simp only [hshatPc]
        exact Or.inr ⟨hnf i, trivial, by simp [specInstStep, hi, shatMid, hvars, hsp, hpc']⟩
      exact hfinish shatMid (nxt s.vars) hstep hpc' (by simp [shatMid, histep.1]) histep.2 rfl rfl
    | assume cond nxt =>
      rw [P.instStep_assume hi] at histep
      rcases histep.2 with ⟨hc, hp'⟩ | ⟨hnc, hp'⟩
      · obtain ⟨pc', hpc'⟩ := SpecPC.exists_isRedirect vinst (nxt s.vars)
        let shatMid : SpecState Var SortOf Loc := { shat with pc := pc', spec := 0 }
        have hstep : (specLTS P vinst k).Tr shat .step shatMid := by
          refine Or.inr ⟨hlt, ?_⟩
          simp only [hshatPc]
          exact Or.inr ⟨hnf i, trivial,
            by simp [specInstStep, hi, shatMid, hvars, hsp, hc, hpc']⟩
        exact hfinish shatMid (nxt s.vars) hstep hpc'
          (by simp [shatMid, hvars, histep.1]) hp' rfl rfl
      · obtain ⟨pc', hpc'⟩ := SpecPC.exists_isRedirect vinst i
        let shatMid : SpecState Var SortOf Loc := { shat with pc := pc', spec := 0 }
        have hstep : (specLTS P vinst k).Tr shat .step shatMid := by
          refine Or.inr ⟨hlt, ?_⟩
          simp only [hshatPc]
          exact Or.inr ⟨hnf i, trivial,
            by simp [specInstStep, hi, shatMid, hvars, hsp, hnc, hpc']⟩
        exact hfinish shatMid i hstep hpc' (by simp [shatMid, hvars, histep.1]) hp' rfl rfl
    | assert cond nxt =>
      rw [P.instStep_assert hi] at histep
      rcases histep.2 with ⟨hc, hp'⟩ | ⟨hnc, hp'⟩
      · obtain ⟨pc', hpc'⟩ := SpecPC.exists_isRedirect vinst (nxt s.vars)
        let shatMid : SpecState Var SortOf Loc := { shat with pc := pc', spec := 0 }
        have hstep : (specLTS P vinst k).Tr shat .step shatMid := by
          refine Or.inr ⟨hlt, ?_⟩
          simp only [hshatPc]
          exact Or.inr ⟨hnf i, trivial,
            by simp [specInstStep, hi, shatMid, hvars, hsp, hc, hpc']⟩
        exact hfinish shatMid (nxt s.vars) hstep hpc'
          (by simp [shatMid, hvars, histep.1]) hp' rfl rfl
      · let shat' : SpecState Var SortOf Loc := { shat with pc := .bot, spec := 0 }
        have hstep : (specLTS P vinst k).Tr shat .step shat' := by
          refine Or.inr ⟨hlt, ?_⟩
          simp only [hshatPc]
          exact Or.inr ⟨hnf i, trivial, by simp [specInstStep, hi, shat', hvars, hsp, hnc]⟩
        refine ⟨shat', ?_, ?_⟩
        · rw [Cslib.LTS.saturate_tr_sTr]
          exact Cslib.LTS.STr.single hstep
        · exact ⟨by simp [shat', hvars, histep.1], by simp [shat', hp', PC.toSpecPC], rfl, hf⟩

/-- When `vinst = ∅` (no auxiliary `a_i` assertions inserted), `simRel B` is a strong one-step
simulation from `M` to `M̂`. -/
theorem lemma_simulation_strong_of_empty {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
    (P : Program Var SortOf Loc) {k : WithTop ℕ} (hk : 0 < k) (B : Set Loc) :
    Cslib.LTS.IsSimulation P.toTransitionSystem.lts (specLTS P ∅ k) (simRel B) := by
  intro s shat hrel μ s' htr
  rcases htr with ⟨rfl, htr⟩
  rcases hrel with ⟨hvars, hpc, hsp, hf⟩
  have hlt : (shat.spec : WithTop ℕ) < k := by simpa [hsp] using hk
  have hnf : ∀ i : Loc, ¬ (shat.fences i = true ∧ 0 < shat.spec) := fun i h ↦ by omega
  have hred : ∀ j : Loc, SpecPC.IsRedirect (∅ : Set Loc) j (.inst j) :=
    fun j ↦ Or.inr ⟨Set.notMem_empty j, rfl⟩
  cases hspc : s.pc with
  | bot =>
    have heq : s' = s := (P.tr_iff_eq_of_bot hspc).mp htr
    subst heq
    exact ⟨shat, Or.inr ⟨hlt, by simp [hpc, hspc, PC.toSpecPC]⟩, ⟨hvars, hpc, hsp, hf⟩⟩
  | inst i =>
    have histep := (P.tr_iff_instStep hspc).mp htr
    have hshatPc : shat.pc = .inst i := by simp [hpc, hspc, PC.toSpecPC]
    cases hi : P.instr i with
    | condBranch cond t e =>
      rw [P.instStep_condBranch hi] at histep
      rcases histep.2 with ⟨hc, hp'⟩ | ⟨hnc, hp'⟩
      · refine ⟨{ shat with pc := .inst (t s.vars), spec := 0 }, Or.inr ⟨hlt, ?_⟩,
          ⟨by simp [hvars, histep.1], by simp [hp', PC.toSpecPC], rfl, hf⟩⟩
        simp only [hshatPc]
        exact Or.inr ⟨hnf i, trivial, by simp [specInstStep, hi, hvars, hred, hc, hsp]⟩
      · refine ⟨{ shat with pc := .inst (e s.vars), spec := 0 }, Or.inr ⟨hlt, ?_⟩,
          ⟨by simp [hvars, histep.1], by simp [hp', PC.toSpecPC], rfl, hf⟩⟩
        simp only [hshatPc]
        exact Or.inr ⟨hnf i, trivial, by simp [specInstStep, hi, hvars, hred, hnc, hsp]⟩
    | uncond upd nxt =>
      rw [P.instStep_uncond hi] at histep
      refine ⟨{ shat with vars := upd s.vars, pc := .inst (nxt s.vars), spec := 0 },
        Or.inr ⟨hlt, ?_⟩, ⟨by simp [histep.1], by simp [histep.2, PC.toSpecPC], rfl, hf⟩⟩
      simp only [hshatPc]
      exact Or.inr ⟨hnf i, trivial, by simp [specInstStep, hi, hvars, hred, hsp]⟩
    | assume cond nxt =>
      rw [P.instStep_assume hi] at histep
      rcases histep.2 with ⟨hc, hp'⟩ | ⟨hnc, hp'⟩
      · refine ⟨{ shat with pc := .inst (nxt s.vars), spec := 0 }, Or.inr ⟨hlt, ?_⟩,
          ⟨by simp [hvars, histep.1], by simp [hp', PC.toSpecPC], rfl, hf⟩⟩
        simp only [hshatPc]
        exact Or.inr ⟨hnf i, trivial, by simp [specInstStep, hi, hvars, hred, hsp, hc]⟩
      · refine ⟨{ shat with pc := .inst i, spec := 0 }, Or.inr ⟨hlt, ?_⟩,
          ⟨by simp [hvars, histep.1], by simp [hp', PC.toSpecPC], rfl, hf⟩⟩
        simp only [hshatPc]
        exact Or.inr ⟨hnf i, trivial, by simp [specInstStep, hi, hvars, hred, hsp, hnc]⟩
    | assert cond nxt =>
      rw [P.instStep_assert hi] at histep
      rcases histep.2 with ⟨hc, hp'⟩ | ⟨hnc, hp'⟩
      · refine ⟨{ shat with pc := .inst (nxt s.vars), spec := 0 }, Or.inr ⟨hlt, ?_⟩,
          ⟨by simp [hvars, histep.1], by simp [hp', PC.toSpecPC], rfl, hf⟩⟩
        simp only [hshatPc]
        exact Or.inr ⟨hnf i, trivial, by simp [specInstStep, hi, hvars, hred, hsp, hc]⟩
      · refine ⟨{ shat with pc := .bot, spec := 0 }, Or.inr ⟨hlt, ?_⟩,
          ⟨by simp [hvars, histep.1], by simp [hp', PC.toSpecPC], rfl, hf⟩⟩
        simp only [hshatPc]
        exact Or.inr ⟨hnf i, trivial, by simp [specInstStep, hi, hvars, hsp, hnc]⟩

/-!
## Non-Speculative Projection and Lemma 2 (`lemma:gspec`, `main.tex:799-809`)
-/

/-- A non-speculative `specInstStep` (`s.spec = 0` and `s'.spec = 0`) directly projects to the
corresponding standard `Program.instStep`. -/
theorem specInstStep_nonSpec_proj {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
    {P : Program Var SortOf Loc} {vinst : Set Loc} {i : Loc}
    {s s' : SpecState Var SortOf Loc}
    (hstep : specInstStep P vinst i s s') (hs : s.spec = 0) (hs' : s'.spec = 0) :
    P.instStep i s.toProgramState s'.toProgramState := by
  cases hi : P.instr i with
  | condBranch cond t e =>
    simp only [specInstStep, hi] at hstep
    rw [P.instStep_condBranch hi]
    simp only [SpecState.toProgramState_vars, SpecState.toProgramState_pc]
    refine ⟨hstep.1, ?_⟩
    rcases hstep.2.2 with ⟨hr, ⟨hc, _, _⟩ | ⟨_, hinc⟩⟩ | ⟨hr, ⟨hnc, _, _⟩ | ⟨_, hinc⟩⟩
    · exact Or.inl ⟨hc, SpecPC.toPC_of_isRedirect hr⟩
    · omega
    · exact Or.inr ⟨hnc, SpecPC.toPC_of_isRedirect hr⟩
    · omega
  | uncond upd nxt =>
    simp only [specInstStep, hi] at hstep
    rw [P.instStep_uncond hi]
    simp only [SpecState.toProgramState_vars, SpecState.toProgramState_pc]
    exact ⟨hstep.1, SpecPC.toPC_of_isRedirect hstep.2.2.1⟩
  | assume cond nxt =>
    simp only [specInstStep, hi] at hstep
    rw [P.instStep_assume hi]
    simp only [SpecState.toProgramState_vars, SpecState.toProgramState_pc]
    refine ⟨hstep.1, ?_⟩
    rcases hstep.2.2.2 with ⟨hc, hr⟩ | ⟨hnc, hr⟩
    · exact Or.inl ⟨hc, SpecPC.toPC_of_isRedirect hr⟩
    · exact Or.inr ⟨hnc, SpecPC.toPC_of_isRedirect hr⟩
  | assert cond nxt =>
    simp only [specInstStep, hi] at hstep
    rw [P.instStep_assert hi]
    simp only [SpecState.toProgramState_vars, SpecState.toProgramState_pc]
    refine ⟨hstep.1, ?_⟩
    rcases hstep.2.2.2 with ⟨hc, hr⟩ | ⟨hnc, hbot⟩
    · exact Or.inl ⟨hc, SpecPC.toPC_of_isRedirect hr⟩
    · exact Or.inr ⟨hnc, by simp [hbot]⟩

/-- A transition in `specTS` with `s.spec = 0` and `s'.spec = 0` either projects to the same
standard program state (at a `.check` step or when `k = 0`) or projects to a genuine standard
transition `P.tr s.toProgramState s'.toProgramState`. -/
theorem specTS_nonSpec_step_proj {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
    {P : Program Var SortOf Loc} {vinst : Set Loc} {k : WithTop ℕ} {B : Set Loc}
    {s s' : SpecState Var SortOf Loc}
    (htr : (specTS P vinst k B).tr s s') (hs : s.spec = 0) (hs' : s'.spec = 0) :
    (s'.toProgramState = s.toProgramState) ∨
      P.tr s.toProgramState s'.toProgramState := by
  rcases htr with ⟨μ, hμ⟩
  rcases hμ with ⟨_, _, rfl⟩ | ⟨_, hbody⟩
  · exact Or.inl rfl
  · cases hpc : s.pc with
    | bot =>
      simp only [hpc] at hbody
      rw [hbody.2]
      exact Or.inl rfl
    | check i =>
      simp only [hpc] at hbody
      rcases hbody with ⟨_, hpos, _, _⟩ | ⟨_, _, rfl⟩ | ⟨_, hpos, _, _⟩
      · omega
      · left
        simp [SpecState.toProgramState, hpc, SpecPC.toPC]
      · omega
    | inst i =>
      simp only [hpc] at hbody
      rcases hbody with ⟨_, hpos, _, _⟩ | ⟨_, _, hstep⟩
      · omega
      · right
        rw [P.tr_iff_instStep (i := i) (by simp [SpecState.toProgramState, hpc, SpecPC.toPC])]
        exact specInstStep_nonSpec_proj hstep hs hs'

/-- Any reachable state of `specTS` with `spec = 0` projects to a reachable state of `M`. -/
theorem specTS_reachable_toProgramState_of_spec_zero {Var : Type u} {SortOf : Var → Type v}
    {Loc : Type w} {P : Program Var SortOf Loc} {vinst : Set Loc} {k : WithTop ℕ} {B : Set Loc}
    {s : SpecState Var SortOf Loc} (hr : (specTS P vinst k B).Reachable s) (hsp : s.spec = 0) :
    P.toTransitionSystem.Reachable s.toProgramState := by
  rw [TransitionSystem.reachable_iff_exists_reachableIn] at hr
  rcases hr with ⟨n, hn⟩
  induction hn with
  | @init s₁ hinit =>
    change specInit P B _ at hinit
    rcases hinit with ⟨s₀, h0, hv, hpc, _, _⟩
    have heq : s₁.toProgramState = s₀ := by
      apply ProgramState.ext
      · exact hv
      · simp only [SpecState.toProgramState, hpc]
        cases s₀.pc <;> rfl
    rw [heq]
    exact .of_init h0
  | mono _ ih => exact ih hsp
  | @step _ s₁ s₂ _ htr ih =>
    have hs₁ : s₁.spec = 0 := by
      rcases htr with ⟨μ, hμ⟩
      have hle := specLTS_spec_le hμ
      omega
    have hr₁ := ih hs₁
    rcases specTS_nonSpec_step_proj htr hs₁ hsp with heq | hptr
    · rwa [heq]
    · exact hr₁.step ((TransitionSystem.tr_ofRel P.init P.tr _ _).mpr hptr)

/-- **Lemma 2 (`lemma:gspec`, `main.tex:799-809`)**: assuming the non-speculative program `M` is
SAFE with respect to `Bad` (so `pc = ⊥` cannot be reached without speculation), any execution
`π = σ_0, …, σ_n` of `M̂` with `σ_n ⊨ Bad̂` satisfies:
(i) `σ_0.spec = 0`,
(ii) `σ_n.spec > 0`, and
(iii) there exists a unique `0 ≤ j < n` such that `σ_j.spec = 0` and `σ_{j+1}.spec > 0`. -/
theorem lemma_gspec {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
    {P : Program Var SortOf Loc} {vinst : Set Loc} {k : WithTop ℕ} {B : Set Loc}
    (hsafeM : P.toTransitionSystem.IsSafe Program.bad)
    {π : List (SpecState Var SortOf Loc)} (hex : (specTS P vinst k B).IsExecution π)
    (hbad : specBad (π.getLast hex.ne_nil)) :
    (π[0]'(List.length_pos_iff_ne_nil.mpr hex.ne_nil)).spec = 0 ∧
    0 < (π.getLast hex.ne_nil).spec ∧
    ∃! j : ℕ, ∃ hj : j + 1 < π.length, π[j].spec = 0 ∧ 0 < π[j + 1].spec := by
  have hpos_len : 0 < π.length := List.length_pos_iff_ne_nil.mpr hex.ne_nil
  have h0 : π[0].spec = 0 := by
    have hi := hex.head_init
    rw [List.head_eq_getElem] at hi
    change specInit P B _ at hi
    rcases hi with ⟨_, _, _, _, hsp, _⟩
    exact hsp
  have hlast_pos : 0 < (π.getLast hex.ne_nil).spec := by
    by_contra hnot
    have hsp0 : (π.getLast hex.ne_nil).spec = 0 := by omega
    have hreach : (specTS P vinst k B).Reachable (π.getLast hex.ne_nil) := by
      rw [TransitionSystem.reachable_iff_exists_execution]
      exact ⟨π, hex, rfl⟩
    have hreachM := specTS_reachable_toProgramState_of_spec_zero hreach hsp0
    have hbadM : Program.bad (π.getLast hex.ne_nil).toProgramState := by
      have hpc : (π.getLast hex.ne_nil).pc = .bot := hbad
      simp [hpc]
    exact (TransitionSystem.isSafe_iff_forall_reachable.mp hsafeM) _ hreachM hbadM
  refine ⟨h0, hlast_pos, ?_⟩
  classical
  have hex_pos : ∃ m : ℕ, ∃ hm : m < π.length, 0 < π[m].spec := by
    refine ⟨π.length - 1, by omega, ?_⟩
    rw [← List.getLast_eq_getElem hex.ne_nil]
    exact hlast_pos
  let m := Nat.find hex_pos
  rcases Nat.find_spec hex_pos with ⟨hm_lt, hm_pos⟩
  change m < π.length at hm_lt
  change 0 < π[m].spec at hm_pos
  have hm_gt : 0 < m := by
    by_contra hle
    have hm0 : m = 0 := by omega
    have hpos0 : 0 < π[0].spec := by
      simpa only [hm0] using hm_pos
    omega
  have hprev0 : π[m - 1].spec = 0 := by
    by_contra hne
    have hpos' : 0 < π[m - 1].spec := Nat.pos_of_ne_zero hne
    exact Nat.find_min hex_pos (by omega : m - 1 < m) ⟨by omega, hpos'⟩
  refine ⟨m - 1, ⟨by omega, hprev0, ?_⟩, ?_⟩
  · have hidx : m - 1 + 1 = m := by omega
    simpa only [hidx] using hm_pos
  · rintro j ⟨hj_lt, hj0, hj1_pos⟩
    have hge : m ≤ j + 1 := Nat.find_min' hex_pos ⟨hj_lt, hj1_pos⟩
    have hlt_j : j < m := by
      by_contra hge'
      have hmono := specTS_spec_mono_index hex.isPath (by omega : m ≤ j) (by omega)
      exact absurd (hj0 ▸ hmono) (not_le_of_gt hm_pos)
    omega

/-!
## Lemma 3 (`lemma:soundness`, `main.tex:811-818`): Speculative Constant-Time Security
-/

/-- A vulnerable instruction `i ∈ tm.vinst` executes (and emits a side-channel memory observation)
at speculative state `s` either non-speculatively (`pc = .inst i`) or speculatively when arriving
at `a_i` (`pc = .check i`) within the speculation window (`0 < spec < k`) without an active fence
(`fences i = false`). -/
def IsVulnerableExec {Var : Type u} {SortOf : Var → Type v} {Loc : Type w} {Obs : Type z}
    (tm : ThreatModel Var SortOf Loc Obs) (k : WithTop ℕ)
    (s : SpecState Var SortOf Loc) (i : Loc) : Prop :=
  i ∈ tm.vinst ∧
    (s.pc = .inst i ∨
      (s.pc = .check i ∧ 0 < s.spec ∧ (s.spec : WithTop ℕ) < k ∧ s.fences i = false))

/-- Characterization of `IsVulnerableExec`. -/
theorem isVulnerableExec_iff {Var : Type u} {SortOf : Var → Type v} {Loc : Type w} {Obs : Type z}
    {tm : ThreatModel Var SortOf Loc Obs} {k : WithTop ℕ}
    {s : SpecState Var SortOf Loc} {i : Loc} :
    IsVulnerableExec tm k s i ↔
      i ∈ tm.vinst ∧
        (s.pc = .inst i ∨
          (s.pc = .check i ∧ 0 < s.spec ∧ (s.spec : WithTop ℕ) < k ∧ s.fences i = false)) :=
  Iff.rfl

/-- Two speculative states are memory-observation indistinguishable under threat model `tm` and
speculation bound `k`: whenever either state performs a vulnerable memory access `i ∈ tm.vinst`,
both perform it and emit the same observation `tm.memObs i`. -/
def SpecMemIndistinguishable {Var : Type u} {SortOf : Var → Type v} {Loc : Type w} {Obs : Type z}
    (tm : ThreatModel Var SortOf Loc Obs) (k : WithTop ℕ)
    (s₁ s₂ : SpecState Var SortOf Loc) : Prop :=
  (∀ i, IsVulnerableExec tm k s₁ i →
    IsVulnerableExec tm k s₂ i ∧ tm.memObs i s₁.vars = tm.memObs i s₂.vars) ∧
  (∀ i, IsVulnerableExec tm k s₂ i →
    IsVulnerableExec tm k s₁ i ∧ tm.memObs i s₁.vars = tm.memObs i s₂.vars)

/-- Characterization of `SpecMemIndistinguishable`. -/
theorem specMemIndistinguishable_iff {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
    {Obs : Type z} {tm : ThreatModel Var SortOf Loc Obs} {k : WithTop ℕ}
    {s₁ s₂ : SpecState Var SortOf Loc} :
    SpecMemIndistinguishable tm k s₁ s₂ ↔
      (∀ i, IsVulnerableExec tm k s₁ i →
        IsVulnerableExec tm k s₂ i ∧ tm.memObs i s₁.vars = tm.memObs i s₂.vars) ∧
      (∀ i, IsVulnerableExec tm k s₂ i →
        IsVulnerableExec tm k s₁ i ∧ tm.memObs i s₁.vars = tm.memObs i s₂.vars) :=
  Iff.rfl

/-- Speculative Constant-Time Security (`main.tex:651-658, 762-769, 811-818`): any two equal-length
executions of `M̂` agreeing on all low-security variables `L = X \ H` and on `spec` (since
`spec ∈ L`) produce identical `VInst`-observations at every step, and identical control flow `pc`
on every non-speculative step (`spec = 0`). -/
def IsSpecConstantTimeSecure {Var : Type u} {SortOf : Var → Type v} {Loc : Type w} {Obs : Type z}
    (P : Program Var SortOf Loc) (H : Set Var) (tm : ThreatModel Var SortOf Loc Obs)
    (k : WithTop ℕ) (B : Set Loc) : Prop :=
  ∀ (π₁ π₂ : List (SpecState Var SortOf Loc)),
    (specTS P tm.vinst k B).IsExecution π₁ →
    (specTS P tm.vinst k B).IsExecution π₂ →
    π₁.length = π₂.length →
    (∀ (t : ℕ) (ht₁ : t < π₁.length) (ht₂ : t < π₂.length),
      LowEquiv H π₁[t].vars π₂[t].vars ∧ π₁[t].spec = π₂[t].spec) →
    ∀ (t : ℕ) (ht₁ : t < π₁.length) (ht₂ : t < π₂.length),
      SpecMemIndistinguishable tm k π₁[t] π₂[t] ∧
        (π₁[t].spec = 0 → π₁[t].pc = π₂[t].pc)

/-- Characterization of `IsSpecConstantTimeSecure`. -/
theorem isSpecConstantTimeSecure_iff {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
    {Obs : Type z} {P : Program Var SortOf Loc} {H : Set Var}
    {tm : ThreatModel Var SortOf Loc Obs} {k : WithTop ℕ} {B : Set Loc} :
    IsSpecConstantTimeSecure P H tm k B ↔
      ∀ (π₁ π₂ : List (SpecState Var SortOf Loc)),
        (specTS P tm.vinst k B).IsExecution π₁ →
        (specTS P tm.vinst k B).IsExecution π₂ →
        π₁.length = π₂.length →
        (∀ (t : ℕ) (ht₁ : t < π₁.length) (ht₂ : t < π₂.length),
          LowEquiv H π₁[t].vars π₂[t].vars ∧ π₁[t].spec = π₂[t].spec) →
        ∀ (t : ℕ) (ht₁ : t < π₁.length) (ht₂ : t < π₂.length),
          SpecMemIndistinguishable tm k π₁[t] π₂[t] ∧
            (π₁[t].spec = 0 → π₁[t].pc = π₂[t].pc) :=
  Iff.rfl

/-- Speculative Constant-Time Security implies indistinguishability of any two low-equivalent
infinite executions agreeing on `spec`. -/
theorem IsSpecConstantTimeSecure.omega {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
    {Obs : Type z} {P : Program Var SortOf Loc} {H : Set Var}
    {tm : ThreatModel Var SortOf Loc Obs} {k : WithTop ℕ} {B : Set Loc}
    (hsct : IsSpecConstantTimeSecure P H tm k B)
    {π₁ π₂ : Cslib.ωSequence (SpecState Var SortOf Loc)}
    (h₁ : (specTS P tm.vinst k B).IsOmegaExecution π₁)
    (h₂ : (specTS P tm.vinst k B).IsOmegaExecution π₂)
    (hlow : ∀ t, LowEquiv H (π₁ t).vars (π₂ t).vars ∧ (π₁ t).spec = (π₂ t).spec) (t : ℕ) :
    SpecMemIndistinguishable tm k (π₁ t) (π₂ t) ∧
      ((π₁ t).spec = 0 → (π₁ t).pc = (π₂ t).pc) := by
  have hex₁ := h₁.take_isExecution t
  have hex₂ := h₂.take_isExecution t
  have hlen₁ : (π₁.extract 0 (t + 1)).length = t + 1 := by simp
  have hlen₂ : (π₂.extract 0 (t + 1)).length = t + 1 := by simp
  have hres := hsct (π₁.extract 0 (t + 1)) (π₂.extract 0 (t + 1)) hex₁ hex₂ (by omega)
    (fun j hj₁ hj₂ ↦ by
      rw [Cslib.ωSequence.get_extract (by omega), Cslib.ωSequence.get_extract (by omega)]
      simpa only [Nat.zero_add] using hlow j)
    t (by omega) (by omega)
  rw [Cslib.ωSequence.get_extract (by omega), Cslib.ωSequence.get_extract (by omega)] at hres
  simpa only [Nat.zero_add] using hres

/-- Helper: when `specTS` is SAFE with respect to `specBad`, no reachable state with `spec > 0`
can perform a vulnerable memory access `i ∈ tm.vinst`. -/
theorem not_isVulnerableExec_of_safe_of_spec_pos {Var : Type u} {SortOf : Var → Type v}
    {Loc : Type w} {Obs : Type z} {P : Program Var SortOf Loc}
    {tm : ThreatModel Var SortOf Loc Obs} {k : WithTop ℕ} {B : Set Loc}
    (hsafe : (specTS P tm.vinst k B).IsSafe specBad)
    {s : SpecState Var SortOf Loc} (hr : (specTS P tm.vinst k B).Reachable s)
    (hpos : 0 < s.spec) (i : Loc) : ¬ IsVulnerableExec tm k s i := by
  rintro ⟨hi, hinst | ⟨hchk, _, hlt, hff⟩⟩
  · have h0 := specTS_spec_eq_zero_of_vinst_reachable hr hi hinst
    omega
  · have hstep : (specTS P tm.vinst k B).tr s { s with pc := .bot } := by
      refine ⟨.step, Or.inr ⟨hlt, ?_⟩⟩
      simp only [hchk]
      exact Or.inr (Or.inr ⟨hff, hpos, trivial, trivial⟩)
    exact (TransitionSystem.isSafe_iff_forall_reachable.mp hsafe) _ (hr.step hstep) rfl

/-- Helper for Lemma 3: if two non-speculative steps start at the same `.inst i` and end with
identical projected standard `pc`, then their extended `SpecPC` values are also equal. -/
private theorem specPC_eq_of_nonSpec_step {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
    {P : Program Var SortOf Loc} {vinst : Set Loc} {k : WithTop ℕ} {B : Set Loc}
    {s₁ s₁' s₂ s₂' : SpecState Var SortOf Loc} {i : Loc}
    (htr₁ : (specTS P vinst k B).tr s₁ s₁') (htr₂ : (specTS P vinst k B).tr s₂ s₂')
    (hk : 0 < k) (hpc₁ : s₁.pc = .inst i) (hpc₂ : s₂.pc = .inst i)
    (hsp₁ : s₁.spec = 0) (hsp₂ : s₂.spec = 0)
    (hproj : s₁'.pc.toPC = s₂'.pc.toPC) : s₁'.pc = s₂'.pc := by
  have hspecInst_red : ∀ {s s' : SpecState Var SortOf Loc},
      specInstStep P vinst i s s' →
      (s'.pc = .bot ∨ ∃ j : Loc, SpecPC.IsRedirect vinst j s'.pc) := by
    intro s s' hst
    cases hi : P.instr i with
    | condBranch cond t e =>
      simp only [specInstStep, hi] at hst
      rcases hst.2.2 with ⟨hr, _⟩ | ⟨hr, _⟩
      · exact Or.inr ⟨t s.vars, hr⟩
      · exact Or.inr ⟨e s.vars, hr⟩
    | uncond upd nxt =>
      simp only [specInstStep, hi] at hst
      exact Or.inr ⟨nxt s.vars, hst.2.2.1⟩
    | assume cond nxt =>
      simp only [specInstStep, hi] at hst
      rcases hst.2.2.2 with ⟨_, hr⟩ | ⟨_, hr⟩
      · exact Or.inr ⟨nxt s.vars, hr⟩
      · exact Or.inr ⟨i, hr⟩
    | assert cond nxt =>
      simp only [specInstStep, hi] at hst
      rcases hst.2.2.2 with ⟨_, hr⟩ | ⟨_, hbot⟩
      · exact Or.inr ⟨nxt s.vars, hr⟩
      · exact Or.inl hbot
  have hextract : ∀ {s s' : SpecState Var SortOf Loc},
      (specTS P vinst k B).tr s s' → s.pc = .inst i → s.spec = 0 →
      specInstStep P vinst i s s' := by
    intro s s' htr hpc hsp
    rcases htr with ⟨μ, hμ⟩
    rcases hμ with ⟨hle, _, _⟩ | ⟨_, hbody⟩
    · exfalso
      have hlt : (s.spec : WithTop ℕ) < k := by simpa [hsp] using hk
      exact not_lt_of_ge hle hlt
    · simp only [hpc] at hbody
      rcases hbody with ⟨_, hpos, _, _⟩ | ⟨_, _, hst⟩
      · omega
      · exact hst
  have hr₁ := hspecInst_red (hextract htr₁ hpc₁ hsp₁)
  have hr₂ := hspecInst_red (hextract htr₂ hpc₂ hsp₂)
  rcases hr₁ with hbot₁ | ⟨j₁, hrj₁⟩ <;> rcases hr₂ with hbot₂ | ⟨j₂, hrj₂⟩
  · rw [hbot₁, hbot₂]
  · rw [hbot₁, SpecPC.toPC_of_isRedirect hrj₂] at hproj
    cases hproj
  · rw [hbot₂, SpecPC.toPC_of_isRedirect hrj₁] at hproj
    cases hproj
  · rw [SpecPC.toPC_of_isRedirect hrj₁, SpecPC.toPC_of_isRedirect hrj₂] at hproj
    cases hproj
    exact SpecPC.isRedirect_unique hrj₁ hrj₂

/-- **Lemma 3 (`lemma:soundness`, `main.tex:811-818`)**: if the non-speculative transition system
`M` is Constant-Time Secure with respect to high-security variables `H` and threat model `tm`,
and `M̂` is SAFE with respect to `Bad̂` (under any positive speculation bound `0 < k` and fence
set `B`), then `M̂` is Speculative Constant-Time Secure (i.e., `P` does not leak information
under speculation). -/
theorem lemma_soundness {Var : Type u} {SortOf : Var → Type v} {Loc : Type w} {Obs : Type z}
    {P : Program Var SortOf Loc} {H : Set Var} {tm : ThreatModel Var SortOf Loc Obs}
    {k : WithTop ℕ} {B : Set Loc}
    (hk : 0 < k)
    (hct : P.IsConstantTimeSecure H tm)
    (hsafe : (specTS P tm.vinst k B).IsSafe specBad) :
    IsSpecConstantTimeSecure P H tm k B := by
  intro π₁ π₂ hex₁ hex₂ hlen hlow
  have hextractInst : ∀ {s s' : SpecState Var SortOf Loc} {i : Loc},
      (specTS P tm.vinst k B).tr s s' → s.pc = .inst i → s.spec = 0 → s'.spec = 0 →
      P.tr s.toProgramState s'.toProgramState := by
    intro s s' i htr hpc hsp hsp'
    rcases htr with ⟨μ, hμ⟩
    rcases hμ with ⟨hle, _, _⟩ | ⟨_, hbody⟩
    · exact absurd (by simpa [hsp] using hk) (not_lt_of_ge hle)
    · simp only [hpc] at hbody
      rcases hbody with ⟨_, hpos, _, _⟩ | ⟨_, _, hst⟩
      · omega
      · rw [P.tr_iff_instStep (i := i) (by simp [SpecState.toProgramState, hpc, SpecPC.toPC])]
        exact specInstStep_nonSpec_proj hst hsp hsp'
  have hprefix :
      ∀ (t : ℕ) (ht₁ : t < π₁.length) (ht₂ : t < π₂.length),
        π₁[t].spec = 0 →
        π₁[t].pc = π₂[t].pc ∧
        StateIndistinguishable tm π₁[t].toProgramState π₂[t].toProgramState ∧
        ∃ (ρ₁ ρ₂ : List (ProgramState Var SortOf Loc))
          (hρ₁ : P.toTransitionSystem.IsExecution ρ₁)
          (hρ₂ : P.toTransitionSystem.IsExecution ρ₂),
          ρ₁.length = ρ₂.length ∧
          ρ₁.getLast hρ₁.ne_nil = π₁[t].toProgramState ∧
          ρ₂.getLast hρ₂.ne_nil = π₂[t].toProgramState ∧
          ∀ (r : ℕ) (hr₁ : r < ρ₁.length) (hr₂ : r < ρ₂.length),
            LowEquiv H ρ₁[r].vars ρ₂[r].vars := by
    intro t
    induction t with
    | zero =>
      intro ht₁ ht₂ _
      have hi₁ := hex₁.head_init
      have hi₂ := hex₂.head_init
      rw [List.head_eq_getElem] at hi₁ hi₂
      change specInit P B _ at hi₁
      change specInit P B _ at hi₂
      rcases hi₁ with ⟨s₁, hs₁_init, hv₁, hpc₁, _, _⟩
      rcases hi₂ with ⟨s₂, hs₂_init, hv₂, hpc₂, _, _⟩
      have heq₁ : π₁[0].toProgramState = s₁ := by
        apply ProgramState.ext
        · exact hv₁
        · simp only [SpecState.toProgramState, hpc₁]
          cases s₁.pc <;> rfl
      have heq₂ : π₂[0].toProgramState = s₂ := by
        apply ProgramState.ext
        · exact hv₂
        · simp only [SpecState.toProgramState, hpc₂]
          cases s₂.pc <;> rfl
      have hρ₁ : P.toTransitionSystem.IsExecution [π₁[0].toProgramState] :=
        TransitionSystem.isExecution_singleton (heq₁.symm ▸ hs₁_init)
      have hρ₂ : P.toTransitionSystem.IsExecution [π₂[0].toProgramState] :=
        TransitionSystem.isExecution_singleton (heq₂.symm ▸ hs₂_init)
      have hlow0 : ∀ (r : ℕ) (hr₁ : r < [π₁[0].toProgramState].length)
          (hr₂ : r < [π₂[0].toProgramState].length),
          LowEquiv H ([π₁[0].toProgramState][r]).vars ([π₂[0].toProgramState][r]).vars := by
        intro r hr₁ hr₂
        have hr0 : r = 0 := by simp at hr₁; omega
        subst hr0
        exact (hlow 0 ht₁ ht₂).1
      have hind := hct.apply hρ₁ hρ₂ rfl hlow0 (k := 0) (by simp) (by simp)
      have hpceq : π₁[0].pc = π₂[0].pc := by
        have hpc_prog : s₁.pc = s₂.pc := by
          have h := hind.pc_eq
          simpa [heq₁, heq₂] using h
        rw [hpc₁, hpc₂, hpc_prog]
      exact ⟨hpceq, hind, [π₁[0].toProgramState], [π₂[0].toProgramState], hρ₁, hρ₂, rfl,
        rfl, rfl, hlow0⟩
    | succ t ih =>
      intro ht₁ ht₂ hsp₁_succ
      have ht₁' : t < π₁.length := by omega
      have ht₂' : t < π₂.length := by omega
      have hsp₂_succ : π₂[t + 1].spec = 0 := by
        rw [← (hlow (t + 1) ht₁ ht₂).2, hsp₁_succ]
      have hstep₁ := (TransitionSystem.isPath_iff_index.mp hex₁.isPath).2 t ht₁
      have hstep₂ := (TransitionSystem.isPath_iff_index.mp hex₂.isPath).2 t ht₂
      have hsp₁_t : π₁[t].spec = 0 := by
        rcases hstep₁ with ⟨μ, hμ⟩
        have hle := specLTS_spec_le hμ
        omega
      have hsp₂_t : π₂[t].spec = 0 := by
        rw [← (hlow t ht₁' ht₂').2, hsp₁_t]
      obtain ⟨hpc_t, hind_t, ρ₁, ρ₂, hρ₁, hρ₂, hρlen, hlast₁, hlast₂, hρlow⟩ :=
        ih ht₁' ht₂' hsp₁_t
      cases hpc_case : π₁[t].pc with
      | check i =>
        have hpc₂_t : π₂[t].pc = .check i := hpc_t.symm.trans hpc_case
        have hlt₁ : (π₁[t].spec : WithTop ℕ) < k := by simpa [hsp₁_t] using hk
        have hlt₂ : (π₂[t].spec : WithTop ℕ) < k := by simpa [hsp₂_t] using hk
        have hnext₁ : π₁[t + 1] = { π₁[t] with pc := .inst i } := by
          rcases hstep₁ with ⟨μ, hμ⟩
          rcases hμ with ⟨hle, _, _⟩ | ⟨_, hbody⟩
          · exact absurd hlt₁ (not_lt_of_ge hle)
          · simp only [hpc_case] at hbody
            rcases hbody with ⟨_, hpos, _, _⟩ | ⟨_, _, heq⟩ | ⟨_, hpos, _, _⟩
            · omega
            · exact heq
            · omega
        have hnext₂ : π₂[t + 1] = { π₂[t] with pc := .inst i } := by
          rcases hstep₂ with ⟨μ, hμ⟩
          rcases hμ with ⟨hle, _, _⟩ | ⟨_, hbody⟩
          · exact absurd hlt₂ (not_lt_of_ge hle)
          · simp only [hpc₂_t] at hbody
            rcases hbody with ⟨_, hpos, _, _⟩ | ⟨_, _, heq⟩ | ⟨_, hpos, _, _⟩
            · omega
            · exact heq
            · omega
        have hps₁ : π₁[t + 1].toProgramState = π₁[t].toProgramState := by
          simp [SpecState.toProgramState, hnext₁, hpc_case, SpecPC.toPC]
        have hps₂ : π₂[t + 1].toProgramState = π₂[t].toProgramState := by
          simp [SpecState.toProgramState, hnext₂, hpc₂_t, SpecPC.toPC]
        refine ⟨by simp [hnext₁, hnext₂], ?_, ρ₁, ρ₂, hρ₁, hρ₂, hρlen,
          hlast₁.trans hps₁.symm, hlast₂.trans hps₂.symm, hρlow⟩
        rw [hps₁, hps₂]
        exact hind_t
      | bot =>
        have hpc₂_t : π₂[t].pc = .bot := hpc_t.symm.trans hpc_case
        have hnext₁ : π₁[t + 1] = π₁[t] := specTS_bot_stutters hstep₁ hpc_case
        have hnext₂ : π₂[t + 1] = π₂[t] := specTS_bot_stutters hstep₂ hpc₂_t
        refine ⟨by rw [hnext₁, hnext₂, hpc_t], by rw [hnext₁, hnext₂]; exact hind_t,
          ρ₁, ρ₂, hρ₁, hρ₂, hρlen, by rw [hnext₁]; exact hlast₁,
          by rw [hnext₂]; exact hlast₂, hρlow⟩
      | inst i =>
        have hpc₂_t : π₂[t].pc = .inst i := hpc_t.symm.trans hpc_case
        have hptr₁ := hextractInst hstep₁ hpc_case hsp₁_t hsp₁_succ
        have hptr₂ := hextractInst hstep₂ hpc₂_t hsp₂_t hsp₂_succ
        let ρ₁' := ρ₁ ++ [π₁[t + 1].toProgramState]
        let ρ₂' := ρ₂ ++ [π₂[t + 1].toProgramState]
        have hne₁' : ρ₁' ≠ [] := by simp [ρ₁']
        have hne₂' : ρ₂' ≠ [] := by simp [ρ₂']
        have hpath₁' : P.toTransitionSystem.IsPath ρ₁' := by
          refine hρ₁.isPath.append (P.toTransitionSystem.isPath_singleton _) ?_
          rw [hlast₁, List.head_cons, Program.tr_toTransitionSystem]
          exact hptr₁
        have hpath₂' : P.toTransitionSystem.IsPath ρ₂' := by
          refine hρ₂.isPath.append (P.toTransitionSystem.isPath_singleton _) ?_
          rw [hlast₂, List.head_cons, Program.tr_toTransitionSystem]
          exact hptr₂
        have hρ₁' : P.toTransitionSystem.IsExecution ρ₁' := by
          refine TransitionSystem.IsExecution.mk hne₁' ?_ hpath₁'
          rw [List.head_append_of_ne_nil hρ₁.ne_nil]
          exact hρ₁.head_init
        have hρ₂' : P.toTransitionSystem.IsExecution ρ₂' := by
          refine TransitionSystem.IsExecution.mk hne₂' ?_ hpath₂'
          rw [List.head_append_of_ne_nil hρ₂.ne_nil]
          exact hρ₂.head_init
        have hρlen' : ρ₁'.length = ρ₂'.length := by simp [ρ₁', ρ₂', hρlen]
        have hρlow' : ∀ (r : ℕ) (hr₁ : r < ρ₁'.length) (hr₂ : r < ρ₂'.length),
            LowEquiv H ρ₁'[r].vars ρ₂'[r].vars := by
          intro r hr₁ hr₂
          by_cases hlt : r < ρ₁.length
          · simp only [ρ₁', ρ₂', List.getElem_append_left hlt,
              List.getElem_append_left (hρlen ▸ hlt)]
            exact hρlow r hlt (hρlen ▸ hlt)
          · have hreq : r = ρ₁.length := by simp [ρ₁'] at hr₁; omega
            have hget₁ : ρ₁'[r] = π₁[t + 1].toProgramState := by
              simp [ρ₁', hreq]
            have hget₂ : ρ₂'[r] = π₂[t + 1].toProgramState := by
              simp [ρ₂', hreq, hρlen]
            rw [hget₁, hget₂]
            exact (hlow (t + 1) ht₁ ht₂).1
        have hind' := hct.apply hρ₁' hρ₂' hρlen' hρlow'
          (k := ρ₁.length) (by simp [ρ₁']) (by simp [ρ₂', hρlen])
        have hget₁ : ρ₁'[ρ₁.length]'(by simp [ρ₁']) = π₁[t + 1].toProgramState := by
          simp [ρ₁']
        have hget₂ : ρ₂'[ρ₁.length]'(by simp [ρ₂', hρlen]) = π₂[t + 1].toProgramState := by
          simp [ρ₂', hρlen]
        rw [hget₁, hget₂] at hind'
        have hpc_next : π₁[t + 1].pc = π₂[t + 1].pc :=
          specPC_eq_of_nonSpec_step hstep₁ hstep₂ hk hpc_case hpc₂_t hsp₁_t hsp₂_t hind'.pc_eq
        refine ⟨hpc_next, hind', ρ₁', ρ₂', hρ₁', hρ₂', hρlen', ?_, ?_, hρlow'⟩
        · simp [ρ₁']
        · simp [ρ₂']
  intro t ht₁ ht₂
  by_cases hsp : π₁[t].spec = 0
  · have hsp₂ : π₂[t].spec = 0 := by rw [← (hlow t ht₁ ht₂).2, hsp]
    obtain ⟨hpc_eq, hind, _⟩ := hprefix t ht₁ ht₂ hsp
    refine ⟨⟨?_, ?_⟩, fun _ ↦ hpc_eq⟩
    · rintro i ⟨hi, hinst | ⟨_, hpos, _, _⟩⟩
      · refine ⟨⟨hi, Or.inl (hpc_eq.symm.trans hinst)⟩, ?_⟩
        exact hind.memObs_eq (by simp [SpecState.toProgramState, hinst, SpecPC.toPC]) hi
      · omega
    · rintro i ⟨hi, hinst | ⟨_, hpos, _, _⟩⟩
      · refine ⟨⟨hi, Or.inl (hpc_eq.trans hinst)⟩, ?_⟩
        exact hind.memObs_eq (by simp [SpecState.toProgramState, hpc_eq, hinst, SpecPC.toPC]) hi
      · omega
  · have hpos₁ : 0 < π₁[t].spec := Nat.pos_of_ne_zero hsp
    have hpos₂ : 0 < π₂[t].spec := by rw [← (hlow t ht₁ ht₂).2]; exact hpos₁
    have hno₁ := not_isVulnerableExec_of_safe_of_spec_pos hsafe (hex₁.mem_reachable ht₁) hpos₁
    have hno₂ := not_isVulnerableExec_of_safe_of_spec_pos hsafe (hex₂.mem_reachable ht₂) hpos₂
    exact ⟨⟨fun i h ↦ absurd h (hno₁ i), fun i h ↦ absurd h (hno₂ i)⟩, fun h0 ↦ absurd h0 hsp⟩

end Papers.arxiv_2305_10092

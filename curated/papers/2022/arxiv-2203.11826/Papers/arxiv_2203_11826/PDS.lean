module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshiaki Takata, Ryoma Senda, Hiroyuki
   Seki, "Reduction of Register Pushdown Systems with Freshness Property to Pushdown Systems in
   LTL Model Checking", arXiv:2203.11826v1, https://arxiv.org/abs/2203.11826, DOI:
   https://doi.org/10.1587/transinf.2022EDL8030. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.OmegaSequence.Defs
public import Cslib.Foundations.Semantics.LTS.Relation
public import Mathlib.Logic.Relation
public import Papers.arxiv_2203_11826.LTL

/-!
# Pushdown Systems and Nondeterministic Finite Automata

Formalization of Section 2.2 (*Pushdown systems and finite automata*, Definitions 1–3) and the
PDS versions of Definitions 7–8 (Section 4) of Takata, Senda, and Seki (`arXiv:2203.11826v1`,
`main.tex:429-502, 792-793`).

## Main definitions

* `Papers.arxiv_2203_11826.Command`: stack commands `Com(Γ) = {pop, skip} ∪ {push(γ) | γ ∈ Γ}`.
* `Papers.arxiv_2203_11826.PDS`, `PDSRule`, `PDSConfig`: pushdown systems, transition rules,
  and instantaneous descriptions (Definition 1, `main.tex:437-467`).
* `Papers.arxiv_2203_11826.PDS.Step`, `PDS.IsRun`, `PDS.toLTS`: transition relation, infinite
  runs, and `Cslib.LTS` view of a PDS.
* `Papers.arxiv_2203_11826.NFA`, `NFARule`, `NFA.basePDS`, `NFA.Step`, `NFA.language`:
  nondeterministic finite automata as pop-only PDSs and their accepted ID languages
  (Definition 2, `main.tex:473-491`).
* `Papers.arxiv_2203_11826.PDS.IsRegular`, `PDS.IsRegularValuation`, `PDS.SatisfiesLTL`:
  regular sets of PDS IDs, regular valuations, and LTL model checking for PDSs (Definition 3,
  `main.tex:497-502`; Section 4, `main.tex:792-793`).
-/

public section

namespace Papers.arxiv_2203_11826

open Cslib

/-- Stack commands `Com(Γ) = {pop, skip} ∪ {push(γ) | γ ∈ Γ}` (`main.tex:431-434`). -/
inductive Command (Γ : Type*) : Type _ where
  /-- Pop the top symbol from the stack. -/
  | pop : Command Γ
  /-- Leave the stack unchanged. -/
  | skip : Command Γ
  /-- Push a new symbol `γ` onto the stack. -/
  | push (γ : Γ) : Command Γ
  deriving DecidableEq

/-- A pushdown transition rule `(p, γ) → (q, com)` (`main.tex:442-445`). -/
@[ext]
structure PDSRule (P Γ : Type*) : Type _ where
  /-- Source control state. -/
  src : P
  /-- Required top stack symbol. -/
  top : Γ
  /-- Target control state. -/
  dst : P
  /-- Stack command to execute. -/
  cmd : Command Γ
  deriving DecidableEq

/-- A pushdown system (PDS) `P = (P, Δ)` over a stack alphabet `Γ`
(Definition 1, `main.tex:437-445`). -/
@[ext]
structure PDS (P Γ : Type*) : Type _ where
  /-- Set of transition rules `Δ ⊆ P × Γ × P × Com(Γ)`. -/
  rules : Set (PDSRule P Γ)

/-- An instantaneous description (ID) `(p, w) ∈ P × Γ*` of a PDS
(Definition 1, `main.tex:447-449`). -/
@[ext]
structure PDSConfig (P Γ : Type*) : Type _ where
  /-- Current control state. -/
  state : P
  /-- Current stack content (head is the top of the stack). -/
  stack : List Γ
  deriving DecidableEq

/-- Stack update function `upds'` for a PDS (`main.tex:453-455`). -/
@[expose] def Command.applyPDS {Γ : Type*} : List Γ → Command Γ → List Γ
  | [], _ => []
  | _ :: v, .pop => v
  | γ :: v, .skip => γ :: v
  | γ :: v, .push γ' => γ' :: γ :: v

namespace PDS

variable {P Γ : Type*}

/-- One-step transition relation `⇒_P` on PDS IDs (Definition 1, `main.tex:450-463`).
An ID with an empty stack has no outgoing transition. -/
inductive Step (M : PDS P Γ) : PDSConfig P Γ → PDSConfig P Γ → Prop where
  | mk {p q : P} {γ : Γ} {v : List Γ} {com : Command Γ} :
      ⟨p, γ, q, com⟩ ∈ M.rules →
      Step M ⟨p, γ :: v⟩ ⟨q, com.applyPDS (γ :: v)⟩

/-- Multi-step reflexive-transitive closure `⇒_P*` of the PDS transition relation. -/
abbrev Steps (M : PDS P Γ) : PDSConfig P Γ → PDSConfig P Γ → Prop :=
  Relation.ReflTransGen M.Step

/-- Unlabelled `Cslib.LTS` view of a PDS transition relation. -/
@[expose] def toLTS (M : PDS P Γ) : LTS (PDSConfig P Γ) Unit :=
  LTS.Relation.toLTS M.Step ()

@[simp] theorem toLTS_tr_iff (M : PDS P Γ) (c₁ c₂ : PDSConfig P Γ) (μ : Unit) :
    M.toLTS.Tr c₁ μ c₂ ↔ M.Step c₁ c₂ := by
  cases μ
  change (if () = () then M.Step c₁ c₂ else False) ↔ M.Step c₁ c₂
  simp only [↓reduceIte]

/-- No PDS transition is enabled when the stack is empty (`main.tex:1438`). -/
theorem not_step_nil (M : PDS P Γ) (p : P) (c : PDSConfig P Γ) :
    ¬ M.Step ⟨p, []⟩ c := by
  cases c
  intro h
  cases h

/-- An infinite run `ρ ∈ ID_P^ω` of a PDS `M` (Definition 1, `main.tex:465-466`). -/
def IsRun (M : PDS P Γ) (ρ : ωSequence (PDSConfig P Γ)) : Prop :=
  ∀ i : ℕ, M.Step (ρ i) (ρ (i + 1))

theorem isRun_iff (M : PDS P Γ) (ρ : ωSequence (PDSConfig P Γ)) :
    M.IsRun ρ ↔ ∀ i : ℕ, M.Step (ρ i) (ρ (i + 1)) :=
  Iff.rfl

/-- LTL model checking predicate for a PDS `M`, valuation `Λ`, LTL formula `φ`, and initial ID
`c₀`: every run starting from `c₀` satisfies `Λ(ρ) ⊨ φ` (`main.tex:753-769, 792-793`). -/
def SatisfiesLTL {At : Type*} (M : PDS P Γ) (Λ : PDSConfig P Γ → Set At)
    (φ : LTLFormula At) (c₀ : PDSConfig P Γ) : Prop :=
  ∀ ρ : ωSequence (PDSConfig P Γ), M.IsRun ρ → ρ 0 = c₀ →
    LTLFormula.satisfies (ρ.map Λ) φ

theorem satisfiesLTL_iff {At : Type*} (M : PDS P Γ) (Λ : PDSConfig P Γ → Set At)
    (φ : LTLFormula At) (c₀ : PDSConfig P Γ) :
    M.SatisfiesLTL Λ φ c₀ ↔
      ∀ ρ : ωSequence (PDSConfig P Γ), M.IsRun ρ → ρ 0 = c₀ →
        LTLFormula.satisfies (ρ.map Λ) φ :=
  Iff.rfl

end PDS

/-- A transition rule `(q₁, γ) → (q₂, pop)` of an NFA (`main.tex:477-478`). -/
@[ext]
structure NFARule (Q Γ : Type*) : Type _ where
  /-- Source state. -/
  src : Q
  /-- Stack symbol popped. -/
  top : Γ
  /-- Target state. -/
  dst : Q
  deriving DecidableEq

/-- A nondeterministic finite automaton (NFA) `A = (Q, I, F, δ)` over an alphabet `Γ`, viewed as
a PDS with pop rules only together with sets of initial and final states
(Definition 2, `main.tex:473-491`). -/
@[ext]
structure NFA (Q Γ : Type*) : Type _ where
  /-- Set of initial states `I ⊆ Q`. -/
  init : Set Q
  /-- Set of final (accepting) states `F ⊆ Q`. -/
  accept : Set Q
  /-- Set of pop transition rules `δ`. -/
  rules : Set (NFARule Q Γ)

namespace NFA

variable {Q Γ : Type*}

/-- The base PDS `(Q, δ)` of an NFA, whose rules are all pop rules (`main.tex:477-481`). -/
def basePDS (A : NFA Q Γ) : PDS Q Γ where
  rules := { r | r.cmd = .pop ∧ ⟨r.src, r.top, r.dst⟩ ∈ A.rules }

theorem mem_basePDS_rules_iff (A : NFA Q Γ) (r : PDSRule Q Γ) :
    r ∈ A.basePDS.rules ↔ r.cmd = .pop ∧ ⟨r.src, r.top, r.dst⟩ ∈ A.rules :=
  by rfl

/-- One-step transition relation `⊢_A` of an NFA, identical to its base PDS
(`main.tex:483-485`). -/
abbrev Step (A : NFA Q Γ) : PDSConfig Q Γ → PDSConfig Q Γ → Prop :=
  A.basePDS.Step

/-- Multi-step transition relation `⊢_A*` of an NFA. -/
abbrev Steps (A : NFA Q Γ) : PDSConfig Q Γ → PDSConfig Q Γ → Prop :=
  Relation.ReflTransGen A.Step

/-- Accepting IDs `{(q, ε) | q ∈ F}` of an NFA (`main.tex:489-490, 1047`). -/
def Accepting (A : NFA Q Γ) (c : PDSConfig Q Γ) : Prop :=
  c.stack = [] ∧ c.state ∈ A.accept

theorem accepting_iff (A : NFA Q Γ) (c : PDSConfig Q Γ) :
    A.Accepting c ↔ c.stack = [] ∧ c.state ∈ A.accept :=
  by rfl

/-- Direct characterization of a single NFA step `⊢_A`. -/
theorem step_iff (A : NFA Q Γ) (c₁ c₂ : PDSConfig Q Γ) :
    A.Step c₁ c₂ ↔
      ∃ (p q : Q) (γ : Γ) (v : List Γ),
        c₁ = ⟨p, γ :: v⟩ ∧ c₂ = ⟨q, v⟩ ∧ ⟨p, γ, q⟩ ∈ A.rules := by
  constructor
  · intro h
    cases h with
    | mk hr =>
      rcases hr with ⟨hpop, hmem⟩
      subst hpop
      exact ⟨_, _, _, _, rfl, rfl, hmem⟩
  · rintro ⟨p, q, γ, v, rfl, rfl, hmem⟩
    exact PDS.Step.mk (com := .pop) ⟨rfl, hmem⟩

/-- Language `L(A) ⊆ ID_A` accepted by an NFA `A` (Definition 2, `main.tex:487-490`). -/
def language (A : NFA Q Γ) : Set (PDSConfig Q Γ) :=
  { c | c.state ∈ A.init ∧ ∃ q ∈ A.accept, A.Steps c ⟨q, []⟩ }

theorem mem_language_iff (A : NFA Q Γ) (c : PDSConfig Q Γ) :
    c ∈ A.language ↔ c.state ∈ A.init ∧ ∃ c', A.Steps c c' ∧ A.Accepting c' := by
  constructor
  · rintro ⟨hi, q, hq, hsteps⟩
    exact ⟨hi, ⟨q, []⟩, hsteps, rfl, hq⟩
  · rintro ⟨hi, ⟨q, w⟩, hsteps, hw, hq⟩
    simp only at hw hq
    subst hw
    exact ⟨hi, q, hq, hsteps⟩

end NFA

namespace PDS

/-- Regularity of a subset `C ⊆ ID_P` of PDS IDs (Definition 3, `main.tex:497-502`): there exists
a finite-state NFA `A` over `Γ` whose states extend `P` via `P ⊕ Q_ext` with initial states `P`
such that `C` is precisely the pull-back of `L(A)` along `Sum.inl`. -/
def IsRegular {P Γ : Type*} (C : Set (PDSConfig P Γ)) : Prop :=
  ∃ (QExt : Type) (_ : Finite QExt) (A : NFA (P ⊕ QExt) Γ),
    A.init = Set.range Sum.inl ∧
    ∀ p w, (⟨p, w⟩ : PDSConfig P Γ) ∈ C ↔ (⟨Sum.inl p, w⟩ : PDSConfig (P ⊕ QExt) Γ) ∈ A.language

/-- Characterization of `PDS.IsRegular`. -/
theorem isRegular_iff {P Γ : Type*} (C : Set (PDSConfig P Γ)) :
    IsRegular C ↔
      ∃ (QExt : Type) (_ : Finite QExt) (A : NFA (P ⊕ QExt) Γ),
        A.init = Set.range Sum.inl ∧
        ∀ p w, (⟨p, w⟩ : PDSConfig P Γ) ∈ C ↔
          (⟨Sum.inl p, w⟩ : PDSConfig (P ⊕ QExt) Γ) ∈ A.language :=
  by rfl

/-- Regularity of a valuation `Λ : ID_P → 2^At` for a PDS (`main.tex:777-781, 792-793`). -/
def IsRegularValuation {P Γ At : Type*} (Λ : PDSConfig P Γ → Set At) : Prop :=
  ∀ a : At, PDS.IsRegular { c : PDSConfig P Γ | a ∈ Λ c }

/-- Characterization of `PDS.IsRegularValuation`. -/
theorem isRegularValuation_iff {P Γ At : Type*} (Λ : PDSConfig P Γ → Set At) :
    IsRegularValuation Λ ↔ ∀ a : At, PDS.IsRegular { c : PDSConfig P Γ | a ∈ Λ c } :=
  by rfl

end PDS

end Papers.arxiv_2203_11826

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
public import Papers.arxiv_2203_11826.PDS
public import Papers.arxiv_2203_11826.RegEquiv

/-!
# Register Pushdown Systems, Register Automata, and the Freshness Property

Formalization of Sections 3, 4 (Definitions 4–8), and 5 (*Freshness property*) of Takata, Senda,
and Seki (`arXiv:2203.11826v1`, `main.tex:552-793, 880-987`).

## Main definitions

* `Papers.arxiv_2203_11826.RPDS`, `RPDSRule`, `RPDSConfig`, `RPDS.Step`, `RPDS.IsRun`,
  `RPDS.SatisfiesLTL`: general (non-fresh) `k`-RPDSs, runs, and LTL model checking
  (Definitions 4 and 7, `main.tex:555-585, 753-769`).
* `Papers.arxiv_2203_11826.RA`, `RARule`, `RA.baseRPDS`, `RA.Step`, `RA.Accepting`,
  `RA.language`, `RPDS.IsRegular`, `RPDS.IsRegularValuation`: general `k`-RAs, regular subsets,
  and regular valuations (Definitions 5, 6, and 8, `main.tex:652-686, 777-788`).
* `Papers.arxiv_2203_11826.FreshRPDSConfig`, `frsp`, `RPDS.FreshStep`, `RPDS.IsFreshRun`,
  `RPDS.SatisfiesFreshLTL`, `RA.FreshStep`, `RA.FreshAccepting`, `RA.freshLanguage`:
  freshness-constrained semantics of `k`-RPDSs and `k`-RAs (Section 5, `main.tex:900-943`).
* `Papers.arxiv_2203_11826.FreshRPDSConfig.IsProper`: proper IDs (`main.tex:945-959`).

## Main results

* `Papers.arxiv_2203_11826.FreshRPDSConfig.IsProper.step`: every fresh RPDS transition preserves
  properness (`main.tex:979-980`).
* `Papers.arxiv_2203_11826.FreshRPDSConfig.IsProper.reachable`: every ID reachable from a proper
  starting ID is proper (`main.tex:979-980`).
* `Papers.arxiv_2203_11826.FreshRPDSConfig.bottom_preserved_step`: every fresh RPDS transition
  preserves the bottom-most stack element (`main.tex:1436-1439`).
-/

public section

namespace Papers.arxiv_2203_11826

open Cslib

/-! ### General (non-fresh) `k`-RPDS and `k`-RA (`main.tex:552-793`) -/

/-- A transition rule `(p, φ) → (q, com)` of a `k`-RPDS (`main.tex:559-562`). -/
@[ext]
structure RPDSRule (k : ℕ) (P : Type*) : Type _ where
  /-- Source state. -/
  src : P
  /-- Equivalence relation guard `φ ∈ Φ_k`. -/
  guard : RegEquivRel k
  /-- Target state. -/
  dst : P
  /-- Stack command `com ∈ Com([k])`. -/
  cmd : Command (Fin k)
  deriving DecidableEq

/-- A register pushdown system with `k` registers (`k`-RPDS) `P = (P, Δ)`
(Definition 4, `main.tex:555-562`). -/
@[ext]
structure RPDS (k : ℕ) (P : Type*) : Type _ where
  /-- Set of transition rules `Δ ⊆ P × Φ_k × P × Com([k])`. -/
  rules : Set (RPDSRule k P)

/-- An instantaneous description `(p, θ, w) ∈ P × Θ_k × D*` of a general (non-fresh) `k`-RPDS
(Definition 4, `main.tex:564-566`). -/
@[ext]
structure RPDSConfig (k : ℕ) (P D : Type*) : Type _ where
  /-- Current control state. -/
  state : P
  /-- Current register assignment `θ : Fin k → D`. -/
  assign : Assignment k D
  /-- Current data stack `w ∈ D*` (head is the top of the stack). -/
  stack : List D

/-- Stack update function `upds(du, θ', com)` for a general `k`-RPDS (`main.tex:570-572`). -/
@[expose] def Command.applyRPDS {k : ℕ} {D : Type*} :
    List D → Assignment k D → Command (Fin k) → List D
  | [], _, _ => []
  | _ :: u, _, .pop => u
  | d :: u, _, .skip => d :: u
  | d :: u, θ', .push j => θ' j :: d :: u

namespace RPDS

variable {k : ℕ} {P D : Type*}

/-- One-step transition relation `⇒_P` of a general (non-fresh) `k`-RPDS
(Definition 4, `main.tex:567-581`). -/
inductive Step (M : RPDS k P) : RPDSConfig k P D → RPDSConfig k P D → Prop where
  | mk {p q : P} {φ : RegEquivRel k} {com : Command (Fin k)}
      {θ θ' : Assignment k D} {d : D} {u : List D} :
      ⟨p, φ, q, com⟩ ∈ M.rules →
      φ.Satisfies θ d θ' →
      Step M ⟨p, θ, d :: u⟩ ⟨q, θ', com.applyRPDS (d :: u) θ'⟩

/-- Multi-step reflexive-transitive closure `⇒_P*` of the general `k`-RPDS transition relation. -/
abbrev Steps (M : RPDS k P) : RPDSConfig k P D → RPDSConfig k P D → Prop :=
  Relation.ReflTransGen M.Step

/-- Unlabelled `Cslib.LTS` view of a general `k`-RPDS. -/
@[expose] def toLTS (M : RPDS k P) : LTS (RPDSConfig k P D) Unit :=
  LTS.Relation.toLTS M.Step ()

/-- An infinite run `ρ ∈ ID_P^ω` of a general `k`-RPDS (Definition 4, `main.tex:583-584`). -/
def IsRun (M : RPDS k P) (ρ : ωSequence (RPDSConfig k P D)) : Prop :=
  ∀ i : ℕ, M.Step (ρ i) (ρ (i + 1))

theorem isRun_iff (M : RPDS k P) (ρ : ωSequence (RPDSConfig k P D)) :
    M.IsRun ρ ↔ ∀ i : ℕ, M.Step (ρ i) (ρ (i + 1)) :=
  Iff.rfl

/-- LTL model checking predicate for a general `k`-RPDS (Definition 7, `main.tex:753-769`). -/
def SatisfiesLTL {At : Type*} (M : RPDS k P) (Λ : RPDSConfig k P D → Set At)
    (φ : LTLFormula At) (c₀ : RPDSConfig k P D) : Prop :=
  ∀ ρ : ωSequence (RPDSConfig k P D), M.IsRun ρ → ρ 0 = c₀ →
    LTLFormula.satisfies (ρ.map Λ) φ

theorem satisfiesLTL_iff {At : Type*} (M : RPDS k P) (Λ : RPDSConfig k P D → Set At)
    (φ : LTLFormula At) (c₀ : RPDSConfig k P D) :
    M.SatisfiesLTL Λ φ c₀ ↔
      ∀ ρ : ωSequence (RPDSConfig k P D), M.IsRun ρ → ρ 0 = c₀ →
        LTLFormula.satisfies (ρ.map Λ) φ :=
  Iff.rfl

end RPDS

/-- A pop transition rule `(q₁, φ) → q₂` of a `k`-RA (`main.tex:656, 678-679`). -/
@[ext]
structure RARule (k : ℕ) (Q : Type*) : Type _ where
  /-- Source state. -/
  src : Q
  /-- Equivalence relation guard `φ ∈ Φ_k`. -/
  guard : RegEquivRel k
  /-- Target state. -/
  dst : Q
  deriving DecidableEq

/-- A register automaton with `k` registers (`k`-RA) `A = (Q, I, ξ, δ)`
(Definition 5, `main.tex:652-676`). -/
@[ext]
structure RA (k : ℕ) (Q : Type*) : Type _ where
  /-- Set of initial states `I ⊆ Q`. -/
  init : Set Q
  /-- Set of accepting conditions `ξ ⊆ Q × Φ'_k`. -/
  accept : Set (Q × RegAssignRel k)
  /-- Set of pop transition rules `δ`. -/
  rules : Set (RARule k Q)

namespace RA

variable {k : ℕ} {Q D : Type*}

/-- The base `k`-RPDS `(Q, δ)` of a `k`-RA, whose rules are all pop rules
(`main.tex:655-659`). -/
def baseRPDS (A : RA k Q) : RPDS k Q where
  rules := { r | r.cmd = .pop ∧ ⟨r.src, r.guard, r.dst⟩ ∈ A.rules }

theorem mem_baseRPDS_rules_iff (A : RA k Q) (r : RPDSRule k Q) :
    r ∈ A.baseRPDS.rules ↔ r.cmd = .pop ∧ ⟨r.src, r.guard, r.dst⟩ ∈ A.rules :=
  by rfl

/-- One-step general transition relation `⊢_A` of a `k`-RA (`main.tex:661-663`). -/
abbrev Step (A : RA k Q) : RPDSConfig k Q D → RPDSConfig k Q D → Prop :=
  A.baseRPDS.Step

/-- Multi-step general transition relation `⊢_A*` of a `k`-RA. -/
abbrev Steps (A : RA k Q) : RPDSConfig k Q D → RPDSConfig k Q D → Prop :=
  Relation.ReflTransGen A.Step

/-- Direct characterization of a single general `k`-RA step `⊢_A`. -/
theorem step_iff (A : RA k Q) (c₁ c₂ : RPDSConfig k Q D) :
    A.Step c₁ c₂ ↔
      ∃ (p q : Q) (φ : RegEquivRel k) (θ θ' : Assignment k D) (d : D) (u : List D),
        c₁ = ⟨p, θ, d :: u⟩ ∧ c₂ = ⟨q, θ', u⟩ ∧ ⟨p, φ, q⟩ ∈ A.rules ∧ φ.Satisfies θ d θ' := by
  constructor
  · intro h
    cases h with
    | mk hr hsat =>
      rcases hr with ⟨hpop, hmem⟩
      subst hpop
      exact ⟨_, _, _, _, _, _, _, rfl, rfl, hmem, hsat⟩
  · rintro ⟨p, q, φ, θ, θ', d, u, rfl, rfl, hmem, hsat⟩
    exact RPDS.Step.mk (com := .pop) ⟨rfl, hmem⟩ hsat

/-- Accepting IDs `Acc_A = {(p, θ, ε) | ∃ ψ, (p, ψ) ∈ ξ ∧ θ ⊨ ψ}` (`main.tex:665-667`). -/
def Accepting (A : RA k Q) (c : RPDSConfig k Q D) : Prop :=
  c.stack = [] ∧ ∃ ψ : RegAssignRel k, (c.state, ψ) ∈ A.accept ∧ ψ.Satisfies c.assign

theorem accepting_iff (A : RA k Q) (c : RPDSConfig k Q D) :
    A.Accepting c ↔
      c.stack = [] ∧ ∃ ψ : RegAssignRel k, (c.state, ψ) ∈ A.accept ∧ ψ.Satisfies c.assign :=
  by rfl

/-- Language `L(A) ⊆ ID_A` of a general `k`-RA (Definition 5, `main.tex:668-675`). -/
def language (A : RA k Q) : Set (RPDSConfig k Q D) :=
  { c | c.state ∈ A.init ∧ ∃ c', A.Steps c c' ∧ A.Accepting c' }

theorem mem_language_iff (A : RA k Q) (c : RPDSConfig k Q D) :
    c ∈ A.language ↔ c.state ∈ A.init ∧ ∃ c', A.Steps c c' ∧ A.Accepting c' :=
  by rfl

end RA

namespace RPDS

/-- Regularity of a subset `C ⊆ ID_P` for a general `k`-RPDS (Definition 6, `main.tex:681-686`). -/
def IsRegular {k : ℕ} {P D : Type*} (C : Set (RPDSConfig k P D)) : Prop :=
  ∃ (QExt : Type) (_ : Finite QExt) (A : RA k (P ⊕ QExt)),
    A.init = Set.range Sum.inl ∧
    ∀ p θ w, (⟨p, θ, w⟩ : RPDSConfig k P D) ∈ C ↔
      (⟨Sum.inl p, θ, w⟩ : RPDSConfig k (P ⊕ QExt) D) ∈ A.language

/-- Characterization of `RPDS.IsRegular`. -/
theorem isRegular_iff {k : ℕ} {P D : Type*} (C : Set (RPDSConfig k P D)) :
    IsRegular C ↔
      ∃ (QExt : Type) (_ : Finite QExt) (A : RA k (P ⊕ QExt)),
        A.init = Set.range Sum.inl ∧
        ∀ p θ w, (⟨p, θ, w⟩ : RPDSConfig k P D) ∈ C ↔
          (⟨Sum.inl p, θ, w⟩ : RPDSConfig k (P ⊕ QExt) D) ∈ A.language :=
  by rfl

/-- Regularity of a valuation `Λ : ID_P → 2^At` for a general `k`-RPDS
(Definition 8, `main.tex:777-781`). -/
def IsRegularValuation {k : ℕ} {P D At : Type*} (Λ : RPDSConfig k P D → Set At) : Prop :=
  ∀ a : At, RPDS.IsRegular { c : RPDSConfig k P D | a ∈ Λ c }

/-- Characterization of `RPDS.IsRegularValuation`. -/
theorem isRegularValuation_iff {k : ℕ} {P D At : Type*} (Λ : RPDSConfig k P D → Set At) :
    IsRegularValuation Λ ↔ ∀ a : At, RPDS.IsRegular { c : RPDSConfig k P D | a ∈ Λ c } :=
  by rfl

end RPDS

/-! ### Freshness-constrained semantics of `k`-RPDS and `k`-RA (`main.tex:880-987`) -/

/-- An instantaneous description `(p, θ, u) ∈ P × Θ_k × (D × Θ_k)*` of a `k`-RPDS with the
freshness property (`main.tex:908-910`). Each stack cell stores its data value paired with the
assignment at the time it was pushed. -/
@[ext]
structure FreshRPDSConfig (k : ℕ) (P D : Type*) : Type _ where
  /-- Current control state. -/
  state : P
  /-- Current register assignment `θ : Fin k → D`. -/
  assign : Assignment k D
  /-- Current stack `(d_{n-1}, θ_{n-1}) ... (d_1, θ_1)` (head is the top of the stack). -/
  stack : List (D × Assignment k D)

/-- Stack update function `upds((d, θ'')u, θ', com)` under freshness semantics
(`main.tex:923-926`). -/
@[expose] def Command.applyFreshRPDS {k : ℕ} {D : Type*} :
    List (D × Assignment k D) → Assignment k D → Command (Fin k) → List (D × Assignment k D)
  | [], _, _ => []
  | _ :: u, _, .pop => u
  | cell :: u, _, .skip => cell :: u
  | cell :: u, θ', .push j => (θ' j, θ') :: cell :: u

/-- The freshness predicate `frsp(θ'; d, θ; hist)` (`main.tex:928-935`): every value `θ'(i)`
either belongs to `θ ∪ {d}` or does not appear in any assignment in `hist`. -/
def frsp {k : ℕ} {D : Type*} (θ' : Assignment k D) (d : D) (θ : Assignment k D)
    (hist : List (Assignment k D)) : Prop :=
  ∀ i : Fin k, memAssignment (θ' i) θ ∨ θ' i = d ∨ ∀ θh ∈ hist, ¬ memAssignment (θ' i) θh

theorem frsp_iff {k : ℕ} {D : Type*} (θ' : Assignment k D) (d : D) (θ : Assignment k D)
    (hist : List (Assignment k D)) :
    frsp θ' d θ hist ↔
      ∀ i : Fin k, memAssignment (θ' i) θ ∨ θ' i = d ∨ ∀ θh ∈ hist, ¬ memAssignment (θ' i) θh :=
  Iff.rfl

namespace RPDS

variable {k : ℕ} {P D : Type*}

/-- One-step freshness-constrained transition relation `⇒_P` (`main.tex:911-922`). -/
inductive FreshStep (M : RPDS k P) :
    FreshRPDSConfig k P D → FreshRPDSConfig k P D → Prop where
  | mk {p q : P} {φ : RegEquivRel k} {com : Command (Fin k)}
      {θ θ' θ'' : Assignment k D} {d : D} {u : List (D × Assignment k D)} :
      ⟨p, φ, q, com⟩ ∈ M.rules →
      φ.Satisfies θ d θ' →
      frsp θ' d θ (θ'' :: u.map Prod.snd) →
      FreshStep M ⟨p, θ, (d, θ'') :: u⟩ ⟨q, θ', com.applyFreshRPDS ((d, θ'') :: u) θ'⟩

/-- Multi-step reflexive-transitive closure `⇒_P*` under freshness semantics. -/
abbrev FreshSteps (M : RPDS k P) :
    FreshRPDSConfig k P D → FreshRPDSConfig k P D → Prop :=
  Relation.ReflTransGen M.FreshStep

/-- Unlabelled `Cslib.LTS` view of a freshness-constrained `k`-RPDS. -/
@[expose] def toFreshLTS (M : RPDS k P) : LTS (FreshRPDSConfig k P D) Unit :=
  LTS.Relation.toLTS M.FreshStep ()

@[simp] theorem toFreshLTS_tr_iff (M : RPDS k P) (c₁ c₂ : FreshRPDSConfig k P D) (μ : Unit) :
    M.toFreshLTS.Tr c₁ μ c₂ ↔ M.FreshStep c₁ c₂ := by
  cases μ
  change (if () = () then M.FreshStep c₁ c₂ else False) ↔ M.FreshStep c₁ c₂
  simp only [↓reduceIte]

/-- No fresh RPDS transition is enabled when the stack is empty (`main.tex:1438`). -/
theorem not_freshStep_nil (M : RPDS k P) (p : P) (θ : Assignment k D)
    (c : FreshRPDSConfig k P D) : ¬ M.FreshStep ⟨p, θ, []⟩ c := by
  cases c
  intro h
  cases h

/-- An infinite run `ρ ∈ ID_P^ω` of a freshness-constrained `k`-RPDS. -/
def IsFreshRun (M : RPDS k P) (ρ : ωSequence (FreshRPDSConfig k P D)) : Prop :=
  ∀ i : ℕ, M.FreshStep (ρ i) (ρ (i + 1))

theorem isFreshRun_iff (M : RPDS k P) (ρ : ωSequence (FreshRPDSConfig k P D)) :
    M.IsFreshRun ρ ↔ ∀ i : ℕ, M.FreshStep (ρ i) (ρ (i + 1)) :=
  by rfl

/-- LTL model checking predicate under freshness semantics (`main.tex:753-769, 883-986`). -/
def SatisfiesFreshLTL {At : Type*} (M : RPDS k P) (Λ : FreshRPDSConfig k P D → Set At)
    (φ : LTLFormula At) (c₀ : FreshRPDSConfig k P D) : Prop :=
  ∀ ρ : ωSequence (FreshRPDSConfig k P D), M.IsFreshRun ρ → ρ 0 = c₀ →
    LTLFormula.satisfies (ρ.map Λ) φ

theorem satisfiesFreshLTL_iff {At : Type*} (M : RPDS k P) (Λ : FreshRPDSConfig k P D → Set At)
    (φ : LTLFormula At) (c₀ : FreshRPDSConfig k P D) :
    M.SatisfiesFreshLTL Λ φ c₀ ↔
      ∀ ρ : ωSequence (FreshRPDSConfig k P D), M.IsFreshRun ρ → ρ 0 = c₀ →
        LTLFormula.satisfies (ρ.map Λ) φ :=
  by rfl

end RPDS

namespace RA

variable {k : ℕ} {Q D : Type*}

/-- One-step freshness-constrained transition relation `⊢_A` of a `k`-RA (`main.tex:884-922`). -/
abbrev FreshStep (A : RA k Q) : FreshRPDSConfig k Q D → FreshRPDSConfig k Q D → Prop :=
  A.baseRPDS.FreshStep

/-- Multi-step freshness-constrained transition relation `⊢_A*` of a `k`-RA. -/
abbrev FreshSteps (A : RA k Q) : FreshRPDSConfig k Q D → FreshRPDSConfig k Q D → Prop :=
  Relation.ReflTransGen A.FreshStep

/-- Direct characterization of a single fresh `k`-RA step `⊢_A`. -/
theorem freshStep_iff (A : RA k Q) (c₁ c₂ : FreshRPDSConfig k Q D) :
    A.FreshStep c₁ c₂ ↔
      ∃ (p q : Q) (φ : RegEquivRel k) (θ θ' θ'' : Assignment k D) (d : D)
        (u : List (D × Assignment k D)),
        c₁ = ⟨p, θ, (d, θ'') :: u⟩ ∧ c₂ = ⟨q, θ', u⟩ ∧ ⟨p, φ, q⟩ ∈ A.rules ∧
        φ.Satisfies θ d θ' ∧ frsp θ' d θ (θ'' :: u.map Prod.snd) := by
  constructor
  · intro h
    cases h with
    | mk hr hsat hfr =>
      rcases hr with ⟨hpop, hmem⟩
      subst hpop
      exact ⟨_, _, _, _, _, _, _, _, rfl, rfl, hmem, hsat, hfr⟩
  · rintro ⟨p, q, φ, θ, θ', θ'', d, u, rfl, rfl, hmem, hsat, hfr⟩
    exact RPDS.FreshStep.mk (com := .pop) ⟨rfl, hmem⟩ hsat hfr

/-- Accepting IDs `Acc_A` under freshness semantics (`main.tex:665-667, 1047`). -/
def FreshAccepting (A : RA k Q) (c : FreshRPDSConfig k Q D) : Prop :=
  c.stack = [] ∧ ∃ ψ : RegAssignRel k, (c.state, ψ) ∈ A.accept ∧ ψ.Satisfies c.assign

theorem freshAccepting_iff (A : RA k Q) (c : FreshRPDSConfig k Q D) :
    A.FreshAccepting c ↔
      c.stack = [] ∧ ∃ ψ : RegAssignRel k, (c.state, ψ) ∈ A.accept ∧ ψ.Satisfies c.assign :=
  by rfl

/-- Language `L(A)` of a freshness-constrained `k`-RA (`main.tex:668-675, 884-922`). -/
def freshLanguage (A : RA k Q) : Set (FreshRPDSConfig k Q D) :=
  { c | c.state ∈ A.init ∧ ∃ c', A.FreshSteps c c' ∧ A.FreshAccepting c' }

theorem mem_freshLanguage_iff (A : RA k Q) (c : FreshRPDSConfig k Q D) :
    c ∈ A.freshLanguage ↔ c.state ∈ A.init ∧ ∃ c', A.FreshSteps c c' ∧ A.FreshAccepting c' :=
  by rfl

end RA

namespace RPDS

/-- Regularity of a subset `C ⊆ ID_P` under freshness semantics. -/
def IsFreshRegular {k : ℕ} {P D : Type*} (C : Set (FreshRPDSConfig k P D)) : Prop :=
  ∃ (QExt : Type) (_ : Finite QExt) (A : RA k (P ⊕ QExt)),
    A.init = Set.range Sum.inl ∧
    ∀ p θ u, (⟨p, θ, u⟩ : FreshRPDSConfig k P D) ∈ C ↔
      (⟨Sum.inl p, θ, u⟩ : FreshRPDSConfig k (P ⊕ QExt) D) ∈ A.freshLanguage

/-- Characterization of `RPDS.IsFreshRegular`. -/
theorem isFreshRegular_iff {k : ℕ} {P D : Type*} (C : Set (FreshRPDSConfig k P D)) :
    IsFreshRegular C ↔
      ∃ (QExt : Type) (_ : Finite QExt) (A : RA k (P ⊕ QExt)),
        A.init = Set.range Sum.inl ∧
        ∀ p θ u, (⟨p, θ, u⟩ : FreshRPDSConfig k P D) ∈ C ↔
          (⟨Sum.inl p, θ, u⟩ : FreshRPDSConfig k (P ⊕ QExt) D) ∈ A.freshLanguage :=
  by rfl

/-- Regularity of a valuation `Λ : ID_P → 2^At` under freshness semantics. -/
def IsFreshRegularValuation {k : ℕ} {P D At : Type*}
    (Λ : FreshRPDSConfig k P D → Set At) : Prop :=
  ∀ a : At, RPDS.IsFreshRegular { c : FreshRPDSConfig k P D | a ∈ Λ c }

/-- Characterization of `RPDS.IsFreshRegularValuation`. -/
theorem isFreshRegularValuation_iff {k : ℕ} {P D At : Type*}
    (Λ : FreshRPDSConfig k P D → Set At) :
    IsFreshRegularValuation Λ ↔
      ∀ a : At, RPDS.IsFreshRegular { c : FreshRPDSConfig k P D | a ∈ Λ c } :=
  by rfl

end RPDS

/-! ### Proper IDs and invariance under fresh transitions (`main.tex:945-987`) -/

namespace FreshRPDSConfig

variable {k : ℕ} {P D : Type*}

/-- Bottom-to-top list of assignments `[θ_1, ..., θ_{n-1}, θ_n]` in a fresh ID
`(p, θ_n, (d_{n-1}, θ_{n-1}) ... (d_1, θ_1))`. -/
def assignList (c : FreshRPDSConfig k P D) : List (Assignment k D) :=
  c.stack.reverse.map Prod.snd ++ [c.assign]

/-- Bottom-to-top list of stack data values `[d_1, ..., d_{n-1}]` in a fresh ID. -/
def dataList (c : FreshRPDSConfig k P D) : List D :=
  c.stack.reverse.map Prod.fst

@[simp] theorem assignList_length (c : FreshRPDSConfig k P D) :
    c.assignList.length = c.stack.length + 1 := by
  simp [assignList]

@[simp] theorem dataList_length (c : FreshRPDSConfig k P D) :
    c.dataList.length = c.stack.length := by
  cases c
  simp [dataList]

theorem getElem_assignList_last (c : FreshRPDSConfig k P D) :
    c.assignList[c.stack.length]'(by simp) = c.assign := by
  simp [assignList]

theorem getElem_assignList_lt (c : FreshRPDSConfig k P D) {i : ℕ} (hi : i < c.stack.length) :
    c.assignList[i]'(by simp; omega) = (c.stack.reverse[i]'(by simp; omega)).2 := by
  simp only [assignList]
  rw [List.getElem_append_left (by simp; omega)]
  simp

theorem getElem_dataList (c : FreshRPDSConfig k P D) {i : ℕ} (hi : i < c.stack.length) :
    c.dataList[i]'(by simp; omega) = (c.stack.reverse[i]'(by simp; omega)).1 := by
  cases c
  simp [dataList]

/-- Properness of a fresh ID `(p, θ_n, (d_{n-1}, θ_{n-1}) ... (d_1, θ_1))` (`main.tex:945-959`):
for all `1 ≤ i < j ≤ l ≤ n`, `d_i ∈ θ_i`, `θ_i(m) ∉ θ_j → θ_i(m) ∉ θ_l`, and
`d_i ∉ θ_j → d_i ∉ θ_l`. -/
def IsProper (c : FreshRPDSConfig k P D) : Prop :=
  (∀ i (hi : i < c.stack.length),
    memAssignment (c.dataList[i]'(by simp; omega)) (c.assignList[i]'(by simp; omega))) ∧
  (∀ i j l (hi : i < j) (hj : j ≤ l) (hl : l < c.assignList.length) (m : Fin k),
    ¬ memAssignment ((c.assignList[i]'(by omega)) m) (c.assignList[j]'(by omega)) →
    ¬ memAssignment ((c.assignList[i]'(by omega)) m) (c.assignList[l]'hl)) ∧
  (∀ i j l (hi : i < j) (hj : j ≤ l) (hl : l < c.assignList.length),
    have hi_d : i < c.dataList.length := by
      rw [dataList_length]; rw [assignList_length] at hl; omega
    ¬ memAssignment (c.dataList[i]'hi_d) (c.assignList[j]'(by omega)) →
    ¬ memAssignment (c.dataList[i]'hi_d) (c.assignList[l]'hl))

/-- Every single-cell fresh ID `(p, θ, [(d, θ)])` with `d ∈ θ` is proper (`main.tex:980-985`). -/
theorem isProper_singleton (p : P) (θ : Assignment k D) (d : D) (hd : memAssignment d θ) :
    (⟨p, θ, [(d, θ)]⟩ : FreshRPDSConfig k P D).IsProper := by
  refine ⟨fun i hi => ?_, fun i j l hi hj hl _ hnot => ?_, fun i j l hi hj hl hnot => ?_⟩
  · have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    exact hd
  · have hlen : (⟨p, θ, [(d, θ)]⟩ : FreshRPDSConfig k P D).assignList.length = 2 := by simp
    have hjl : j = l := by omega
    subst hjl
    exact hnot
  · have hlen : (⟨p, θ, [(d, θ)]⟩ : FreshRPDSConfig k P D).assignList.length = 2 := by simp
    have hjl : j = l := by omega
    subst hjl
    exact hnot

theorem isProper_nil (p : P) (θ : Assignment k D) :
    (⟨p, θ, []⟩ : FreshRPDSConfig k P D).IsProper := by
  refine ⟨fun i hi => by simp at hi, fun i j l hi hj hl => ?_, fun i j l hi hj hl => ?_⟩
  · rw [assignList_length] at hl; simp at hl; omega
  · rw [assignList_length] at hl; simp at hl; omega

theorem IsProper.data_mem_assign {c : FreshRPDSConfig k P D} (hc : c.IsProper)
    {cell : D × Assignment k D} (hcell : cell ∈ c.stack) :
    memAssignment cell.1 cell.2 := by
  have hrev : cell ∈ c.stack.reverse := List.mem_reverse.mpr hcell
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hrev
  have hi' : i < c.stack.length := by simpa using hi
  have h := hc.1 i hi'
  simpa only [getElem_dataList c hi', getElem_assignList_lt c hi'] using h

theorem IsProper.not_mem_of_lt_le {c : FreshRPDSConfig k P D} (hc : c.IsProper)
    {i j l : ℕ} (hi : i < j) (hj : j ≤ l) (hl : l < c.assignList.length)
    {d : D} (hd : memAssignment d (c.assignList[i]'(by omega)))
    (hnot : ¬ memAssignment d (c.assignList[j]'(by omega))) :
    ¬ memAssignment d (c.assignList[l]'hl) := by
  obtain ⟨m, rfl⟩ := (memAssignment_iff _ _).mp hd
  exact hc.2.1 i j l hi hj hl m hnot

theorem IsProper.mem_of_lt_le {c : FreshRPDSConfig k P D} (hc : c.IsProper)
    {i j l : ℕ} (hi : i < j) (hj : j ≤ l) (hl : l < c.assignList.length)
    {d : D} (hd : memAssignment d (c.assignList[i]'(by omega)))
    (hmem : memAssignment d (c.assignList[l]'hl)) :
    memAssignment d (c.assignList[j]'(by omega)) := by
  by_contra hnot
  exact hc.not_mem_of_lt_le hi hj hl hd hnot hmem

private lemma isProper_of_assign_monotone {c : FreshRPDSConfig k P D}
    (h1 : ∀ i (hi : i < c.stack.length),
      memAssignment (c.dataList[i]'(by simp; omega)) (c.assignList[i]'(by simp; omega)))
    (h2 : ∀ i j l (hi : i < j) (hj : j ≤ l) (hl : l < c.assignList.length) (m : Fin k),
      ¬ memAssignment ((c.assignList[i]'(by omega)) m) (c.assignList[j]'(by omega)) →
      ¬ memAssignment ((c.assignList[i]'(by omega)) m) (c.assignList[l]'hl)) :
    c.IsProper := by
  refine ⟨h1, h2, fun i j l hi hj hl hnot => ?_⟩
  have hi_len : i < c.stack.length := by
    rw [assignList_length] at hl
    omega
  obtain ⟨m, hm⟩ := (memAssignment_iff _ _).mp (h1 i hi_len)
  rw [← hm] at hnot ⊢
  exact h2 i j l hi hj hl m hnot

/-- Core freshness propagation lemma: if `c = (p, θ, (d, θ'') :: u)` is proper and
`frsp θ' d θ (θ'' :: u.map Prod.snd)`, then any value `v ∈ θ_i` (`i < c.stack.length`)
absent from some `θ_j` (`i < j < c.stack.length`) is also absent from `θ'`. -/
private lemma fresh_not_mem_of_proper {p : P} {θ θ' θ'' : Assignment k D} {d : D}
    {u : List (D × Assignment k D)}
    (hc : (⟨p, θ, (d, θ'') :: u⟩ : FreshRPDSConfig k P D).IsProper)
    (hfr : frsp θ' d θ (θ'' :: u.map Prod.snd))
    {i j : ℕ} (hi : i < j) (hj : j < u.length + 1) {v : D}
    (hv_i : memAssignment v
      ((⟨p, θ, (d, θ'') :: u⟩ : FreshRPDSConfig k P D).assignList[i]'(by simp; omega)))
    (hv_not_j : ¬ memAssignment v
      ((⟨p, θ, (d, θ'') :: u⟩ : FreshRPDSConfig k P D).assignList[j]'(by simp; omega))) :
    ¬ memAssignment v θ' := by
  intro hv'
  obtain ⟨r, hr⟩ := (memAssignment_iff _ _).mp hv'
  set c : FreshRPDSConfig k P D := ⟨p, θ, (d, θ'') :: u⟩
  have hmem_hist : c.assignList[i]'(by simp [c]; omega) ∈ θ'' :: u.map Prod.snd := by
    rw [getElem_assignList_lt c (by simp [c]; omega)]
    have hmem_rev : (((d, θ'') :: u).reverse[i]'(by simp; omega)) ∈ ((d, θ'') :: u).reverse :=
      List.getElem_mem _
    have hmem_st : (((d, θ'') :: u).reverse[i]'(by simp; omega)) ∈ (d, θ'') :: u :=
      List.mem_reverse.mp hmem_rev
    rcases List.mem_cons.mp hmem_st with heq | htail
    · change (((d, θ'') :: u).reverse[i]'(by simp; omega)).2 ∈ θ'' :: u.map Prod.snd
      rw [heq]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, htail, rfl⟩)
  rcases hfr r with hθ | hd | hfresh
  · rw [hr] at hθ
    have hlast : c.assignList[c.stack.length]'(by simp) = θ := getElem_assignList_last c
    have hmem_last : memAssignment v (c.assignList[c.stack.length]'(by simp)) := by
      rwa [hlast]
    exact hc.not_mem_of_lt_le hi (by simp [c]; omega) (by simp) hv_i hv_not_j hmem_last
  · rw [hr] at hd
    have hd_mem : memAssignment d θ'' := hc.data_mem_assign (List.mem_cons_self)
    have htop_eq : c.assignList[u.length]'(by simp [c]) = θ'' := by
      rw [getElem_assignList_lt c (by simp [c])]
      simp [c, List.reverse_cons]
    have hmem_top : memAssignment v (c.assignList[u.length]'(by simp [c])) := by
      rw [htop_eq, hd]
      exact hd_mem
    exact hc.not_mem_of_lt_le hi (by omega) (by simp [c]) hv_i hv_not_j hmem_top
  · exact hfresh _ hmem_hist (hr ▸ hv_i)

/-- Every freshness-constrained transition preserves properness of IDs (`main.tex:979-980`). -/
theorem IsProper.step {M : RPDS k P} {c₁ c₂ : FreshRPDSConfig k P D}
    (hc₁ : c₁.IsProper) (hstep : M.FreshStep c₁ c₂) : c₂.IsProper := by
  cases hstep with
  | @mk p q φ com θ θ' θ'' d u hrule hsat hfr =>
    set c : FreshRPDSConfig k P D := ⟨p, θ, (d, θ'') :: u⟩
    cases com with
    | skip =>
      dsimp only [Command.applyFreshRPDS]
      set c' : FreshRPDSConfig k P D := ⟨q, θ', (d, θ'') :: u⟩
      have hassign_lt : ∀ t (ht : t < u.length + 1),
          c'.assignList[t]'(by simp [c']; omega) = c.assignList[t]'(by simp [c]; omega) := by
        intro t ht
        rw [getElem_assignList_lt c' ht, getElem_assignList_lt c ht]
      apply isProper_of_assign_monotone
      · intro i hi
        have hi' : i < u.length + 1 := hi
        rw [hassign_lt i hi']
        exact hc₁.1 i hi'
      · intro i j l hi hj hl m hnot
        have hl' : l ≤ u.length + 1 := by simp [c'] at hl; omega
        by_cases hle : l < u.length + 1
        · rw [hassign_lt i (by omega), hassign_lt j (by omega)] at hnot
          rw [hassign_lt i (by omega), hassign_lt l hle]
          exact hc₁.2.1 i j l hi hj (by simp [c]; omega) m hnot
        · have hleq : l = u.length + 1 := by omega
          subst hleq
          by_cases hjeq : j = u.length + 1
          · subst hjeq; exact hnot
          · have hjlt : j < u.length + 1 := by omega
            rw [hassign_lt i (by omega), hassign_lt j hjlt] at hnot
            rw [hassign_lt i (by omega)]
            have hlast' : c'.assignList[u.length + 1]'hl = θ' := getElem_assignList_last c'
            rw [hlast']
            exact fresh_not_mem_of_proper hc₁ hfr hi hjlt
              ((memAssignment_iff _ _).mpr ⟨m, rfl⟩) hnot
    | pop =>
      dsimp only [Command.applyFreshRPDS]
      set c' : FreshRPDSConfig k P D := ⟨q, θ', u⟩
      have hassign_lt : ∀ t (ht : t < u.length),
          c'.assignList[t]'(by simp [c']; omega) = c.assignList[t]'(by simp [c]; omega) := by
        intro t ht
        rw [getElem_assignList_lt c' ht, getElem_assignList_lt c (by simp [c]; omega)]
        simp only [c, c', List.reverse_cons]
        rw [List.getElem_append_left (by simp; omega)]
      have hdata_lt : ∀ t (ht : t < u.length),
          c'.dataList[t]'(by simp [c']; omega) = c.dataList[t]'(by simp [c]; omega) := by
        intro t ht
        rw [getElem_dataList c' ht, getElem_dataList c (by simp [c]; omega)]
        simp only [c, c', List.reverse_cons]
        rw [List.getElem_append_left (by simp; omega)]
      apply isProper_of_assign_monotone
      · intro i hi
        have hi' : i < u.length := hi
        rw [hdata_lt i hi', hassign_lt i hi']
        exact hc₁.1 i (by simp [c]; omega)
      · intro i j l hi hj hl m hnot
        have hl' : l ≤ u.length := by simp [c'] at hl; omega
        by_cases hle : l < u.length
        · rw [hassign_lt i (by omega), hassign_lt j (by omega)] at hnot
          rw [hassign_lt i (by omega), hassign_lt l hle]
          exact hc₁.2.1 i j l hi hj (by simp [c]; omega) m hnot
        · have hleq : l = u.length := by omega
          subst hleq
          by_cases hjeq : j = u.length
          · subst hjeq; exact hnot
          · have hjlt : j < u.length := by omega
            rw [hassign_lt i (by omega), hassign_lt j hjlt] at hnot
            rw [hassign_lt i (by omega), getElem_assignList_last c']
            exact fresh_not_mem_of_proper hc₁ hfr hi (by omega)
              ((memAssignment_iff _ _).mpr ⟨m, rfl⟩) hnot
    | push r =>
      dsimp only [Command.applyFreshRPDS]
      set c' : FreshRPDSConfig k P D := ⟨q, θ', (θ' r, θ') :: (d, θ'') :: u⟩
      have hassign_lt : ∀ t (ht : t < u.length + 1),
          c'.assignList[t]'(by simp [c']; omega) = c.assignList[t]'(by simp [c]; omega) := by
        intro t ht
        rw [getElem_assignList_lt c' (by simp [c']; omega), getElem_assignList_lt c ht]
        simp only [c, c', List.reverse_cons]
        rw [List.getElem_append_left (by simp; omega)]
      have hdata_lt : ∀ t (ht : t < u.length + 1),
          c'.dataList[t]'(by simp [c']; omega) = c.dataList[t]'(by simp [c]; omega) := by
        intro t ht
        rw [getElem_dataList c' (by simp [c']; omega), getElem_dataList c ht]
        simp only [c, c', List.reverse_cons]
        rw [List.getElem_append_left (by simp; omega)]
      have hassign_top : c'.assignList[u.length + 1]'(by simp [c']) = θ' := by
        rw [getElem_assignList_lt c' (by simp [c'])]
        simp [c', List.reverse_cons]
      have hdata_top : c'.dataList[u.length + 1]'(by simp [c']) = θ' r := by
        rw [getElem_dataList c' (by simp [c'])]
        simp [c', List.reverse_cons]
      have hassign_last : c'.assignList[u.length + 2]'(by simp [c']) = θ' :=
        getElem_assignList_last c'
      apply isProper_of_assign_monotone
      · intro i hi
        have hi' : i < u.length + 2 := hi
        by_cases hlt : i < u.length + 1
        · rw [hdata_lt i hlt, hassign_lt i hlt]
          exact hc₁.1 i hlt
        · have hieq : i = u.length + 1 := by omega
          subst hieq
          rw [hdata_top, hassign_top]
          exact (memAssignment_iff _ _).mpr ⟨r, rfl⟩
      · intro i j l hi hj hl m hnot
        have hl' : l ≤ u.length + 2 := by simp [c'] at hl; omega
        by_cases hlt : l < u.length + 1
        · rw [hassign_lt i (by omega), hassign_lt j (by omega)] at hnot
          rw [hassign_lt i (by omega), hassign_lt l hlt]
          exact hc₁.2.1 i j l hi hj (by simp [c]; omega) m hnot
        · have hassign_l : c'.assignList[l]'hl = θ' := by
            have hcases : l = u.length + 1 ∨ l = u.length + 2 := by omega
            rcases hcases with rfl | rfl
            · exact hassign_top
            · exact hassign_last
          rw [hassign_l]
          by_cases hjlt : j < u.length + 1
          · rw [hassign_lt i (by omega), hassign_lt j hjlt] at hnot
            rw [hassign_lt i (by omega)]
            exact fresh_not_mem_of_proper hc₁ hfr hi hjlt
              ((memAssignment_iff _ _).mpr ⟨m, rfl⟩) hnot
          · have hassign_j : c'.assignList[j]'(by omega) = θ' := by
              have hcases : j = u.length + 1 ∨ j = u.length + 2 := by omega
              rcases hcases with rfl | rfl
              · exact hassign_top
              · exact hassign_last
            rw [hassign_j] at hnot
            exact hnot

/-- Every ID reachable from a proper ID under freshness semantics is proper
(`main.tex:979-980`). -/
theorem IsProper.reachable {M : RPDS k P} {c₁ c₂ : FreshRPDSConfig k P D}
    (hc₁ : c₁.IsProper) (hsteps : M.FreshSteps c₁ c₂) : c₂.IsProper := by
  induction hsteps with
  | refl => exact hc₁
  | tail _ hstep ih => exact ih.step hstep

/-- A fresh ID has bottom-most stack element `bot`, or has an empty stack (`main.tex:1451`). -/
def HasBottomOrEmpty (bot : D × Assignment k D) (c : FreshRPDSConfig k P D) : Prop :=
  c.stack.getLast? = some bot ∨ c.stack = []

theorem hasBottomOrEmpty_iff (bot : D × Assignment k D) (c : FreshRPDSConfig k P D) :
    c.HasBottomOrEmpty bot ↔ c.stack.getLast? = some bot ∨ c.stack = [] :=
  by rfl

/-- Properness depends only on the assignment and stack, not on the control state. -/
theorem isProper_mapState {Q : Type*} (f : P → Q) (c : FreshRPDSConfig k P D) :
    (⟨f c.state, c.assign, c.stack⟩ : FreshRPDSConfig k Q D).IsProper ↔ c.IsProper :=
  by rfl

/-- Every fresh RPDS transition preserves `HasBottomOrEmpty bot` (`main.tex:1436-1439`). -/
theorem HasBottomOrEmpty.step {M : RPDS k P} {bot : D × Assignment k D}
    {c₁ c₂ : FreshRPDSConfig k P D} (hb : c₁.HasBottomOrEmpty bot)
    (hstep : M.FreshStep c₁ c₂) : c₂.HasBottomOrEmpty bot := by
  cases hstep with
  | @mk p q φ com θ θ' θ'' d u _ _ _ =>
    rcases hb with hlast | hnil
    · cases com with
      | skip => exact Or.inl hlast
      | push r =>
        left
        simp only [Command.applyFreshRPDS]
        rw [List.getLast?_cons_cons]
        exact hlast
      | pop =>
        cases u with
        | nil => exact Or.inr rfl
        | cons x xs =>
          left
          simpa [Command.applyFreshRPDS] using hlast
    · simp at hnil

theorem HasBottomOrEmpty.reachable {M : RPDS k P} {bot : D × Assignment k D}
    {c₁ c₂ : FreshRPDSConfig k P D} (hb : c₁.HasBottomOrEmpty bot)
    (hsteps : M.FreshSteps c₁ c₂) : c₂.HasBottomOrEmpty bot := by
  induction hsteps with
  | refl => exact hb
  | tail _ hstep ih => exact ih.step hstep

end FreshRPDSConfig

end Papers.arxiv_2203_11826

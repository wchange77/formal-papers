module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Bolotov, "On the Expressive Power
   of the Normal Form for Branching-Time Temporal Logics", arXiv:2204.06736,
   https://arxiv.org/abs/2204.06736, DOI: https://doi.org/10.4204/EPTCS.358.19. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.OmegaSequence.Defs
public import Mathlib.Data.Finset.Basic
public import Mathlib.Logic.Relation

import Cslib.Foundations.Data.OmegaSequence.Init
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Union

/-!
# Branching Normal Form (BNF) Syntax and Semantics

Formalizes Section 3 (`ctl-snf`) of Alexander Bolotov,
"On the Expressive Power of the Normal Form for Branching-Time Temporal Logics"
(`arXiv:2204.06736`, `main.tex:315-544`), together with the fixpoint characterizations
(`max-fixpoints`, `main.tex:876-883`), initial/global decomposition (`main.tex:863-868`),
canonical tree unwinding (`main.tex:306-313`), and finite active-index reduction
(`main.tex:929-930`).

## Main definitions

- `Literal`: propositional literals, `⊤`, and `⊥` (`def:snfctl`, `main.tex:365-366`).
- `BNFClause`: the five clause forms of Branching Normal Form (`def:snfctl`, `main.tex:359-407`).
- `Formula`: CTL/BNF formulas used in semantics and generalized Fischer–Ladner closures.
- `IndexedModel`: indexed tree-like model structures (`snf-semantics`, `main.tex:420-490`).
- `Satisfiable` and `Valid`: BNF satisfiability and validity (`main.tex:495-504`).

## Main results

- `IndexedModel.sat_ag_iff`, `IndexedModel.sat_af_iff`, `IndexedModel.sat_ef_iff`:
  fixpoint identities (`max-fixpoints`, `main.tex:876-883`).
- `IndexedModel.satisfiesBNF_iff_init_and_ag_global`: equivalence between `A □ (⋀ C_i)` and
  `In ∧ A □ φ` (`main.tex:863-868`).
- `satisfiable_iff_tree_satisfiable`: canonical tree unwinding equivalence (`main.tex:306-313`).
- `satisfiable_iff_activeIdx`: equisatisfiability under restriction to the finite set of indices
  occurring in a clause set (`main.tex:929-930`).
-/

public section

namespace Papers.arxiv_2204_06736

open Cslib

universe u v w

/-- A BNF literal: a proposition `p`, its negation `¬p`, `⊤`, or `⊥`
(`def:snfctl`, `main.tex:365-366`). -/
inductive Literal (PropVar : Type u) : Type u
  /-- Positive atomic proposition. -/
  | pos : PropVar → Literal PropVar
  /-- Negated atomic proposition. -/
  | neg : PropVar → Literal PropVar
  /-- Boolean truth constant `T`. -/
  | tt : Literal PropVar
  /-- Boolean falsity constant `F`. -/
  | ff : Literal PropVar
  deriving DecidableEq

namespace Literal

variable {PropVar : Type u} {PropVar' : Type w}

/-- Syntactic negation of a literal. -/
def negate : Literal PropVar → Literal PropVar
  | pos p => neg p
  | neg p => pos p
  | tt => ff
  | ff => tt

/-- Semantic evaluation of a literal under a propositional valuation `v : Set PropVar`. -/
@[expose]
def eval (v : Set PropVar) : Literal PropVar → Prop
  | pos p => p ∈ v
  | neg p => p ∉ v
  | tt => True
  | ff => False

/-- Evaluation of `pos p`. -/
@[simp] theorem eval_pos (v : Set PropVar) (p : PropVar) : (pos p).eval v ↔ p ∈ v := Iff.rfl

/-- Evaluation of `neg p`. -/
@[simp] theorem eval_neg (v : Set PropVar) (p : PropVar) : (neg p).eval v ↔ p ∉ v := Iff.rfl

/-- Evaluation of `tt`. -/
@[simp] theorem eval_tt (v : Set PropVar) : (tt : Literal PropVar).eval v ↔ True := Iff.rfl

/-- Evaluation of `ff`. -/
@[simp] theorem eval_ff (v : Set PropVar) : (ff : Literal PropVar).eval v ↔ False := Iff.rfl

/-- Negating a literal negates its truth value. -/
theorem eval_negate_iff (v : Set PropVar) (l : Literal PropVar) :
    l.negate.eval v ↔ ¬ l.eval v := by
  cases l <;> simp [negate]

/-- Map a function over atomic propositions in a literal. -/
def map (f : PropVar → PropVar') : Literal PropVar → Literal PropVar'
  | pos p => pos (f p)
  | neg p => neg (f p)
  | tt => tt
  | ff => ff

/-- Mapping propositions commutes with evaluation. -/
theorem eval_map (f : PropVar → PropVar') (v : Set PropVar') (l : Literal PropVar) :
    (l.map f).eval v ↔ l.eval (f ⁻¹' v) := by
  cases l <;> simp [map]

end Literal

/-- The five clause forms of Branching Normal Form (`def:snfctl`, `main.tex:359-407`). -/
inductive BNFClause (PropVar : Type u) (Idx : Type v) : Type (max u v)
  /-- Initial clause: `start ⇒ ⋁_j β_j`. -/
  | init (rhs : List (Literal PropVar)) : BNFClause PropVar Idx
  /-- Universal step clause: `⋀_i α_i ⇒ A ○ (⋁_j β_j)`. -/
  | aStep (lhs rhs : List (Literal PropVar)) : BNFClause PropVar Idx
  /-- Indexed existential step clause: `⋀_i α_i ⇒ E ○ (⋁_j β_j)_{ind}`. -/
  | eStep (lhs rhs : List (Literal PropVar)) (ind : Idx) : BNFClause PropVar Idx
  /-- Universal sometime (eventuality) clause: `⋀_i α_i ⇒ A ◇ γ`. -/
  | aSometime (lhs : List (Literal PropVar)) (target : Literal PropVar) : BNFClause PropVar Idx
  /-- Indexed existential sometime (eventuality) clause: `⋀_i α_i ⇒ E ◇ γ_{ind}`. -/
  | eSometime (lhs : List (Literal PropVar)) (target : Literal PropVar) (ind : Idx) :
      BNFClause PropVar Idx
  deriving DecidableEq

namespace BNFClause

variable {PropVar : Type u} {PropVar' : Type w} {Idx : Type v} {Idx' : Type w}

/-- Map atomic propositions across a BNF clause. -/
@[expose]
def mapProps (f : PropVar → PropVar') : BNFClause PropVar Idx → BNFClause PropVar' Idx
  | init rhs => init (rhs.map (Literal.map f))
  | aStep lhs rhs => aStep (lhs.map (Literal.map f)) (rhs.map (Literal.map f))
  | eStep lhs rhs i => eStep (lhs.map (Literal.map f)) (rhs.map (Literal.map f)) i
  | aSometime lhs t => aSometime (lhs.map (Literal.map f)) (t.map f)
  | eSometime lhs t i => eSometime (lhs.map (Literal.map f)) (t.map f) i

/-- Map indices across a BNF clause. -/
def mapIdx (g : Idx → Idx') : BNFClause PropVar Idx → BNFClause PropVar Idx'
  | init rhs => init rhs
  | aStep lhs rhs => aStep lhs rhs
  | eStep lhs rhs i => eStep lhs rhs (g i)
  | aSometime lhs t => aSometime lhs t
  | eSometime lhs t i => eSometime lhs t (g i)

/-- The optional index occurring in a BNF clause. -/
def optIdx : BNFClause PropVar Idx → Option Idx
  | init _ => none
  | aStep _ _ => none
  | eStep _ _ i => some i
  | aSometime _ _ => none
  | eSometime _ _ i => some i

/-- Mapping propositions across an initial clause. -/
theorem mapProps_init (f : PropVar → PropVar') (rhs : List (Literal PropVar)) :
    (BNFClause.init (Idx := Idx) rhs).mapProps f = .init (rhs.map (Literal.map f)) := by
  rfl

/-- Mapping propositions across a universal step clause. -/
theorem mapProps_aStep (f : PropVar → PropVar') (lhs rhs : List (Literal PropVar)) :
    (BNFClause.aStep (Idx := Idx) lhs rhs).mapProps f =
      .aStep (lhs.map (Literal.map f)) (rhs.map (Literal.map f)) := by
  rfl

/-- Mapping propositions across an indexed existential step clause. -/
theorem mapProps_eStep (f : PropVar → PropVar') (lhs rhs : List (Literal PropVar)) (i : Idx) :
    (BNFClause.eStep lhs rhs i).mapProps f =
      .eStep (lhs.map (Literal.map f)) (rhs.map (Literal.map f)) i := by
  rfl

/-- Mapping propositions across a universal sometime clause. -/
theorem mapProps_aSometime (f : PropVar → PropVar') (lhs : List (Literal PropVar))
    (t : Literal PropVar) :
    (BNFClause.aSometime (Idx := Idx) lhs t).mapProps f =
      .aSometime (lhs.map (Literal.map f)) (t.map f) := by
  rfl

/-- Mapping propositions across an indexed existential sometime clause. -/
theorem mapProps_eSometime (f : PropVar → PropVar') (lhs : List (Literal PropVar))
    (t : Literal PropVar) (i : Idx) :
    (BNFClause.eSometime lhs t i).mapProps f =
      .eSometime (lhs.map (Literal.map f)) (t.map f) i := by
  rfl

end BNFClause

/-- CTL/BNF formulas used for clause semantics and generalized Fischer–Ladner closures
(`snf-langauge`, `main.tex:328-407`; `ctl-fl-closure`, `main.tex:935-959`). -/
inductive Formula (PropVar : Type u) (Idx : Type v) : Type (max u v)
  /-- Truth constant `T`. -/
  | tt : Formula PropVar Idx
  /-- Falsity constant `F`. -/
  | ff : Formula PropVar Idx
  /-- Initial-moment operator `start`. -/
  | start : Formula PropVar Idx
  /-- Atomic proposition. -/
  | atom : PropVar → Formula PropVar Idx
  /-- Classical negation `¬φ`. -/
  | neg : Formula PropVar Idx → Formula PropVar Idx
  /-- Classical conjunction `φ ∧ ψ`. -/
  | and : Formula PropVar Idx → Formula PropVar Idx → Formula PropVar Idx
  /-- Classical disjunction `φ ∨ ψ`. -/
  | or : Formula PropVar Idx → Formula PropVar Idx → Formula PropVar Idx
  /-- Classical implication `φ ⇒ ψ`. -/
  | imp : Formula PropVar Idx → Formula PropVar Idx → Formula PropVar Idx
  /-- Universal next-time `A ○ φ`. -/
  | ax : Formula PropVar Idx → Formula PropVar Idx
  /-- Indexed existential next-time `E ○ φ_{ind}`. -/
  | ex : Idx → Formula PropVar Idx → Formula PropVar Idx
  /-- Universal always `A □ φ`. -/
  | ag : Formula PropVar Idx → Formula PropVar Idx
  /-- Universal eventually `A ◇ φ`. -/
  | af : Formula PropVar Idx → Formula PropVar Idx
  /-- Indexed existential eventually `E ◇ φ_{ind}`. -/
  | ef : Idx → Formula PropVar Idx → Formula PropVar Idx
  deriving DecidableEq

/-- Translate a `Literal` into a `Formula`. -/
@[expose]
def Literal.toFormula {PropVar : Type u} {Idx : Type v} :
    Literal PropVar → Formula PropVar Idx
  | .pos p => .atom p
  | .neg p => .neg (.atom p)
  | .tt => .tt
  | .ff => .ff

/-- Conjunction of a list of literals (`[] ↦ T`). -/
@[expose]
def conjLiterals {PropVar : Type u} {Idx : Type v} :
    List (Literal PropVar) → Formula PropVar Idx
  | [] => .tt
  | l :: ls => .and l.toFormula (conjLiterals ls)

/-- Disjunction of a list of literals (`[] ↦ F`). -/
@[expose]
def disjLiterals {PropVar : Type u} {Idx : Type v} :
    List (Literal PropVar) → Formula PropVar Idx
  | [] => .ff
  | l :: ls => .or l.toFormula (disjLiterals ls)

/-- Conjunction of a list of formulas (`[] ↦ T`). -/
@[expose]
def conjFormulas {PropVar : Type u} {Idx : Type v} :
    List (Formula PropVar Idx) → Formula PropVar Idx
  | [] => .tt
  | φ :: φs => .and φ (conjFormulas φs)

/-- Translate a `BNFClause` into its `Formula` representation (`def:snfctl`, `main.tex:376-401`). -/
@[expose]
def BNFClause.toFormula {PropVar : Type u} {Idx : Type v} :
    BNFClause PropVar Idx → Formula PropVar Idx
  | .init rhs => .imp .start (disjLiterals rhs)
  | .aStep lhs rhs => .imp (conjLiterals lhs) (.ax (disjLiterals rhs))
  | .eStep lhs rhs i => .imp (conjLiterals lhs) (.ex i (disjLiterals rhs))
  | .aSometime lhs t => .imp (conjLiterals lhs) (.af t.toFormula)
  | .eSometime lhs t i => .imp (conjLiterals lhs) (.ef i t.toFormula)

/-- Conjunction `In` of the right-hand sides of all initial clauses in `C` (`main.tex:863-868`). -/
@[expose]
def initConj {PropVar : Type u} {Idx : Type v} :
    List (BNFClause PropVar Idx) → Formula PropVar Idx
  | [] => .tt
  | .init rhs :: cs => .and (disjLiterals rhs) (initConj cs)
  | _ :: cs => initConj cs

/-- Conjunction `φ` of all global (step and sometime) clauses in `C` (`main.tex:864-868`). -/
@[expose]
def globalConj {PropVar : Type u} {Idx : Type v} :
    List (BNFClause PropVar Idx) → Formula PropVar Idx
  | [] => .tt
  | .init _ :: cs => globalConj cs
  | c :: cs => .and c.toFormula (globalConj cs)

/-- The full BNF formula `A □ (⋀_i C_i)` associated with a finite clause list `C`
(`def:snfctl`, `main.tex:362`). -/
@[expose]
def bnfFormula {PropVar : Type u} {Idx : Type v}
    (C : List (BNFClause PropVar Idx)) : Formula PropVar Idx :=
  .ag (conjFormulas (C.map BNFClause.toFormula))

/-- Translation equation for a universal step clause. -/
theorem BNFClause.toFormula_aStep {PropVar : Type u} {Idx : Type v}
    (lhs rhs : List (Literal PropVar)) :
    (BNFClause.aStep (Idx := Idx) lhs rhs).toFormula =
      .imp (conjLiterals lhs) (.ax (disjLiterals rhs)) := by
  rfl

/-- Translation equation for an indexed existential step clause. -/
theorem BNFClause.toFormula_eStep {PropVar : Type u} {Idx : Type v}
    (lhs rhs : List (Literal PropVar)) (i : Idx) :
    (BNFClause.eStep lhs rhs i).toFormula =
      .imp (conjLiterals lhs) (.ex i (disjLiterals rhs)) := by
  rfl

/-- Translation equation for a universal sometime clause. -/
theorem BNFClause.toFormula_aSometime {PropVar : Type u} {Idx : Type v}
    (lhs : List (Literal PropVar)) (t : Literal PropVar) :
    (BNFClause.aSometime (Idx := Idx) lhs t).toFormula =
      .imp (conjLiterals lhs) (.af t.toFormula) := by
  rfl

/-- Translation equation for an indexed existential sometime clause. -/
theorem BNFClause.toFormula_eSometime {PropVar : Type u} {Idx : Type v}
    (lhs : List (Literal PropVar)) (t : Literal PropVar) (i : Idx) :
    (BNFClause.eSometime lhs t i).toFormula =
      .imp (conjLiterals lhs) (.ef i t.toFormula) := by
  rfl

/-- `globalConj []` is `Formula.tt`. -/
theorem globalConj_nil {PropVar : Type u} {Idx : Type v} :
    globalConj ([] : List (BNFClause PropVar Idx)) = .tt := by
  rfl

/-- `globalConj` skips initial clauses. -/
theorem globalConj_cons_init {PropVar : Type u} {Idx : Type v}
    (rhs : List (Literal PropVar)) (cs : List (BNFClause PropVar Idx)) :
    globalConj (.init rhs :: cs) = globalConj cs := by
  rfl

/-- `globalConj` conjoins any non-initial clause onto the tail. -/
theorem globalConj_cons_nonInit {PropVar : Type u} {Idx : Type v}
    {c : BNFClause PropVar Idx} (hc : ∀ rhs, c ≠ .init rhs)
    (cs : List (BNFClause PropVar Idx)) :
    globalConj (c :: cs) = .and c.toFormula (globalConj cs) := by
  cases c with
  | init rhs => exact False.elim (hc rhs rfl)
  | aStep _ _ | eStep _ _ _ | aSometime _ _ | eSometime _ _ _ => rfl

/-- The equivalent `start`-free initial/global representation `In ∧ A □ φ` (`main.tex:865-868`). -/
@[expose]
def bnfInitGlobalFormula {PropVar : Type u} {Idx : Type v}
    (C : List (BNFClause PropVar Idx)) : Formula PropVar Idx :=
  .and (initConj C) (.ag (globalConj C))

/-- Equation decomposing `bnfInitGlobalFormula C` into `initConj C` and `A □ (globalConj C)`. -/
theorem bnfInitGlobalFormula_eq {PropVar : Type u} {Idx : Type v}
    (C : List (BNFClause PropVar Idx)) :
    bnfInitGlobalFormula C = .and (initConj C) (.ag (globalConj C)) := by
  rfl

/-- An indexed tree-like model structure `M = ⟨S, R, L, ind→, s₀⟩` (`snf-semantics`,
`main.tex:420-490`), where the transition relation `R` is generated by the total functional
successor relations `succ ind` (`ind ∈ Idx`), and `root` has no incoming edge so `start`
holds exclusively at step `0` along every fullpath. -/
structure IndexedModel (PropVar : Type u) (Idx : Type v) where
  /-- State space `S`. -/
  State : Type w
  /-- Distinguished initial state (root) `s₀ ∈ S`. -/
  root : State
  /-- For each index `ind`, the total functional successor map `ind→`. -/
  succ : Idx → State → State
  /-- Valuation `L : S → 2^{Prop}` assigning truth values to atomic propositions. -/
  val : State → Set PropVar
  /-- The root has no predecessor, ensuring `s = root` corresponds to step `0` (`start`). -/
  noPredRoot : ∀ ind s, succ ind s ≠ root

namespace IndexedModel

variable {PropVar : Type u} {Idx : Type v} (M : IndexedModel.{u, v, w} PropVar Idx)

/-- The underlying transition relation `R = ⋃_{ind} ind→`. -/
def step (s t : M.State) : Prop :=
  ∃ ind : Idx, M.succ ind s = t

/-- An infinite path starting at `s` in `M`. -/
def IsPathFrom (s : M.State) (π : ωSequence M.State) : Prop :=
  π 0 = s ∧ ∀ n : ℕ, M.step (π n) (π (n + 1))

/-- Reachability from `s` in zero or more indexed transitions. -/
def Reachable (s t : M.State) : Prop :=
  Relation.ReflTransGen M.step s t

/-- Characterization of `M.step`. -/
theorem step_iff (s t : M.State) : M.step s t ↔ ∃ ind : Idx, M.succ ind s = t :=
  Iff.rfl

/-- Characterization of `M.IsPathFrom`. -/
theorem isPathFrom_iff (s : M.State) (π : ωSequence M.State) :
    M.IsPathFrom s π ↔ π 0 = s ∧ ∀ n : ℕ, M.step (π n) (π (n + 1)) :=
  Iff.rfl

/-- Characterization of `M.Reachable`. -/
theorem reachable_iff (s t : M.State) : M.Reachable s t ↔ Relation.ReflTransGen M.step s t :=
  Iff.rfl

/-- Reflexivity of `M.Reachable`. -/
theorem reachable_refl (s : M.State) : M.Reachable s s :=
  Relation.ReflTransGen.refl

/-- One-step extension of `M.Reachable`. -/
theorem reachable_succ {s t : M.State} (h : M.Reachable s t) (ind : Idx) :
    M.Reachable s (M.succ ind t) :=
  Relation.ReflTransGen.tail h ⟨ind, rfl⟩

/-- The unique infinite `ind`-path `χ_{s}^{ind}` starting at `s` (`main.tex:443-444`). -/
def indPath (ind : Idx) (s : M.State) : ωSequence M.State :=
  ωSequence.iterate (M.succ ind) s

/-- The `n`-th state of `indPath ind s` is `(M.succ ind)^[n] s`. -/
@[simp]
theorem indPath_apply (ind : Idx) (s : M.State) (n : ℕ) :
    M.indPath ind s n = (M.succ ind)^[n] s := by
  rfl

/-- Every `indPath` is a valid path starting at `s`. -/
theorem indPath_isPathFrom (ind : Idx) (s : M.State) :
    M.IsPathFrom s (M.indPath ind s) := by
  refine ⟨rfl, fun n ↦ ⟨ind, ?_⟩⟩
  change M.succ ind ((M.succ ind)^[n] s) = (M.succ ind)^[n + 1] s
  rw [Function.iterate_succ_apply']

/-- Every state reachable from `s` lies on some infinite path starting at `s` when `Idx` is
nonempty. -/
theorem exists_path_through [Nonempty Idx] {s t : M.State} (h : M.Reachable s t) :
    ∃ π : ωSequence M.State, M.IsPathFrom s π ∧ ∃ n : ℕ, π n = t := by
  induction h with
  | refl =>
    obtain ⟨i₀⟩ := ‹Nonempty Idx›
    exact ⟨M.indPath i₀ s, M.indPath_isPathFrom i₀ s, 0, rfl⟩
  | @tail b c _ hbc ih =>
    rcases ih with ⟨π, ⟨hπ0, hπstep⟩, n, hπn⟩
    obtain ⟨i₀⟩ := ‹Nonempty Idx›
    let tail := M.indPath i₀ c
    let γ : ωSequence M.State := ωSequence.mk fun k ↦
      if k ≤ n then π k else tail (k - (n + 1))
    refine ⟨γ, ⟨?_, ?_⟩, n + 1, ?_⟩
    · change (if 0 ≤ n then π 0 else tail (0 - (n + 1))) = s
      simp [hπ0]
    · intro k
      change M.step (if k ≤ n then π k else tail (k - (n + 1)))
        (if k + 1 ≤ n then π (k + 1) else tail (k + 1 - (n + 1)))
      by_cases h1 : k + 1 ≤ n
      · have h0 : k ≤ n := by omega
        simp only [h0, h1, ↓reduceIte]
        exact hπstep k
      · by_cases h0 : k ≤ n
        · have hkn : k = n := by omega
          subst hkn
          have hnot : ¬ (k + 1 ≤ k) := by omega
          simp only [le_refl, hnot, ↓reduceIte, Nat.sub_self, hπn]
          exact hbc
        · simp only [h0, h1, ↓reduceIte]
          have hsub : k + 1 - (n + 1) = (k - (n + 1)) + 1 := by omega
          rw [hsub]
          exact (M.indPath_isPathFrom i₀ c).2 (k - (n + 1))
    · change (if n + 1 ≤ n then π (n + 1) else tail (n + 1 - (n + 1))) = c
      have hnot : ¬ (n + 1 ≤ n) := by omega
      simp [hnot, tail]

/-- Every state along an infinite path starting at `s` is reachable from `s`. -/
theorem reachable_of_path {s : M.State} {π : ωSequence M.State}
    (hπ : M.IsPathFrom s π) (n : ℕ) : M.Reachable s (π n) := by
  induction n with
  | zero =>
    rw [hπ.1]
    exact Relation.ReflTransGen.refl
  | succ n ih =>
    exact Relation.ReflTransGen.tail ih (hπ.2 n)

/-- Satisfaction relation `⟨M, s⟩ ⊨ φ` (`snf-semantics`, `main.tex:476-489`). -/
def Sat (M : IndexedModel.{u, v, w} PropVar Idx) : M.State → Formula PropVar Idx → Prop
  | _, .tt => True
  | _, .ff => False
  | s, .start => s = M.root
  | s, .atom p => p ∈ M.val s
  | s, .neg φ => ¬ Sat M s φ
  | s, .and φ ψ => Sat M s φ ∧ Sat M s ψ
  | s, .or φ ψ => Sat M s φ ∨ Sat M s ψ
  | s, .imp φ ψ => Sat M s φ → Sat M s ψ
  | s, .ax φ => ∀ ind : Idx, Sat M (M.succ ind s) φ
  | s, .ex ind φ => Sat M (M.succ ind s) φ
  | s, .ag φ => ∀ π : ωSequence M.State, M.IsPathFrom s π → ∀ n : ℕ, Sat M (π n) φ
  | s, .af φ => ∀ π : ωSequence M.State, M.IsPathFrom s π → ∃ n : ℕ, Sat M (π n) φ
  | s, .ef ind φ => ∃ n : ℕ, Sat M (M.indPath ind s n) φ

/-- Satisfaction equation for `tt`. -/
@[simp] theorem sat_tt (s : M.State) : M.Sat s .tt ↔ True := by rfl

/-- Satisfaction equation for `ff`. -/
@[simp] theorem sat_ff (s : M.State) : M.Sat s .ff ↔ False := by rfl

/-- Satisfaction equation for `start`. -/
@[simp] theorem sat_start (s : M.State) : M.Sat s .start ↔ s = M.root := by rfl

/-- Satisfaction equation for `atom p`. -/
@[simp] theorem sat_atom (s : M.State) (p : PropVar) : M.Sat s (.atom p) ↔ p ∈ M.val s := by rfl

/-- Satisfaction equation for `neg φ`. -/
@[simp] theorem sat_neg (s : M.State) (φ : Formula PropVar Idx) :
    M.Sat s (.neg φ) ↔ ¬ M.Sat s φ := by rfl

/-- Satisfaction equation for `and φ ψ`. -/
theorem sat_and_iff (s : M.State) (φ ψ : Formula PropVar Idx) :
    M.Sat s (.and φ ψ) ↔ M.Sat s φ ∧ M.Sat s ψ := by rfl

/-- Satisfaction equation for `or φ ψ`. -/
theorem sat_or_iff (s : M.State) (φ ψ : Formula PropVar Idx) :
    M.Sat s (.or φ ψ) ↔ M.Sat s φ ∨ M.Sat s ψ := by rfl

/-- Satisfaction equation for `imp φ ψ`. -/
theorem sat_imp_iff (s : M.State) (φ ψ : Formula PropVar Idx) :
    M.Sat s (.imp φ ψ) ↔ (M.Sat s φ → M.Sat s ψ) := by rfl

/-- Satisfaction equation for `ax φ`. -/
theorem sat_ax_iff (s : M.State) (φ : Formula PropVar Idx) :
    M.Sat s (.ax φ) ↔ ∀ ind : Idx, M.Sat (M.succ ind s) φ := by rfl

/-- Satisfaction equation for `ex ind φ`. -/
@[simp] theorem sat_ex (s : M.State) (ind : Idx) (φ : Formula PropVar Idx) :
    M.Sat s (.ex ind φ) ↔ M.Sat (M.succ ind s) φ := by rfl

/-- Satisfaction equation for `af φ`. -/
theorem sat_af_def_iff (s : M.State) (φ : Formula PropVar Idx) :
    M.Sat s (.af φ) ↔ ∀ π : ωSequence M.State, M.IsPathFrom s π → ∃ n : ℕ, M.Sat (π n) φ := by
  rfl

/-- Satisfaction equation for `ef ind φ`. -/
theorem sat_ef_def_iff (s : M.State) (ind : Idx) (φ : Formula PropVar Idx) :
    M.Sat s (.ef ind φ) ↔ ∃ n : ℕ, M.Sat (M.indPath ind s n) φ := by
  rfl

/-- Satisfaction of a literal formula agrees with `Literal.eval`. -/
@[simp]
theorem sat_literal (s : M.State) (l : Literal PropVar) :
    M.Sat s (l.toFormula (Idx := Idx)) ↔ l.eval (M.val s) := by
  cases l <;> rfl

/-- Satisfaction of `conjLiterals` means every literal in the list holds. -/
theorem sat_conjLiterals_iff (s : M.State) (ls : List (Literal PropVar)) :
    M.Sat s (conjLiterals (Idx := Idx) ls) ↔ ∀ l ∈ ls, l.eval (M.val s) := by
  induction ls with
  | nil => simp [conjLiterals]
  | cons l ls ih =>
    simp [conjLiterals, Sat, ih]

/-- Satisfaction of `disjLiterals` means some literal in the list holds. -/
theorem sat_disjLiterals_iff (s : M.State) (ls : List (Literal PropVar)) :
    M.Sat s (disjLiterals (Idx := Idx) ls) ↔ ∃ l ∈ ls, l.eval (M.val s) := by
  induction ls with
  | nil => simp [disjLiterals]
  | cons l ls ih =>
    simp [disjLiterals, Sat, ih]

/-- Satisfaction of `conjFormulas` means every formula in the list holds. -/
theorem sat_conjFormulas_iff (s : M.State) (φs : List (Formula PropVar Idx)) :
    M.Sat s (conjFormulas φs) ↔ ∀ φ ∈ φs, M.Sat s φ := by
  induction φs with
  | nil => simp [conjFormulas]
  | cons φ φs ih =>
    simp [conjFormulas, Sat, ih]

/-- Satisfaction of an `A`-step clause at `s`. -/
theorem sat_aStep_iff (s : M.State) (lhs rhs : List (Literal PropVar)) :
    M.Sat s (BNFClause.aStep lhs rhs).toFormula ↔
      (∀ l ∈ lhs, l.eval (M.val s)) → ∀ ind : Idx, ∃ r ∈ rhs, r.eval (M.val (M.succ ind s)) := by
  change (M.Sat s (conjLiterals lhs) → ∀ ind : Idx, M.Sat (M.succ ind s) (disjLiterals rhs)) ↔ _
  simp only [sat_conjLiterals_iff, sat_disjLiterals_iff]

/-- Satisfaction of an `E`-step clause at `s`. -/
theorem sat_eStep_iff (s : M.State) (lhs rhs : List (Literal PropVar)) (ind : Idx) :
    M.Sat s (BNFClause.eStep lhs rhs ind).toFormula ↔
      (∀ l ∈ lhs, l.eval (M.val s)) → ∃ r ∈ rhs, r.eval (M.val (M.succ ind s)) := by
  change (M.Sat s (conjLiterals lhs) → M.Sat (M.succ ind s) (disjLiterals rhs)) ↔ _
  simp only [sat_conjLiterals_iff, sat_disjLiterals_iff]

/-- Satisfaction of an `A`-sometime clause at `s`. -/
theorem sat_aSometime_iff (s : M.State) (lhs : List (Literal PropVar)) (t : Literal PropVar) :
    M.Sat s (BNFClause.aSometime lhs t).toFormula ↔
      (∀ l ∈ lhs, l.eval (M.val s)) →
        ∀ π : ωSequence M.State, M.IsPathFrom s π → ∃ n : ℕ, t.eval (M.val (π n)) := by
  change (M.Sat s (conjLiterals lhs) →
    ∀ π : ωSequence M.State, M.IsPathFrom s π → ∃ n : ℕ, M.Sat (π n) t.toFormula) ↔ _
  simp only [sat_conjLiterals_iff, sat_literal]

/-- Satisfaction of an `E`-sometime clause at `s`. -/
theorem sat_eSometime_iff (s : M.State) (lhs : List (Literal PropVar))
    (t : Literal PropVar) (ind : Idx) :
    M.Sat s (BNFClause.eSometime lhs t ind).toFormula ↔
      (∀ l ∈ lhs, l.eval (M.val s)) → ∃ n : ℕ, t.eval (M.val (M.indPath ind s n)) := by
  change (M.Sat s (conjLiterals lhs) → ∃ n : ℕ, M.Sat (M.indPath ind s n) t.toFormula) ↔ _
  simp only [sat_conjLiterals_iff, sat_literal]

/-- Characterization of `A □ φ` via reachability when `Idx` is nonempty. -/
theorem sat_ag_iff_reachable [Nonempty Idx] (s : M.State) (φ : Formula PropVar Idx) :
    M.Sat s (.ag φ) ↔ ∀ t, M.Reachable s t → M.Sat t φ := by
  constructor
  · intro h t hrt
    rcases M.exists_path_through hrt with ⟨π, hπ, n, rfl⟩
    exact h π hπ n
  · intro h π hπ n
    exact h (π n) (M.reachable_of_path hπ n)

/-- Fixpoint identity for `A □ φ`: `A □ φ ↔ φ ∧ A ○ (A □ φ)`
(`max-fixpoints`, `main.tex:879`). -/
theorem sat_ag_iff [Nonempty Idx] (s : M.State) (φ : Formula PropVar Idx) :
    M.Sat s (.ag φ) ↔ M.Sat s φ ∧ M.Sat s (.ax (.ag φ)) := by
  change M.Sat s (.ag φ) ↔ M.Sat s φ ∧ ∀ ind : Idx, M.Sat (M.succ ind s) (.ag φ)
  simp only [sat_ag_iff_reachable]
  constructor
  · intro h
    refine ⟨h s Relation.ReflTransGen.refl, fun ind t hrt ↦ ?_⟩
    exact h t (Relation.ReflTransGen.head ⟨ind, rfl⟩ hrt)
  · rintro ⟨hs, hax⟩ t hrt
    cases hrt using Relation.ReflTransGen.head_induction_on with
    | refl => exact hs
    | @head a b hab hbt _ =>
      rcases hab with ⟨ind, rfl⟩
      exact hax ind t hbt

/-- Fixpoint identity for `A ◇ φ`: `A ◇ φ ↔ φ ∨ A ○ (A ◇ φ)`
(`max-fixpoints`, `main.tex:881`). -/
theorem sat_af_iff (s : M.State) (φ : Formula PropVar Idx) :
    M.Sat s (.af φ) ↔ M.Sat s φ ∨ M.Sat s (.ax (.af φ)) := by
  constructor
  · intro h
    by_cases hs : M.Sat s φ
    · exact Or.inl hs
    · refine Or.inr fun ind π hπ ↦ ?_
      let γ : ωSequence M.State := ωSequence.cons s π
      have hγ : M.IsPathFrom s γ := by
        refine ⟨rfl, fun n ↦ ?_⟩
        cases n with
        | zero => exact ⟨ind, by simp [γ, hπ.1]⟩
        | succ n => exact hπ.2 n
      rcases h γ hγ with ⟨n, hn⟩
      cases n with
      | zero => exact False.elim (hs (by simpa [γ] using hn))
      | succ n => exact ⟨n, by simpa [γ] using hn⟩
  · rintro (hs | hax) π hπ
    · exact ⟨0, by rwa [hπ.1]⟩
    · rcases hπ.2 0 with ⟨ind, hind⟩
      have htail : M.IsPathFrom (M.succ ind s) π.tail := by
        refine ⟨?_, fun n ↦ hπ.2 (n + 1)⟩
        simpa [ωSequence.get_tail, hπ.1] using hind.symm
      rcases hax ind π.tail htail with ⟨n, hn⟩
      exact ⟨n + 1, by simpa [ωSequence.get_tail] using hn⟩

/-- Fixpoint identity for `E ◇ φ_{ind}`: `E ◇ φ_{ind} ↔ φ ∨ E ○ (E ◇ φ_{ind})_{ind}`
(`max-fixpoints`, `main.tex:880`). -/
theorem sat_ef_iff (s : M.State) (ind : Idx) (φ : Formula PropVar Idx) :
    M.Sat s (.ef ind φ) ↔ M.Sat s φ ∨ M.Sat s (.ex ind (.ef ind φ)) := by
  constructor
  · rintro ⟨n, hn⟩
    cases n with
    | zero => exact Or.inl hn
    | succ n =>
      refine Or.inr ⟨n, ?_⟩
      rw [indPath_apply] at hn ⊢
      rwa [Function.iterate_succ_apply] at hn
  · rintro (hs | ⟨n, hn⟩)
    · exact ⟨0, hs⟩
    · refine ⟨n + 1, ?_⟩
      rw [indPath_apply, Function.iterate_succ_apply]
      rwa [indPath_apply] at hn

/-- `M` satisfies a BNF clause set `C` at its root `s₀`
(`def:snfctl`, `main.tex:362`, `498-499`). -/
def SatisfiesBNF (C : List (BNFClause PropVar Idx)) : Prop :=
  M.Sat M.root (bnfFormula C)

/-- `M` satisfies `initConj C` at `s` iff every initial clause's RHS holds at `s`. -/
theorem sat_initConj_iff (s : M.State) (C : List (BNFClause PropVar Idx)) :
    M.Sat s (initConj C) ↔ ∀ rhs, BNFClause.init rhs ∈ C → M.Sat s (disjLiterals rhs) := by
  induction C with
  | nil => simp [initConj]
  | cons c cs ih =>
    cases c with
    | init rhs =>
      simp only [initConj, Sat, ih, List.mem_cons, BNFClause.init.injEq]
      constructor
      · rintro ⟨h1, h2⟩ rhs' (rfl | hmem)
        · exact h1
        · exact h2 rhs' hmem
      · intro h
        exact ⟨h rhs (Or.inl rfl), fun rhs' hmem ↦ h rhs' (Or.inr hmem)⟩
    | aStep _ _ | eStep _ _ _ | aSometime _ _ | eSometime _ _ _ =>
      simp [initConj, ih]

/-- `M` satisfies `globalConj C` at `s` iff every non-initial clause in `C` holds at `s`. -/
theorem sat_globalConj_iff (s : M.State) (C : List (BNFClause PropVar Idx)) :
    M.Sat s (globalConj C) ↔
      ∀ c ∈ C, (∀ rhs, c ≠ BNFClause.init rhs) → M.Sat s c.toFormula := by
  induction C with
  | nil => simp [globalConj]
  | cons c cs ih =>
    cases c with
    | init rhs =>
      simp only [globalConj, ih, List.mem_cons]
      constructor
      · intro h c' hc' hne
        rcases hc' with rfl | hmem
        · exact False.elim (hne rhs rfl)
        · exact h c' hmem hne
      · intro h c' hmem hne
        exact h c' (Or.inr hmem) hne
    | aStep _ _ | eStep _ _ _ | aSometime _ _ | eSometime _ _ _ =>
      simp only [globalConj, Sat, ih, List.mem_cons]
      constructor
      · rintro ⟨h1, h2⟩ c' (rfl | hmem) hne
        · exact h1
        · exact h2 c' hmem hne
      · intro h
        exact ⟨h _ (Or.inl rfl) (by intro rhs; simp),
          fun c' hmem hne ↦ h c' (Or.inr hmem) hne⟩

/-- Initial/global decomposition: `⟨M, s₀⟩ ⊨ C ↔ ⟨M, s₀⟩ ⊨ In ∧ A □ φ`
(`main.tex:863-868`). -/
theorem satisfiesBNF_iff_init_and_ag_global [Nonempty Idx]
    (C : List (BNFClause PropVar Idx)) :
    M.SatisfiesBNF C ↔ M.Sat M.root (bnfInitGlobalFormula C) := by
  change M.Sat M.root (.ag (conjFormulas (C.map BNFClause.toFormula))) ↔
    M.Sat M.root (initConj C) ∧ M.Sat M.root (.ag (globalConj C))
  rw [sat_ag_iff_reachable, sat_ag_iff_reachable]
  simp only [sat_conjFormulas_iff, sat_initConj_iff, sat_globalConj_iff, List.mem_map]
  constructor
  · intro h
    refine ⟨fun rhs hmem ↦ ?_, fun t hrt c hc hne ↦ ?_⟩
    · exact h M.root Relation.ReflTransGen.refl _ ⟨.init rhs, hmem, rfl⟩ rfl
    · exact h t hrt _ ⟨c, hc, rfl⟩
  · rintro ⟨hinit, hglob⟩ t hrt _ ⟨c, hc, rfl⟩
    cases c with
    | init rhs =>
      intro ht
      rw [ht]
      exact hinit rhs hc
    | aStep _ _ | eStep _ _ _ | aSometime _ _ | eSometime _ _ _ =>
      exact hglob t hrt _ hc (by intro rhs; simp)

/-- Direct clause-level characterization of `M.SatisfiesBNF C`. -/
theorem satisfiesBNF_iff_clauses [Nonempty Idx] (C : List (BNFClause PropVar Idx)) :
    M.SatisfiesBNF C ↔
      (∀ rhs, BNFClause.init rhs ∈ C → M.Sat M.root (disjLiterals rhs)) ∧
      (∀ t, M.Reachable M.root t → ∀ c ∈ C,
        (∀ rhs, c ≠ BNFClause.init rhs) → M.Sat t c.toFormula) := by
  rw [M.satisfiesBNF_iff_init_and_ag_global]
  change M.Sat M.root (initConj C) ∧ M.Sat M.root (.ag (globalConj C)) ↔ _
  rw [sat_ag_iff_reachable]
  simp only [sat_initConj_iff, sat_globalConj_iff]

/-- Evaluate a finite sequence of index transitions starting from `s`. -/
def follow (M : IndexedModel.{u, v, w} PropVar Idx) (s : M.State) : List Idx → M.State
  | [] => s
  | ind :: rest => follow M (M.succ ind s) rest

/-- Appending a single index step to `follow`. -/
@[simp]
theorem follow_append_singleton (s : M.State) (w : List Idx) (ind : Idx) :
    M.follow s (w ++ [ind]) = M.succ ind (M.follow s w) := by
  induction w generalizing s with
  | nil => rfl
  | cons a rest ih => exact ih (M.succ a s)

/-- Canonical `List Idx`-tree model built from a valuation `val : List Idx → Set PropVar`. -/
@[expose]
def treeModel (val : List Idx → Set PropVar) : IndexedModel.{u, v, v} PropVar Idx where
  State := List Idx
  root := []
  succ ind w := w ++ [ind]
  val := val
  noPredRoot ind w h := by simp at h

/-- Canonical tree unwinding of an arbitrary `IndexedModel` into a tree model on `List Idx`
(`main.tex:306-313`). -/
@[expose]
def unwind : IndexedModel.{u, v, v} PropVar Idx :=
  treeModel (fun w ↦ M.val (M.follow M.root w))

/-- Unwinding preserves satisfaction of all `Formula`s at every node `w : List Idx`. -/
theorem sat_unwind_iff (φ : Formula PropVar Idx) (w : List Idx) :
    M.unwind.Sat w φ ↔ M.Sat (M.follow M.root w) φ := by
  induction φ generalizing w with
  | tt => rfl
  | ff => rfl
  | start =>
    change w = [] ↔ M.follow M.root w = M.root
    cases w using List.reverseRecOn with
    | nil => simp [follow]
    | append_singleton u ind =>
      simp only [List.append_eq_nil_iff, List.cons_ne_self, and_false, false_iff,
        follow_append_singleton]
      exact M.noPredRoot ind (M.follow M.root u)
  | atom p => rfl
  | neg φ ih => exact not_congr (ih w)
  | and φ ψ ih1 ih2 => exact and_congr (ih1 w) (ih2 w)
  | or φ ψ ih1 ih2 => exact or_congr (ih1 w) (ih2 w)
  | imp φ ψ ih1 ih2 => exact imp_congr (ih1 w) (ih2 w)
  | ax φ ih =>
    constructor
    · intro h ind
      simpa [follow_append_singleton] using (ih (w ++ [ind])).1 (h ind)
    · intro h ind
      exact (ih (w ++ [ind])).2 (by simpa [follow_append_singleton] using h ind)
  | ex ind φ ih =>
    change M.unwind.Sat (w ++ [ind]) φ ↔ M.Sat (M.succ ind (M.follow M.root w)) φ
    simpa [follow_append_singleton] using ih (w ++ [ind])
  | ag φ ih =>
    constructor
    · intro h π hπ n
      have hlift : ∃ γ : ωSequence (List Idx), M.unwind.IsPathFrom w γ ∧
          ∀ k, M.follow M.root (γ k) = π k := by
        let nextDir : ℕ → Idx := fun k ↦ Classical.choose (hπ.2 k)
        have hnext : ∀ k, M.succ (nextDir k) (π k) = π (k + 1) :=
          fun k ↦ Classical.choose_spec (hπ.2 k)
        let γ : ωSequence (List Idx) :=
          ωSequence.mk fun k ↦ w ++ List.ofFn (fun i : Fin k ↦ nextDir i.1)
        refine ⟨γ, ⟨?_, fun k ↦ ⟨nextDir k, ?_⟩⟩, ?_⟩
        · change w ++ List.ofFn (fun i : Fin 0 ↦ nextDir i.1) = w
          simp
        · change (w ++ List.ofFn (fun i : Fin k ↦ nextDir i.1)) ++ [nextDir k] =
            w ++ List.ofFn (fun i : Fin (k + 1) ↦ nextDir i.1)
          rw [List.append_assoc, List.ofFn_succ', List.concat_eq_append]
        · intro k
          induction k with
          | zero => simpa [γ] using hπ.1.symm
          | succ k ihk =>
            have hstep : γ (k + 1) = γ k ++ [nextDir k] := by
              change w ++ List.ofFn (fun i : Fin (k + 1) ↦ nextDir i.1) =
                (w ++ List.ofFn (fun i : Fin k ↦ nextDir i.1)) ++ [nextDir k]
              rw [List.append_assoc, List.ofFn_succ', List.concat_eq_append]
            rw [hstep, follow_append_singleton, ihk, hnext k]
      rcases hlift with ⟨γ, hγ, hproj⟩
      rw [← hproj n]
      exact (ih (γ n)).1 (h γ hγ n)
    · intro h γ hγ n
      let π : ωSequence M.State := γ.map (M.follow M.root)
      have hπ : M.IsPathFrom (M.follow M.root w) π := by
        refine ⟨?_, fun k ↦ ?_⟩
        · change M.follow M.root (γ 0) = M.follow M.root w
          rw [hγ.1]
        · rcases hγ.2 k with ⟨ind, hind⟩
          exact ⟨ind, by
            change M.succ ind (M.follow M.root (γ k)) = M.follow M.root (γ (k + 1))
            rw [← hind]
            exact (M.follow_append_singleton M.root (γ k) ind).symm⟩
      exact (ih (γ n)).2 (h π hπ n)
  | af φ ih =>
    constructor
    · intro h π hπ
      let nextDir : ℕ → Idx := fun k ↦ Classical.choose (hπ.2 k)
      have hnext : ∀ k, M.succ (nextDir k) (π k) = π (k + 1) :=
        fun k ↦ Classical.choose_spec (hπ.2 k)
      let γ : ωSequence (List Idx) :=
        ωSequence.mk fun k ↦ w ++ List.ofFn (fun i : Fin k ↦ nextDir i.1)
      have hγ : M.unwind.IsPathFrom w γ := by
        refine ⟨?_, fun k ↦ ⟨nextDir k, ?_⟩⟩
        · change w ++ List.ofFn (fun i : Fin 0 ↦ nextDir i.1) = w
          simp
        · change (w ++ List.ofFn (fun i : Fin k ↦ nextDir i.1)) ++ [nextDir k] =
            w ++ List.ofFn (fun i : Fin (k + 1) ↦ nextDir i.1)
          rw [List.append_assoc, List.ofFn_succ', List.concat_eq_append]
      have hproj : ∀ k, M.follow M.root (γ k) = π k := by
        intro k
        induction k with
        | zero => simpa [γ] using hπ.1.symm
        | succ k ihk =>
          have hstep : γ (k + 1) = γ k ++ [nextDir k] := by
            change w ++ List.ofFn (fun i : Fin (k + 1) ↦ nextDir i.1) =
              (w ++ List.ofFn (fun i : Fin k ↦ nextDir i.1)) ++ [nextDir k]
            rw [List.append_assoc, List.ofFn_succ', List.concat_eq_append]
          rw [hstep, follow_append_singleton, ihk, hnext k]
      rcases h γ hγ with ⟨n, hn⟩
      exact ⟨n, by rw [← hproj n]; exact (ih (γ n)).1 hn⟩
    · intro h γ hγ
      let π : ωSequence M.State := γ.map (M.follow M.root)
      have hπ : M.IsPathFrom (M.follow M.root w) π := by
        refine ⟨?_, fun k ↦ ?_⟩
        · change M.follow M.root (γ 0) = M.follow M.root w
          rw [hγ.1]
        · rcases hγ.2 k with ⟨ind, hind⟩
          exact ⟨ind, by
            change M.succ ind (M.follow M.root (γ k)) = M.follow M.root (γ (k + 1))
            rw [← hind]
            exact (M.follow_append_singleton M.root (γ k) ind).symm⟩
      rcases h π hπ with ⟨n, hn⟩
      exact ⟨n, (ih (γ n)).2 hn⟩
  | ef ind φ ih =>
    have hind : ∀ n, M.follow M.root (M.unwind.indPath ind w n) =
        M.indPath ind (M.follow M.root w) n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ihn =>
        change M.follow M.root ((fun u : List Idx ↦ u ++ [ind])^[n + 1] w) =
          (M.succ ind)^[n + 1] (M.follow M.root w)
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact (M.follow_append_singleton M.root _ ind).trans (congrArg (M.succ ind) ihn)
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n, by rw [← hind n]; exact (ih _).1 hn⟩
    · rintro ⟨n, hn⟩
      exact ⟨n, (ih _).2 (by rwa [hind n])⟩

/-- Tree unwinding preserves BNF satisfaction. -/
theorem satisfiesBNF_unwind_iff (C : List (BNFClause PropVar Idx)) :
    M.unwind.SatisfiesBNF C ↔ M.SatisfiesBNF C :=
  M.sat_unwind_iff (bnfFormula C) []

end IndexedModel

/-- A BNF clause set `C` is satisfiable if there exists an indexed model satisfying `C` at its
root (`Satisfiability, Validity`, `main.tex:495-504`). -/
def Satisfiable {PropVar : Type u} {Idx : Type v}
    (C : List (BNFClause PropVar Idx)) : Prop :=
  ∃ M : IndexedModel.{u, v, v} PropVar Idx, M.SatisfiesBNF C

/-- A BNF clause set `C` is valid if every indexed model satisfies `C` at its root
(`Satisfiability, Validity`, `main.tex:501-503`). -/
def Valid {PropVar : Type u} {Idx : Type v}
    (C : List (BNFClause PropVar Idx)) : Prop :=
  ∀ M : IndexedModel.{u, v, v} PropVar Idx, M.SatisfiesBNF C

/-- Characterization of `Satisfiable`. -/
theorem satisfiable_iff {PropVar : Type u} {Idx : Type v}
    (C : List (BNFClause PropVar Idx)) :
    Satisfiable C ↔ ∃ M : IndexedModel.{u, v, v} PropVar Idx, M.SatisfiesBNF C :=
  Iff.rfl

/-- Characterization of `Valid`. -/
theorem valid_iff {PropVar : Type u} {Idx : Type v}
    (C : List (BNFClause PropVar Idx)) :
    Valid C ↔ ∀ M : IndexedModel.{u, v, v} PropVar Idx, M.SatisfiesBNF C :=
  Iff.rfl

/-- Universe-polymorphic introduction for `Satisfiable`: any model in any universe `w` witnesses
satisfiability via canonical tree unwinding. -/
theorem satisfiable_of_model {PropVar : Type u} {Idx : Type v}
    {M : IndexedModel.{u, v, w} PropVar Idx} {C : List (BNFClause PropVar Idx)}
    (h : M.SatisfiesBNF C) : Satisfiable C :=
  ⟨M.unwind, (M.satisfiesBNF_unwind_iff C).2 h⟩

/-- Validity implies satisfaction in every `IndexedModel` in any universe `w`. -/
theorem valid_satisfies {PropVar : Type u} {Idx : Type v}
    {C : List (BNFClause PropVar Idx)} (h : Valid C)
    (M : IndexedModel.{u, v, w} PropVar Idx) : M.SatisfiesBNF C :=
  (M.satisfiesBNF_unwind_iff C).1 (h M.unwind)

/-- Canonical tree-model characterization: `C` is satisfiable iff some `List Idx`-tree model
satisfies `C` (`main.tex:306-313`). -/
theorem satisfiable_iff_tree_satisfiable {PropVar : Type u} {Idx : Type v}
    (C : List (BNFClause PropVar Idx)) :
    Satisfiable C ↔ ∃ val : List Idx → Set PropVar,
      (IndexedModel.treeModel val).SatisfiesBNF C := by
  constructor
  · rintro ⟨M, hM⟩
    exact ⟨fun w ↦ M.val (M.follow M.root w), (M.satisfiesBNF_unwind_iff C).2 hM⟩
  · rintro ⟨val, hval⟩
    exact ⟨IndexedModel.treeModel val, hval⟩

/-- The finite set of active indices occurring in `C`, padded with one default index if `C`
contains no indexed modalities (`main.tex:929-930`). -/
noncomputable def activeIndices {PropVar : Type u} {Idx : Type v} [Nonempty Idx]
    (C : List (BNFClause PropVar Idx)) : Finset Idx := by
  classical
  let used : Finset Idx := (C.filterMap BNFClause.optIdx).toFinset
  exact if used.Nonempty then used else {Classical.arbitrary Idx}

/-- `activeIndices C` is always nonempty. -/
theorem activeIndices_nonempty {PropVar : Type u} {Idx : Type v} [Nonempty Idx]
    (C : List (BNFClause PropVar Idx)) : (activeIndices C).Nonempty := by
  classical
  dsimp only [activeIndices]
  split_ifs with h
  · exact h
  · exact Finset.singleton_nonempty _

/-- Every index occurring in a clause `c ∈ C` belongs to `activeIndices C`. -/
theorem mem_activeIndices_of_optIdx {PropVar : Type u} {Idx : Type v} [Nonempty Idx]
    {C : List (BNFClause PropVar Idx)} {c : BNFClause PropVar Idx} {i : Idx}
    (hc : c ∈ C) (hi : c.optIdx = some i) : i ∈ activeIndices C := by
  classical
  dsimp only [activeIndices]
  have hmem : i ∈ (C.filterMap BNFClause.optIdx).toFinset := by
    rw [List.mem_toFinset, List.mem_filterMap]
    exact ⟨c, hc, hi⟩
  have hne : (C.filterMap BNFClause.optIdx).toFinset.Nonempty := ⟨i, hmem⟩
  simpa [hne] using hmem

/-- The finite active-index subtype `{ i : Idx // i ∈ activeIndices C }`. -/
abbrev ActiveIdx {PropVar : Type u} {Idx : Type v} [Nonempty Idx]
    (C : List (BNFClause PropVar Idx)) : Type v :=
  { i : Idx // i ∈ activeIndices C }

/-- `ActiveIdx C` is always nonempty. -/
noncomputable instance instNonemptyActiveIdx {PropVar : Type u} {Idx : Type v} [Nonempty Idx]
    (C : List (BNFClause PropVar Idx)) : Nonempty (ActiveIdx C) :=
  ⟨⟨(activeIndices_nonempty C).choose, (activeIndices_nonempty C).choose_spec⟩⟩

/-- Lift a clause `c ∈ C` to the finite active-index type `ActiveIdx C`. -/
noncomputable def liftClauseToActive {PropVar : Type u} {Idx : Type v} [Nonempty Idx]
    (C : List (BNFClause PropVar Idx)) (c : BNFClause PropVar Idx) :
    BNFClause PropVar (ActiveIdx C) := by
  classical
  let dflt : ActiveIdx C := Classical.arbitrary (ActiveIdx C)
  exact c.mapIdx fun i ↦ if hi : i ∈ activeIndices C then ⟨i, hi⟩ else dflt

/-- Restrict a clause list `C` to its finite active-index type `ActiveIdx C`. -/
noncomputable def restrictToActiveIdx {PropVar : Type u} {Idx : Type v} [Nonempty Idx]
    (C : List (BNFClause PropVar Idx)) : List (BNFClause PropVar (ActiveIdx C)) :=
  C.map (liftClauseToActive C)

/-- Finite active-index reduction: a finite BNF clause set `C` over an arbitrary (possibly
infinite) nonempty index type `Idx` is satisfiable if and only if its restriction
`restrictToActiveIdx C` to the finite type `ActiveIdx C` is satisfiable (`main.tex:929-930`). -/
theorem satisfiable_iff_activeIdx {PropVar : Type u} {Idx : Type v} [Nonempty Idx]
    (C : List (BNFClause PropVar Idx)) :
    Satisfiable C ↔ Satisfiable (restrictToActiveIdx C) := by
  classical
  constructor
  · rintro ⟨M, hM⟩
    let M' : IndexedModel.{u, v, v} PropVar (ActiveIdx C) := {
      State := M.State
      root := M.root
      succ := fun i s ↦ M.succ i.1 s
      val := M.val
      noPredRoot := fun i s ↦ M.noPredRoot i.1 s
    }
    have hreach : ∀ s, M'.Reachable M'.root s → M.Reachable M.root s := by
      intro s h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        rcases hstep with ⟨i, rfl⟩
        exact Relation.ReflTransGen.tail ih ⟨i.1, rfl⟩
    have hpath : ∀ s π, M'.IsPathFrom s π → M.IsPathFrom s π := by
      intro s π hπ
      refine ⟨hπ.1, fun n ↦ ?_⟩
      rcases hπ.2 n with ⟨i, hi⟩
      exact ⟨i.1, hi⟩
    rw [M.satisfiesBNF_iff_clauses] at hM
    refine ⟨M', (M'.satisfiesBNF_iff_clauses _).2 ⟨?_, ?_⟩⟩
    · intro rhs hmem
      rw [restrictToActiveIdx, List.mem_map] at hmem
      rcases hmem with ⟨c, hc, hceq⟩
      cases c with
      | init rhs' =>
        simp only [liftClauseToActive, BNFClause.mapIdx, BNFClause.init.injEq] at hceq
        subst hceq
        simpa [IndexedModel.sat_disjLiterals_iff] using hM.1 rhs' hc
      | aStep _ _ | eStep _ _ _ | aSometime _ _ | eSometime _ _ _ =>
        simp [liftClauseToActive, BNFClause.mapIdx] at hceq
    · intro t hrt c' hc' hne
      rw [restrictToActiveIdx, List.mem_map] at hc'
      rcases hc' with ⟨c, hc, rfl⟩
      have hM_c := hM.2 t (hreach t hrt) c hc
      cases c with
      | init rhs =>
        exact False.elim (hne rhs rfl)
      | aStep lhs rhs =>
        have hsat := hM_c (by intro r; simp)
        intro hlhs i
        have hsat' := hsat ((M.sat_conjLiterals_iff t lhs).2
          ((M'.sat_conjLiterals_iff t lhs).1 hlhs)) i.1
        exact (M'.sat_disjLiterals_iff _ rhs).2 ((M.sat_disjLiterals_iff _ rhs).1 hsat')
      | eStep lhs rhs i =>
        have hsat := hM_c (by intro r; simp)
        have hi : i ∈ activeIndices C := mem_activeIndices_of_optIdx hc rfl
        intro hlhs
        have hsat' := hsat ((M.sat_conjLiterals_iff t lhs).2
          ((M'.sat_conjLiterals_iff t lhs).1 hlhs))
        dsimp only [liftClauseToActive, BNFClause.mapIdx, BNFClause.toFormula, IndexedModel.Sat]
        simp only [hi, ↓reduceDIte]
        exact (M'.sat_disjLiterals_iff _ rhs).2 ((M.sat_disjLiterals_iff _ rhs).1 hsat')
      | aSometime lhs target =>
        have hsat := hM_c (by intro r; simp)
        intro hlhs π hπ
        rcases hsat ((M.sat_conjLiterals_iff t lhs).2
          ((M'.sat_conjLiterals_iff t lhs).1 hlhs)) π (hpath t π hπ) with ⟨n, hn⟩
        exact ⟨n, (M'.sat_literal _ target).2 ((M.sat_literal _ target).1 hn)⟩
      | eSometime lhs target i =>
        have hsat := hM_c (by intro r; simp)
        have hi : i ∈ activeIndices C := mem_activeIndices_of_optIdx hc rfl
        intro hlhs
        rcases hsat ((M.sat_conjLiterals_iff t lhs).2
          ((M'.sat_conjLiterals_iff t lhs).1 hlhs)) with ⟨n, hn⟩
        refine ⟨n, ?_⟩
        dsimp only [liftClauseToActive, BNFClause.mapIdx, BNFClause.toFormula, IndexedModel.Sat]
        simp only [hi, ↓reduceDIte]
        exact (M'.sat_literal _ target).2 ((M.sat_literal _ target).1 hn)
  · rintro ⟨M', hM'⟩
    let dflt : ActiveIdx C := Classical.arbitrary (ActiveIdx C)
    let proj : Idx → ActiveIdx C := fun i ↦ if hi : i ∈ activeIndices C then ⟨i, hi⟩ else dflt
    let M : IndexedModel.{u, v, v} PropVar Idx := {
      State := M'.State
      root := M'.root
      succ := fun i s ↦ M'.succ (proj i) s
      val := M'.val
      noPredRoot := fun i s ↦ M'.noPredRoot (proj i) s
    }
    have hreach : ∀ s, M.Reachable M.root s → M'.Reachable M'.root s := by
      intro s h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        rcases hstep with ⟨i, rfl⟩
        exact Relation.ReflTransGen.tail ih ⟨proj i, rfl⟩
    have hpath : ∀ s π, M.IsPathFrom s π → M'.IsPathFrom s π := by
      intro s π hπ
      refine ⟨hπ.1, fun n ↦ ?_⟩
      rcases hπ.2 n with ⟨i, hi⟩
      exact ⟨proj i, hi⟩
    rw [M'.satisfiesBNF_iff_clauses] at hM'
    refine ⟨M, (M.satisfiesBNF_iff_clauses C).2 ⟨?_, ?_⟩⟩
    · intro rhs hmem
      have hc' : BNFClause.init rhs ∈ restrictToActiveIdx C :=
        List.mem_map.2 ⟨.init rhs, hmem, rfl⟩
      simpa [IndexedModel.sat_disjLiterals_iff] using hM'.1 rhs hc'
    · intro t hrt c hc hne
      have hc' : liftClauseToActive C c ∈ restrictToActiveIdx C :=
        List.mem_map.2 ⟨c, hc, rfl⟩
      have hM'_c := hM'.2 t (hreach t hrt) (liftClauseToActive C c) hc'
      cases c with
      | init rhs => exact False.elim (hne rhs rfl)
      | aStep lhs rhs =>
        have hsat := hM'_c (by intro r; simp [liftClauseToActive, BNFClause.mapIdx])
        intro hlhs i
        have hsat' := hsat ((M'.sat_conjLiterals_iff t lhs).2
          ((M.sat_conjLiterals_iff t lhs).1 hlhs)) (proj i)
        exact (M.sat_disjLiterals_iff _ rhs).2 ((M'.sat_disjLiterals_iff _ rhs).1 hsat')
      | eStep lhs rhs i =>
        have hsat := hM'_c (by intro r; simp [liftClauseToActive, BNFClause.mapIdx])
        have hi : i ∈ activeIndices C := mem_activeIndices_of_optIdx hc rfl
        intro hlhs
        have hsat' := hsat ((M'.sat_conjLiterals_iff t lhs).2
          ((M.sat_conjLiterals_iff t lhs).1 hlhs))
        have hproj_eq : proj i = (if hi : i ∈ activeIndices C then ⟨i, hi⟩ else dflt) := rfl
        change M.Sat (M'.succ (proj i) t) _
        rw [hproj_eq]
        exact (M.sat_disjLiterals_iff _ rhs).2 ((M'.sat_disjLiterals_iff _ rhs).1 hsat')
      | aSometime lhs target =>
        have hsat := hM'_c (by intro r; simp [liftClauseToActive, BNFClause.mapIdx])
        intro hlhs π hπ
        rcases hsat ((M'.sat_conjLiterals_iff t lhs).2
          ((M.sat_conjLiterals_iff t lhs).1 hlhs)) π (hpath t π hπ) with ⟨n, hn⟩
        exact ⟨n, (M.sat_literal _ target).2 ((M'.sat_literal _ target).1 hn)⟩
      | eSometime lhs target i =>
        have hsat := hM'_c (by intro r; simp [liftClauseToActive, BNFClause.mapIdx])
        intro hlhs
        rcases hsat ((M'.sat_conjLiterals_iff t lhs).2
          ((M.sat_conjLiterals_iff t lhs).1 hlhs)) with ⟨n, hn⟩
        refine ⟨n, ?_⟩
        exact (M.sat_literal _ target).2 ((M'.sat_literal _ target).1 hn)

attribute [nolint defsWithUnderscore]
  instDecidableEqLiteral instDecidableEqLiteral.decEq Literal.negate Literal.eval Literal.map
  instDecidableEqBNFClause instDecidableEqBNFClause.decEq BNFClause.mapProps BNFClause.mapIdx
  BNFClause.optIdx instDecidableEqFormula instDecidableEqFormula.decEq Literal.toFormula
  conjLiterals disjLiterals conjFormulas BNFClause.toFormula initConj globalConj bnfFormula
  bnfInitGlobalFormula IndexedModel.State IndexedModel.root IndexedModel.succ IndexedModel.val
  IndexedModel.step IndexedModel.IsPathFrom IndexedModel.Reachable IndexedModel.indPath
  IndexedModel.Sat IndexedModel.SatisfiesBNF IndexedModel.follow IndexedModel.treeModel
  IndexedModel.unwind Satisfiable Valid activeIndices ActiveIdx liftClauseToActive
  restrictToActiveIdx

end Papers.arxiv_2204_06736

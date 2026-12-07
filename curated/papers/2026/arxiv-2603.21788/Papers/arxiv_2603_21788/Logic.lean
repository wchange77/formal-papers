module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars-Henrik Eriksson, "Why does it fail?
   Explanation of verification failures", arXiv:2603.21788, https://arxiv.org/abs/2603.21788.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-! # Many-Sorted Bounded First-Order Logic and Grounding Rewrite

Formalizes Section 2 (`Foundations`, `main.tex:99-130`) and Definition `rewrite`
(`main.tex:208-219`) of Lars-Henrik Eriksson, *"Why does it fail? Explanation of verification
failures"* (`arXiv:2603.21788`).

## Main definitions

- `Signature`: many-sorted relational signature with a finite universe and nonempty finite sort
  domains (no function symbols).
- `Term`, `PredAtom`, `GroundAtom`, `PredLit`, `GroundLit`, `Formula`, `PredicateDef`: terms,
  atoms, literals (reusing `Cslib.Logic.PL.Literal`), formulas, and predicate definitions.
- `Interpretation`, `evalB`, `Sat`, `SatSet`, `Satisfiable`, `Unsatisfiable`, `Valid`, `Entails`:
  Tarski semantics over a fixed finite universe.
- `rewriteStep`, `ground`: one-step connective/quantifier rewriting (`Definition rewrite`) and
  full grounding to propositional formulas.

## Main results

- `sat_not_iff`, `entails_iff_valid_imp`, `entails_iff_unsat_not_imp`,
  `entails_iff_unsat_and_not`, `verification_iff_unsat`: logical consequence and verification
  condition reductions (`main.tex:120-130`).
- `not_valid_and_not_does_not_imply_entails`: counterexample to reading `¬Valid (P ∧ D ∧ ¬R)`
  literally as `P, D ⊨ R` (`main.tex:130`).
- `evalB_rewriteStep`, `freeVars_rewriteStep`, `weight_rewriteStep_lt`: semantic, free-variable,
  and termination properties of `rewriteStep`.
- `evalB_ground`, `ground_isPropositional`: correctness of grounding to propositional logic.
- `predicateDef_toFormula_sat_iff`: equivalence of a predicate definition formula with ground
  unfolding.
-/

public section

namespace Papers.arxiv_2603_21788

universe u s p v

/-- A many-sorted relational signature over a finite universe with nonempty sort domains
(`main.tex:104-114`). Subsorts are naturally modeled by sort domains sharing the ambient
universe `U`. -/
structure Signature where
  /-- Ambient universe of individuals (identified with constant symbols). -/
  U : Type u
  /-- Sort identifiers. -/
  SortId : Type s
  /-- Predicate symbols (0-ary predicates are propositional symbols). -/
  Pred : Type p
  /-- Arity of each predicate symbol. -/
  arity : Pred → ℕ
  /-- Finite list of constants belonging to each sort. -/
  sortDom : SortId → List U
  /-- Every sort has at least one constant in the universe. -/
  sortDom_nonempty : ∀ σ : SortId, sortDom σ ≠ []
  /-- Computable decidable equality on universe elements. -/
  decEqU : DecidableEq U := by infer_instance
  /-- Computable decidable equality on sort identifiers. -/
  decEqSort : DecidableEq SortId := by infer_instance
  /-- Computable decidable equality on predicate symbols. -/
  decEqPred : DecidableEq Pred := by infer_instance

/-- Computable `DecidableEq` instance on a signature's universe `Sig.U`. -/
public instance instDecidableEqSignatureU {Sig : Signature.{u, s, p}} : DecidableEq Sig.U :=
  Sig.decEqU

/-- Computable `DecidableEq` instance on a signature's sort identifiers `Sig.SortId`. -/
public instance instDecidableEqSignatureSortId {Sig : Signature.{u, s, p}} :
    DecidableEq Sig.SortId := Sig.decEqSort

/-- Computable `DecidableEq` instance on a signature's predicate symbols `Sig.Pred`. -/
public instance instDecidableEqSignaturePred {Sig : Signature.{u, s, p}} : DecidableEq Sig.Pred :=
  Sig.decEqPred

/-- Terms in a function-free relational language: either a universe constant or a variable
(`main.tex:104`). -/
inductive Term (U : Type u) (Var : Type v) : Type max u v
  | const (c : U)
  | var (x : Var)
  deriving DecidableEq

/-- A ground non-equality predicate atom `p(c₁, …, cₙ)` (`main.tex:104, 114`). -/
@[ext]
structure PredAtom (Sig : Signature.{u, s, p}) : Type max u p where
  /-- Predicate symbol. -/
  pred : Sig.Pred
  /-- Ground constant arguments. -/
  args : Fin (Sig.arity pred) → Sig.U

/-- Computable decidable equality for ground predicate atoms. -/
public instance instDecidableEqPredAtom {Sig : Signature.{u, s, p}}
    : DecidableEq (PredAtom Sig) := fun a b ↦
  if hp : a.pred = b.pred then
    match a, b, hp with
    | ⟨p, args₁⟩, ⟨_, args₂⟩, rfl =>
      if ha : ∀ i : Fin (Sig.arity p), args₁ i = args₂ i then
        isTrue (by congr; funext i; exact ha i)
      else
        isFalse (fun h ↦ ha (fun i ↦ by cases h; rfl))
  else
    isFalse (fun h ↦ hp (by cases h; rfl))

/-- A ground atom: either a predicate atom or an equality between two universe constants
(`main.tex:104`). -/
inductive GroundAtom (Sig : Signature.{u, s, p}) : Type max u p
  | pred (a : PredAtom Sig)
  | eq (c₁ c₂ : Sig.U)

/-- Computable decidable equality for ground atoms. -/
public instance instDecidableEqGroundAtom {Sig : Signature.{u, s, p}}
    : DecidableEq (GroundAtom Sig) := fun a b ↦
  match a, b with
  | .pred a₁, .pred a₂ =>
    if h : a₁ = a₂ then isTrue (h ▸ rfl) else isFalse (fun heq ↦ h (by cases heq; rfl))
  | .eq c₁ c₂, .eq d₁ d₂ =>
    if h₁ : c₁ = d₁ then
      if h₂ : c₂ = d₂ then isTrue (h₁ ▸ h₂ ▸ rfl)
      else isFalse (fun heq ↦ h₂ (by cases heq; rfl))
    else isFalse (fun heq ↦ h₁ (by cases heq; rfl))
  | .pred _, .eq _ _ => isFalse (fun h ↦ by cases h)
  | .eq _ _, .pred _ => isFalse (fun h ↦ by cases h)

/-- A ground literal over predicate atoms, reusing `Cslib.Logic.PL.Literal` (`Std.Sat.Literal`). -/
abbrev PredLit (Sig : Signature.{u, s, p}) : Type max u p :=
  Cslib.Logic.PL.Literal (PredAtom Sig)

/-- A ground literal over all ground atoms (including equality), reusing `Cslib.Logic.PL.Literal`.
-/
abbrev GroundLit (Sig : Signature.{u, s, p}) : Type max u p :=
  Cslib.Logic.PL.Literal (GroundAtom Sig)

/-- Positive ground literal `A`. -/
@[expose]
public def GroundLit.pos {Sig : Signature.{u, s, p}} (a : GroundAtom Sig) : GroundLit Sig :=
  (a, true)

/-- Negative ground literal `¬A`. -/
@[expose]
public def GroundLit.neg {Sig : Signature.{u, s, p}} (a : GroundAtom Sig) : GroundLit Sig :=
  (a, false)

/-- Positive predicate literal `p(c₁, …, cₙ)`. -/
@[expose]
public def PredLit.pos {Sig : Signature.{u, s, p}} (a : PredAtom Sig) : PredLit Sig :=
  (a, true)

/-- Negative predicate literal `¬p(c₁, …, cₙ)`. -/
@[expose]
public def PredLit.neg {Sig : Signature.{u, s, p}} (a : PredAtom Sig) : PredLit Sig :=
  (a, false)

@[simp] public theorem GroundLit.pos_fst {Sig : Signature.{u, s, p}} (a : GroundAtom Sig) :
    (GroundLit.pos a).1 = a := rfl
@[simp] public theorem GroundLit.pos_snd {Sig : Signature.{u, s, p}} (a : GroundAtom Sig) :
    (GroundLit.pos a).2 = true := rfl
@[simp] public theorem GroundLit.neg_fst {Sig : Signature.{u, s, p}} (a : GroundAtom Sig) :
    (GroundLit.neg a).1 = a := rfl
@[simp] public theorem GroundLit.neg_snd {Sig : Signature.{u, s, p}} (a : GroundAtom Sig) :
    (GroundLit.neg a).2 = false := rfl
@[simp] public theorem PredLit.pos_fst {Sig : Signature.{u, s, p}} (a : PredAtom Sig) :
    (PredLit.pos a).1 = a := rfl
@[simp] public theorem PredLit.pos_snd {Sig : Signature.{u, s, p}} (a : PredAtom Sig) :
    (PredLit.pos a).2 = true := rfl
@[simp] public theorem PredLit.neg_fst {Sig : Signature.{u, s, p}} (a : PredAtom Sig) :
    (PredLit.neg a).1 = a := rfl
@[simp] public theorem PredLit.neg_snd {Sig : Signature.{u, s, p}} (a : PredAtom Sig) :
    (PredLit.neg a).2 = false := rfl

/-- Formulas of many-sorted first-order predicate logic (`main.tex:104`). -/
inductive Formula (Sig : Signature.{u, s, p}) (Var : Type v) : Type max u s p v
  | pred (p : Sig.Pred) (args : Fin (Sig.arity p) → Term Sig.U Var)
  | eq (t₁ t₂ : Term Sig.U Var)
  | not (φ : Formula Sig Var)
  | and (φ ψ : Formula Sig Var)
  | or (φ ψ : Formula Sig Var)
  | imp (φ ψ : Formula Sig Var)
  | iff (φ ψ : Formula Sig Var)
  | all (x : Var) (σ : Sig.SortId) (φ : Formula Sig Var)
  | ex (x : Var) (σ : Sig.SortId) (φ : Formula Sig Var)

private def decEqBin {α β : Type*} (f : α → α → β)
    (hinj : ∀ {a₁ a₂ b₁ b₂}, f a₁ a₂ = f b₁ b₂ → a₁ = b₁ ∧ a₂ = b₂)
    {a₁ a₂ b₁ b₂ : α} (d₁ : Decidable (a₁ = b₁)) (d₂ : Decidable (a₂ = b₂)) :
    Decidable (f a₁ a₂ = f b₁ b₂) :=
  match d₁, d₂ with
  | isTrue h₁, isTrue h₂ => isTrue (h₁ ▸ h₂ ▸ rfl)
  | isFalse h₁, _ => isFalse (fun h ↦ h₁ (hinj h).1)
  | _, isFalse h₂ => isFalse (fun h ↦ h₂ (hinj h).2)

private def decEqQuant {α β γ δ : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β → γ → δ)
    (hinj : ∀ {a₁ b₁ c₁ a₂ b₂ c₂}, f a₁ b₁ c₁ = f a₂ b₂ c₂ → a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂)
    {a₁ a₂ : α} {b₁ b₂ : β} {c₁ c₂ : γ} (dc : Decidable (c₁ = c₂)) :
    Decidable (f a₁ b₁ c₁ = f a₂ b₂ c₂) :=
  if ha : a₁ = a₂ then
    if hb : b₁ = b₂ then
      match dc with
      | isTrue hc => isTrue (ha ▸ hb ▸ hc ▸ rfl)
      | isFalse hc => isFalse (fun h ↦ hc (hinj h).2.2)
    else isFalse (fun h ↦ hb (hinj h).2.1)
  else isFalse (fun h ↦ ha (hinj h).1)

/-- Computable decidable equality for formulas. -/
public def Formula.decEq {Sig : Signature.{u, s, p}} {Var : Type v} [DecidableEq Var] :
    (φ ψ : Formula Sig Var) → Decidable (φ = ψ)
  | .pred p₁ a₁, .pred p₂ a₂ =>
    if hp : p₁ = p₂ then
      match p₁, p₂, a₁, a₂, hp with
      | p, _, a₁, a₂, rfl =>
        if ha : ∀ i : Fin (Sig.arity p), a₁ i = a₂ i then
          isTrue (by congr; funext i; exact ha i)
        else isFalse (fun h ↦ ha (fun i ↦ by cases h; rfl))
    else isFalse (fun h ↦ hp (by cases h; rfl))
  | .eq t₁ t₂, .eq s₁ s₂ =>
    decEqBin Formula.eq (fun h ↦ by cases h; exact ⟨rfl, rfl⟩) (inferInstance) (inferInstance)
  | .not φ, .not ψ =>
    match Formula.decEq φ ψ with
    | isTrue h => isTrue (h ▸ rfl)
    | isFalse h => isFalse (fun heq ↦ h (by cases heq; rfl))
  | .and φ₁ φ₂, .and ψ₁ ψ₂ =>
    decEqBin Formula.and (fun h ↦ by cases h; exact ⟨rfl, rfl⟩)
      (Formula.decEq φ₁ ψ₁) (Formula.decEq φ₂ ψ₂)
  | .or φ₁ φ₂, .or ψ₁ ψ₂ =>
    decEqBin Formula.or (fun h ↦ by cases h; exact ⟨rfl, rfl⟩)
      (Formula.decEq φ₁ ψ₁) (Formula.decEq φ₂ ψ₂)
  | .imp φ₁ φ₂, .imp ψ₁ ψ₂ =>
    decEqBin Formula.imp (fun h ↦ by cases h; exact ⟨rfl, rfl⟩)
      (Formula.decEq φ₁ ψ₁) (Formula.decEq φ₂ ψ₂)
  | .iff φ₁ φ₂, .iff ψ₁ ψ₂ =>
    decEqBin Formula.iff (fun h ↦ by cases h; exact ⟨rfl, rfl⟩)
      (Formula.decEq φ₁ ψ₁) (Formula.decEq φ₂ ψ₂)
  | .all x₁ σ₁ φ₁, .all x₂ σ₂ φ₂ =>
    decEqQuant Formula.all (fun h ↦ by cases h; exact ⟨rfl, rfl, rfl⟩) (Formula.decEq φ₁ φ₂)
  | .ex x₁ σ₁ φ₁, .ex x₂ σ₂ φ₂ =>
    decEqQuant Formula.ex (fun h ↦ by cases h; exact ⟨rfl, rfl, rfl⟩) (Formula.decEq φ₁ φ₂)
  | .pred _ _, .eq _ _ | .pred _ _, .not _ | .pred _ _, .and _ _ | .pred _ _, .or _ _
  | .pred _ _, .imp _ _ | .pred _ _, .iff _ _ | .pred _ _, .all _ _ _ | .pred _ _, .ex _ _ _
  | .eq _ _, .pred _ _ | .eq _ _, .not _ | .eq _ _, .and _ _ | .eq _ _, .or _ _
  | .eq _ _, .imp _ _ | .eq _ _, .iff _ _ | .eq _ _, .all _ _ _ | .eq _ _, .ex _ _ _
  | .not _, .pred _ _ | .not _, .eq _ _ | .not _, .and _ _ | .not _, .or _ _
  | .not _, .imp _ _ | .not _, .iff _ _ | .not _, .all _ _ _ | .not _, .ex _ _ _
  | .and _ _, .pred _ _ | .and _ _, .eq _ _ | .and _ _, .not _ | .and _ _, .or _ _
  | .and _ _, .imp _ _ | .and _ _, .iff _ _ | .and _ _, .all _ _ _ | .and _ _, .ex _ _ _
  | .or _ _, .pred _ _ | .or _ _, .eq _ _ | .or _ _, .not _ | .or _ _, .and _ _
  | .or _ _, .imp _ _ | .or _ _, .iff _ _ | .or _ _, .all _ _ _ | .or _ _, .ex _ _ _
  | .imp _ _, .pred _ _ | .imp _ _, .eq _ _ | .imp _ _, .not _ | .imp _ _, .and _ _
  | .imp _ _, .or _ _ | .imp _ _, .iff _ _ | .imp _ _, .all _ _ _ | .imp _ _, .ex _ _ _
  | .iff _ _, .pred _ _ | .iff _ _, .eq _ _ | .iff _ _, .not _ | .iff _ _, .and _ _
  | .iff _ _, .or _ _ | .iff _ _, .imp _ _ | .iff _ _, .all _ _ _ | .iff _ _, .ex _ _ _
  | .all _ _ _, .pred _ _ | .all _ _ _, .eq _ _ | .all _ _ _, .not _ | .all _ _ _, .and _ _
  | .all _ _ _, .or _ _ | .all _ _ _, .imp _ _ | .all _ _ _, .iff _ _ | .all _ _ _, .ex _ _ _
  | .ex _ _ _, .pred _ _ | .ex _ _ _, .eq _ _ | .ex _ _ _, .not _ | .ex _ _ _, .and _ _
  | .ex _ _ _, .or _ _ | .ex _ _ _, .imp _ _ | .ex _ _ _, .iff _ _ | .ex _ _ _, .all _ _ _ =>
    isFalse (fun h ↦ by cases h)

/-- Computable `DecidableEq` instance for formulas. -/
public instance instDecidableEqFormula {Sig : Signature.{u, s, p}} {Var : Type v}
    [DecidableEq Var] :
    DecidableEq (Formula Sig Var) :=
  Formula.decEq

section SyntaxOps

variable {Sig : Signature.{u, s, p}} {Var : Type v}

/-- Embed a ground atom as a formula. -/
@[expose]
public def GroundAtom.toFormula : GroundAtom Sig → Formula Sig Var
  | .pred a => .pred a.pred (fun i ↦ .const (a.args i))
  | .eq c₁ c₂ => .eq (.const c₁) (.const c₂)

/-- Embed a ground literal as a formula. -/
@[expose]
public def GroundLit.toFormula (l : GroundLit Sig) : Formula Sig Var :=
  if l.2 then l.1.toFormula else .not l.1.toFormula

/-- Embed a predicate literal as a formula. -/
@[expose]
public def PredLit.toFormula (l : PredLit Sig) : Formula Sig Var :=
  if l.2 then .pred l.1.pred (fun i ↦ .const (l.1.args i))
  else .not (.pred l.1.pred (fun i ↦ .const (l.1.args i)))

/-- Embedding a positive predicate literal as a formula yields the atomic formula. -/
@[simp] public theorem PredLit.toFormula_pos (a : PredAtom Sig) :
    (PredLit.pos a).toFormula (Var := Var) = .pred a.pred (fun i ↦ .const (a.args i)) := rfl

/-- Embedding a negative predicate literal as a formula yields the negated atomic formula. -/
@[simp] public theorem PredLit.toFormula_neg (a : PredAtom Sig) :
    (PredLit.neg a).toFormula (Var := Var) = .not (.pred a.pred (fun i ↦ .const (a.args i))) := rfl

/-- Formula representation of a predicate literal by polarity. -/
public theorem PredLit.toFormula_eq_ite (l : PredLit Sig) :
    l.toFormula (Var := Var) = if l.2 then .pred l.1.pred (fun i ↦ .const (l.1.args i))
      else .not (.pred l.1.pred (fun i ↦ .const (l.1.args i))) := rfl

/-- Build a right-associated conjunction of a nonempty list of formulas. -/
@[expose]
public def conjListNe : (l : List (Formula Sig Var)) → l ≠ [] → Formula Sig Var
  | [φ], _ => φ
  | φ :: ψ :: rest, _ => .and φ (conjListNe (ψ :: rest) (List.cons_ne_nil _ _))

@[simp] public theorem conjListNe_singleton (φ : Formula Sig Var) (h : [φ] ≠ []) :
    conjListNe [φ] h = φ := rfl
@[simp] public theorem conjListNe_cons_cons (φ ψ : Formula Sig Var) (rest : List (Formula Sig Var))
    (h : φ :: ψ :: rest ≠ []) :
    conjListNe (φ :: ψ :: rest) h = .and φ (conjListNe (ψ :: rest) (List.cons_ne_nil _ _)) := rfl

/-- Build a right-associated disjunction of a nonempty list of formulas. -/
@[expose]
public def disjListNe : (l : List (Formula Sig Var)) → l ≠ [] → Formula Sig Var
  | [φ], _ => φ
  | φ :: ψ :: rest, _ => .or φ (disjListNe (ψ :: rest) (List.cons_ne_nil _ _))

/-- Flatten top-level binary conjunctions into a nonempty list of conjuncts. -/
@[expose]
public def flattenAnd : Formula Sig Var → List (Formula Sig Var)
  | .and φ ψ => flattenAnd φ ++ flattenAnd ψ
  | φ => [φ]

@[simp] public theorem flattenAnd_pred (p : Sig.Pred)
    (args : Fin (Sig.arity p) → Term Sig.U Var) : flattenAnd (.pred p args) = [.pred p args] := rfl
@[simp] public theorem flattenAnd_eq (t₁ t₂ : Term Sig.U Var) :
    flattenAnd (.eq t₁ t₂) = [.eq t₁ t₂] := rfl
@[simp] public theorem flattenAnd_not (φ : Formula Sig Var) : flattenAnd (.not φ) = [.not φ] := rfl
@[simp] public theorem flattenAnd_and (φ ψ : Formula Sig Var) :
    flattenAnd (.and φ ψ) = flattenAnd φ ++ flattenAnd ψ := rfl
@[simp] public theorem flattenAnd_or (φ ψ : Formula Sig Var) :
    flattenAnd (.or φ ψ) = [.or φ ψ] := rfl
@[simp] public theorem flattenAnd_imp (φ ψ : Formula Sig Var) :
    flattenAnd (.imp φ ψ) = [.imp φ ψ] := rfl
@[simp] public theorem flattenAnd_iff (φ ψ : Formula Sig Var) :
    flattenAnd (.iff φ ψ) = [.iff φ ψ] := rfl
@[simp] public theorem flattenAnd_all (x : Var) (σ : Sig.SortId) (φ : Formula Sig Var) :
    flattenAnd (.all x σ φ) = [.all x σ φ] := rfl
@[simp] public theorem flattenAnd_ex (x : Var) (σ : Sig.SortId) (φ : Formula Sig Var) :
    flattenAnd (.ex x σ φ) = [.ex x σ φ] := rfl

/-- `flattenAnd` always returns a nonempty list. -/
public theorem flattenAnd_ne_nil (φ : Formula Sig Var) : flattenAnd φ ≠ [] := by
  induction φ with
  | and φ ψ ih₁ _ =>
    simp only [flattenAnd, ne_eq, List.append_eq_nil_iff, not_and]; exact fun h ↦ absurd h ih₁
  | _ => simp [flattenAnd]

/-- Flatten top-level binary disjunctions into a nonempty list of disjuncts. -/
@[expose]
public def flattenOr : Formula Sig Var → List (Formula Sig Var)
  | .or φ ψ => flattenOr φ ++ flattenOr ψ
  | φ => [φ]

@[simp] public theorem flattenOr_pred (p : Sig.Pred)
    (args : Fin (Sig.arity p) → Term Sig.U Var) : flattenOr (.pred p args) = [.pred p args] := rfl
@[simp] public theorem flattenOr_eq (t₁ t₂ : Term Sig.U Var) :
    flattenOr (.eq t₁ t₂) = [.eq t₁ t₂] := rfl
@[simp] public theorem flattenOr_not (φ : Formula Sig Var) : flattenOr (.not φ) = [.not φ] := rfl
@[simp] public theorem flattenOr_and (φ ψ : Formula Sig Var) :
    flattenOr (.and φ ψ) = [.and φ ψ] := rfl
@[simp] public theorem flattenOr_or (φ ψ : Formula Sig Var) :
    flattenOr (.or φ ψ) = flattenOr φ ++ flattenOr ψ := rfl
@[simp] public theorem flattenOr_imp (φ ψ : Formula Sig Var) :
    flattenOr (.imp φ ψ) = [.imp φ ψ] := rfl
@[simp] public theorem flattenOr_iff (φ ψ : Formula Sig Var) :
    flattenOr (.iff φ ψ) = [.iff φ ψ] := rfl
@[simp] public theorem flattenOr_all (x : Var) (σ : Sig.SortId) (φ : Formula Sig Var) :
    flattenOr (.all x σ φ) = [.all x σ φ] := rfl
@[simp] public theorem flattenOr_ex (x : Var) (σ : Sig.SortId) (φ : Formula Sig Var) :
    flattenOr (.ex x σ φ) = [.ex x σ φ] := rfl

/-- `flattenOr` always returns a nonempty list. -/
public theorem flattenOr_ne_nil (φ : Formula Sig Var) : flattenOr φ ≠ [] := by
  induction φ with
  | or φ ψ ih₁ _ =>
    simp only [flattenOr, ne_eq, List.append_eq_nil_iff, not_and]; exact fun h ↦ absurd h ih₁
  | _ => simp [flattenOr]

/-- Free variables occurring in a term. -/
@[expose]
public def Term.freeVars {U : Type u} : Term U Var → Finset Var
  | .const _ => ∅
  | .var x => {x}

@[simp] public theorem Term.freeVars_const {U : Type u} (c : U) :
    (Term.const c : Term U Var).freeVars = ∅ := rfl
@[simp] public theorem Term.freeVars_var {U : Type u} (x : Var) :
    (Term.var x : Term U Var).freeVars = {x} := rfl

/-- Free variables occurring in a formula (`main.tex:108`). -/
@[expose]
public def Formula.freeVars [DecidableEq Var] : Formula Sig Var → Finset Var
  | .pred _ args => Finset.univ.biUnion (fun i ↦ (args i).freeVars)
  | .eq t₁ t₂ => t₁.freeVars ∪ t₂.freeVars
  | .not φ => φ.freeVars
  | .and φ ψ => φ.freeVars ∪ ψ.freeVars
  | .or φ ψ => φ.freeVars ∪ ψ.freeVars
  | .imp φ ψ => φ.freeVars ∪ ψ.freeVars
  | .iff φ ψ => φ.freeVars ∪ ψ.freeVars
  | .all x _ φ => φ.freeVars.erase x
  | .ex x _ φ => φ.freeVars.erase x

@[simp] public theorem Formula.freeVars_pred [DecidableEq Var] (p : Sig.Pred)
    (args : Fin (Sig.arity p) → Term Sig.U Var) :
    (Formula.pred p args).freeVars = Finset.univ.biUnion (fun i ↦ (args i).freeVars) := rfl
@[simp] public theorem Formula.freeVars_eq [DecidableEq Var] (t₁ t₂ : Term Sig.U Var) :
    (Formula.eq t₁ t₂ : Formula Sig Var).freeVars = t₁.freeVars ∪ t₂.freeVars := rfl
@[simp] public theorem Formula.freeVars_not [DecidableEq Var] (φ : Formula Sig Var) :
    (Formula.not φ).freeVars = φ.freeVars := rfl
@[simp] public theorem Formula.freeVars_and [DecidableEq Var] (φ ψ : Formula Sig Var) :
    (Formula.and φ ψ).freeVars = φ.freeVars ∪ ψ.freeVars := rfl
@[simp] public theorem Formula.freeVars_or [DecidableEq Var] (φ ψ : Formula Sig Var) :
    (Formula.or φ ψ).freeVars = φ.freeVars ∪ ψ.freeVars := rfl
@[simp] public theorem Formula.freeVars_imp [DecidableEq Var] (φ ψ : Formula Sig Var) :
    (Formula.imp φ ψ).freeVars = φ.freeVars ∪ ψ.freeVars := rfl
@[simp] public theorem Formula.freeVars_iff [DecidableEq Var] (φ ψ : Formula Sig Var) :
    (Formula.iff φ ψ).freeVars = φ.freeVars ∪ ψ.freeVars := rfl
@[simp] public theorem Formula.freeVars_all [DecidableEq Var] (x : Var) (σ : Sig.SortId)
    (φ : Formula Sig Var) : (Formula.all x σ φ).freeVars = φ.freeVars.erase x := rfl
@[simp] public theorem Formula.freeVars_ex [DecidableEq Var] (x : Var) (σ : Sig.SortId)
    (φ : Formula Sig Var) : (Formula.ex x σ φ).freeVars = φ.freeVars.erase x := rfl

/-- A formula is closed if it has no free variables (`main.tex:108`). -/
@[expose]
public def Formula.IsClosed [DecidableEq Var] (φ : Formula Sig Var) : Prop :=
  φ.freeVars = ∅

/-- Characterization of closedness by empty free-variable set. -/
public theorem Formula.isClosed_iff [DecidableEq Var] (φ : Formula Sig Var) :
    φ.IsClosed ↔ φ.freeVars = ∅ := Iff.rfl

/-- Substitute a constant `c` for a free variable `x` in a term. -/
@[expose]
public def Term.substConst {U : Type u} [DecidableEq Var] (x : Var) (c : U) :
    Term U Var → Term U Var
  | .const d => .const d
  | .var y => if y = x then .const c else .var y

@[simp] public theorem Term.substConst_const {U : Type u} [DecidableEq Var] (x : Var) (c d : U) :
    (Term.const d : Term U Var).substConst x c = .const d := rfl
@[simp] public theorem Term.substConst_var {U : Type u} [DecidableEq Var] (x y : Var) (c : U) :
    (Term.var y : Term U Var).substConst x c = if y = x then .const c else .var y := rfl

/-- Substitute a constant `c` for free occurrences of variable `x` in a formula. Since `c` is a
constant, variable capture cannot occur. -/
@[expose]
public def Formula.substConst [DecidableEq Var] (x : Var) (c : Sig.U) :
    Formula Sig Var → Formula Sig Var
  | .pred p args => .pred p (fun i ↦ (args i).substConst x c)
  | .eq t₁ t₂ => .eq (t₁.substConst x c) (t₂.substConst x c)
  | .not φ => .not (φ.substConst x c)
  | .and φ ψ => .and (φ.substConst x c) (ψ.substConst x c)
  | .or φ ψ => .or (φ.substConst x c) (ψ.substConst x c)
  | .imp φ ψ => .imp (φ.substConst x c) (ψ.substConst x c)
  | .iff φ ψ => .iff (φ.substConst x c) (ψ.substConst x c)
  | .all y σ φ => if y = x then .all y σ φ else .all y σ (φ.substConst x c)
  | .ex y σ φ => if y = x then .ex y σ φ else .ex y σ (φ.substConst x c)

@[simp] public theorem Formula.substConst_pred [DecidableEq Var] (x : Var) (c : Sig.U)
    (p : Sig.Pred) (args : Fin (Sig.arity p) → Term Sig.U Var) :
    (Formula.pred p args).substConst x c = .pred p (fun i ↦ (args i).substConst x c) := rfl
@[simp] public theorem Formula.substConst_eq [DecidableEq Var] (x : Var) (c : Sig.U)
    (t₁ t₂ : Term Sig.U Var) :
    (Formula.eq t₁ t₂ : Formula Sig Var).substConst x c =
      .eq (t₁.substConst x c) (t₂.substConst x c) := rfl
@[simp] public theorem Formula.substConst_not [DecidableEq Var] (x : Var) (c : Sig.U)
    (φ : Formula Sig Var) : (Formula.not φ).substConst x c = .not (φ.substConst x c) := rfl
@[simp] public theorem Formula.substConst_and [DecidableEq Var] (x : Var) (c : Sig.U)
    (φ ψ : Formula Sig Var) :
    (Formula.and φ ψ).substConst x c = .and (φ.substConst x c) (ψ.substConst x c) := rfl
@[simp] public theorem Formula.substConst_or [DecidableEq Var] (x : Var) (c : Sig.U)
    (φ ψ : Formula Sig Var) :
    (Formula.or φ ψ).substConst x c = .or (φ.substConst x c) (ψ.substConst x c) := rfl
@[simp] public theorem Formula.substConst_imp [DecidableEq Var] (x : Var) (c : Sig.U)
    (φ ψ : Formula Sig Var) :
    (Formula.imp φ ψ).substConst x c = .imp (φ.substConst x c) (ψ.substConst x c) := rfl
@[simp] public theorem Formula.substConst_iff [DecidableEq Var] (x : Var) (c : Sig.U)
    (φ ψ : Formula Sig Var) :
    (Formula.iff φ ψ).substConst x c = .iff (φ.substConst x c) (ψ.substConst x c) := rfl
@[simp] public theorem Formula.substConst_all [DecidableEq Var] (x y : Var) (σ : Sig.SortId)
    (c : Sig.U) (φ : Formula Sig Var) :
    (Formula.all y σ φ).substConst x c =
      if y = x then .all y σ φ else .all y σ (φ.substConst x c) := rfl
@[simp] public theorem Formula.substConst_ex [DecidableEq Var] (x y : Var) (σ : Sig.SortId)
    (c : Sig.U) (φ : Formula Sig Var) :
    (Formula.ex y σ φ).substConst x c =
      if y = x then .ex y σ φ else .ex y σ (φ.substConst x c) := rfl

/-- Simultaneously substitute constants for a list of variable-constant pairs. -/
@[expose]
public def Formula.substList [DecidableEq Var] :
    List (Var × Sig.U) → Formula Sig Var → Formula Sig Var
  | [], φ => φ
  | (x, c) :: rest, φ => (Formula.substList rest φ).substConst x c

@[simp] public theorem Formula.substList_nil [DecidableEq Var] (φ : Formula Sig Var) :
    Formula.substList [] φ = φ := rfl
@[simp] public theorem Formula.substList_cons [DecidableEq Var] (x : Var) (c : Sig.U)
    (rest : List (Var × Sig.U)) (φ : Formula Sig Var) :
    Formula.substList ((x, c) :: rest) φ = (Formula.substList rest φ).substConst x c := rfl

/-- Complexity measure on formulas that strictly decreases under `rewriteStep` and subformula
extraction, ensuring well-founded termination of `expl`, `intr`, `provenancePos`, and
`provenanceNeg`. -/
@[expose]
public def Formula.weight : Formula Sig Var → ℕ
  | .pred _ _ => 1
  | .eq _ _ => 1
  | .not φ => φ.weight + 1
  | .and φ ψ => φ.weight + ψ.weight + 1
  | .or φ ψ => φ.weight + ψ.weight + 5
  | .imp φ ψ => φ.weight + ψ.weight + 4
  | .iff φ ψ => 2 * φ.weight + 2 * ψ.weight + 10
  | .all _ σ φ => (Sig.sortDom σ).length * (φ.weight + 1) + 1
  | .ex _ σ φ => (Sig.sortDom σ).length * (φ.weight + 2) + 3

@[simp] public theorem Formula.weight_pred (p : Sig.Pred)
    (args : Fin (Sig.arity p) → Term Sig.U Var) : (Formula.pred p args).weight = 1 := rfl
@[simp] public theorem Formula.weight_eq (t₁ t₂ : Term Sig.U Var) :
    (Formula.eq t₁ t₂ : Formula Sig Var).weight = 1 := rfl
@[simp] public theorem Formula.weight_not (φ : Formula Sig Var) :
    (Formula.not φ).weight = φ.weight + 1 := rfl
@[simp] public theorem Formula.weight_and (φ ψ : Formula Sig Var) :
    (Formula.and φ ψ).weight = φ.weight + ψ.weight + 1 := rfl
@[simp] public theorem Formula.weight_or (φ ψ : Formula Sig Var) :
    (Formula.or φ ψ).weight = φ.weight + ψ.weight + 5 := rfl
@[simp] public theorem Formula.weight_imp (φ ψ : Formula Sig Var) :
    (Formula.imp φ ψ).weight = φ.weight + ψ.weight + 4 := rfl
@[simp] public theorem Formula.weight_iff (φ ψ : Formula Sig Var) :
    (Formula.iff φ ψ).weight = 2 * φ.weight + 2 * ψ.weight + 10 := rfl
@[simp] public theorem Formula.weight_all (x : Var) (σ : Sig.SortId) (φ : Formula Sig Var) :
    (Formula.all x σ φ).weight = (Sig.sortDom σ).length * (φ.weight + 1) + 1 := rfl
@[simp] public theorem Formula.weight_ex (x : Var) (σ : Sig.SortId) (φ : Formula Sig Var) :
    (Formula.ex x σ φ).weight = (Sig.sortDom σ).length * (φ.weight + 2) + 3 := rfl

/-- Substituting a constant does not change formula weight. -/
@[simp]
public theorem Formula.weight_substConst [DecidableEq Var] (x : Var) (c : Sig.U)
    (φ : Formula Sig Var) : (φ.substConst x c).weight = φ.weight := by
  induction φ with
  | pred _ _ | eq _ _ => rfl
  | not _ ih => simp [Formula.substConst, Formula.weight, ih]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ | iff _ _ ih₁ ih₂ =>
    simp [Formula.substConst, Formula.weight, ih₁, ih₂]
  | all y σ φ ih =>
    by_cases h : y = x <;> simp [Formula.substConst, Formula.weight, h, ih]
  | ex y σ φ ih =>
    by_cases h : y = x <;> simp [Formula.substConst, Formula.weight, h, ih]

/-- Weight bound for a nonempty conjunction list. -/
public theorem weight_conjListNe_le (l : List (Formula Sig Var)) (hl : l ≠ []) (w : ℕ)
    (hw : ∀ ψ ∈ l, ψ.weight ≤ w) : (conjListNe l hl).weight ≤ l.length * (w + 1) := by
  induction l with
  | nil => exact absurd rfl hl
  | cons φ tl ih =>
    cases tl with
    | nil =>
      simp only [conjListNe, List.length_singleton, one_mul]
      have hφ := hw φ (by simp)
      omega
    | cons ψ rest =>
      have htl : (ψ :: rest) ≠ [] := List.cons_ne_nil _ _
      have hφ : φ.weight ≤ w := hw φ (by simp)
      have hrec := ih htl (fun χ hχ ↦ hw χ (List.mem_cons_of_mem _ hχ))
      simp only [conjListNe, Formula.weight, List.length_cons] at hrec ⊢
      linarith

/-- Every flattened conjunct has weight at most the weight of the formula. -/
public theorem weight_le_of_mem_flattenAnd {φ ψ : Formula Sig Var} (h : ψ ∈ flattenAnd φ) :
    ψ.weight ≤ φ.weight := by
  induction φ with
  | and φ₁ φ₂ ih₁ ih₂ =>
    simp only [flattenAnd, List.mem_append] at h
    rcases h with h₁ | h₂
    · have := ih₁ h₁; simp only [Formula.weight]; omega
    · have := ih₂ h₂; simp only [Formula.weight]; omega
  | _ =>
    simp only [flattenAnd, List.mem_singleton] at h
    subst h; exact le_rfl

/-- Every flattened conjunct of a conjunction has strictly smaller weight. -/
public theorem weight_lt_of_mem_flattenAnd_and {φ₁ φ₂ ψ : Formula Sig Var}
    (h : ψ ∈ flattenAnd (.and φ₁ φ₂)) : ψ.weight < (Formula.and φ₁ φ₂).weight := by
  simp only [flattenAnd, List.mem_append] at h
  simp only [Formula.weight]
  rcases h with h₁ | h₂
  · have := weight_le_of_mem_flattenAnd h₁; omega
  · have := weight_le_of_mem_flattenAnd h₂; omega

/-- Every formula in `flattenAnd φ` has free variables contained in `φ.freeVars`. -/
public theorem freeVars_subset_of_mem_flattenAnd [DecidableEq Var] {φ ψ : Formula Sig Var}
    (h : ψ ∈ flattenAnd φ) : ψ.freeVars ⊆ φ.freeVars := by
  induction φ with
  | and φ₁ φ₂ ih₁ ih₂ =>
    simp only [flattenAnd, List.mem_append] at h
    simp only [Formula.freeVars]
    rcases h with h₁ | h₂
    · exact (ih₁ h₁).trans Finset.subset_union_left
    · exact (ih₂ h₂).trans Finset.subset_union_right
  | _ =>
    simp only [flattenAnd, List.mem_singleton] at h
    subst h; exact Finset.Subset.rfl

/-- Free variables after substituting a constant for `x` equal `freeVars.erase x`. -/
@[simp]
public theorem Term.freeVars_substConst {U : Type u} [DecidableEq Var] (x : Var) (c : U)
    (t : Term U Var) : (t.substConst x c).freeVars = t.freeVars.erase x := by
  cases t with
  | const d => simp [Term.substConst, Term.freeVars]
  | var y =>
    by_cases h : y = x
    · subst h; simp [Term.substConst, Term.freeVars]
    · simp only [Term.substConst, h, ↓reduceIte, Term.freeVars]
      exact (Finset.erase_eq_of_notMem (by simp [Ne.symm h])).symm

/-- Free variables of a formula after substituting a constant for `x`. -/
@[simp]
public theorem Formula.freeVars_substConst [DecidableEq Var] (x : Var) (c : Sig.U)
    (φ : Formula Sig Var) : (φ.substConst x c).freeVars = φ.freeVars.erase x := by
  induction φ with
  | pred p args =>
    ext y
    simp only [Formula.substConst, Formula.freeVars, Finset.mem_biUnion, Finset.mem_univ,
      true_and, Term.freeVars_substConst, Finset.mem_erase]
    constructor
    · rintro ⟨i, hne, hi⟩; exact ⟨hne, i, hi⟩
    · rintro ⟨hne, i, hi⟩; exact ⟨i, hne, hi⟩
  | eq t₁ t₂ =>
    simp [Formula.substConst, Formula.freeVars, Finset.erase_union_distrib]
  | not φ ih => simp [Formula.substConst, Formula.freeVars, ih]
  | and φ ψ ih₁ ih₂ | or φ ψ ih₁ ih₂ | imp φ ψ ih₁ ih₂ | iff φ ψ ih₁ ih₂ =>
    simp [Formula.substConst, Formula.freeVars, ih₁, ih₂, Finset.erase_union_distrib]
  | all y σ φ ih =>
    by_cases h : y = x
    · subst h; simp [Formula.substConst, Formula.freeVars]
    · simp [Formula.substConst, Formula.freeVars, h, ih, Finset.erase_right_comm]
  | ex y σ φ ih =>
    by_cases h : y = x
    · subst h; simp [Formula.substConst, Formula.freeVars]
    · simp [Formula.substConst, Formula.freeVars, h, ih, Finset.erase_right_comm]

/-- Free variables of a nonempty conjunction list are the union of its members' free variables. -/
public theorem freeVars_conjListNe [DecidableEq Var] (l : List (Formula Sig Var)) (hl : l ≠ []) :
    (conjListNe l hl).freeVars = l.foldr (fun φ acc ↦ φ.freeVars ∪ acc) ∅ := by
  induction l with
  | nil => exact absurd rfl hl
  | cons φ tl ih =>
    cases tl with
    | nil => simp [conjListNe]
    | cons ψ rest =>
      simp [conjListNe, ih (List.cons_ne_nil _ _)]

/-- A predicate definition `p(x₁, …, xₙ) ≡ P` with distinct parameter variables (`main.tex:106`). -/
structure PredicateDef (Sig : Signature.{u, s, p}) (Var : Type v) [DecidableEq Var] where
  /-- Defined predicate symbol. -/
  pred : Sig.Pred
  /-- Distinct formal parameter variables. -/
  params : Fin (Sig.arity pred) → Var
  /-- Sort of each parameter variable. -/
  paramSorts : Fin (Sig.arity pred) → Sig.SortId
  /-- Parameters are pairwise distinct. -/
  params_injective : Function.Injective params
  /-- Defining formula `P`. -/
  body : Formula Sig Var
  /-- Every free variable of `body` is among `params`. -/
  body_freeVars_sub : body.freeVars ⊆ Finset.univ.image params

/-- Wrap a formula in universal quantifiers over a list of typed variables. -/
@[expose]
public def forallBind : List (Var × Sig.SortId) → Formula Sig Var → Formula Sig Var
  | [], φ => φ
  | (x, σ) :: rest, φ => .all x σ (forallBind rest φ)

/-- Logical formula `∀ x₁ … xₙ. (p(x₁, …, xₙ) ↔ P)` represented by a definition (`main.tex:106`).
-/
@[expose]
public def PredicateDef.toFormula [DecidableEq Var] (d : PredicateDef Sig Var) :
    Formula Sig Var :=
  let binders : List (Var × Sig.SortId) :=
    (List.finRange (Sig.arity d.pred)).map (fun i ↦ (d.params i, d.paramSorts i))
  let lhs : Formula Sig Var := .pred d.pred (fun i ↦ .var (d.params i))
  forallBind binders (.iff lhs d.body)

/-- Unfold a predicate definition on a tuple of ground constant arguments `P[c₁/x₁, …, cₙ/xₙ]`
(`main.tex:252`). -/
@[expose]
public def PredicateDef.unfold [DecidableEq Var] (d : PredicateDef Sig Var)
    (args : Fin (Sig.arity d.pred) → Sig.U) : Formula Sig Var :=
  let pairs : List (Var × Sig.U) :=
    (List.finRange (Sig.arity d.pred)).map (fun i ↦ (d.params i, args i))
  Formula.substList pairs d.body

/-- Expansion of `PredicateDef.unfold` as a list substitution over `List.finRange`. -/
public theorem PredicateDef.unfold_eq_substList [DecidableEq Var] (d : PredicateDef Sig Var)
    (args : Fin (Sig.arity d.pred) → Sig.U) :
    d.unfold args = Formula.substList
      ((List.finRange (Sig.arity d.pred)).map (fun i ↦ (d.params i, args i))) d.body := rfl

/-- One-step connective and quantifier rewriting (`Definition rewrite`, `main.tex:208-219`).
Note that atoms, negations, and conjunctions are left unchanged; all other operators are
rewritten into strictly lower-weight formulas. -/
@[expose]
public def rewriteStep [DecidableEq Var] : Formula Sig Var → Formula Sig Var
  | .pred p args => .pred p args
  | .eq t₁ t₂ => .eq t₁ t₂
  | .not φ => .not φ
  | .and φ ψ => .and φ ψ
  | .or φ ψ =>
    let negs := (flattenOr (.or φ ψ)).map Formula.not
    .not (conjListNe negs (by simp [negs, flattenOr_ne_nil]))
  | .imp φ ψ => .not (.and φ (.not ψ))
  | .iff φ ψ => .and (.imp φ ψ) (.imp ψ φ)
  | .all x σ φ =>
    let insts := (Sig.sortDom σ).map (fun c ↦ φ.substConst x c)
    conjListNe insts (by simp [insts, Sig.sortDom_nonempty σ])
  | .ex x σ φ => .not (.all x σ (.not φ))

public theorem rewriteStep_or [DecidableEq Var] (φ ψ : Formula Sig Var) :
    rewriteStep (.or φ ψ) =
      .not (conjListNe ((flattenOr (.or φ ψ)).map Formula.not)
        (by simp [flattenOr_ne_nil])) := rfl
public theorem rewriteStep_or_binary [DecidableEq Var] (φ ψ : Formula Sig Var)
    (hφ : flattenOr φ = [φ]) (hψ : flattenOr ψ = [ψ]) :
    rewriteStep (.or φ ψ) = .not (.and (.not φ) (.not ψ)) := by
  simp [rewriteStep_or, flattenOr, hφ, hψ]
public theorem rewriteStep_imp [DecidableEq Var] (φ ψ : Formula Sig Var) :
    rewriteStep (.imp φ ψ) = .not (.and φ (.not ψ)) := rfl
public theorem rewriteStep_iff [DecidableEq Var] (φ ψ : Formula Sig Var) :
    rewriteStep (.iff φ ψ) = .and (.imp φ ψ) (.imp ψ φ) := rfl
public theorem rewriteStep_all [DecidableEq Var] (x : Var) (σ : Sig.SortId) (φ : Formula Sig Var) :
    rewriteStep (.all x σ φ) =
      conjListNe ((Sig.sortDom σ).map (fun c ↦ φ.substConst x c))
        (by simp [Sig.sortDom_nonempty σ]) := rfl
public theorem rewriteStep_ex [DecidableEq Var] (x : Var) (σ : Sig.SortId) (φ : Formula Sig Var) :
    rewriteStep (.ex x σ φ) = .not (.all x σ (.not φ)) := rfl

private theorem weight_conjListNe_map_not (l : List (Formula Sig Var)) (hl : l ≠ []) :
    (conjListNe (l.map Formula.not) (by simp [hl])).weight + 1 =
      (l.map (fun ψ ↦ ψ.weight + 2)).sum := by
  induction l with
  | nil => exact absurd rfl hl
  | cons φ tl ih =>
    cases tl with
    | nil => simp
    | cons ψ rest =>
      have hrec := ih (List.cons_ne_nil ψ rest)
      simp only [List.map_cons, conjListNe_cons_cons, Formula.weight, List.sum_cons] at hrec ⊢
      omega

private theorem sum_weight_flattenOr_le (φ : Formula Sig Var) :
    ((flattenOr φ).map (fun ψ ↦ ψ.weight + 2)).sum ≤ φ.weight + 2 := by
  induction φ with
  | or φ₁ φ₂ ih₁ ih₂ =>
    simp only [flattenOr, List.map_append, List.sum_append, Formula.weight]; omega
  | _ => simp [flattenOr]

/-- `rewriteStep` strictly decreases `weight` on all non-core operators (`∨`, `→`, `↔`, `∀`, `∃`).
-/
public theorem weight_rewriteStep_lt [DecidableEq Var] (φ : Formula Sig Var)
    (h : match φ with
      | .pred _ _ | .eq _ _ | .not _ | .and _ _ => False
      | .or _ _ | .imp _ _ | .iff _ _ | .all _ _ _ | .ex _ _ _ => True) :
    (rewriteStep φ).weight < φ.weight := by
  cases φ with
  | pred _ _ | eq _ _ | not _ | and _ _ => exact h.elim
  | or φ ψ =>
    simp only [rewriteStep, Formula.weight]
    rw [weight_conjListNe_map_not _ (flattenOr_ne_nil (.or φ ψ))]
    simp only [flattenOr, List.map_append, List.sum_append]
    have h₁ := sum_weight_flattenOr_le φ
    have h₂ := sum_weight_flattenOr_le ψ
    omega
  | imp φ ψ => simp only [rewriteStep, Formula.weight]; omega
  | iff φ ψ => simp only [rewriteStep, Formula.weight]; omega
  | all x σ φ =>
    simp only [rewriteStep, Formula.weight]
    have hle := weight_conjListNe_le
      ((Sig.sortDom σ).map (fun c ↦ φ.substConst x c))
      (by simp [Sig.sortDom_nonempty σ]) φ.weight
      (by intro ψ hψ; rcases List.mem_map.mp hψ with ⟨c, _, rfl⟩; simp)
    simp only [List.length_map] at hle; omega
  | ex x σ φ => simp only [rewriteStep, Formula.weight]; linarith

private theorem freeVars_foldr_flattenOr [DecidableEq Var] (φ : Formula Sig Var) :
    (flattenOr φ).foldr (fun ψ acc ↦ ψ.freeVars ∪ acc) ∅ = φ.freeVars := by
  induction φ with
  | or φ₁ φ₂ ih₁ ih₂ =>
    simp only [flattenOr, List.foldr_append, Formula.freeVars]
    have hfold : ∀ (l : List (Formula Sig Var)) (s : Finset Var),
        l.foldr (fun ψ acc ↦ ψ.freeVars ∪ acc) s =
          l.foldr (fun ψ acc ↦ ψ.freeVars ∪ acc) ∅ ∪ s := by
      intro l s; induction l with
      | nil => simp
      | cons hd tl ih => simp [ih, Finset.union_assoc]
    rw [hfold, ih₁, ih₂]
  | _ => simp [flattenOr]

/-- `rewriteStep` preserves the exact set of free variables. -/
@[simp]
public theorem freeVars_rewriteStep [DecidableEq Var] (φ : Formula Sig Var) :
    (rewriteStep φ).freeVars = φ.freeVars := by
  cases φ with
  | pred _ _ | eq _ _ | not _ | and _ _ => rfl
  | or φ ψ =>
    simp only [rewriteStep, Formula.freeVars]
    rw [freeVars_conjListNe]
    have hmap : ∀ l : List (Formula Sig Var),
        (l.map Formula.not).foldr (fun ψ acc ↦ ψ.freeVars ∪ acc) ∅ =
          l.foldr (fun ψ acc ↦ ψ.freeVars ∪ acc) ∅ := by
      intro l; induction l with
      | nil => rfl
      | cons hd tl ih => simp [Formula.freeVars, ih]
    rw [hmap, freeVars_foldr_flattenOr]; rfl
  | imp φ ψ => simp [rewriteStep, Formula.freeVars]
  | iff φ ψ =>
    ext y; simp only [rewriteStep, Formula.freeVars, Finset.mem_union]; tauto
  | all x σ φ =>
    simp only [rewriteStep]
    rw [freeVars_conjListNe]
    have hne : Sig.sortDom σ ≠ [] := Sig.sortDom_nonempty σ
    suffices ∀ l : List Sig.U, l ≠ [] →
        (l.map (fun c ↦ φ.substConst x c)).foldr (fun ψ acc ↦ ψ.freeVars ∪ acc) ∅ =
          φ.freeVars.erase x by
      exact this (Sig.sortDom σ) hne
    intro l hl
    induction l with
    | nil => exact absurd rfl hl
    | cons c tl ih =>
      cases tl with
      | nil => simp
      | cons d rest =>
        change (φ.substConst x c).freeVars ∪
          ((d :: rest).map (fun c ↦ φ.substConst x c)).foldr (fun ψ acc ↦ ψ.freeVars ∪ acc) ∅ = _
        rw [ih (List.cons_ne_nil _ _), Formula.freeVars_substConst, Finset.union_idempotent]
  | ex x σ φ =>
    simp [rewriteStep, Formula.freeVars]

/-- A formula is propositional (core groundable fragment: atoms, equality, `¬`, `∧`). -/
@[expose]
public def Formula.IsPropositional : Formula Sig Var → Prop
  | .pred _ _ => True
  | .eq _ _ => True
  | .not φ => φ.IsPropositional
  | .and φ ψ => φ.IsPropositional ∧ ψ.IsPropositional
  | .or _ _ | .imp _ _ | .iff _ _ | .all _ _ _ | .ex _ _ _ => False

/-- Full grounding of a bounded first-order formula into an equivalent propositional formula
over `{pred, eq, not, and}` (`main.tex:126-128`). -/
@[expose]
public def ground [DecidableEq Var] (φ : Formula Sig Var) : Formula Sig Var :=
  match φ with
  | .pred p args => .pred p args
  | .eq t₁ t₂ => .eq t₁ t₂
  | .not ψ => .not (ground ψ)
  | .and ψ₁ ψ₂ => .and (ground ψ₁) (ground ψ₂)
  | .or ψ₁ ψ₂ => ground (rewriteStep (.or ψ₁ ψ₂))
  | .imp ψ₁ ψ₂ => ground (rewriteStep (.imp ψ₁ ψ₂))
  | .iff ψ₁ ψ₂ => ground (rewriteStep (.iff ψ₁ ψ₂))
  | .all x σ ψ => ground (rewriteStep (.all x σ ψ))
  | .ex x σ ψ => ground (rewriteStep (.ex x σ ψ))
termination_by φ.weight
decreasing_by
  · simp [Formula.weight]
  · simp [Formula.weight]; omega
  · simp [Formula.weight]; omega
  · exact weight_rewriteStep_lt (.or _ _) trivial
  · exact weight_rewriteStep_lt (.imp _ _) trivial
  · exact weight_rewriteStep_lt (.iff _ _) trivial
  · exact weight_rewriteStep_lt (.all _ _ _) trivial
  · exact weight_rewriteStep_lt (.ex _ _ _) trivial

/-- `ground φ` always yields a propositional formula (no quantifiers, `∨`, `→`, or `↔`). -/
public theorem ground_isPropositional [DecidableEq Var] (φ : Formula Sig Var) :
    (ground φ).IsPropositional := by
  induction h : φ.weight using Nat.strong_induction_on generalizing φ with
  | _ n ih =>
    cases φ with
    | pred p args => simp [ground, Formula.IsPropositional]
    | eq t₁ t₂ => simp [ground, Formula.IsPropositional]
    | not ψ =>
      rw [ground]
      exact ih ψ.weight (by subst h; simp [Formula.weight]) ψ rfl
    | and ψ₁ ψ₂ =>
      rw [ground]
      refine ⟨ih ψ₁.weight (by subst h; simp [Formula.weight]; omega) ψ₁ rfl,
        ih ψ₂.weight (by subst h; simp [Formula.weight]; omega) ψ₂ rfl⟩
    | or ψ₁ ψ₂ =>
      rw [ground]
      exact ih _ (h ▸ weight_rewriteStep_lt (.or ψ₁ ψ₂) trivial) _ rfl
    | imp ψ₁ ψ₂ =>
      rw [ground]
      exact ih _ (h ▸ weight_rewriteStep_lt (.imp ψ₁ ψ₂) trivial) _ rfl
    | iff ψ₁ ψ₂ =>
      rw [ground]
      exact ih _ (h ▸ weight_rewriteStep_lt (.iff ψ₁ ψ₂) trivial) _ rfl
    | all x σ ψ =>
      rw [ground]
      exact ih _ (h ▸ weight_rewriteStep_lt (.all x σ ψ) trivial) _ rfl
    | ex x σ ψ =>
      rw [ground]
      exact ih _ (h ▸ weight_rewriteStep_lt (.ex x σ ψ) trivial) _ rfl

/-- `ground` preserves free variables (hence maps closed formulas to ground propositional ones).
-/
public theorem freeVars_ground [DecidableEq Var] (φ : Formula Sig Var) :
    (ground φ).freeVars = φ.freeVars := by
  induction h : φ.weight using Nat.strong_induction_on generalizing φ with
  | _ n ih =>
    cases φ with
    | pred _ _ | eq _ _ => rw [ground]
    | not ψ =>
      rw [ground]
      simp [Formula.freeVars, ih ψ.weight (by subst h; simp [Formula.weight]) ψ rfl]
    | and ψ₁ ψ₂ =>
      rw [ground]
      simp [Formula.freeVars,
        ih ψ₁.weight (by subst h; simp [Formula.weight]; omega) ψ₁ rfl,
        ih ψ₂.weight (by subst h; simp [Formula.weight]; omega) ψ₂ rfl]
    | or ψ₁ ψ₂ =>
      rw [ground, ih _ (h ▸ weight_rewriteStep_lt (.or ψ₁ ψ₂) trivial) _ rfl, freeVars_rewriteStep]
    | imp ψ₁ ψ₂ =>
      rw [ground, ih _ (h ▸ weight_rewriteStep_lt (.imp ψ₁ ψ₂) trivial) _ rfl, freeVars_rewriteStep]
    | iff ψ₁ ψ₂ =>
      rw [ground, ih _ (h ▸ weight_rewriteStep_lt (.iff ψ₁ ψ₂) trivial) _ rfl, freeVars_rewriteStep]
    | all x σ ψ =>
      rw [ground, ih _ (h ▸ weight_rewriteStep_lt (.all x σ ψ) trivial) _ rfl, freeVars_rewriteStep]
    | ex x σ ψ =>
      rw [ground, ih _ (h ▸ weight_rewriteStep_lt (.ex x σ ψ) trivial) _ rfl, freeVars_rewriteStep]

end SyntaxOps

section Semantics

variable {Sig : Signature.{u, s, p}} {Var : Type v}

/-- An interpretation assigns a truth value to every ground predicate atom (`main.tex:114`).
It corresponds bijectively to the set `{a | I a = true}` of true ground atoms. -/
abbrev Interpretation (Sig : Signature.{u, s, p}) : Type max u p :=
  PredAtom Sig → Bool

/-- Evaluate a term under a variable assignment. -/
@[expose]
public def evalTerm {U : Type u} (env : Var → U) : Term U Var → U
  | .const c => c
  | .var x => env x

@[simp] public theorem evalTerm_const {U : Type u} (env : Var → U) (c : U) :
    evalTerm env (.const c) = c := rfl
@[simp] public theorem evalTerm_var {U : Type u} (env : Var → U) (x : Var) :
    evalTerm env (.var x) = env x := rfl

/-- Evaluate a ground atom under an interpretation (equality is fixed to identity on `Sig.U`). -/
@[expose]
public def evalGroundAtom (I : Interpretation Sig) : GroundAtom Sig → Bool
  | .pred a => I a
  | .eq c₁ c₂ => decide (c₁ = c₂)

@[simp] public theorem evalGroundAtom_pred (I : Interpretation Sig) (a : PredAtom Sig) :
    evalGroundAtom I (.pred a) = I a := rfl
@[simp] public theorem evalGroundAtom_eq (I : Interpretation Sig) (c₁ c₂ : Sig.U) :
    evalGroundAtom I (.eq c₁ c₂) = decide (c₁ = c₂) := rfl

/-- Evaluate a predicate literal under an interpretation, delegating to
`Cslib.Logic.PL.Literal.eval`. -/
@[expose]
public def evalPredLit (I : Interpretation Sig) (l : PredLit Sig) : Bool :=
  Cslib.Logic.PL.Literal.eval I l

@[simp] public theorem evalPredLit_pos (I : Interpretation Sig) (a : PredAtom Sig) :
    evalPredLit I (.pos a) = I a := rfl
@[simp] public theorem evalPredLit_neg (I : Interpretation Sig) (a : PredAtom Sig) :
    evalPredLit I (.neg a) = !(I a) := rfl
public theorem evalPredLit_eq_ite (I : Interpretation Sig) (l : PredLit Sig) :
    evalPredLit I l = if l.2 then I l.1 else !(I l.1) := by
  cases l with | mk a b => cases b <;> rfl

/-- Evaluate a ground literal under an interpretation, delegating to
`Cslib.Logic.PL.Literal.eval`. -/
@[expose]
public def evalGroundLit (I : Interpretation Sig) (l : GroundLit Sig) : Bool :=
  Cslib.Logic.PL.Literal.eval (evalGroundAtom I) l

@[simp] public theorem evalGroundLit_pos (I : Interpretation Sig) (a : GroundAtom Sig) :
    evalGroundLit I (.pos a) = evalGroundAtom I a := rfl
@[simp] public theorem evalGroundLit_neg (I : Interpretation Sig) (a : GroundAtom Sig) :
    evalGroundLit I (.neg a) = !(evalGroundAtom I a) := rfl
public theorem evalGroundLit_eq_ite (I : Interpretation Sig) (l : GroundLit Sig) :
    evalGroundLit I l = if l.2 then evalGroundAtom I l.1 else !(evalGroundAtom I l.1) := by
  cases l with | mk a b => cases b <;> rfl

/-- Update a variable environment at variable `x` with value `c`. -/
@[expose]
public def updateEnv {U : Type u} [DecidableEq Var] (env : Var → U) (x : Var) (c : U) :
    Var → U :=
  fun y ↦ if y = x then c else env y

@[simp] public theorem updateEnv_same {U : Type u} [DecidableEq Var] (env : Var → U) (x : Var)
    (c : U) : updateEnv env x c x = c := by simp [updateEnv]
@[simp] public theorem updateEnv_of_ne {U : Type u} [DecidableEq Var] (env : Var → U) {x y : Var}
    (c : U) (h : y ≠ x) : updateEnv env x c y = env y := by simp [updateEnv, h]

/-- Boolean evaluation of a formula under an interpretation `I` and variable assignment `env`
(`main.tex:114-126`). -/
@[expose]
public def evalB [DecidableEq Var] (I : Interpretation Sig) (env : Var → Sig.U) :
    Formula Sig Var → Bool
  | .pred p args => I ⟨p, fun i ↦ evalTerm env (args i)⟩
  | .eq t₁ t₂ => decide (evalTerm env t₁ = evalTerm env t₂)
  | .not φ => !(evalB I env φ)
  | .and φ ψ => evalB I env φ && evalB I env ψ
  | .or φ ψ => evalB I env φ || evalB I env ψ
  | .imp φ ψ => !(evalB I env φ) || evalB I env ψ
  | .iff φ ψ => evalB I env φ == evalB I env ψ
  | .all x σ φ => (Sig.sortDom σ).all (fun c ↦ evalB I (updateEnv env x c) φ)
  | .ex x σ φ => (Sig.sortDom σ).any (fun c ↦ evalB I (updateEnv env x c) φ)

@[simp] public theorem evalB_pred [DecidableEq Var] (I : Interpretation Sig) (env : Var → Sig.U)
    (p : Sig.Pred) (args : Fin (Sig.arity p) → Term Sig.U Var) :
    evalB I env (.pred p args) = I ⟨p, fun i ↦ evalTerm env (args i)⟩ := rfl
@[simp] public theorem evalB_eq [DecidableEq Var] (I : Interpretation Sig) (env : Var → Sig.U)
    (t₁ t₂ : Term Sig.U Var) :
    evalB I env (.eq t₁ t₂) = decide (evalTerm env t₁ = evalTerm env t₂) := rfl
@[simp] public theorem evalB_not [DecidableEq Var] (I : Interpretation Sig) (env : Var → Sig.U)
    (φ : Formula Sig Var) : evalB I env (.not φ) = !(evalB I env φ) := rfl
@[simp] public theorem evalB_and [DecidableEq Var] (I : Interpretation Sig) (env : Var → Sig.U)
    (φ ψ : Formula Sig Var) : evalB I env (.and φ ψ) = (evalB I env φ && evalB I env ψ) := rfl
@[simp] public theorem evalB_or [DecidableEq Var] (I : Interpretation Sig) (env : Var → Sig.U)
    (φ ψ : Formula Sig Var) : evalB I env (.or φ ψ) = (evalB I env φ || evalB I env ψ) := rfl
@[simp] public theorem evalB_imp [DecidableEq Var] (I : Interpretation Sig) (env : Var → Sig.U)
    (φ ψ : Formula Sig Var) : evalB I env (.imp φ ψ) = (!(evalB I env φ) || evalB I env ψ) := rfl
@[simp] public theorem evalB_iff [DecidableEq Var] (I : Interpretation Sig) (env : Var → Sig.U)
    (φ ψ : Formula Sig Var) : evalB I env (.iff φ ψ) = (evalB I env φ == evalB I env ψ) := rfl
@[simp] public theorem evalB_all [DecidableEq Var] (I : Interpretation Sig) (env : Var → Sig.U)
    (x : Var) (σ : Sig.SortId) (φ : Formula Sig Var) :
    evalB I env (.all x σ φ) = (Sig.sortDom σ).all (fun c ↦ evalB I (updateEnv env x c) φ) := rfl
@[simp] public theorem evalB_ex [DecidableEq Var] (I : Interpretation Sig) (env : Var → Sig.U)
    (x : Var) (σ : Sig.SortId) (φ : Formula Sig Var) :
    evalB I env (.ex x σ φ) = (Sig.sortDom σ).any (fun c ↦ evalB I (updateEnv env x c) φ) := rfl

/-- Satisfaction relation `I ⊨ φ` under assignment `env` (`main.tex:116`). -/
@[expose]
public def Sat [DecidableEq Var] (I : Interpretation Sig) (env : Var → Sig.U)
    (φ : Formula Sig Var) : Prop := evalB I env φ = true

/-- Satisfaction holds iff Boolean evaluation returns `true`. -/
public theorem sat_iff_evalB [DecidableEq Var] (I : Interpretation Sig) (env : Var → Sig.U)
    (φ : Formula Sig Var) : Sat I env φ ↔ evalB I env φ = true := Iff.rfl

/-- Satisfaction of a set (conjunction) of formulas (`main.tex:112, 116`). -/
@[expose]
public def SatSet [DecidableEq Var] (I : Interpretation Sig) (env : Var → Sig.U)
    (T : Set (Formula Sig Var)) : Prop := ∀ φ ∈ T, Sat I env φ

/-- A formula is satisfiable if some interpretation satisfies it (`main.tex:118`). -/
@[expose]
public def Satisfiable [DecidableEq Var] (env : Var → Sig.U) (φ : Formula Sig Var) : Prop :=
  ∃ I : Interpretation Sig, Sat I env φ

/-- A formula is unsatisfiable if no interpretation satisfies it (`main.tex:118`). -/
@[expose]
public def Unsatisfiable [DecidableEq Var] (env : Var → Sig.U) (φ : Formula Sig Var) : Prop :=
  ¬ Satisfiable env φ

/-- A formula is valid (`⊨ φ`) if every interpretation satisfies it (`main.tex:124`). -/
@[expose]
public def Valid [DecidableEq Var] (env : Var → Sig.U) (φ : Formula Sig Var) : Prop :=
  ∀ I : Interpretation Sig, Sat I env φ

/-- Logical consequence `P ⊨ R`: every interpretation satisfying `P` satisfies `R`
(`main.tex:124`). -/
@[expose]
public def Entails [DecidableEq Var] (env : Var → Sig.U) (P R : Formula Sig Var) : Prop :=
  ∀ I : Interpretation Sig, Sat I env P → Sat I env R

/-- Logical consequence from a set of formulas `T ⊨ R` (`main.tex:112, 124`). -/
@[expose]
public def EntailsSet [DecidableEq Var] (env : Var → Sig.U) (T : Set (Formula Sig Var))
    (R : Formula Sig Var) : Prop := ∀ I : Interpretation Sig, SatSet I env T → Sat I env R

/-- Empty set of formulas is always satisfied (`main.tex:112`). -/
@[simp]
public theorem satSet_empty [DecidableEq Var]
    (I : Interpretation Sig) (env : Var → Sig.U) : SatSet I env ∅ :=
  fun _ h ↦ False.elim h

/-- Satisfaction of negation (`main.tex:120`): `I ⊨ ¬P ↔ I ⊭ P`. -/
public theorem sat_not_iff [DecidableEq Var]
    (I : Interpretation Sig) (env : Var → Sig.U) (φ : Formula Sig Var) :
    Sat I env (.not φ) ↔ ¬ Sat I env φ := by
  simp [Sat, evalB]

/-- Logical consequence equals validity of implication (`main.tex:124`): `P ⊨ R ↔ ⊨ (P → R)`. -/
public theorem entails_iff_valid_imp [DecidableEq Var]
    (env : Var → Sig.U) (P R : Formula Sig Var) :
    Entails env P R ↔ Valid env (.imp P R) := by
  simp only [Entails, Valid, Sat, evalB, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · intro h I
    cases hP : evalB I env P
    · left; rfl
    · right; exact h I hP
  · intro h I hP
    rcases h I with hF | hR
    · rw [hP] at hF; cases hF
    · exact hR

/-- Logical consequence equals unsatisfiability of `¬(P → R)` (`main.tex:124`). -/
public theorem entails_iff_unsat_not_imp [DecidableEq Var]
    (env : Var → Sig.U) (P R : Formula Sig Var) :
    Entails env P R ↔ Unsatisfiable env (.not (.imp P R)) := by
  rw [entails_iff_valid_imp]
  simp only [Valid, Unsatisfiable, Satisfiable, Sat, evalB, Bool.not_eq_true', not_exists]
  constructor
  · intro h I hF
    have := h I
    simp [this] at hF
  · intro h I
    by_contra hne
    have hF : (evalB I env P == false || evalB I env R == true) = false := by
      cases hP : evalB I env P <;> cases hR : evalB I env R <;> simp_all
    exact h I (by cases hP : evalB I env P <;> cases hR : evalB I env R <;> simp_all)

/-- Logical consequence equals unsatisfiability of `P ∧ ¬R` (`main.tex:124`). -/
public theorem entails_iff_unsat_and_not [DecidableEq Var]
    (env : Var → Sig.U) (P R : Formula Sig Var) :
    Entails env P R ↔ Unsatisfiable env (.and P (.not R)) := by
  simp only [Entails, Unsatisfiable, Satisfiable, Sat, evalB, Bool.and_eq_true,
    Bool.not_eq_true', not_exists, not_and]
  constructor
  · intro h I hP hR
    have := h I hP
    rw [this] at hR; cases hR
  · intro h I hP
    cases hR : evalB I env R
    · exact absurd hR (h I hP)
    · rfl

/-- Formal verification condition reduction (`main.tex:130`): `P, D ⊨ R` iff `P ∧ D ∧ ¬R` is
unsatisfiable (equivalently `⊨ ¬(P ∧ D ∧ ¬R)`). -/
public theorem verification_iff_unsat [DecidableEq Var]
    (env : Var → Sig.U) (P D R : Formula Sig Var) :
    Entails env (.and P D) R ↔ Unsatisfiable env (.and P (.and D (.not R))) := by
  rw [entails_iff_unsat_and_not]
  simp only [Unsatisfiable, Satisfiable, Sat, evalB, Bool.and_assoc]

/-- Evaluation of a term depends only on its free variables. -/
public theorem evalTerm_congr_freeVars {U : Type u} {env₁ env₂ : Var → U} (t : Term U Var)
    (h : ∀ x ∈ t.freeVars, env₁ x = env₂ x) : evalTerm env₁ t = evalTerm env₂ t := by
  cases t with
  | const c => rfl
  | var x => exact h x (by simp [Term.freeVars])

/-- Evaluation of a formula depends only on its free variables. -/
public theorem evalB_congr_freeVars [DecidableEq Var]
    (I : Interpretation Sig) {env₁ env₂ : Var → Sig.U} (φ : Formula Sig Var)
    (h : ∀ x ∈ φ.freeVars, env₁ x = env₂ x) : evalB I env₁ φ = evalB I env₂ φ := by
  induction φ generalizing env₁ env₂ with
  | pred p args =>
    simp only [evalB]
    have hargs : (fun i ↦ evalTerm env₁ (args i)) = (fun i ↦ evalTerm env₂ (args i)) := by
      funext i
      exact evalTerm_congr_freeVars (args i) (fun x hx ↦
        h x (by
          simp only [Formula.freeVars, Finset.mem_biUnion, Finset.mem_univ, true_and]
          exact ⟨i, hx⟩))
    rw [hargs]
  | eq t₁ t₂ =>
    simp only [evalB]
    rw [evalTerm_congr_freeVars t₁ (fun x hx ↦ h x (by simp [Formula.freeVars, hx])),
      evalTerm_congr_freeVars t₂ (fun x hx ↦ h x (by simp [Formula.freeVars, hx]))]
  | not φ ih => simp only [evalB]; rw [ih h]
  | and φ ψ ih₁ ih₂ | or φ ψ ih₁ ih₂ | imp φ ψ ih₁ ih₂ | iff φ ψ ih₁ ih₂ =>
    simp only [evalB]
    rw [ih₁ (fun x hx ↦ h x (by simp [Formula.freeVars, hx])),
      ih₂ (fun x hx ↦ h x (by simp [Formula.freeVars, hx]))]
  | all x σ φ ih =>
    simp only [evalB]
    refine List.all_congr rfl fun c ↦ ih fun y hy ↦ ?_
    simp only [updateEnv]; split_ifs with hyx
    · rfl
    · exact h y (by simp [Formula.freeVars, hy, hyx])
  | ex x σ φ ih =>
    simp only [evalB]
    refine List.any_congr rfl fun c ↦ ih fun y hy ↦ ?_
    simp only [updateEnv]; split_ifs with hyx
    · rfl
    · exact h y (by simp [Formula.freeVars, hy, hyx])

/-- Closed formulas evaluate identically under all variable assignments. -/
public theorem evalB_closed_congr [DecidableEq Var]
    (I : Interpretation Sig) {φ : Formula Sig Var} (hφ : φ.IsClosed)
    (env₁ env₂ : Var → Sig.U) : evalB I env₁ φ = evalB I env₂ φ :=
  evalB_congr_freeVars I φ (fun x hx ↦ by rw [hφ] at hx; simp at hx)

/-- Evaluating a substituted term equals evaluating under an updated environment. -/
public theorem evalTerm_substConst {U : Type u} [DecidableEq Var] (env : Var → U) (x : Var) (c : U)
    (t : Term U Var) : evalTerm env (t.substConst x c) = evalTerm (updateEnv env x c) t := by
  cases t with
  | const d => rfl
  | var y =>
    by_cases h : y = x <;> simp [Term.substConst, evalTerm, updateEnv, h]

/-- Substitution lemma for formulas: evaluating `φ[c/x]` equals evaluating `φ` under
`env[x ↦ c]`. -/
public theorem evalB_substConst [DecidableEq Var]
    (I : Interpretation Sig) (env : Var → Sig.U) (x : Var) (c : Sig.U) (φ : Formula Sig Var) :
    evalB I env (φ.substConst x c) = evalB I (updateEnv env x c) φ := by
  induction φ generalizing env with
  | pred p args =>
    simp only [Formula.substConst, evalB]
    have hargs : (fun i ↦ evalTerm env ((args i).substConst x c)) =
        (fun i ↦ evalTerm (updateEnv env x c) (args i)) := by
      funext i; exact evalTerm_substConst env x c (args i)
    rw [hargs]
  | eq t₁ t₂ =>
    simp [Formula.substConst, evalB, evalTerm_substConst]
  | not φ ih => simp [Formula.substConst, evalB, ih]
  | and φ ψ ih₁ ih₂ | or φ ψ ih₁ ih₂ | imp φ ψ ih₁ ih₂ | iff φ ψ ih₁ ih₂ =>
    simp [Formula.substConst, evalB, ih₁, ih₂]
  | all y σ φ ih =>
    by_cases hy : y = x
    · subst hy; simp only [Formula.substConst, ↓reduceIte, evalB]
      exact List.all_congr rfl fun d ↦ evalB_congr_freeVars I _ fun z _ ↦ by
        simp only [updateEnv]; split_ifs <;> rfl
    · simp only [Formula.substConst, hy, ↓reduceIte, evalB]
      refine List.all_congr rfl fun d ↦ ?_
      rw [ih]; exact evalB_congr_freeVars I _ fun z _ ↦ by
        simp only [updateEnv]; split_ifs with h₁ h₂
        · exact absurd (h₂.symm.trans h₁) hy
        · rfl
        · rfl
        · rfl
  | ex y σ φ ih =>
    by_cases hy : y = x
    · subst hy; simp only [Formula.substConst, ↓reduceIte, evalB]
      exact List.any_congr rfl fun d ↦ evalB_congr_freeVars I _ fun z _ ↦ by
        simp only [updateEnv]; split_ifs <;> rfl
    · simp only [Formula.substConst, hy, ↓reduceIte, evalB]
      refine List.any_congr rfl fun d ↦ ?_
      rw [ih]; exact evalB_congr_freeVars I _ fun z _ ↦ by
        simp only [updateEnv]; split_ifs with h₁ h₂
        · exact absurd (h₂.symm.trans h₁) hy
        · rfl
        · rfl
        · rfl

/-- Evaluating a nonempty conjunction list equals `List.all` of the evaluations. -/
public theorem evalB_conjListNe [DecidableEq Var]
    (I : Interpretation Sig) (env : Var → Sig.U)
    (l : List (Formula Sig Var)) (hl : l ≠ []) :
    evalB I env (conjListNe l hl) = l.all (evalB I env) := by
  induction l with
  | nil => exact absurd rfl hl
  | cons φ tl ih =>
    cases tl with
    | nil => simp [conjListNe]
    | cons ψ rest => simp [conjListNe, ih (List.cons_ne_nil _ _)]

/-- Evaluating a nonempty disjunction list equals `List.any` of the evaluations. -/
public theorem evalB_disjListNe [DecidableEq Var]
    (I : Interpretation Sig) (env : Var → Sig.U)
    (l : List (Formula Sig Var)) (hl : l ≠ []) :
    evalB I env (disjListNe l hl) = l.any (evalB I env) := by
  induction l with
  | nil => exact absurd rfl hl
  | cons φ tl ih =>
    cases tl with
    | nil => simp [disjListNe]
    | cons ψ rest => simp [disjListNe, ih (List.cons_ne_nil _ _)]

/-- `evalB` agrees with `List.all` over `flattenAnd`. -/
public theorem evalB_eq_all_flattenAnd [DecidableEq Var]
    (I : Interpretation Sig) (env : Var → Sig.U) (φ : Formula Sig Var) :
    evalB I env φ = (flattenAnd φ).all (evalB I env) := by
  induction φ with
  | and φ₁ φ₂ ih₁ ih₂ => simp [flattenAnd, evalB, ih₁, ih₂, List.all_append]
  | _ => simp [flattenAnd]

/-- `evalB` agrees with `List.any` over `flattenOr`. -/
public theorem evalB_eq_any_flattenOr [DecidableEq Var]
    (I : Interpretation Sig) (env : Var → Sig.U) (φ : Formula Sig Var) :
    evalB I env φ = (flattenOr φ).any (evalB I env) := by
  induction φ with
  | or φ₁ φ₂ ih₁ ih₂ => simp [flattenOr, evalB, ih₁, ih₂, List.any_append]
  | _ => simp [flattenOr]

/-- `rewriteStep` preserves truth values under every interpretation and assignment
(`Definition rewrite`, `main.tex:208-219`). -/
@[simp]
public theorem evalB_rewriteStep [DecidableEq Var]
    (I : Interpretation Sig) (env : Var → Sig.U) (φ : Formula Sig Var) :
    evalB I env (rewriteStep φ) = evalB I env φ := by
  cases φ with
  | pred _ _ | eq _ _ | not _ | and _ _ => rfl
  | or φ ψ =>
    simp only [rewriteStep, evalB_not, evalB_conjListNe, List.all_map]
    have hnot : ∀ l : List (Formula Sig Var),
        (!(l.all (fun χ ↦ evalB I env (Formula.not χ)))) = l.any (evalB I env) := by
      intro l; induction l with
      | nil => rfl
      | cons hd tl ih =>
        simp only [List.all_cons, List.any_cons, evalB_not, Bool.not_and, Bool.not_not]
        exact congrArg (evalB I env hd || ·) ih
    change (!(flattenOr (.or φ ψ)).all (fun χ ↦ evalB I env (Formula.not χ))) = _
    rw [hnot, ← evalB_eq_any_flattenOr]
  | imp φ ψ => simp only [rewriteStep, evalB]; cases evalB I env φ <;> cases evalB I env ψ <;> rfl
  | iff φ ψ => simp only [rewriteStep, evalB]; cases evalB I env φ <;> cases evalB I env ψ <;> rfl
  | all x σ φ =>
    simp only [rewriteStep, evalB_conjListNe, List.all_map, evalB]
    exact List.all_congr rfl fun c ↦ evalB_substConst I env x c φ
  | ex x σ φ =>
    simp only [rewriteStep, evalB]
    induction Sig.sortDom σ with
    | nil => rfl
    | cons c tl ih => simp only [List.all_cons, List.any_cons, Bool.not_and, Bool.not_not, ih]

/-- Full grounding preserves truth values under every interpretation (`main.tex:126-128`). -/
public theorem evalB_ground [DecidableEq Var]
    (I : Interpretation Sig) (env : Var → Sig.U) (φ : Formula Sig Var) :
    evalB I env (ground φ) = evalB I env φ := by
  induction h : φ.weight using Nat.strong_induction_on generalizing φ with
  | _ n ih =>
    cases φ with
    | pred _ _ | eq _ _ => rw [ground]
    | not ψ => rw [ground]; simp [evalB, ih ψ.weight (by subst h; simp [Formula.weight]) ψ rfl]
    | and ψ₁ ψ₂ =>
      rw [ground]; simp [evalB, ih ψ₁.weight (by subst h; simp [Formula.weight]; omega) ψ₁ rfl,
        ih ψ₂.weight (by subst h; simp [Formula.weight]; omega) ψ₂ rfl]
    | or ψ₁ ψ₂ =>
      rw [ground, ih _ (h ▸ weight_rewriteStep_lt (.or ψ₁ ψ₂) trivial) _ rfl, evalB_rewriteStep]
    | imp ψ₁ ψ₂ =>
      rw [ground, ih _ (h ▸ weight_rewriteStep_lt (.imp ψ₁ ψ₂) trivial) _ rfl, evalB_rewriteStep]
    | iff ψ₁ ψ₂ =>
      rw [ground, ih _ (h ▸ weight_rewriteStep_lt (.iff ψ₁ ψ₂) trivial) _ rfl, evalB_rewriteStep]
    | all x σ ψ =>
      rw [ground, ih _ (h ▸ weight_rewriteStep_lt (.all x σ ψ) trivial) _ rfl, evalB_rewriteStep]
    | ex x σ ψ =>
      rw [ground, ih _ (h ▸ weight_rewriteStep_lt (.ex x σ ψ) trivial) _ rfl, evalB_rewriteStep]

/-- Evaluating a ground atom formula agrees with `evalGroundAtom`. -/
@[simp] public theorem evalB_groundAtom_toFormula [DecidableEq Var]
    (I : Interpretation Sig) (env : Var → Sig.U) (a : GroundAtom Sig) :
    evalB I env (a.toFormula : Formula Sig Var) = evalGroundAtom I a := by cases a <;> rfl

/-- Evaluating a ground literal formula agrees with `evalGroundLit`. -/
@[simp] public theorem evalB_groundLit_toFormula [DecidableEq Var]
    (I : Interpretation Sig) (env : Var → Sig.U) (l : GroundLit Sig) :
    evalB I env (l.toFormula : Formula Sig Var) = evalGroundLit I l := by
  obtain ⟨a, b⟩ := l
  cases b <;> simp [GroundLit.toFormula, evalGroundLit, Cslib.Logic.PL.Literal.eval]

/-- Evaluating a predicate literal formula agrees with `evalPredLit`. -/
@[simp] public theorem evalB_predLit_toFormula [DecidableEq Var]
    (I : Interpretation Sig) (env : Var → Sig.U) (l : PredLit Sig) :
    evalB I env (l.toFormula : Formula Sig Var) = evalPredLit I l := by
  obtain ⟨a, b⟩ := l
  cases b <;> simp [PredLit.toFormula, evalPredLit, Cslib.Logic.PL.Literal.eval, evalB, evalTerm]

/-- Helper: updating an environment along a list of variable-value pairs matches `substList`. -/
private def updateEnvList [DecidableEq Var] (env : Var → Sig.U) :
    List (Var × Sig.U) → Var → Sig.U
  | [] => env
  | (x, c) :: rest => updateEnvList (updateEnv env x c) rest

private theorem evalB_substList [DecidableEq Var]
    (I : Interpretation Sig) (env : Var → Sig.U) (pairs : List (Var × Sig.U))
    (φ : Formula Sig Var) :
    evalB I env (Formula.substList pairs φ) = evalB I (updateEnvList env pairs) φ := by
  induction pairs generalizing env with
  | nil => rfl
  | cons xc rest ih =>
    obtain ⟨x, c⟩ := xc; simp only [Formula.substList, updateEnvList, evalB_substConst, ih]

private theorem evalB_forallBind_eq_true [DecidableEq Var]
    (I : Interpretation Sig) (env : Var → Sig.U) (binders : List (Var × Sig.SortId))
    (φ : Formula Sig Var) :
    evalB I env (forallBind binders φ) = true ↔
      ∀ vals : List Sig.U,
        List.Forall₂ (fun c p ↦ c ∈ Sig.sortDom p.2) vals binders →
        evalB I (updateEnvList env (List.zip (binders.map Prod.fst) vals)) φ = true := by
  induction binders generalizing env with
  | nil =>
    simp only [forallBind, List.map_nil, List.zip_nil_left, updateEnvList]
    exact ⟨fun h _ hvals ↦ by cases hvals; exact h, fun h ↦ h [] .nil⟩
  | cons p rest ih =>
    obtain ⟨x, σ⟩ := p; simp only [forallBind, evalB, List.all_eq_true, ih]
    exact ⟨fun h vals hvals ↦ by cases hvals with | cons hc hrest => exact h _ hc _ hrest,
      fun h c hc vals hrest ↦ h (c :: vals) (.cons hc hrest)⟩

/-- Helper: for distinct parameter variables, updating along `zip (map params) (map args)`
evaluates each `params i` to `args i`. -/
private theorem updateEnvList_distinct [DecidableEq Var]
    (env : Var → Sig.U) {n : ℕ} (params : Fin n → Var) (hinj : Function.Injective params)
    (args : Fin n → Sig.U) :
    ∀ l : List (Fin n), l.Nodup → ∀ i ∈ l,
      updateEnvList env (l.map (fun j ↦ (params j, args j))) (params i) = args i := by
  intro l hnodup i hi
  induction l generalizing env with
  | nil => cases hi
  | cons j rest ih =>
    simp only [List.map_cons, updateEnvList]
    rcases List.nodup_cons.mp hnodup with ⟨hj_not_mem, hrest⟩
    rcases List.mem_cons.mp hi with rfl | hi_rest
    · suffices ∀ (l' : List (Fin n)), i ∉ l' → ∀ e : Var → Sig.U,
          updateEnvList e (l'.map (fun k ↦ (params k, args k))) (params i) = e (params i) by
        rw [this rest hj_not_mem (updateEnv env (params i) (args i))]; simp [updateEnv]
      intro l' hl' e; induction l' generalizing e with
      | nil => rfl
      | cons k ks ih' =>
        simp only [List.map_cons, updateEnvList]
        rw [ih' fun h ↦ hl' (List.mem_cons_of_mem _ h)]
        have hki : params i ≠ params k := fun h ↦ hl' (by rw [hinj h]; exact List.mem_cons_self ..)
        simp [updateEnv, hki]
    · exact ih (updateEnv env (params j) (args j)) hrest hi_rest

/-- A predicate definition `p(x₁, …, xₙ) ≡ P` is satisfied as a quantified biconditional iff
for every tuple of arguments in the parameter sorts, `p(c₁, …, cₙ)` has the same truth value as
its ground unfolding `P[c₁/x₁, …, cₙ/xₙ]` (`main.tex:106`). -/
public theorem predicateDef_toFormula_sat_iff [DecidableEq Var]
    (I : Interpretation Sig) (env : Var → Sig.U) (d : PredicateDef Sig Var) :
    Sat I env d.toFormula ↔
      ∀ args : Fin (Sig.arity d.pred) → Sig.U,
        (∀ i, args i ∈ Sig.sortDom (d.paramSorts i)) →
        (I ⟨d.pred, args⟩ = evalB I env (d.unfold args)) := by
  unfold Sat PredicateDef.toFormula PredicateDef.unfold; rw [evalB_forallBind_eq_true]
  have hzip_fn : ∀ (args : Fin (Sig.arity d.pred) → Sig.U),
      List.zip (((List.finRange (Sig.arity d.pred)).map (fun i ↦ (d.params i, d.paramSorts i))).map
        Prod.fst) ((List.finRange (Sig.arity d.pred)).map args) =
      (List.finRange (Sig.arity d.pred)).map (fun i ↦ (d.params i, args i)) := fun args ↦ by
    simp only [List.map_map]; induction List.finRange (Sig.arity d.pred) with
    | nil => rfl
    | cons i rest ih => simp [Function.comp, ih]
  have hlhs_fn : ∀ (args : Fin (Sig.arity d.pred) → Sig.U),
      (fun i ↦ evalTerm (updateEnvList env
        ((List.finRange (Sig.arity d.pred)).map (fun j ↦ (d.params j, args j))))
        (.var (d.params i))) = args := fun args ↦ funext fun i ↦
    updateEnvList_distinct env d.params d.params_injective args
      (List.finRange (Sig.arity d.pred)) (List.nodup_finRange _) i (List.mem_finRange i)
  constructor
  · intro h args hargs
    have hvals : List.Forall₂ (fun c p ↦ c ∈ Sig.sortDom p.2)
        ((List.finRange (Sig.arity d.pred)).map args)
        ((List.finRange (Sig.arity d.pred)).map (fun i ↦ (d.params i, d.paramSorts i))) := by
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
      exact fun i _ ↦ hargs i
    have hspec := h _ hvals; rw [hzip_fn] at hspec; simp only [evalB, beq_iff_eq] at hspec
    rw [evalB_substList, hlhs_fn args] at *; exact hspec
  · intro h vals hvals
    have hlen : vals.length = Sig.arity d.pred := by
      have := hvals.length_eq; simp only [List.length_map, List.length_finRange] at this; exact this
    let args : Fin (Sig.arity d.pred) → Sig.U := fun i ↦ vals.get (i.cast hlen.symm)
    have hvals_eq : vals = (List.finRange (Sig.arity d.pred)).map args :=
      List.ext_getElem (by simp [hlen]) fun k _ _ ↦ by simp [args]
    have hargs : ∀ i, args i ∈ Sig.sortDom (d.paramSorts i) := fun i ↦ by
      rw [hvals_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff,
        List.forall₂_same] at hvals
      exact hvals i (List.mem_finRange i)
    rw [hvals_eq, hzip_fn]; simp only [evalB, beq_iff_eq]; rw [hlhs_fn]
    have heq := h args hargs; rw [evalB_substList] at heq; exact heq

/-- Counterexample (`main.tex:130`): under the paper's definition of `⊨ φ` as validity
(`main.tex:124`), `¬Valid (P ∧ D ∧ ¬R)` is strictly weaker than `P, D ⊨ R` (which requires
unsatisfiability of `P ∧ D ∧ ¬R`, as established in `verification_iff_unsat`). -/
public theorem not_valid_and_not_does_not_imply_entails :
    ∃ (Sig : Signature.{0, 0, 0}) (env : Unit → Sig.U) (P D R : Formula Sig Unit),
      P.IsClosed ∧ D.IsClosed ∧ R.IsClosed ∧
      ¬ Valid env (.and P (.and D (.not R))) ∧ ¬ Entails env (.and P D) R := by
  let Sig : Signature.{0, 0, 0} :=
    { U := Unit, SortId := Unit, Pred := Bool, arity := fun _ ↦ 0,
      sortDom := fun _ ↦ [()], sortDom_nonempty := fun _ ↦ by simp }
  let P : Formula Sig Unit := .pred true Fin.elim0
  let D : Formula Sig Unit := .pred true Fin.elim0
  let R : Formula Sig Unit := .pred false Fin.elim0
  refine ⟨Sig, fun _ ↦ (), P, D, R, rfl, rfl, rfl, ?_, ?_⟩
  · intro hv; have h0 := hv (fun _ ↦ false); simp [Sat, evalB, P, D, R] at h0
  · intro he; have hR := he (fun a ↦ a.pred) (by simp [Sat, evalB, P, D])
    simp [Sat, evalB, R] at hR

end Semantics

end Papers.arxiv_2603_21788

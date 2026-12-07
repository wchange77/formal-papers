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

public import Papers.arxiv_2603_21788.Explanation
public import Mathlib.Logic.Relation

/-! # Syntactic Interest Hierarchy and Phase-2 Explanation Trees

Formalizes predicate definition systems (`DefSystem`), transitive predicate dependency
(`PredDepends` via Mathlib's `Relation.TransGen`), the 5-tier syntactic interest ordering
(`syntacticInterest`, `main.tex:372-380`), and Phase-2 explanation trees with soundness
(`ExplSubtree`, `ExplTree`, `ExplSubtree.Valid`, `ExplTree.Valid`, `main.tex:252, 396-438`) from
Lars-Henrik Eriksson, *"Why does it fail? Explanation of verification failures"*
(`arXiv:2603.21788`).

## Main definitions

- `Formula.mentionedPreds`: finite set of predicate symbols appearing in a formula.
- `DefSystem`, `PredDependsOne`, `PredDepends`, `IsFreePred`: predicate definition systems and
  direct/transitive dependency relations.
- `syntacticInterest`: 5-tier syntactic interest assignment (`4` down to `0`).
- `ExplSubtree`, `ExplTree`, `DefSystem.unfoldLit`, `ExplSubtree.ValidFrom`,
  `ExplSubtree.ValidListFrom`, `ExplSubtree.Valid`, `ExplTree.Valid`: Phase-2 explanation trees and
  their validity predicates.

## Main results

- `syntacticInterest_eq`, `syntacticInterest_free`, `syntacticInterest_dep_free`,
  `syntacticInterest_dep_defined_only`, `syntacticInterest_no_dep`: characterization of all 5
  syntactic interest tiers.
- `ExplSubtree.validFrom_all_literals_sat`, `ExplSubtree.validListFrom_all_literals_sat`,
  `ExplSubtree.valid_all_literals_sat`, `ExplTree.valid_all_literals_sat`: every ground literal
  occurring in a valid explanation tree is true under the interpretation.
-/

public section

namespace Papers.arxiv_2603_21788

universe u s p v w

variable {Sig : Signature.{u, s, p}} {Var : Type v}

/-- Set of predicate symbols occurring anywhere in a formula. -/
@[expose]
def Formula.mentionedPreds : Formula Sig Var → Finset Sig.Pred
  | .pred p _ => {p}
  | .eq _ _ => ∅
  | .not φ => φ.mentionedPreds
  | .and φ ψ | .or φ ψ | .imp φ ψ | .iff φ ψ => φ.mentionedPreds ∪ ψ.mentionedPreds
  | .all _ _ φ | .ex _ _ φ => φ.mentionedPreds

@[simp] theorem Formula.mentionedPreds_pred (p : Sig.Pred)
    (args : Fin (Sig.arity p) → Term Sig.U Var) :
    (Formula.pred p args).mentionedPreds = {p} := rfl
@[simp] theorem Formula.mentionedPreds_eq (t₁ t₂ : Term Sig.U Var) :
    (Formula.eq t₁ t₂ : Formula Sig Var).mentionedPreds = ∅ := rfl
@[simp] theorem Formula.mentionedPreds_not (φ : Formula Sig Var) :
    (Formula.not φ).mentionedPreds = φ.mentionedPreds := rfl
@[simp] theorem Formula.mentionedPreds_and (φ ψ : Formula Sig Var) :
    (Formula.and φ ψ).mentionedPreds = φ.mentionedPreds ∪ ψ.mentionedPreds := rfl
@[simp] theorem Formula.mentionedPreds_or (φ ψ : Formula Sig Var) :
    (Formula.or φ ψ).mentionedPreds = φ.mentionedPreds ∪ ψ.mentionedPreds := rfl
@[simp] theorem Formula.mentionedPreds_imp (φ ψ : Formula Sig Var) :
    (Formula.imp φ ψ).mentionedPreds = φ.mentionedPreds ∪ ψ.mentionedPreds := rfl
@[simp] theorem Formula.mentionedPreds_iff (φ ψ : Formula Sig Var) :
    (Formula.iff φ ψ).mentionedPreds = φ.mentionedPreds ∪ ψ.mentionedPreds := rfl
@[simp] theorem Formula.mentionedPreds_all (x : Var) (σ : Sig.SortId)
    (φ : Formula Sig Var) : (Formula.all x σ φ).mentionedPreds = φ.mentionedPreds := rfl
@[simp] theorem Formula.mentionedPreds_ex (x : Var) (σ : Sig.SortId)
    (φ : Formula Sig Var) : (Formula.ex x σ φ).mentionedPreds = φ.mentionedPreds := rfl

/-- A system of predicate definitions assigning at most one `PredicateDef` to each predicate symbol
(`main.tex:106, 252, 372-380`). -/
structure DefSystem (Sig : Signature.{u, s, p}) (Var : Type v) [DecidableEq Var] where
  /-- Lookup definition of a predicate symbol (`none` for free/undefined predicates). -/
  lookup : Sig.Pred → Option (PredicateDef Sig Var)
  /-- Any looked-up definition defines the queried predicate symbol. -/
  lookup_pred : ∀ p d, lookup p = some d → d.pred = p

/-- Direct dependency `p → q`: `p` is defined by `d` and `q` occurs in `d.body`. -/
@[expose]
def PredDependsOne [DecidableEq Var]
    (ds : DefSystem Sig Var) (p q : Sig.Pred) : Prop :=
  ∃ d, ds.lookup p = some d ∧ q ∈ d.body.mentionedPreds

/-- Characterization of direct predicate dependency. -/
theorem predDependsOne_iff [DecidableEq Var]
    (ds : DefSystem Sig Var) (p q : Sig.Pred) :
    PredDependsOne ds p q ↔ ∃ d, ds.lookup p = some d ∧ q ∈ d.body.mentionedPreds :=
  by rfl

/-- Direct or indirect dependency `p →⁺ q` via Mathlib's `Relation.TransGen` (`main.tex:376-378`).
-/
@[expose]
def PredDepends [DecidableEq Var]
    (ds : DefSystem Sig Var) : Sig.Pred → Sig.Pred → Prop :=
  Relation.TransGen (PredDependsOne ds)

/-- A predicate is free (undefined) in `ds` (`main.tex:372, 375`). -/
@[expose]
def IsFreePred [DecidableEq Var] (ds : DefSystem Sig Var) (p : Sig.Pred) : Prop :=
  ds.lookup p = none

/-- Characterization of a free (undefined) predicate in `ds`. -/
theorem isFreePred_iff [DecidableEq Var] (ds : DefSystem Sig Var) (p : Sig.Pred) :
    IsFreePred ds p ↔ ds.lookup p = none :=
  by rfl

/-- If `ds.lookup p = none`, then `p` is a free predicate in `ds`. -/
theorem isFreePred_of_lookup_none [DecidableEq Var] {ds : DefSystem Sig Var} {p : Sig.Pred}
    (h : ds.lookup p = none) : IsFreePred ds p := h

/-- If `ds.lookup p = some d`, then `p` is not a free predicate in `ds`. -/
theorem not_isFreePred_of_lookup_some [DecidableEq Var] {ds : DefSystem Sig Var} {p : Sig.Pred}
    {d : PredicateDef Sig Var} (h : ds.lookup p = some d) : ¬ IsFreePred ds p := by
  intro hf; rw [IsFreePred, h] at hf; cases hf

/-- A single direct dependency step implies `PredDepends`. -/
theorem PredDepends.single [DecidableEq Var]
    {ds : DefSystem Sig Var} {p q : Sig.Pred} (d : PredicateDef Sig Var)
    (hl : ds.lookup p = some d) (hq : q ∈ d.body.mentionedPreds) :
    PredDepends ds p q :=
  Relation.TransGen.single ⟨d, hl, hq⟩

/-- Transitivity of predicate dependency. -/
theorem PredDepends.trans [DecidableEq Var]
    {ds : DefSystem Sig Var} {p q r : Sig.Pred}
    (hpq : PredDepends ds p q) (hqr : PredDepends ds q r) :
    PredDepends ds p r :=
  Relation.TransGen.trans hpq hqr

/-- Decompose a predicate dependency into its first direct step plus either equality or a tail
dependency. -/
theorem PredDepends.head'_cases [DecidableEq Var]
    {ds : DefSystem Sig Var} {p q : Sig.Pred} (h : PredDepends ds p q) :
    ∃ r d, ds.lookup p = some d ∧ r ∈ d.body.mentionedPreds ∧ (r = q ∨ PredDepends ds r q) := by
  induction h with
  | single h1 =>
    rcases h1 with ⟨d, hd, hr⟩
    exact ⟨_, d, hd, hr, Or.inl rfl⟩
  | tail _ h2 ih =>
    rcases ih with ⟨r, d, hd, hr, rfl | hrest⟩
    · exact ⟨r, d, hd, hr, Or.inr (Relation.TransGen.single h2)⟩
    · exact ⟨r, d, hd, hr, Or.inr (Relation.TransGen.tail hrest h2)⟩

/-- Five-tier syntactic interest assignment (`main.tex:373-380`, descending order 4 down to 0):
- `4`: free predicates (no definition), e.g. `tc1`;
- `3`: defined predicates depending directly or indirectly on at least one free predicate,
  e.g. `occupied`;
- `2`: defined predicates depending directly or indirectly on some predicate, but only on defined
  predicates, e.g. `conflict`;
- `1`: defined predicates not depending on any other predicate, e.g. `partof`;
- `0`: equality (least interesting). -/
noncomputable def syntacticInterest [DecidableEq Var]
    (ds : DefSystem Sig Var) : GroundAtom Sig → ℕ
  | .eq _ _ => 0
  | .pred a => by
    classical
    exact
      if IsFreePred ds a.pred then 4
      else if ∃ q, PredDepends ds a.pred q ∧ IsFreePred ds q then 3
      else if ∃ q, PredDepends ds a.pred q then 2
      else 1

/-- Equality atoms always receive the lowest syntactic interest tier (`0`, `main.tex:379`). -/
@[simp]
theorem syntacticInterest_eq [DecidableEq Var]
    (ds : DefSystem Sig Var) (c₁ c₂ : Sig.U) :
    syntacticInterest ds (.eq c₁ c₂) = 0 := by
  show syntacticInterest ds (.eq c₁ c₂) = 0
  simp [syntacticInterest]

/-- Free predicates always receive the highest syntactic interest tier (`4`, `main.tex:375`). -/
theorem syntacticInterest_free [DecidableEq Var]
    (ds : DefSystem Sig Var) (a : PredAtom Sig) (h : IsFreePred ds a.pred) :
    syntacticInterest ds (.pred a) = 4 := by
  classical
  have h1 : IsFreePred ds a.pred := h
  simp [syntacticInterest, h1]

/-- Defined predicates depending on a free predicate receive tier `3` (`main.tex:376`). -/
theorem syntacticInterest_dep_free [DecidableEq Var]
    (ds : DefSystem Sig Var) (a : PredAtom Sig)
    (hdef : ¬ IsFreePred ds a.pred) (hdep : ∃ q, PredDepends ds a.pred q ∧ IsFreePred ds q) :
    syntacticInterest ds (.pred a) = 3 := by
  classical
  have h1 : ¬ IsFreePred ds a.pred := hdef
  simp [syntacticInterest, h1, hdep]

/-- Defined predicates depending only on defined predicates receive tier `2` (`main.tex:377`). -/
theorem syntacticInterest_dep_defined_only [DecidableEq Var]
    (ds : DefSystem Sig Var) (a : PredAtom Sig)
    (hdef : ¬ IsFreePred ds a.pred)
    (hnofree : ¬ ∃ q, PredDepends ds a.pred q ∧ IsFreePred ds q)
    (hdep : ∃ q, PredDepends ds a.pred q) :
    syntacticInterest ds (.pred a) = 2 := by
  classical
  have h1 : ¬ IsFreePred ds a.pred := hdef
  simp [syntacticInterest, h1, hnofree, hdep]

/-- Defined predicates with no predicate dependencies receive tier `1` (`main.tex:378`). -/
theorem syntacticInterest_no_dep [DecidableEq Var]
    (ds : DefSystem Sig Var) (a : PredAtom Sig)
    (hdef : ¬ IsFreePred ds a.pred) (hnodep : ¬ ∃ q, PredDepends ds a.pred q) :
    syntacticInterest ds (.pred a) = 1 := by
  classical
  have hnofree : ¬ ∃ q, PredDepends ds a.pred q ∧ IsFreePred ds q :=
    fun ⟨q, hq, _⟩ ↦ hnodep ⟨q, hq⟩
  simp [syntacticInterest, hdef, hnofree, hnodep]

/-- An explanation subtree rooted at a ground literal (`main.tex:252, 396-438`). -/
inductive ExplSubtree (Sig : Signature.{u, s, p}) : Type max u p
  | node (lit : GroundLit Sig) (children : List (ExplSubtree Sig))

/-- An explanation tree rooted at a formula with literal-rooted branches (`main.tex:252, 396`). -/
structure ExplTree (Sig : Signature.{u, s, p}) (Var : Type v) : Type max u s p v where
  /-- Root formula being explained (e.g. a verification condition). -/
  root : Formula Sig Var
  /-- Top-level literal explanation branches. -/
  branches : List (ExplSubtree Sig)

/-- Collect all ground literals appearing in an explanation subtree. -/
@[expose]
def ExplSubtree.literals : ExplSubtree Sig → List (GroundLit Sig)
  | .node l cs => l :: cs.flatMap ExplSubtree.literals

/-- Collect all ground literals appearing in an explanation tree. -/
@[expose]
def ExplTree.literals (t : ExplTree Sig Var) : List (GroundLit Sig) :=
  t.branches.flatMap ExplSubtree.literals

/-- Unfold a ground predicate literal using a definition system if its predicate is defined.
Returns `d.unfold args` for a positive literal and `¬(d.unfold args)` for a negative literal
(`main.tex:252, 383-394`). -/
@[expose]
def DefSystem.unfoldLit [DecidableEq Var] (ds : DefSystem Sig Var) (l : GroundLit Sig) :
    Option (Formula Sig Var) :=
  match l.1 with
  | .eq _ _ => none
  | .pred a =>
    match h : ds.lookup a.pred with
    | none => none
    | some d =>
      have hpred : d.pred = a.pred := ds.lookup_pred a.pred d h
      let args' : Fin (Sig.arity d.pred) → Sig.U := fun i ↦ a.args (i.cast (by rw [hpred]))
      let body := d.unfold args'
      some (if l.2 then body else .not body)

mutual
  /-- Pre-order validity of an explanation subtree relative to an interpretation `I`, definition
  system `ds`, interest function `atomIntr`, and prior expanded literals `seen`. A leaf
  `(.node l [])` is permitted iff either `ds.unfoldLit l = none` (no definition, `main.tex:396`)
  or `l ∈ seen` (cut off at a repeated literal already explained earlier in the tree,
  `main.tex:438`). -/
  inductive ExplSubtree.ValidFrom [DecidableEq Var]
      {α : Type w} [LinearOrder α]
      (I : Interpretation Sig) (env : Var → Sig.U) (ds : DefSystem Sig Var)
      (atomIntr : GroundAtom Sig → α) :
      List (GroundLit Sig) → ExplSubtree Sig → List (GroundLit Sig) → Prop
    | leaf (seen : List (GroundLit Sig)) (l : GroundLit Sig)
        (hsat : evalGroundLit I l = true)
        (hcut : ds.unfoldLit l = none ∨ l ∈ seen) :
        ExplSubtree.ValidFrom I env ds atomIntr seen (.node l []) seen
    | expand (seen seen' : List (GroundLit Sig)) (l : GroundLit Sig)
        (φ : Formula Sig Var) (E : Finset (GroundLit Sig))
        (cs : List (ExplSubtree Sig))
        (hsat : evalGroundLit I l = true)
        (hunfold : ds.unfoldLit l = some φ)
        (hE : E ∈ explChoices I env atomIntr φ)
        (hroots : cs.map (fun t ↦ match t with | .node l' _ => l') ⊆ E.toList)
        (hcover : ∀ l' ∈ E, l' ∈ cs.map (fun t ↦ match t with | .node l' _ => l'))
        (hchildren : ExplSubtree.ValidListFrom I env ds atomIntr (l :: seen) cs seen') :
        ExplSubtree.ValidFrom I env ds atomIntr seen (.node l cs) seen'

  /-- Pre-order validity of a list of explanation subtrees threading prior expanded literals
  `seen`. -/
  inductive ExplSubtree.ValidListFrom [DecidableEq Var]
      {α : Type w} [LinearOrder α]
      (I : Interpretation Sig) (env : Var → Sig.U) (ds : DefSystem Sig Var)
      (atomIntr : GroundAtom Sig → α) :
      List (GroundLit Sig) → List (ExplSubtree Sig) → List (GroundLit Sig) → Prop
    | nil (seen : List (GroundLit Sig)) :
        ExplSubtree.ValidListFrom I env ds atomIntr seen [] seen
    | cons (seen seen₁ seen₂ : List (GroundLit Sig))
        (hd : ExplSubtree Sig) (tl : List (ExplSubtree Sig))
        (hhd : ExplSubtree.ValidFrom I env ds atomIntr seen hd seen₁)
        (htl : ExplSubtree.ValidListFrom I env ds atomIntr seen₁ tl seen₂) :
        ExplSubtree.ValidListFrom I env ds atomIntr seen (hd :: tl) seen₂
end

/-- Validity of a standalone Phase-2 explanation subtree (`main.tex:252, 396-438`). -/
@[expose]
def ExplSubtree.Valid [DecidableEq Var]
    {α : Type w} [LinearOrder α]
    (I : Interpretation Sig) (env : Var → Sig.U) (ds : DefSystem Sig Var)
    (atomIntr : GroundAtom Sig → α) (t : ExplSubtree Sig) : Prop :=
  ∃ seen', ExplSubtree.ValidFrom I env ds atomIntr [] t seen'

/-- Constructor for validity of a standalone Phase-2 explanation subtree. -/
theorem ExplSubtree.Valid.mk [DecidableEq Var]
    {α : Type w} [LinearOrder α]
    {I : Interpretation Sig} {env : Var → Sig.U} {ds : DefSystem Sig Var}
    {atomIntr : GroundAtom Sig → α} {t : ExplSubtree Sig}
    (seen' : List (GroundLit Sig))
    (h : ExplSubtree.ValidFrom I env ds atomIntr [] t seen') :
    ExplSubtree.Valid I env ds atomIntr t :=
  ⟨seen', h⟩

/-- Characterization of `ExplSubtree.Valid` in terms of `ExplSubtree.ValidFrom`. -/
theorem ExplSubtree.valid_iff [DecidableEq Var]
    {α : Type w} [LinearOrder α]
    (I : Interpretation Sig) (env : Var → Sig.U) (ds : DefSystem Sig Var)
    (atomIntr : GroundAtom Sig → α) (t : ExplSubtree Sig) :
    ExplSubtree.Valid I env ds atomIntr t ↔
      ∃ seen', ExplSubtree.ValidFrom I env ds atomIntr [] t seen' :=
  by rfl

/-- Validity of a Phase-2 explanation tree (`main.tex:252, 396-438`). -/
@[expose]
def ExplTree.Valid [DecidableEq Var]
    {α : Type w} [LinearOrder α]
    (I : Interpretation Sig) (env : Var → Sig.U) (ds : DefSystem Sig Var)
    (atomIntr : GroundAtom Sig → α) (t : ExplTree Sig Var) : Prop :=
  ∃ topExpl ∈ explChoices I env atomIntr t.root,
    t.branches.map (fun s ↦ match s with | .node l _ => l) ⊆ topExpl.toList ∧
    (∀ l ∈ topExpl, l ∈ t.branches.map (fun s ↦ match s with | .node l' _ => l')) ∧
    ∃ seen', ExplSubtree.ValidListFrom I env ds atomIntr [] t.branches seen'

/-- Constructor for validity of a Phase-2 explanation tree. -/
theorem ExplTree.Valid.mk [DecidableEq Var]
    {α : Type w} [LinearOrder α]
    {I : Interpretation Sig} {env : Var → Sig.U} {ds : DefSystem Sig Var}
    {atomIntr : GroundAtom Sig → α} {t : ExplTree Sig Var}
    (topExpl : Finset (GroundLit Sig))
    (htop : topExpl ∈ explChoices I env atomIntr t.root)
    (hroots : t.branches.map (fun s ↦ match s with | .node l _ => l) ⊆ topExpl.toList)
    (hcover : ∀ l ∈ topExpl, l ∈ t.branches.map (fun s ↦ match s with | .node l' _ => l'))
    (seen' : List (GroundLit Sig))
    (hbranches : ExplSubtree.ValidListFrom I env ds atomIntr [] t.branches seen') :
    ExplTree.Valid I env ds atomIntr t :=
  ⟨topExpl, htop, hroots, hcover, seen', hbranches⟩

/-- Characterization of `ExplTree.Valid` unpacking its top-level explanation and branch
validity. -/
theorem ExplTree.valid_iff [DecidableEq Var]
    {α : Type w} [LinearOrder α]
    (I : Interpretation Sig) (env : Var → Sig.U) (ds : DefSystem Sig Var)
    (atomIntr : GroundAtom Sig → α) (t : ExplTree Sig Var) :
    ExplTree.Valid I env ds atomIntr t ↔
      ∃ topExpl ∈ explChoices I env atomIntr t.root,
        t.branches.map (fun s ↦ match s with | .node l _ => l) ⊆ topExpl.toList ∧
        (∀ l ∈ topExpl, l ∈ t.branches.map (fun s ↦ match s with | .node l' _ => l')) ∧
        ∃ seen', ExplSubtree.ValidListFrom I env ds atomIntr [] t.branches seen' :=
  by rfl

mutual
  /-- Every literal anywhere in a `ValidFrom` explanation subtree is true in `I`. -/
  theorem ExplSubtree.validFrom_all_literals_sat
      [DecidableEq Var] {α : Type w} [LinearOrder α]
      {I : Interpretation Sig} {env : Var → Sig.U} {ds : DefSystem Sig Var}
      {atomIntr : GroundAtom Sig → α}
      (t : ExplSubtree Sig) :
      ∀ {seen seen' : List (GroundLit Sig)},
        ExplSubtree.ValidFrom I env ds atomIntr seen t seen' →
        ∀ l ∈ t.literals, evalGroundLit I l = true := by
    intro seen seen' hv
    cases hv with
    | leaf _ l hsat _ =>
      intro l' hl'
      simp only [ExplSubtree.literals, List.flatMap_nil, List.mem_singleton] at hl'
      subst hl'; exact hsat
    | expand _ _ l φ E cs hsat _ _ _ _ hchildren =>
      intro l' hl'
      simp only [ExplSubtree.literals, List.mem_cons, List.mem_flatMap] at hl'
      rcases hl' with rfl | ⟨c, hc, hlc⟩
      · exact hsat
      · exact ExplSubtree.validListFrom_all_literals_sat cs hchildren c hc l' hlc

  /-- Every literal anywhere in a `ValidListFrom` list of subtrees is true in `I`. -/
  theorem ExplSubtree.validListFrom_all_literals_sat
      [DecidableEq Var] {α : Type w} [LinearOrder α]
      {I : Interpretation Sig} {env : Var → Sig.U} {ds : DefSystem Sig Var}
      {atomIntr : GroundAtom Sig → α}
      (cs : List (ExplSubtree Sig)) :
      ∀ {seen seen' : List (GroundLit Sig)},
        ExplSubtree.ValidListFrom I env ds atomIntr seen cs seen' →
        ∀ c ∈ cs, ∀ l ∈ c.literals, evalGroundLit I l = true := by
    intro seen seen' hv
    cases hv with
    | nil _ => intro c hc; cases hc
    | cons _ _ _ hd tl hhd htl =>
      intro c hc l hl
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hct
      · exact ExplSubtree.validFrom_all_literals_sat c hhd l hl
      · exact ExplSubtree.validListFrom_all_literals_sat tl htl c hct l hl
end

/-- Soundness of explanation subtrees: every literal anywhere in a valid subtree is true in `I`. -/
theorem ExplSubtree.valid_all_literals_sat
    [DecidableEq Var] {α : Type w} [LinearOrder α]
    {I : Interpretation Sig} {env : Var → Sig.U} {ds : DefSystem Sig Var}
    {atomIntr : GroundAtom Sig → α} {t : ExplSubtree Sig}
    (hv : ExplSubtree.Valid I env ds atomIntr t) :
    ∀ l ∈ t.literals, evalGroundLit I l = true := by
  rcases hv with ⟨_, h⟩
  exact ExplSubtree.validFrom_all_literals_sat t h

/-- Soundness of Phase-2 explanation trees: every literal occurring in a valid explanation tree is
true under `I`. -/
theorem ExplTree.valid_all_literals_sat
    [DecidableEq Var] {α : Type w} [LinearOrder α]
    {I : Interpretation Sig} {env : Var → Sig.U} {ds : DefSystem Sig Var}
    {atomIntr : GroundAtom Sig → α} {t : ExplTree Sig Var}
    (hv : ExplTree.Valid I env ds atomIntr t) :
    ∀ l ∈ t.literals, evalGroundLit I l = true := by
  rcases hv with ⟨_, _, _, _, _, hbranches⟩
  intro l hl
  simp only [ExplTree.literals, List.mem_flatMap] at hl
  rcases hl with ⟨b, hb, hlb⟩
  exact ExplSubtree.validListFrom_all_literals_sat t.branches hbranches b hb l hlb

end Papers.arxiv_2603_21788

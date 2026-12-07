module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Runge, Tabea Bordis, Alex Potanin,
   Thomas Thüm, Ina Schaefer, "Flexible Correct-by-Construction Programming", arXiv:2211.15261,
   https://arxiv.org/abs/2211.15261v2, DOI: https://doi.org/10.46298/lmcs-19(2:16)2023. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_15261.TraitFlatteningAndSoundness

/-!
# TraitCbC First-Order Specification Logic and `MaxE` / `MinE` Program Definitions

Formalizes the concrete first-order assertion language, deductive verification logic, semantic
domain model, and trait/class declarations for the running `MaxE` / `MinE` case study in
Sections 4.1--4.3 (Listings 5--10) of Runge, Bordis, Potanin, Thüm, and Schaefer
(*Flexible Correct-by-Construction Programming*, `arXiv:2211.15261`, LMCS 19(2:16), 2023).

## Main declarations

- `Papers.arxiv_2211_15261.ObjVal`, `Papers.arxiv_2211_15261.FOLFormula`,
  `Papers.arxiv_2211_15261.FOLProof`: semantic runtime object domain, first-order assertion
  language with de Bruijn quantified variables, and sound natural-deduction verification logic
  instantiating `Papers.arxiv_2211_15261.AssertionLogic` in Lean under standard Lean axioms.
- `Papers.arxiv_2211_15261.maxETrait1`, `Papers.arxiv_2211_15261.maxETrait2`,
  `Papers.arxiv_2211_15261.maxETrait3`, `Papers.arxiv_2211_15261.maxETrait4`,
  `Papers.arxiv_2211_15261.maxEClassBody`: the four traits and composed class `MaxE` of
  Listings 5--9.
- `Papers.arxiv_2211_15261.minETrait`, `Papers.arxiv_2211_15261.minEClassBody`: the `MinE`
  trait (`Listing 10`) and composed class `MinEClass = MinE + MaxETrait3` (`Section 4.1`)
  reusing `MaxETrait3`.
- `Papers.arxiv_2211_15261.maxEProgramDecls`, `Papers.arxiv_2211_15261.maxEFlatTable`: source
  declarations and flattened declaration table for the `MaxE` / `MinE` program.
- `Papers.arxiv_2211_15261.folProof_consistent`: consistency witness showing that
  `maxEFlatTable ⊢ top ⊨ (x = y)` is unprovable.
-/

public section

namespace Papers.arxiv_2211_15261

section FirstOrderSpecificationLogic

mutual
  /-- Decision procedure for syntactic equality of `TraitExprSyntax`. -/
  @[expose] def decEqTraitExpr : (a b : TraitExprSyntax) → Decidable (a = b)
    | .var x, .var y =>
        if h : x = y then isTrue (h ▸ rfl) else isFalse (fun h' ↦ by cases h'; exact h rfl)
    | .methodCall r₁ m₁ es₁, .methodCall r₂ m₂ es₂ =>
        match decEqTraitExpr r₁ r₂, decEq m₁ m₂, decEqTraitExprList es₁ es₂ with
        | isTrue hr, isTrue hm, isTrue hes => isTrue (by subst hr hm hes; rfl)
        | isFalse hr, _, _ => isFalse (fun h ↦ by cases h; exact hr rfl)
        | _, isFalse hm, _ => isFalse (fun h ↦ by cases h; exact hm rfl)
        | _, _, isFalse hes => isFalse (fun h ↦ by cases h; exact hes rfl)
    | .newObj c₁ es₁, .newObj c₂ es₂ =>
        match decEq c₁ c₂, decEqTraitExprList es₁ es₂ with
        | isTrue hc, isTrue hes => isTrue (by subst hc hes; rfl)
        | isFalse hc, _ => isFalse (fun h ↦ by cases h; exact hc rfl)
        | _, isFalse hes => isFalse (fun h ↦ by cases h; exact hes rfl)
    | .var _, .methodCall _ _ _ => isFalse (fun h ↦ by cases h)
    | .var _, .newObj _ _ => isFalse (fun h ↦ by cases h)
    | .methodCall _ _ _, .var _ => isFalse (fun h ↦ by cases h)
    | .methodCall _ _ _, .newObj _ _ => isFalse (fun h ↦ by cases h)
    | .newObj _ _, .var _ => isFalse (fun h ↦ by cases h)
    | .newObj _ _, .methodCall _ _ _ => isFalse (fun h ↦ by cases h)

  /-- Decision procedure for syntactic equality of `List TraitExprSyntax`. -/
  @[expose] def decEqTraitExprList : (a b : List TraitExprSyntax) → Decidable (a = b)
    | [], [] => isTrue rfl
    | _ :: _, [] => isFalse (fun h ↦ by cases h)
    | [], _ :: _ => isFalse (fun h ↦ by cases h)
    | x :: xs, y :: ys =>
        match decEqTraitExpr x y, decEqTraitExprList xs ys with
        | isTrue hx, isTrue hxs => isTrue (by subst hx hxs; rfl)
        | isFalse hx, _ => isFalse (fun h ↦ by cases h; exact hx rfl)
        | _, isFalse hxs => isFalse (fun h ↦ by cases h; exact hxs rfl)
end

/-- Decidable equality for `TraitExprSyntax`. -/
instance : DecidableEq TraitExprSyntax := decEqTraitExpr

/-- Decidable equality for `MethodDecl`. -/
instance {Formula : Type*} [DecidableEq Formula] : DecidableEq (MethodDecl Formula)
  | ⟨h₁, b₁⟩, ⟨h₂, b₂⟩ =>
      match decEq h₁ h₂, decEq b₁ b₂ with
      | isTrue hh, isTrue hb => isTrue (by subst hh hb; rfl)
      | isFalse hh, _ => isFalse (fun h ↦ by cases h; exact hh rfl)
      | _, isFalse hb => isFalse (fun h ↦ by cases h; exact hb rfl)

/-- Decidable equality for `TraitBody`. -/
instance {Formula : Type*} [DecidableEq Formula] : DecidableEq (TraitBody Formula)
  | ⟨i₁, is₁, ms₁⟩, ⟨i₂, is₂, ms₂⟩ =>
      match decEq i₁ i₂, decEq is₁ is₂, decEq ms₁ ms₂ with
      | isTrue hi, isTrue his, isTrue hms => isTrue (by subst hi his hms; rfl)
      | isFalse hi, _, _ => isFalse (fun h ↦ by cases h; exact hi rfl)
      | _, isFalse his, _ => isFalse (fun h ↦ by cases h; exact his rfl)
      | _, _, isFalse hms => isFalse (fun h ↦ by cases h; exact hms rfl)

/-- Semantic runtime object domain for the `MaxE` / `MinE` case study: Peano numbers (`Zero`,
`Succ`), non-empty lists (`SingleList`, `ConsList`), and trait/class instances. -/
inductive ObjVal : Type where
  /-- Natural number value `n`. -/
  | num : Nat → ObjVal
  /-- Non-empty list value `head :: tail`. -/
  | list : Nat → List Nat → ObjVal
  /-- Object instance of a user-defined trait or class `C`. -/
  | traitObj : ClassName → ObjVal
  deriving DecidableEq, Repr

/-- Dynamic class name of a semantic runtime object `ObjVal`. -/
@[expose] def ObjVal.dynamicClass : ObjVal → ClassName
  | .num 0 => ⟨"Zero"⟩
  | .num (_ + 1) => ⟨"Succ"⟩
  | .list _ [] => ⟨"SingleList"⟩
  | .list _ (_ :: _) => ⟨"ConsList"⟩
  | .traitObj C =>
      if C.val = "Zero" ∨ C.val = "Succ" ∨ C.val = "Num" ∨
          C.val = "SingleList" ∨ C.val = "ConsList" ∨ C.val = "List" then
        ⟨"Invalid"⟩
      else
        C

/-- Evaluates abstract zero-argument getters (`pred`, `element`, `tail`, `size`) on `ObjVal`. -/
@[expose] def ObjVal.evalGetter? : ObjVal → MethodName → Option ObjVal
  | .num (k + 1), "pred" => some (.num k)
  | .list h [], "element" => some (.num h)
  | .list _ [], "size" => some (.num 1)
  | .list h (_ :: _), "element" => some (.num h)
  | .list _ (h' :: t'), "tail" => some (.list h' t')
  | .list _ (_ :: t'), "size" => some (.num (2 + t'.length))
  | _, _ => none

@[simp, grind =]
theorem ObjVal.evalGetter?_succ_pred (k : Nat) :
    (ObjVal.num (k + 1)).evalGetter? "pred" = some (.num k) :=
  rfl

@[simp, grind =]
theorem ObjVal.evalGetter?_single_element (h : Nat) :
    (ObjVal.list h []).evalGetter? "element" = some (.num h) :=
  rfl

@[simp, grind =]
theorem ObjVal.evalGetter?_single_size (h : Nat) :
    (ObjVal.list h []).evalGetter? "size" = some (.num 1) :=
  rfl

@[simp, grind =]
theorem ObjVal.evalGetter?_cons_element (h h' : Nat) (t' : List Nat) :
    (ObjVal.list h (h' :: t')).evalGetter? "element" = some (.num h) :=
  rfl

@[simp, grind =]
theorem ObjVal.evalGetter?_cons_tail (h h' : Nat) (t' : List Nat) :
    (ObjVal.list h (h' :: t')).evalGetter? "tail" = some (.list h' t') :=
  rfl

@[simp, grind =]
theorem ObjVal.evalGetter?_cons_size (h h' : Nat) (t' : List Nat) :
    (ObjVal.list h (h' :: t')).evalGetter? "size" = some (.num (2 + t'.length)) :=
  rfl

/-- First-order specification formulas for `TraitCbC` contracts, separating program variable
names (`VarName`) from de Bruijn-indexed universally quantified domain values (`Nat`). -/
inductive FOLFormula : Type where
  /-- Logical truth `true`. -/
  | top : FOLFormula
  /-- Conjunction `P & Q`. -/
  | and : FOLFormula → FOLFormula → FOLFormula
  /-- Implication `P ==> Q`. -/
  | imp : FOLFormula → FOLFormula → FOLFormula
  /-- Disjunction `P | Q`. -/
  | or : FOLFormula → FOLFormula → FOLFormula
  /-- Dynamic type predicate `v : T`. -/
  | hasType : VarName → DeclName → FOLFormula
  /-- Program-variable equality `v₁ = v₂`. -/
  | varEq : VarName → VarName → FOLFormula
  /-- Getter equality `v.m() = y`. -/
  | getterEq : VarName → MethodName → VarName → FOLFormula
  /-- Positive natural number predicate `v > 0`. -/
  | numPos : VarName → FOLFormula
  /-- Non-empty list predicate `l.size() > 0`. -/
  | listSizePos : VarName → FOLFormula
  /-- Multi-element list predicate `l.size() > 1`. -/
  | listSizeGtOne : VarName → FOLFormula
  /-- Numeric comparison `v₁ >= v₂`. -/
  | geVar : VarName → VarName → FOLFormula
  /-- Numeric comparison `v₁ <= v₂`. -/
  | leVar : VarName → VarName → FOLFormula
  /-- Numeric comparison against bound variable `v >= nₖ`. -/
  | geBVar : VarName → Nat → FOLFormula
  /-- Numeric comparison against bound variable `v <= nₖ`. -/
  | leBVar : VarName → Nat → FOLFormula
  /-- List membership `l.contains(v)`. -/
  | containsVar : VarName → VarName → FOLFormula
  /-- List membership of bound variable `l.contains(nₖ)`. -/
  | containsBVar : VarName → Nat → FOLFormula
  /-- Tail membership `l.tail().contains(v)`. -/
  | tailContainsVar : VarName → VarName → FOLFormula
  /-- Tail membership of bound variable `l.tail().contains(nₖ)`. -/
  | tailContainsBVar : VarName → Nat → FOLFormula
  /-- Tail equality `r = l.tail()` on non-empty tails. -/
  | tailEq : VarName → VarName → FOLFormula
  /-- Universal quantification over natural numbers `∀ Num n, P(n)`. -/
  | forallNum : FOLFormula → FOLFormula
  deriving Repr

/-- Exposed boolean equality on `FOLFormula` for cross-module `DecidableEq` reduction. -/
@[expose] def FOLFormula.beq : FOLFormula → FOLFormula → Bool
  | .top, .top => true
  | .and p₁ q₁, .and p₂ q₂ => p₁.beq p₂ && q₁.beq q₂
  | .imp p₁ q₁, .imp p₂ q₂ => p₁.beq p₂ && q₁.beq q₂
  | .or p₁ q₁, .or p₂ q₂ => p₁.beq p₂ && q₁.beq q₂
  | .hasType v₁ t₁, .hasType v₂ t₂ => v₁ == v₂ && t₁ == t₂
  | .varEq a₁ b₁, .varEq a₂ b₂ => a₁ == a₂ && b₁ == b₂
  | .getterEq v₁ m₁ y₁, .getterEq v₂ m₂ y₂ => v₁ == v₂ && m₁ == m₂ && y₁ == y₂
  | .numPos v₁, .numPos v₂ => v₁ == v₂
  | .listSizePos v₁, .listSizePos v₂ => v₁ == v₂
  | .listSizeGtOne v₁, .listSizeGtOne v₂ => v₁ == v₂
  | .geVar a₁ b₁, .geVar a₂ b₂ => a₁ == a₂ && b₁ == b₂
  | .leVar a₁ b₁, .leVar a₂ b₂ => a₁ == a₂ && b₁ == b₂
  | .geBVar v₁ k₁, .geBVar v₂ k₂ => v₁ == v₂ && k₁ == k₂
  | .leBVar v₁ k₁, .leBVar v₂ k₂ => v₁ == v₂ && k₁ == k₂
  | .containsVar a₁ b₁, .containsVar a₂ b₂ => a₁ == a₂ && b₁ == b₂
  | .containsBVar v₁ k₁, .containsBVar v₂ k₂ => v₁ == v₂ && k₁ == k₂
  | .tailContainsVar a₁ b₁, .tailContainsVar a₂ b₂ => a₁ == a₂ && b₁ == b₂
  | .tailContainsBVar v₁ k₁, .tailContainsBVar v₂ k₂ => v₁ == v₂ && k₁ == k₂
  | .tailEq a₁ b₁, .tailEq a₂ b₂ => a₁ == a₂ && b₁ == b₂
  | .forallNum p₁, .forallNum p₂ => p₁.beq p₂
  | _, _ => false

theorem FOLFormula.beq_eq_true_iff :
    ∀ a b : FOLFormula, a.beq b = true ↔ a = b := by
  intro a
  induction a <;> intro b <;> cases b <;>
    simp [FOLFormula.beq, Bool.and_eq_true, beq_iff_eq, and_assoc, *]

/-- Exposed decidable equality for `FOLFormula`. -/
@[expose] def decEqFOLFormula (a b : FOLFormula) : Decidable (a = b) :=
  if h : a.beq b then isTrue ((FOLFormula.beq_eq_true_iff a b).1 h)
  else isFalse (fun heq ↦ h ((FOLFormula.beq_eq_true_iff a b).2 heq))

instance : DecidableEq FOLFormula := decEqFOLFormula

/-- Simultaneous capture-free renaming of program variables `VarName` in `FOLFormula`. -/
@[expose] def FOLFormula.rename (ρ : VarName → VarName) : FOLFormula → FOLFormula
  | .top => .top
  | .and P Q => .and (P.rename ρ) (Q.rename ρ)
  | .imp P Q => .imp (P.rename ρ) (Q.rename ρ)
  | .or P Q => .or (P.rename ρ) (Q.rename ρ)
  | .hasType v T => .hasType (ρ v) T
  | .varEq v₁ v₂ => .varEq (ρ v₁) (ρ v₂)
  | .getterEq v m y => .getterEq (ρ v) m (ρ y)
  | .numPos v => .numPos (ρ v)
  | .listSizePos v => .listSizePos (ρ v)
  | .listSizeGtOne v => .listSizeGtOne (ρ v)
  | .geVar v₁ v₂ => .geVar (ρ v₁) (ρ v₂)
  | .leVar v₁ v₂ => .leVar (ρ v₁) (ρ v₂)
  | .geBVar v k => .geBVar (ρ v) k
  | .leBVar v k => .leBVar (ρ v) k
  | .containsVar l v => .containsVar (ρ l) (ρ v)
  | .containsBVar l k => .containsBVar (ρ l) k
  | .tailContainsVar l v => .tailContainsVar (ρ l) (ρ v)
  | .tailContainsBVar l k => .tailContainsBVar (ρ l) k
  | .tailEq l r => .tailEq (ρ l) (ρ r)
  | .forallNum P => .forallNum (P.rename ρ)

/-- List of program variables occurring in a `FOLFormula`. -/
@[expose] def FOLFormula.vars : FOLFormula → List VarName
  | .top => []
  | .and P Q => P.vars ++ Q.vars
  | .imp P Q => P.vars ++ Q.vars
  | .or P Q => P.vars ++ Q.vars
  | .hasType v _ => [v]
  | .varEq v₁ v₂ => [v₁, v₂]
  | .getterEq v _ y => [v, y]
  | .numPos v => [v]
  | .listSizePos v => [v]
  | .listSizeGtOne v => [v]
  | .geVar v₁ v₂ => [v₁, v₂]
  | .leVar v₁ v₂ => [v₁, v₂]
  | .geBVar v _ => [v]
  | .leBVar v _ => [v]
  | .containsVar l v => [l, v]
  | .containsBVar l _ => [l]
  | .tailContainsVar l v => [l, v]
  | .tailContainsBVar l _ => [l]
  | .tailEq l r => [l, r]
  | .forallNum P => P.vars

private theorem FOLFormula.vars_rename (ρ : VarName → VarName) :
    ∀ P : FOLFormula, (P.rename ρ).vars = P.vars.map ρ
  | .top => rfl
  | .and P Q => by simp [FOLFormula.rename, FOLFormula.vars, vars_rename ρ P, vars_rename ρ Q]
  | .imp P Q => by simp [FOLFormula.rename, FOLFormula.vars, vars_rename ρ P, vars_rename ρ Q]
  | .or P Q => by simp [FOLFormula.rename, FOLFormula.vars, vars_rename ρ P, vars_rename ρ Q]
  | .hasType _ _ => rfl
  | .varEq _ _ => rfl
  | .getterEq _ _ _ => rfl
  | .numPos _ => rfl
  | .listSizePos _ => rfl
  | .listSizeGtOne _ => rfl
  | .geVar _ _ => rfl
  | .leVar _ _ => rfl
  | .geBVar _ _ => rfl
  | .leBVar _ _ => rfl
  | .containsVar _ _ => rfl
  | .containsBVar _ _ => rfl
  | .tailContainsVar _ _ => rfl
  | .tailContainsBVar _ _ => rfl
  | .tailEq _ _ => rfl
  | .forallNum P => vars_rename ρ P

private theorem FOLFormula.rename_comp (ρ₂ ρ₁ : VarName → VarName) :
    ∀ P : FOLFormula, (P.rename ρ₁).rename ρ₂ = P.rename (ρ₂ ∘ ρ₁)
  | .top => rfl
  | .and P Q => by
      simp [FOLFormula.rename, rename_comp ρ₂ ρ₁ P, rename_comp ρ₂ ρ₁ Q]
  | .imp P Q => by
      simp [FOLFormula.rename, rename_comp ρ₂ ρ₁ P, rename_comp ρ₂ ρ₁ Q]
  | .or P Q => by
      simp [FOLFormula.rename, rename_comp ρ₂ ρ₁ P, rename_comp ρ₂ ρ₁ Q]
  | .hasType _ _ => rfl
  | .varEq _ _ => rfl
  | .getterEq _ _ _ => rfl
  | .numPos _ => rfl
  | .listSizePos _ => rfl
  | .listSizeGtOne _ => rfl
  | .geVar _ _ => rfl
  | .leVar _ _ => rfl
  | .geBVar _ _ => rfl
  | .leBVar _ _ => rfl
  | .containsVar _ _ => rfl
  | .containsBVar _ _ => rfl
  | .tailContainsVar _ _ => rfl
  | .tailContainsBVar _ _ => rfl
  | .tailEq _ _ => rfl
  | .forallNum P => congrArg FOLFormula.forallNum (rename_comp ρ₂ ρ₁ P)

private theorem FOLFormula.rename_id : ∀ P : FOLFormula, P.rename id = P
  | .top => rfl
  | .and P Q => by simp [FOLFormula.rename, rename_id P, rename_id Q]
  | .imp P Q => by simp [FOLFormula.rename, rename_id P, rename_id Q]
  | .or P Q => by simp [FOLFormula.rename, rename_id P, rename_id Q]
  | .hasType _ _ => rfl
  | .varEq _ _ => rfl
  | .getterEq _ _ _ => rfl
  | .numPos _ => rfl
  | .listSizePos _ => rfl
  | .listSizeGtOne _ => rfl
  | .geVar _ _ => rfl
  | .leVar _ _ => rfl
  | .geBVar _ _ => rfl
  | .leBVar _ _ => rfl
  | .containsVar _ _ => rfl
  | .containsBVar _ _ => rfl
  | .tailContainsVar _ _ => rfl
  | .tailContainsBVar _ _ => rfl
  | .tailEq _ _ => rfl
  | .forallNum P => congrArg FOLFormula.forallNum (rename_id P)

private theorem FOLFormula.rename_congr_vars {ρ₁ ρ₂ : VarName → VarName} :
    ∀ P : FOLFormula, (∀ v ∈ P.vars, ρ₁ v = ρ₂ v) → P.rename ρ₁ = P.rename ρ₂
  | .top, _ => rfl
  | .and P Q, h => by
      simp only [FOLFormula.rename]
      exact congrArg₂ FOLFormula.and
        (rename_congr_vars P (fun v hv ↦ h v (List.mem_append_left _ hv)))
        (rename_congr_vars Q (fun v hv ↦ h v (List.mem_append_right _ hv)))
  | .imp P Q, h => by
      simp only [FOLFormula.rename]
      exact congrArg₂ FOLFormula.imp
        (rename_congr_vars P (fun v hv ↦ h v (List.mem_append_left _ hv)))
        (rename_congr_vars Q (fun v hv ↦ h v (List.mem_append_right _ hv)))
  | .or P Q, h => by
      simp only [FOLFormula.rename]
      exact congrArg₂ FOLFormula.or
        (rename_congr_vars P (fun v hv ↦ h v (List.mem_append_left _ hv)))
        (rename_congr_vars Q (fun v hv ↦ h v (List.mem_append_right _ hv)))
  | .hasType v T, h => by
      simp only [FOLFormula.rename, h v List.mem_cons_self]
  | .varEq v₁ v₂, h => by
      simp only [FOLFormula.rename, h v₁ List.mem_cons_self,
        h v₂ (List.mem_cons_of_mem _ List.mem_cons_self)]
  | .getterEq v m y, h => by
      simp only [FOLFormula.rename, h v List.mem_cons_self,
        h y (List.mem_cons_of_mem _ List.mem_cons_self)]
  | .numPos v, h => by
      simp only [FOLFormula.rename, h v List.mem_cons_self]
  | .listSizePos v, h => by
      simp only [FOLFormula.rename, h v List.mem_cons_self]
  | .listSizeGtOne v, h => by
      simp only [FOLFormula.rename, h v List.mem_cons_self]
  | .geVar v₁ v₂, h => by
      simp only [FOLFormula.rename, h v₁ List.mem_cons_self,
        h v₂ (List.mem_cons_of_mem _ List.mem_cons_self)]
  | .leVar v₁ v₂, h => by
      simp only [FOLFormula.rename, h v₁ List.mem_cons_self,
        h v₂ (List.mem_cons_of_mem _ List.mem_cons_self)]
  | .geBVar v k, h => by
      simp only [FOLFormula.rename, h v List.mem_cons_self]
  | .leBVar v k, h => by
      simp only [FOLFormula.rename, h v List.mem_cons_self]
  | .containsVar l v, h => by
      simp only [FOLFormula.rename, h l List.mem_cons_self,
        h v (List.mem_cons_of_mem _ List.mem_cons_self)]
  | .containsBVar l k, h => by
      simp only [FOLFormula.rename, h l List.mem_cons_self]
  | .tailContainsVar l v, h => by
      simp only [FOLFormula.rename, h l List.mem_cons_self,
        h v (List.mem_cons_of_mem _ List.mem_cons_self)]
  | .tailContainsBVar l k, h => by
      simp only [FOLFormula.rename, h l List.mem_cons_self]
  | .tailEq l r, h => by
      simp only [FOLFormula.rename, h l List.mem_cons_self,
        h r (List.mem_cons_of_mem _ List.mem_cons_self)]
  | .forallNum P, h => congrArg FOLFormula.forallNum (rename_congr_vars P h)

/-- Canonical `AssertionSyntax` instance for `FOLFormula`. -/
instance : AssertionSyntax FOLFormula where
  top := .top
  and := .and
  imp := .imp
  hasType := .hasType
  varEq := .varEq
  getterEq := .getterEq
  rename := FOLFormula.rename
  vars := FOLFormula.vars

/-- Tarskian truth evaluation of `FOLFormula` relative to type interpretation `ty`, bound `Nat`
stack `benv`, and program-variable environment `env`. -/
@[expose] def FOLFormula.semEval (ty : DeclName → ObjVal → Prop)
    (benv : List Nat) (env : VarName → ObjVal) : FOLFormula → Prop
  | .top => True
  | .and P Q => P.semEval ty benv env ∧ Q.semEval ty benv env
  | .imp P Q => P.semEval ty benv env → Q.semEval ty benv env
  | .or P Q => P.semEval ty benv env ∨ Q.semEval ty benv env
  | .hasType v T => ty T (env v)
  | .varEq v₁ v₂ => env v₁ = env v₂
  | .getterEq v m y => (env v).evalGetter? m = some (env y)
  | .numPos v => ∃ k : Nat, env v = .num (k + 1)
  | .listSizePos v => ∃ h : Nat, ∃ t : List Nat, env v = .list h t
  | .listSizeGtOne v => ∃ h h' : Nat, ∃ t' : List Nat, env v = .list h (h' :: t')
  | .geVar v₁ v₂ => ∃ a b : Nat, env v₁ = .num a ∧ env v₂ = .num b ∧ a ≥ b
  | .leVar v₁ v₂ => ∃ a b : Nat, env v₁ = .num a ∧ env v₂ = .num b ∧ a ≤ b
  | .geBVar v k => ∃ a b : Nat, env v = .num a ∧ benv[k]? = some b ∧ a ≥ b
  | .leBVar v k => ∃ a b : Nat, env v = .num a ∧ benv[k]? = some b ∧ a ≤ b
  | .containsVar l v => ∃ h t a, env l = .list h t ∧ env v = .num a ∧ a ∈ h :: t
  | .containsBVar l k => ∃ h t a, env l = .list h t ∧ benv[k]? = some a ∧ a ∈ h :: t
  | .tailContainsVar l v => ∃ h t a, env l = .list h t ∧ env v = .num a ∧ a ∈ t
  | .tailContainsBVar l k => ∃ h t a, env l = .list h t ∧ benv[k]? = some a ∧ a ∈ t
  | .tailEq l r => ∃ h h' : Nat, ∃ t' : List Nat,
      env l = .list h (h' :: t') ∧ env r = .list h' t'
  | .forallNum P => ∀ n : Nat, P.semEval ty (n :: benv) env

private theorem FOLFormula.semEval_rename (ty : DeclName → ObjVal → Prop)
    (ρ : VarName → VarName) :
    ∀ (P : FOLFormula) (benv : List Nat) (env : VarName → ObjVal),
      (P.rename ρ).semEval ty benv env ↔ P.semEval ty benv (env ∘ ρ)
  | .top, _, _ => Iff.rfl
  | .and P Q, benv, env =>
      and_congr (semEval_rename ty ρ P benv env) (semEval_rename ty ρ Q benv env)
  | .imp P Q, benv, env =>
      imp_congr (semEval_rename ty ρ P benv env) (semEval_rename ty ρ Q benv env)
  | .or P Q, benv, env =>
      or_congr (semEval_rename ty ρ P benv env) (semEval_rename ty ρ Q benv env)
  | .hasType _ _, _, _ => Iff.rfl
  | .varEq _ _, _, _ => Iff.rfl
  | .getterEq _ _ _, _, _ => Iff.rfl
  | .numPos _, _, _ => Iff.rfl
  | .listSizePos _, _, _ => Iff.rfl
  | .listSizeGtOne _, _, _ => Iff.rfl
  | .geVar _ _, _, _ => Iff.rfl
  | .leVar _ _, _, _ => Iff.rfl
  | .geBVar _ _, _, _ => Iff.rfl
  | .leBVar _ _, _, _ => Iff.rfl
  | .containsVar _ _, _, _ => Iff.rfl
  | .containsBVar _ _, _, _ => Iff.rfl
  | .tailContainsVar _ _, _, _ => Iff.rfl
  | .tailContainsBVar _ _, _, _ => Iff.rfl
  | .tailEq _ _, _, _ => Iff.rfl
  | .forallNum P, benv, env =>
      forall_congr' fun n ↦ semEval_rename ty ρ P (n :: benv) env

/-- Marker interface distinguishing `Zero`. -/
@[expose] def cZeroTag : ClassName := ⟨"ZeroTag"⟩
/-- Marker interface distinguishing `Succ`. -/
@[expose] def cSuccTag : ClassName := ⟨"SuccTag"⟩
/-- Marker interface distinguishing `SingleList`. -/
@[expose] def cSingleTag : ClassName := ⟨"SingleTag"⟩
/-- Marker interface distinguishing `ConsList`. -/
@[expose] def cConsTag : ClassName := ⟨"ConsTag"⟩
/-- Concrete class `Zero` representing `0 : Nat`. -/
@[expose] def cZero : ClassName := ⟨"Zero"⟩
/-- Concrete class `Succ` representing `n + 1 : Nat`. -/
@[expose] def cSucc : ClassName := ⟨"Succ"⟩
/-- Interface `Num` for natural numbers. -/
@[expose] def cNum : ClassName := ⟨"Num"⟩
/-- Concrete class `SingleList` representing singleton lists `[a]`. -/
@[expose] def cSingleList : ClassName := ⟨"SingleList"⟩
/-- Concrete class `ConsList` representing non-empty cons lists `a :: b :: bs`. -/
@[expose] def cConsList : ClassName := ⟨"ConsList"⟩
/-- Interface `List` for non-empty lists. -/
@[expose] def cList : ClassName := ⟨"List"⟩
/-- Handler interface exposing `accessHead` and `maxTail` to `List.foldMax`. -/
@[expose] def cMaxHandler : ClassName := ⟨"MaxHandler"⟩
/-- Handler interface exposing `accessHead` and `minElement` to `List.foldMin`. -/
@[expose] def cMinHandler : ClassName := ⟨"MinHandler"⟩
/-- Composed target class `MaxE` (`Listing 9`). -/
@[expose] def cMaxE : ClassName := ⟨"MaxE"⟩
/-- Composed target class `MinEClass` (`Section 4.1`). -/
@[expose] def cMinE : ClassName := ⟨"MinEClass"⟩

/-- Trait name `MaxETrait1` (`Listing 5`). -/
@[expose] def tMax1 : TraitName := ⟨"MaxETrait1"⟩
/-- Trait name `MaxETrait2` (`Listing 6`). -/
@[expose] def tMax2 : TraitName := ⟨"MaxETrait2"⟩
/-- Trait name `MaxETrait3` (`Listing 7`). -/
@[expose] def tMax3 : TraitName := ⟨"MaxETrait3"⟩
/-- Trait name `MaxETrait4` (`Listing 8`). -/
@[expose] def tMax4 : TraitName := ⟨"MaxETrait4"⟩
/-- Trait name `MinE` (`Listing 10`). -/
@[expose] def tMin : TraitName := ⟨"MinE"⟩

/-- Domain invariant satisfied by any valid `ObjVal` type interpretation of the `MaxE`/`MinE`
hierarchy. -/
@[expose] def ValidDomainTy (ty : DeclName → ObjVal → Prop) : Prop :=
  (∀ x, ty (Sum.inr cZero) x → x = .num 0) ∧
  (∀ x, ty (Sum.inr cSucc) x → ∃ k, x = .num (k + 1)) ∧
  (∀ x, ty (Sum.inr cNum) x → ∃ n, x = .num n) ∧
  (∀ x, ty (Sum.inr cSingleList) x → ∃ a, x = .list a []) ∧
  (∀ x, ty (Sum.inr cConsList) x → ∃ a b bs, x = .list a (b :: bs)) ∧
  (∀ x, ty (Sum.inr cList) x → ∃ a t, x = .list a t)

mutual
  /-- Witness that some method in `ms₁` refines `m₂` under `FOLProof Ds` (modulo parameter
  α-renaming per `def:mplus`). -/
  inductive FOLMethodIn (Ds : DeclTable FOLFormula) :
      MethodDecl FOLFormula → List (MethodDecl FOLFormula) → Prop where
    /-- Head of `ms₁` refines `m₂`. -/
    | head (m₁ m₂ : MethodDecl FOLFormula) (ms₁ : List (MethodDecl FOLFormula)) :
        m₂.header.name = m₁.header.name →
        m₂.header.retType = m₁.header.retType →
        m₂.header.paramTypes = m₁.header.paramTypes →
        (∀ (ws : List VarName),
          ws.length = m₂.header.params.length →
          ws.Nodup →
          (∀ w ∈ ws, w ≠ thisVar ∧ w ≠ resultVar ∧
            w ∉ FOLFormula.vars m₂.header.spec.pre ∧
            w ∉ FOLFormula.vars m₂.header.spec.post ∧
            w ∉ FOLFormula.vars m₁.header.spec.pre ∧
            w ∉ FOLFormula.vars m₁.header.spec.post) →
          FOLProof Ds
            (m₂.header.spec.pre.rename (paramRenameMap m₂.header.params ws))
            (m₁.header.spec.pre.rename (paramRenameMap m₁.header.params ws))) →
        (∀ (ws : List VarName),
          ws.length = m₂.header.params.length →
          ws.Nodup →
          (∀ w ∈ ws, w ≠ thisVar ∧ w ≠ resultVar ∧
            w ∉ FOLFormula.vars m₂.header.spec.pre ∧
            w ∉ FOLFormula.vars m₂.header.spec.post ∧
            w ∉ FOLFormula.vars m₁.header.spec.pre ∧
            w ∉ FOLFormula.vars m₁.header.spec.post) →
          FOLProof Ds
            (m₁.header.spec.post.rename (paramRenameMap m₁.header.params ws))
            (m₂.header.spec.post.rename (paramRenameMap m₂.header.params ws))) →
        FOLMethodIn Ds m₂ (m₁ :: ms₁)
    /-- Tail of `ms₁` refines `m₂`. -/
    | tail (m₁ m₂ : MethodDecl FOLFormula) (ms₁ : List (MethodDecl FOLFormula)) :
        FOLMethodIn Ds m₂ ms₁ →
        FOLMethodIn Ds m₂ (m₁ :: ms₁)

  /-- Witness that every method in `ms₂` is refined by a method in `ms₁` under `FOLProof Ds`. -/
  inductive FOLMethodsRefine (Ds : DeclTable FOLFormula) :
      List (MethodDecl FOLFormula) → List (MethodDecl FOLFormula) → Prop where
    /-- Empty target method list. -/
    | nil (ms₁ : List (MethodDecl FOLFormula)) : FOLMethodsRefine Ds ms₁ []
    /-- Head of `ms₂` refined in `ms₁` and tail refined recursively. -/
    | cons (m₂ : MethodDecl FOLFormula) (ms₁ ms₂ : List (MethodDecl FOLFormula)) :
        FOLMethodIn Ds m₂ ms₁ →
        FOLMethodsRefine Ds ms₁ ms₂ →
        FOLMethodsRefine Ds ms₁ (m₂ :: ms₂)

  /-- Internal subtype closure of the first-order specification model combining nominal `InstanceOf`
  with behavioral body refinement (`RefinesBody`) for `entails_hasType_of_refinesBody`. -/
  inductive FOLSub (Ds : DeclTable FOLFormula) : DeclName → DeclName → Prop where
    /-- Reflexivity `T ⊑ T`. -/
    | refl (T : DeclName) : FOLSub Ds T T
    /-- Transitivity `T₁ ⊑ T₂ → T₂ ⊑ T₃ → T₁ ⊑ T₃`. -/
    | trans {T₁ T₂ T₃ : DeclName} :
        FOLSub Ds T₁ T₂ → FOLSub Ds T₂ T₃ → FOLSub Ds T₁ T₃
    /-- Interface implementation `T ⊑ C`. -/
    | iface {T : DeclName} {b : TraitBody FOLFormula} {C : ClassName} :
        Ds.lookupBody? T = some b → C ∈ b.interfaces → FOLSub Ds T (Sum.inr C)
    /-- Behavioral body refinement `T₁ ⊑ T₂` (used internally for `RefinesBody` transfer). -/
    | refine {T₁ T₂ : DeclName} {b₁ b₂ : TraitBody FOLFormula} :
        Ds.lookupBody? T₁ = some b₁ → Ds.lookupBody? T₂ = some b₂ →
        b₂.interfaces.all (fun c ↦ b₁.interfaces.contains c) = true →
        FOLMethodsRefine Ds b₁.methods b₂.methods →
        FOLSub Ds T₁ T₂

  /-- Natural deduction proof system `Ds ⊢ P ⊨ Q` for `FOLFormula`. -/
  inductive FOLProof (Ds : DeclTable FOLFormula) : FOLFormula → FOLFormula → Prop where
    /-- Reflexivity `P ⊨ P`. -/
    | refl (P : FOLFormula) : FOLProof Ds P P
    /-- Transitivity `P ⊨ Q → Q ⊨ R → P ⊨ R`. -/
    | trans {P Q R : FOLFormula} :
        FOLProof Ds P Q → FOLProof Ds Q R → FOLProof Ds P R
    /-- Truth introduction `P ⊨ true`. -/
    | top (P : FOLFormula) : FOLProof Ds P .top
    /-- Conjunction introduction. -/
    | andIntro {P Q R : FOLFormula} :
        FOLProof Ds P Q → FOLProof Ds P R → FOLProof Ds P (.and Q R)
    /-- Left conjunction projection. -/
    | andLeft (P Q : FOLFormula) : FOLProof Ds (.and P Q) P
    /-- Right conjunction projection. -/
    | andRight (P Q : FOLFormula) : FOLProof Ds (.and P Q) Q
    /-- Implication introduction (deduction theorem). -/
    | impIntro {P Q R : FOLFormula} :
        FOLProof Ds (.and P Q) R → FOLProof Ds P (.imp Q R)
    /-- Implication elimination (modus ponens). -/
    | impElim {P Q R : FOLFormula} :
        FOLProof Ds P (.imp Q R) → FOLProof Ds (.and P Q) R
    /-- Variable-renaming congruence. -/
    | rename (ρ : VarName → VarName) {P Q : FOLFormula} :
        FOLProof Ds P Q → FOLProof Ds (P.rename ρ) (Q.rename ρ)
    /-- Subtyping monotonicity for `hasType`. -/
    | subType {T₁ T₂ : DeclName} (v : VarName) :
        FOLSub Ds T₁ T₂ → FOLProof Ds (.hasType v T₁) (.hasType v T₂)
    /-- Semantic first-order validity over all valid domain interpretations. -/
    | semValid (P Q : FOLFormula) :
        (∀ ty : DeclName → ObjVal → Prop, ValidDomainTy ty →
          ∀ benv env, P.semEval ty benv env → Q.semEval ty benv env) →
        FOLProof Ds P Q
end

/-- Canonical `AssertionEntails` instance for `FOLFormula`. -/
instance : AssertionEntails FOLFormula where
  entailsSet Ds := { p | FOLProof Ds p.1 p.2 }

private theorem folMethodIn_of_mem {Ds : DeclTable FOLFormula}
    {m_sub m_sup : MethodDecl FOLFormula} :
    ∀ {ms_sub : List (MethodDecl FOLFormula)},
      m_sub ∈ ms_sub → RefinesMethod Ds m_sup m_sub → FOLMethodIn Ds m_sup ms_sub
  | _ :: _, .head _, ⟨hn, hr, hp, hspec⟩ =>
      FOLMethodIn.head _ _ _ hn hr hp
        (fun ws hlen hnd hdisj ↦ (hspec ws hlen hnd hdisj).1)
        (fun ws hlen hnd hdisj ↦ (hspec ws hlen hnd hdisj).2)
  | _ :: _, .tail _ hm, href =>
      FOLMethodIn.tail _ _ _ (folMethodIn_of_mem hm href)

private theorem folMethodsRefine_of_forall {Ds : DeclTable FOLFormula}
    {ms_sub : List (MethodDecl FOLFormula)} :
    ∀ {ms_sup : List (MethodDecl FOLFormula)},
      (∀ m_sup ∈ ms_sup, ∃ m_sub ∈ ms_sub, RefinesMethod Ds m_sup m_sub) →
      FOLMethodsRefine Ds ms_sub ms_sup
  | [], _ => FOLMethodsRefine.nil ms_sub
  | m_sup :: ms_sup, hall =>
      Exists.elim (hall m_sup List.mem_cons_self) fun _ ⟨hm_sub, href⟩ ↦
        FOLMethodsRefine.cons m_sup ms_sub ms_sup (folMethodIn_of_mem hm_sub href)
          (folMethodsRefine_of_forall (fun m hm ↦ hall m (List.mem_cons_of_mem _ hm)))

/-- Translates semantic subtyping `InstanceOf Ds T₁ T₂` into `FOLSub Ds T₁ T₂`. -/
theorem instanceOf_imp_folSub {Ds : DeclTable FOLFormula} {T₁ T₂ : DeclName}
    (h : InstanceOf Ds T₁ T₂) : FOLSub Ds T₁ T₂ := by
  induction h with
  | refl T => exact FOLSub.refl T
  | trans _ _ ih₁ ih₂ => exact FOLSub.trans ih₁ ih₂
  | iface hlook hmem => exact FOLSub.iface hlook hmem

/-- Canonical `AssertionLogic` instance for `FOLFormula`, proved under standard Lean axioms.
-/
instance : AssertionLogic FOLFormula where
  entails_refl _ P := FOLProof.refl P
  entails_trans := FOLProof.trans
  entails_top _ P := FOLProof.top P
  entails_and_intro := FOLProof.andIntro
  entails_and_left _ P Q := FOLProof.andLeft P Q
  entails_and_right _ P Q := FOLProof.andRight P Q
  entails_imp_iff _ _ _ _ := ⟨FOLProof.impIntro, FOLProof.impElim⟩
  rename_top _ := rfl
  rename_and _ _ _ := rfl
  rename_imp _ _ _ := rfl
  rename_hasType _ _ _ := rfl
  rename_varEq _ _ _ := rfl
  rename_getterEq _ _ _ _ := rfl
  rename_comp ρ₂ ρ₁ P := by exact FOLFormula.rename_comp ρ₂ ρ₁ P
  rename_id P := by exact FOLFormula.rename_id P
  rename_congr_vars h := by exact FOLFormula.rename_congr_vars _ h
  entails_rename {_} ρ {_ _} := FOLProof.rename ρ
  entails_hasType_of_instanceOf h := FOLProof.subType _ (instanceOf_imp_folSub h)
  entails_hasType_of_refinesBody hlook₁ hlook₂ href := by
    exact FOLProof.subType _ (FOLSub.refine hlook₁ hlook₂
      (List.all_eq_true.2 (fun c hc ↦ List.elem_iff.2 (href.1 c hc)))
      (folMethodsRefine_of_forall href.2))
  vars_top w := by simp [AssertionSyntax.vars, AssertionSyntax.top, FOLFormula.vars]
  vars_and P Q w := by simp [AssertionSyntax.vars, AssertionSyntax.and, FOLFormula.vars]
  vars_imp P Q w := by simp [AssertionSyntax.vars, AssertionSyntax.imp, FOLFormula.vars]
  vars_hasType v T w := by simp [AssertionSyntax.vars, AssertionSyntax.hasType, FOLFormula.vars]
  vars_varEq v₁ v₂ w := by simp [AssertionSyntax.vars, AssertionSyntax.varEq, FOLFormula.vars]
  vars_getterEq v m y w := by
    simp [AssertionSyntax.vars, AssertionSyntax.getterEq, FOLFormula.vars]
  vars_rename ρ P w := by
    change w ∈ (P.rename ρ).vars ↔ ∃ u ∈ P.vars, ρ u = w
    rw [FOLFormula.vars_rename]
    exact List.mem_map

end FirstOrderSpecificationLogic

section MaxEAndMinEProgram

/-- Pairwise maximum/minimum postcondition on `result` relative to `v₁` and `v₂`. -/
@[expose] def orderSpec (isMax : Bool) (v₁ v₂ : VarName) : FOLFormula :=
  .and (.or (.varEq "result" v₁) (.varEq "result" v₂))
    (if isMax then .and (.geVar "result" v₁) (.geVar "result" v₂)
     else .and (.leVar "result" v₁) (.leVar "result" v₂))

/-- Extremal-element postcondition on `listVar` (or `listVar.tail()`). -/
@[expose] def extListPost (listVar : VarName) (isMax isTail : Bool) : FOLFormula :=
  let memRes :=
    if isTail then .tailContainsVar listVar "result" else .containsVar listVar "result"
  let memBVar :=
    if isTail then .tailContainsBVar listVar 0 else .containsBVar listVar 0
  let cmpBVar := if isMax then .geBVar "result" 0 else .leBVar "result" 0
  .and memRes (.forallNum (.imp memBVar cmpBVar))

/-- Helper constructing a `MethodHeader FOLFormula`. -/
@[expose] def mkHeader (pre post : FOLFormula) (ret : ClassName) (m : MethodName)
    (params : List ParamDecl) : MethodHeader FOLFormula :=
  { spec := { pre := pre, post := post }, retType := ret, name := m, params := params }

@[simp, grind =]
theorem mkHeader_params (pre post : FOLFormula) (ret : ClassName) (m : MethodName)
    (params : List ParamDecl) :
    (mkHeader pre post ret m params).params = params :=
  rfl

/-- Header of `pred()`. -/
@[expose] def mhPred : MethodHeader FOLFormula :=
  mkHeader .top (.getterEq thisVar "pred" resultVar) cNum "pred" []

@[simp]
theorem mhPred_params : mhPred.params = [] :=
  rfl

/-- Header of `maxWith(Num other)`. -/
@[expose] def mhMaxWith : MethodHeader FOLFormula :=
  mkHeader .top (orderSpec true thisVar "other") cNum "maxWith" [⟨cNum, "other"⟩]

@[simp]
theorem mhMaxWith_params : mhMaxWith.params = [⟨cNum, "other"⟩] :=
  rfl

/-- Header of `maxWithSucc(Succ s)`. -/
@[expose] def mhMaxWithSucc : MethodHeader FOLFormula :=
  mkHeader (.numPos "s") (orderSpec true thisVar "s") cNum "maxWithSucc" [⟨cSucc, "s"⟩]

@[simp]
theorem mhMaxWithSucc_params : mhMaxWithSucc.params = [⟨cSucc, "s"⟩] :=
  rfl

/-- Header of `minWith(Num other)`. -/
@[expose] def mhMinWith : MethodHeader FOLFormula :=
  mkHeader .top (orderSpec false thisVar "other") cNum "minWith" [⟨cNum, "other"⟩]

@[simp]
theorem mhMinWith_params : mhMinWith.params = [⟨cNum, "other"⟩] :=
  rfl

/-- Header of `minWithSucc(Succ s)`. -/
@[expose] def mhMinWithSucc : MethodHeader FOLFormula :=
  mkHeader (.numPos "s") (orderSpec false thisVar "s") cNum "minWithSucc" [⟨cSucc, "s"⟩]

@[simp]
theorem mhMinWithSucc_params : mhMinWithSucc.params = [⟨cSucc, "s"⟩] :=
  rfl

/-- Header of `size()`. -/
@[expose] def mhSize : MethodHeader FOLFormula :=
  mkHeader .top (.getterEq thisVar "size" resultVar) cNum "size" []

@[simp]
theorem mhSize_params : mhSize.params = [] :=
  rfl

/-- Interface header of `element()`. -/
@[expose] def mhElemIface : MethodHeader FOLFormula :=
  mkHeader (.listSizePos thisVar) (.getterEq thisVar "element" resultVar) cNum "element" []

@[simp]
theorem mhElemIface_params : mhElemIface.params = [] :=
  rfl

/-- Getter header of `element()`. -/
@[expose] def mhElemGetter : MethodHeader FOLFormula :=
  mkHeader .top (.getterEq thisVar "element" resultVar) cNum "element" []

@[simp]
theorem mhElemGetter_params : mhElemGetter.params = [] :=
  rfl

/-- Interface header of `tail()`. -/
@[expose] def mhTailIface : MethodHeader FOLFormula :=
  mkHeader (.listSizeGtOne thisVar) (.tailEq thisVar resultVar) cList "tail" []

@[simp]
theorem mhTailIface_params : mhTailIface.params = [] :=
  rfl

/-- Getter header of `tail()`. -/
@[expose] def mhTailGetter : MethodHeader FOLFormula :=
  mkHeader .top (.tailEq thisVar resultVar) cList "tail" []

@[simp]
theorem mhTailGetter_params : mhTailGetter.params = [] :=
  rfl

/-- Header of `foldMax(MaxHandler h)`. -/
@[expose] def mhFoldMax : MethodHeader FOLFormula :=
  mkHeader (.listSizePos thisVar) (extListPost thisVar true false)
    cNum "foldMax" [⟨cMaxHandler, "h"⟩]

@[simp]
theorem mhFoldMax_params : mhFoldMax.params = [⟨cMaxHandler, "h"⟩] :=
  rfl

/-- Header of `foldMin(MinHandler h)`. -/
@[expose] def mhFoldMin : MethodHeader FOLFormula :=
  mkHeader (.listSizePos thisVar) (extListPost thisVar false false)
    cNum "foldMin" [⟨cMinHandler, "h"⟩]

@[simp]
theorem mhFoldMin_params : mhFoldMin.params = [⟨cMinHandler, "h"⟩] :=
  rfl

/-- Header of `maxElement(List list)` (`Listing 5`). -/
@[expose] def mhMaxElement : MethodHeader FOLFormula :=
  mkHeader (.listSizePos "list") (extListPost "list" true false)
    cNum "maxElement" [⟨cList, "list"⟩]

@[simp]
theorem mhMaxElement_params : mhMaxElement.params = [⟨cList, "list"⟩] :=
  rfl

/-- Header of `minElement(List list)` (`Listing 10`). -/
@[expose] def mhMinElement : MethodHeader FOLFormula :=
  mkHeader (.listSizePos "list") (extListPost "list" false false)
    cNum "minElement" [⟨cList, "list"⟩]

@[simp]
theorem mhMinElement_params : mhMinElement.params = [⟨cList, "list"⟩] :=
  rfl

/-- Header of `accessHead(List list)` (`Listings 6, 7, 10`). -/
@[expose] def mhAccessHead : MethodHeader FOLFormula :=
  mkHeader (.listSizePos "list") (.getterEq "list" "element" resultVar)
    cNum "accessHead" [⟨cList, "list"⟩]

@[simp]
theorem mhAccessHead_params : mhAccessHead.params = [⟨cList, "list"⟩] :=
  rfl

@[simp]
theorem mhAccessHead_name : mhAccessHead.name = "accessHead" :=
  rfl

/-- Header of `maxTail(List list)` (`Listings 6, 8`). -/
@[expose] def mhMaxTail : MethodHeader FOLFormula :=
  mkHeader (.listSizeGtOne "list") (extListPost "list" true true)
    cNum "maxTail" [⟨cList, "list"⟩]

@[simp]
theorem mhMaxTail_params : mhMaxTail.params = [⟨cList, "list"⟩] :=
  rfl

/-- Helper constructing a tagged marker interface body. -/
@[expose] def mkTagIface (m : MethodName) : TraitBody FOLFormula :=
  { isInterface := true
    interfaces := []
    methods := [⟨mkHeader .top .top cNum m [], none⟩] }

/-- Body of `ZeroTag` interface. -/
@[expose] def bZeroTag : TraitBody FOLFormula := mkTagIface "zeroTag"
/-- Body of `SuccTag` interface. -/
@[expose] def bSuccTag : TraitBody FOLFormula := mkTagIface "succTag"
/-- Body of `SingleTag` interface. -/
@[expose] def bSingleTag : TraitBody FOLFormula := mkTagIface "singleTag"
/-- Body of `ConsTag` interface. -/
@[expose] def bConsTag : TraitBody FOLFormula := mkTagIface "consTag"

/-- Body of `Num` interface. -/
@[expose] def bNum : TraitBody FOLFormula :=
  { isInterface := true
    interfaces := []
    methods :=
      [ ⟨mhMaxWith, none⟩, ⟨mhMaxWithSucc, none⟩, ⟨mhMinWith, none⟩, ⟨mhMinWithSucc, none⟩ ] }

theorem bNum_methods :
    bNum.methods =
      [ ⟨mhMaxWith, none⟩, ⟨mhMaxWithSucc, none⟩, ⟨mhMinWith, none⟩, ⟨mhMinWithSucc, none⟩ ] :=
  rfl

/-- Body of `Zero` class. -/
@[expose] def bZero : TraitBody FOLFormula :=
  { isInterface := false
    interfaces := [cNum, cZeroTag]
    methods :=
      [ ⟨mhMaxWith, some (.var "other")⟩,
        ⟨mhMaxWithSucc, some (.var "s")⟩,
        ⟨mhMinWith, some (.var thisVar)⟩,
        ⟨mhMinWithSucc, some (.var thisVar)⟩,
        ⟨mkHeader .top .top cNum "zeroTag" [], some (.var thisVar)⟩ ] }

theorem bZero_methods :
    bZero.methods =
      [ ⟨mhMaxWith, some (.var "other")⟩,
        ⟨mhMaxWithSucc, some (.var "s")⟩,
        ⟨mhMinWith, some (.var thisVar)⟩,
        ⟨mhMinWithSucc, some (.var thisVar)⟩,
        ⟨mkHeader .top .top cNum "zeroTag" [], some (.var thisVar)⟩ ] :=
  rfl

/-- Body of `Succ` class. -/
@[expose] def bSucc : TraitBody FOLFormula :=
  { isInterface := false
    interfaces := [cNum, cSuccTag]
    methods :=
      [ ⟨mhPred, none⟩,
        ⟨mhMaxWith, some (.methodCall (.var "other") "maxWithSucc" [.var thisVar])⟩,
        ⟨mhMaxWithSucc, some (.newObj cSucc
          [.methodCall (.methodCall (.var thisVar) "pred" []) "maxWith"
            [.methodCall (.var "s") "pred" []]])⟩,
        ⟨mhMinWith, some (.methodCall (.var "other") "minWithSucc" [.var thisVar])⟩,
        ⟨mhMinWithSucc, some (.newObj cSucc
          [.methodCall (.methodCall (.var thisVar) "pred" []) "minWith"
            [.methodCall (.var "s") "pred" []]])⟩,
        ⟨mkHeader .top .top cNum "succTag" [], some (.var thisVar)⟩ ] }

theorem bSucc_methods :
    bSucc.methods =
      [ ⟨mhPred, none⟩,
        ⟨mhMaxWith, some (.methodCall (.var "other") "maxWithSucc" [.var thisVar])⟩,
        ⟨mhMaxWithSucc, some (.newObj cSucc
          [.methodCall (.methodCall (.var thisVar) "pred" []) "maxWith"
            [.methodCall (.var "s") "pred" []]])⟩,
        ⟨mhMinWith, some (.methodCall (.var "other") "minWithSucc" [.var thisVar])⟩,
        ⟨mhMinWithSucc, some (.newObj cSucc
          [.methodCall (.methodCall (.var thisVar) "pred" []) "minWith"
            [.methodCall (.var "s") "pred" []]])⟩,
        ⟨mkHeader .top .top cNum "succTag" [], some (.var thisVar)⟩ ] :=
  rfl

/-- Body of `List` interface. -/
@[expose] def bList : TraitBody FOLFormula :=
  { isInterface := true
    interfaces := []
    methods :=
      [ ⟨mhSize, none⟩, ⟨mhElemIface, none⟩, ⟨mhTailIface, none⟩,
        ⟨mhFoldMax, none⟩, ⟨mhFoldMin, none⟩ ] }

theorem bList_methods :
    bList.methods =
      [ ⟨mhSize, none⟩, ⟨mhElemIface, none⟩, ⟨mhTailIface, none⟩,
        ⟨mhFoldMax, none⟩, ⟨mhFoldMin, none⟩ ] :=
  rfl

/-- Body of `SingleList` class. -/
@[expose] def bSingleList : TraitBody FOLFormula :=
  { isInterface := false
    interfaces := [cList, cSingleTag]
    methods :=
      [ ⟨mhElemGetter, none⟩,
        ⟨mhSize, some (.newObj cSucc [.newObj cZero []])⟩,
        ⟨mhTailIface, some (.var thisVar)⟩,
        ⟨mhFoldMax, some (.methodCall (.var "h") "accessHead" [.var thisVar])⟩,
        ⟨mhFoldMin, some (.methodCall (.var "h") "accessHead" [.var thisVar])⟩,
        ⟨mkHeader .top .top cNum "singleTag" [], some (.newObj cZero [])⟩ ] }

theorem bSingleList_methods :
    bSingleList.methods =
      [ ⟨mhElemGetter, none⟩,
        ⟨mhSize, some (.newObj cSucc [.newObj cZero []])⟩,
        ⟨mhTailIface, some (.var thisVar)⟩,
        ⟨mhFoldMax, some (.methodCall (.var "h") "accessHead" [.var thisVar])⟩,
        ⟨mhFoldMin, some (.methodCall (.var "h") "accessHead" [.var thisVar])⟩,
        ⟨mkHeader .top .top cNum "singleTag" [], some (.newObj cZero [])⟩ ] :=
  rfl

/-- Body of `ConsList` class. -/
@[expose] def bConsList : TraitBody FOLFormula :=
  { isInterface := false
    interfaces := [cList, cConsTag]
    methods :=
      [ ⟨mhElemGetter, none⟩,
        ⟨mhTailGetter, none⟩,
        ⟨mhSize, some (.newObj cSucc
          [.methodCall (.methodCall (.var thisVar) "tail" []) "size" []])⟩,
        ⟨mhFoldMax, some (.methodCall
          (.methodCall (.var "h") "accessHead" [.var thisVar]) "maxWith"
          [.methodCall (.var "h") "maxTail" [.var thisVar]])⟩,
        ⟨mhFoldMin, some (.methodCall
          (.methodCall (.var "h") "accessHead" [.var thisVar]) "minWith"
          [.methodCall (.var "h") "minElement" [.methodCall (.var thisVar) "tail" []]])⟩,
        ⟨mkHeader .top .top cNum "consTag" [], some (.newObj cZero [])⟩ ] }

theorem bConsList_methods :
    bConsList.methods =
      [ ⟨mhElemGetter, none⟩,
        ⟨mhTailGetter, none⟩,
        ⟨mhSize, some (.newObj cSucc
          [.methodCall (.methodCall (.var thisVar) "tail" []) "size" []])⟩,
        ⟨mhFoldMax, some (.methodCall
          (.methodCall (.var "h") "accessHead" [.var thisVar]) "maxWith"
          [.methodCall (.var "h") "maxTail" [.var thisVar]])⟩,
        ⟨mhFoldMin, some (.methodCall
          (.methodCall (.var "h") "accessHead" [.var thisVar]) "minWith"
          [.methodCall (.var "h") "minElement" [.methodCall (.var thisVar) "tail" []]])⟩,
        ⟨mkHeader .top .top cNum "consTag" [], some (.newObj cZero [])⟩ ] :=
  rfl

/-- Body of `MaxHandler` interface. -/
@[expose] def bMaxHandler : TraitBody FOLFormula :=
  { isInterface := true
    interfaces := []
    methods := [⟨mhAccessHead, none⟩, ⟨mhMaxTail, none⟩] }

theorem bMaxHandler_methods :
    bMaxHandler.methods = [⟨mhAccessHead, none⟩, ⟨mhMaxTail, none⟩] :=
  rfl

/-- Body of `MinHandler` interface exposing `accessHead` and `minElement`. -/
@[expose] def bMinHandler : TraitBody FOLFormula :=
  { isInterface := true
    interfaces := []
    methods := [⟨mhAccessHead, none⟩, ⟨mhMinElement, none⟩] }

theorem bMinHandler_methods :
    bMinHandler.methods = [⟨mhAccessHead, none⟩, ⟨mhMinElement, none⟩] :=
  rfl

/-- Initial abstract trait `MaxETrait1` (`Listing 5`). -/
@[expose] def maxETrait1 : TraitBody FOLFormula :=
  { isInterface := false
    interfaces := []
    methods := [⟨mhMaxElement, none⟩] }

/-- Step-1 trait `MaxETrait2` (`Listing 6`) implementing `maxElement` via abstract `accessHead`
and `maxTail`. -/
@[expose] def maxETrait2 : TraitBody FOLFormula :=
  { isInterface := false
    interfaces := [cMaxHandler]
    methods :=
      [ ⟨mhMaxElement, some (.methodCall (.var "list") "foldMax" [.var thisVar])⟩,
        ⟨mhAccessHead, none⟩,
        ⟨mhMaxTail, none⟩ ] }

theorem maxETrait2_methods :
    maxETrait2.methods =
      [ ⟨mhMaxElement, some (.methodCall (.var "list") "foldMax" [.var thisVar])⟩,
        ⟨mhAccessHead, none⟩,
        ⟨mhMaxTail, none⟩ ] :=
  rfl

/-- Step-2 trait `MaxETrait3` (`Listing 7`) implementing `accessHead`. -/
@[expose] def maxETrait3 : TraitBody FOLFormula :=
  { isInterface := false
    interfaces := []
    methods :=
      [ ⟨mhAccessHead, some (.methodCall (.var "list") "element" [])⟩ ] }

theorem maxETrait3_methods :
    maxETrait3.methods =
      [ ⟨mhAccessHead, some (.methodCall (.var "list") "element" [])⟩ ] :=
  rfl

/-- Step-3 trait `MaxETrait4` (`Listing 8`) implementing `maxTail` via recursive `maxElement`. -/
@[expose] def maxETrait4 : TraitBody FOLFormula :=
  { isInterface := false
    interfaces := []
    methods :=
      [ ⟨mhMaxTail, some (.methodCall (.var thisVar) "maxElement"
          [.methodCall (.var "list") "tail" []])⟩,
        ⟨mhMaxElement, none⟩ ] }

theorem maxETrait4_methods :
    maxETrait4.methods =
      [ ⟨mhMaxTail, some (.methodCall (.var thisVar) "maxElement"
          [.methodCall (.var "list") "tail" []])⟩,
        ⟨mhMaxElement, none⟩ ] :=
  rfl

/-- Flattened body of class `MaxE = MaxETrait1 + MaxETrait2 + MaxETrait3 + MaxETrait4`
(`Listing 9`). -/
@[expose] def maxEClassBody : TraitBody FOLFormula :=
  { isInterface := false
    interfaces := [cMaxHandler]
    methods :=
      [ ⟨mhMaxElement, some (.methodCall (.var "list") "foldMax" [.var thisVar])⟩,
        ⟨mhAccessHead, some (.methodCall (.var "list") "element" [])⟩,
        ⟨mhMaxTail, some (.methodCall (.var thisVar) "maxElement"
          [.methodCall (.var "list") "tail" []])⟩ ] }

/-- Reusable `MinE` trait (`Listing 10`) implementing `minElement` directly (without introducing an
auxiliary `minTail` method) and declaring abstract `accessHead`. -/
@[expose] def minETrait : TraitBody FOLFormula :=
  { isInterface := false
    interfaces := [cMinHandler]
    methods :=
      [ ⟨mhMinElement, some (.methodCall (.var "list") "foldMin" [.var thisVar])⟩,
        ⟨mhAccessHead, none⟩ ] }

theorem minETrait_methods :
    minETrait.methods =
      [ ⟨mhMinElement, some (.methodCall (.var "list") "foldMin" [.var thisVar])⟩,
        ⟨mhAccessHead, none⟩ ] :=
  rfl

/-- Flattened body of class `MinEClass = MinE + MaxETrait3` (`Section 4.1`, line 834). -/
@[expose] def minEClassBody : TraitBody FOLFormula :=
  { isInterface := false
    interfaces := [cMinHandler]
    methods :=
      [ ⟨mhMinElement, some (.methodCall (.var "list") "foldMin" [.var thisVar])⟩,
        ⟨mhAccessHead, some (.methodCall (.var "list") "element" [])⟩ ] }

/-- Source declaration list for the complete `MaxE` and `MinE` program. -/
@[expose] def maxEProgramDecls : List (DeclItem FOLFormula) :=
  [ ⟨Sum.inr cZeroTag, .body bZeroTag⟩,
    ⟨Sum.inr cSuccTag, .body bSuccTag⟩,
    ⟨Sum.inr cSingleTag, .body bSingleTag⟩,
    ⟨Sum.inr cConsTag, .body bConsTag⟩,
    ⟨Sum.inr cNum, .body bNum⟩,
    ⟨Sum.inr cZero, .body bZero⟩,
    ⟨Sum.inr cSucc, .body bSucc⟩,
    ⟨Sum.inr cList, .body bList⟩,
    ⟨Sum.inr cSingleList, .body bSingleList⟩,
    ⟨Sum.inr cConsList, .body bConsList⟩,
    ⟨Sum.inr cMaxHandler, .body bMaxHandler⟩,
    ⟨Sum.inr cMinHandler, .body bMinHandler⟩,
    ⟨Sum.inl tMax1, .body maxETrait1⟩,
    ⟨Sum.inl tMax2, .body maxETrait2⟩,
    ⟨Sum.inl tMax3, .body maxETrait3⟩,
    ⟨Sum.inl tMax4, .body maxETrait4⟩,
    ⟨Sum.inr cMaxE,
      .comp (.comp (.comp (.traitRef tMax1) (.traitRef tMax2)) (.traitRef tMax3))
        (.traitRef tMax4)⟩,
    ⟨Sum.inl tMin, .body minETrait⟩,
    ⟨Sum.inr cMinE, .comp (.traitRef tMin) (.traitRef tMax3)⟩ ]

theorem maxEProgramDecls_def :
    maxEProgramDecls =
      [ ⟨Sum.inr cZeroTag, .body bZeroTag⟩,
        ⟨Sum.inr cSuccTag, .body bSuccTag⟩,
        ⟨Sum.inr cSingleTag, .body bSingleTag⟩,
        ⟨Sum.inr cConsTag, .body bConsTag⟩,
        ⟨Sum.inr cNum, .body bNum⟩,
        ⟨Sum.inr cZero, .body bZero⟩,
        ⟨Sum.inr cSucc, .body bSucc⟩,
        ⟨Sum.inr cList, .body bList⟩,
        ⟨Sum.inr cSingleList, .body bSingleList⟩,
        ⟨Sum.inr cConsList, .body bConsList⟩,
        ⟨Sum.inr cMaxHandler, .body bMaxHandler⟩,
        ⟨Sum.inr cMinHandler, .body bMinHandler⟩,
        ⟨Sum.inl tMax1, .body maxETrait1⟩,
        ⟨Sum.inl tMax2, .body maxETrait2⟩,
        ⟨Sum.inl tMax3, .body maxETrait3⟩,
        ⟨Sum.inl tMax4, .body maxETrait4⟩,
        ⟨Sum.inr cMaxE,
          .comp (.comp (.comp (.traitRef tMax1) (.traitRef tMax2)) (.traitRef tMax3))
            (.traitRef tMax4)⟩,
        ⟨Sum.inl tMin, .body minETrait⟩,
        ⟨Sum.inr cMinE, .comp (.traitRef tMin) (.traitRef tMax3)⟩ ] :=
  rfl

/-- Flattened declaration table `Ds'` of `maxEProgramDecls`. -/
@[expose] def maxEFlatTable : DeclTable FOLFormula :=
  [ ⟨Sum.inr cZeroTag, bZeroTag⟩,
    ⟨Sum.inr cSuccTag, bSuccTag⟩,
    ⟨Sum.inr cSingleTag, bSingleTag⟩,
    ⟨Sum.inr cConsTag, bConsTag⟩,
    ⟨Sum.inr cNum, bNum⟩,
    ⟨Sum.inr cZero, bZero⟩,
    ⟨Sum.inr cSucc, bSucc⟩,
    ⟨Sum.inr cList, bList⟩,
    ⟨Sum.inr cSingleList, bSingleList⟩,
    ⟨Sum.inr cConsList, bConsList⟩,
    ⟨Sum.inr cMaxHandler, bMaxHandler⟩,
    ⟨Sum.inr cMinHandler, bMinHandler⟩,
    ⟨Sum.inl tMax1, maxETrait1⟩,
    ⟨Sum.inl tMax2, maxETrait2⟩,
    ⟨Sum.inl tMax3, maxETrait3⟩,
    ⟨Sum.inl tMax4, maxETrait4⟩,
    ⟨Sum.inr cMaxE, maxEClassBody⟩,
    ⟨Sum.inl tMin, minETrait⟩,
    ⟨Sum.inr cMinE, minEClassBody⟩ ]

end MaxEAndMinEProgram

section ConsistencyModel

private def maxESubEdges : List (DeclName × DeclName) :=
  [ (Sum.inr cZero, Sum.inr cNum),
    (Sum.inr cZero, Sum.inr cZeroTag),
    (Sum.inr cSucc, Sum.inr cNum),
    (Sum.inr cSucc, Sum.inr cSuccTag),
    (Sum.inr cSingleList, Sum.inr cList),
    (Sum.inr cSingleList, Sum.inr cSingleTag),
    (Sum.inr cConsList, Sum.inr cList),
    (Sum.inr cConsList, Sum.inr cConsTag),
    (Sum.inl tMax2, Sum.inr cMaxHandler),
    (Sum.inl tMax2, Sum.inl tMax1),
    (Sum.inl tMax2, Sum.inl tMax3),
    (Sum.inl tMax2, Sum.inl tMax4),
    (Sum.inl tMax2, Sum.inr cMaxE),
    (Sum.inl tMax4, Sum.inl tMax1),
    (Sum.inr cMaxE, Sum.inr cMaxHandler),
    (Sum.inr cMaxE, Sum.inl tMax1),
    (Sum.inr cMaxE, Sum.inl tMax2),
    (Sum.inr cMaxE, Sum.inl tMax3),
    (Sum.inr cMaxE, Sum.inl tMax4),
    (Sum.inr cMaxHandler, Sum.inl tMax3),
    (Sum.inr cMinHandler, Sum.inl tMax3),
    (Sum.inl tMin, Sum.inr cMinHandler),
    (Sum.inl tMin, Sum.inl tMax3),
    (Sum.inl tMin, Sum.inr cMinE),
    (Sum.inr cMinE, Sum.inr cMinHandler),
    (Sum.inr cMinE, Sum.inl tMin),
    (Sum.inr cMinE, Sum.inl tMax3) ]

private def maxESubRel (T₁ T₂ : DeclName) : Bool :=
  (T₁ == T₂) || maxESubEdges.contains (T₁, T₂)

private def allMaxENames : List DeclName :=
  maxEFlatTable.map FlatDeclItem.name

private theorem mem_of_list_all {α : Type*} {p : α → Bool} {l : List α}
    (hall : l.all p = true) {x : α} (hx : x ∈ l) : p x = true :=
  List.all_eq_true.1 hall x hx

private theorem mem_of_contains_true {α : Type*} [BEq α] [LawfulBEq α]
    {l : List α} {x : α} (hc : l.contains x = true) : x ∈ l :=
  List.elem_iff.1 hc

private theorem lookupBody?_mem_flat {Formula : Type*} :
    ∀ {Ds : DeclTable Formula} {name : DeclName} {b : TraitBody Formula},
      Ds.lookupBody? name = some b → FlatDeclItem.mk name b ∈ Ds
  | [], _, _, h => by simp [DeclTable.lookupBody?] at h
  | ⟨dn, db⟩ :: Ds, name, b, h => by
      simp only [DeclTable.lookupBody?, List.find?] at h
      cases hcmp : (dn == name) with
      | true =>
          rw [hcmp] at h
          have hname : dn = name := beq_iff_eq.1 hcmp
          simp only at h
          cases hname; cases h
          exact List.mem_cons_self
      | false =>
          rw [hcmp] at h
          exact List.mem_cons_of_mem _ (lookupBody?_mem_flat h)

private def checkEdgesInNames : Bool :=
  maxESubEdges.all fun p ↦ allMaxENames.contains p.1 && allMaxENames.contains p.2

private def checkTransRel : Bool :=
  allMaxENames.all fun a ↦ allMaxENames.all fun b ↦ allMaxENames.all fun c ↦
    !(maxESubRel a b && maxESubRel b c) || maxESubRel a c

private theorem maxESubRel_trans_any {T₁ T₂ T₃ : DeclName}
    (h₁₂ : maxESubRel T₁ T₂ = true) (h₂₃ : maxESubRel T₂ T₃ = true) :
    maxESubRel T₁ T₃ = true := by
  rcases Bool.or_eq_true_iff.1 h₁₂ with h₁₂' | h₁₂'
  · exact (beq_iff_eq.1 h₁₂') ▸ h₂₃
  rcases Bool.or_eq_true_iff.1 h₂₃ with h₂₃' | h₂₃'
  · exact (beq_iff_eq.1 h₂₃') ▸ h₁₂
  have hedges : checkEdgesInNames = true := rfl
  have hp₁₂ := mem_of_list_all hedges (mem_of_contains_true h₁₂')
  have hp₂₃ := mem_of_list_all hedges (mem_of_contains_true h₂₃')
  simp only [Bool.and_eq_true] at hp₁₂ hp₂₃
  have h1 : T₁ ∈ allMaxENames := mem_of_contains_true hp₁₂.1
  have h2 : T₂ ∈ allMaxENames := mem_of_contains_true hp₁₂.2
  have h3 : T₃ ∈ allMaxENames := mem_of_contains_true hp₂₃.2
  have htrans : checkTransRel = true := rfl
  have hstep := mem_of_list_all (mem_of_list_all (mem_of_list_all htrans h1) h2) h3
  rw [h₁₂, h₂₃] at hstep
  simpa using hstep

private def syntacticallyRefines (b₁ b₂ : TraitBody FOLFormula) : Bool :=
  b₂.interfaces.all (fun c ↦ b₁.interfaces.contains c) &&
  b₂.dom.all (fun m ↦ b₁.dom.contains m)

private theorem folMethodIn_mem_dom {Ds : DeclTable FOLFormula} {m₂ : MethodDecl FOLFormula} :
    ∀ {ms₁ : List (MethodDecl FOLFormula)},
      FOLMethodIn Ds m₂ ms₁ → m₂.header.name ∈ ms₁.map (fun m ↦ m.header.name)
  | _ :: _, .head _ _ _ hn _ _ _ _ => hn ▸ List.mem_cons_self
  | _ :: _, .tail _ _ _ htail => List.mem_cons_of_mem _ (folMethodIn_mem_dom htail)

private theorem folMethodsRefine_dom {Ds : DeclTable FOLFormula}
    {ms₁ : List (MethodDecl FOLFormula)} :
    ∀ {ms₂ : List (MethodDecl FOLFormula)},
      FOLMethodsRefine Ds ms₁ ms₂ →
      ∀ m ∈ ms₂.map (fun d ↦ d.header.name), m ∈ ms₁.map (fun d ↦ d.header.name)
  | [], .nil _, _, h => False.elim (List.not_mem_nil h)
  | _ :: _, .cons _ _ _ hin hrest, m, hm => by
      rcases List.mem_cons.1 hm with rfl | htail
      · exact folMethodIn_mem_dom hin
      · exact folMethodsRefine_dom hrest m htail

private def checkAllIfaces : Bool :=
  maxEFlatTable.all fun d ↦
    d.body.interfaces.all fun C ↦ maxESubRel d.name (Sum.inr C)

private def checkAllRefines : Bool :=
  maxEFlatTable.all fun d₁ ↦
    maxEFlatTable.all fun d₂ ↦
      !syntacticallyRefines d₁.body d₂.body || maxESubRel d₁.name d₂.name

private theorem folSub_maxEFlatTable_sound :
    ∀ {T₁ T₂ : DeclName}, FOLSub maxEFlatTable T₁ T₂ → maxESubRel T₁ T₂ = true
  | _, _, .refl T => by simp [maxESubRel]
  | _, _, .trans h₁ h₂ =>
      maxESubRel_trans_any (folSub_maxEFlatTable_sound h₁) (folSub_maxEFlatTable_sound h₂)
  | _, _, .iface hlook hmem => by
      have hcheck : checkAllIfaces = true := rfl
      exact mem_of_list_all (mem_of_list_all hcheck (lookupBody?_mem_flat hlook)) hmem
  | _, _, @FOLSub.refine _ _ _ b₁ b₂ hlook₁ hlook₂ hifaces hmethods => by
      have hdom : b₂.dom.all (fun m ↦ b₁.dom.contains m) = true :=
        List.all_eq_true.2 (fun m hm ↦ List.elem_iff.2 (folMethodsRefine_dom hmethods m hm))
      have hsyn : syntacticallyRefines b₁ b₂ = true :=
        (Bool.and_eq_true _ _).mpr ⟨hifaces, hdom⟩
      have hcheck : checkAllRefines = true := by decide
      have hstep := mem_of_list_all
        (mem_of_list_all hcheck (lookupBody?_mem_flat hlook₁)) (lookupBody?_mem_flat hlook₂)
      rw [hsyn] at hstep
      simpa using hstep

private def validSuperOfDynamic (target : ClassName) (allowed : List ClassName) : Bool :=
  allowed.contains target &&
  maxESubEdges.all fun p ↦
    !(p.2 == Sum.inr target) ||
    match p.1 with
    | Sum.inr c => allowed.contains c
    | Sum.inl _ => false

private theorem dynamicClass_in_allowed {c target : ClassName} {allowed : List ClassName}
    (hvalid : validSuperOfDynamic target allowed = true)
    (hrel : maxESubRel (Sum.inr c) (Sum.inr target) = true) :
    c ∈ allowed := by
  simp only [validSuperOfDynamic, Bool.and_eq_true] at hvalid
  rcases Bool.or_eq_true_iff.1 hrel with h | h
  · have hceq : c = target := Sum.inr.inj (beq_iff_eq.1 h)
    subst hceq
    exact mem_of_contains_true hvalid.1
  · have hp := mem_of_list_all hvalid.2 (mem_of_contains_true h)
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hp
    rcases hp with hne | hp
    · simp at hne
    · exact mem_of_contains_true hp

private def concreteMaxETy (T : DeclName) (x : ObjVal) : Prop :=
  maxESubRel (Sum.inr x.dynamicClass) T = true

private theorem dynamicClass_cases (x : ObjVal) :
    (x.dynamicClass = cZero ∧ x = .num 0) ∨
    (x.dynamicClass = cSucc ∧ ∃ k, x = .num (k + 1)) ∨
    (x.dynamicClass = cSingleList ∧ ∃ a, x = .list a []) ∨
    (x.dynamicClass = cConsList ∧ ∃ a b bs, x = .list a (b :: bs)) ∨
    (x.dynamicClass ≠ cZero ∧ x.dynamicClass ≠ cSucc ∧ x.dynamicClass ≠ cNum ∧
     x.dynamicClass ≠ cSingleList ∧ x.dynamicClass ≠ cConsList ∧ x.dynamicClass ≠ cList) := by
  cases x with
  | num n =>
      cases n with
      | zero => exact Or.inl ⟨rfl, rfl⟩
      | succ k => exact Or.inr (Or.inl ⟨rfl, k, rfl⟩)
  | list a t =>
      cases t with
      | nil => exact Or.inr (Or.inr (Or.inl ⟨rfl, a, rfl⟩))
      | cons b bs => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, a, b, bs, rfl⟩)))
  | traitObj C =>
      refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
      simp only [ObjVal.dynamicClass]
      split_ifs with hif
      · refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
      · refine ⟨fun h ↦ hif (Or.inl (congrArg ClassName.val h)),
          fun h ↦ hif (Or.inr (Or.inl (congrArg ClassName.val h))),
          fun h ↦ hif (Or.inr (Or.inr (Or.inl (congrArg ClassName.val h)))),
          fun h ↦ hif (Or.inr (Or.inr (Or.inr (Or.inl (congrArg ClassName.val h))))),
          fun h ↦ hif (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (congrArg ClassName.val h)))))),
          fun h ↦ hif (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (congrArg ClassName.val h))))))⟩

private theorem validDomainTy_concreteMaxETy : ValidDomainTy concreteMaxETy := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hmem := dynamicClass_in_allowed (rfl : validSuperOfDynamic cZero [cZero] = true) hx
    rcases dynamicClass_cases x with ⟨h, rfl⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _, _, _⟩ | hne
    · rfl
    · rw [h] at hmem; exact False.elim (by revert hmem; decide)
    · rw [h] at hmem; exact False.elim (by revert hmem; decide)
    · rw [h] at hmem; exact False.elim (by revert hmem; decide)
    · exact False.elim (hne.1 (List.mem_singleton.1 hmem))
  · intro x hx
    have hmem := dynamicClass_in_allowed (rfl : validSuperOfDynamic cSucc [cSucc] = true) hx
    rcases dynamicClass_cases x with ⟨h, _⟩ | ⟨h, k, rfl⟩ | ⟨h, _, _⟩ | ⟨h, _, _, _, _⟩ | hne
    · rw [h] at hmem; exact False.elim (by revert hmem; decide)
    · exact ⟨k, rfl⟩
    · rw [h] at hmem; exact False.elim (by revert hmem; decide)
    · rw [h] at hmem; exact False.elim (by revert hmem; decide)
    · exact False.elim (hne.2.1 (List.mem_singleton.1 hmem))
  · intro x hx
    have hmem := dynamicClass_in_allowed
      (rfl : validSuperOfDynamic cNum [cNum, cZero, cSucc] = true) hx
    rcases dynamicClass_cases x with ⟨h, rfl⟩ | ⟨h, k, rfl⟩ | ⟨h, _, _⟩ | ⟨h, _, _, _, _⟩ | hne
    · exact ⟨0, rfl⟩
    · exact ⟨k + 1, rfl⟩
    · rw [h] at hmem; exact False.elim (by revert hmem; decide)
    · rw [h] at hmem; exact False.elim (by revert hmem; decide)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h1 | h2 | h3
      · exact False.elim (hne.2.2.1 h1)
      · exact False.elim (hne.1 h2)
      · exact False.elim (hne.2.1 h3)
  · intro x hx
    have hmem := dynamicClass_in_allowed
      (rfl : validSuperOfDynamic cSingleList [cSingleList] = true) hx
    rcases dynamicClass_cases x with ⟨h, _⟩ | ⟨h, _, _⟩ | ⟨h, a, rfl⟩ | ⟨h, _, _, _, _⟩ | hne
    · rw [h] at hmem; exact False.elim (by revert hmem; decide)
    · rw [h] at hmem; exact False.elim (by revert hmem; decide)
    · exact ⟨a, rfl⟩
    · rw [h] at hmem; exact False.elim (by revert hmem; decide)
    · exact False.elim (hne.2.2.2.1 (List.mem_singleton.1 hmem))
  · intro x hx
    have hmem := dynamicClass_in_allowed
      (rfl : validSuperOfDynamic cConsList [cConsList] = true) hx
    rcases dynamicClass_cases x with ⟨h, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, a, b, bs, rfl⟩ | hne
    · rw [h] at hmem; exact False.elim (by revert hmem; decide)
    · rw [h] at hmem; exact False.elim (by revert hmem; decide)
    · rw [h] at hmem; exact False.elim (by revert hmem; decide)
    · exact ⟨a, b, bs, rfl⟩
    · exact False.elim (hne.2.2.2.2.1 (List.mem_singleton.1 hmem))
  · intro x hx
    have hmem := dynamicClass_in_allowed
      (rfl : validSuperOfDynamic cList [cList, cSingleList, cConsList] = true) hx
    rcases dynamicClass_cases x with ⟨h, _⟩ | ⟨h, _, _⟩ | ⟨h, a, rfl⟩ | ⟨h, a, b, bs, rfl⟩ | hne
    · rw [h] at hmem; exact False.elim (by revert hmem; decide)
    · rw [h] at hmem; exact False.elim (by revert hmem; decide)
    · exact ⟨a, [], rfl⟩
    · exact ⟨a, b :: bs, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h1 | h2 | h3
      · exact False.elim (hne.2.2.2.2.2 h1)
      · exact False.elim (hne.2.2.2.1 h2)
      · exact False.elim (hne.2.2.2.2.1 h3)

private theorem folProof_maxEFlatTable_sound :
    ∀ {P Q : FOLFormula}, FOLProof maxEFlatTable P Q →
      ∀ benv env, P.semEval concreteMaxETy benv env → Q.semEval concreteMaxETy benv env
  | _, _, .refl _ => fun _ _ hp ↦ hp
  | _, _, .trans h₁ h₂ => fun benv env hp ↦
      folProof_maxEFlatTable_sound h₂ benv env (folProof_maxEFlatTable_sound h₁ benv env hp)
  | _, _, .top _ => fun _ _ _ ↦ trivial
  | _, _, .andIntro h₁ h₂ => fun benv env hp ↦
      ⟨folProof_maxEFlatTable_sound h₁ benv env hp, folProof_maxEFlatTable_sound h₂ benv env hp⟩
  | _, _, .andLeft _ _ => fun _ _ h ↦ h.1
  | _, _, .andRight _ _ => fun _ _ h ↦ h.2
  | _, _, .impIntro h => fun benv env hp hq ↦
      folProof_maxEFlatTable_sound h benv env ⟨hp, hq⟩
  | _, _, .impElim h => fun benv env ⟨hp, hq⟩ ↦
      folProof_maxEFlatTable_sound h benv env hp hq
  | _, _, .rename ρ h => fun benv env hp ↦ by
      rw [FOLFormula.semEval_rename] at hp ⊢
      exact folProof_maxEFlatTable_sound h benv (env ∘ ρ) hp
  | _, _, .subType v hsub => fun _ env hp ↦
      maxESubRel_trans_any hp (folSub_maxEFlatTable_sound hsub)
  | _, _, .semValid _ _ hsem =>
      hsem concreteMaxETy validDomainTy_concreteMaxETy

/-- Non-degeneracy / logical consistency witness: `maxEFlatTable ⊢ top ⊨ (x = y)` is
unprovable for distinct program variables `"x"` and `"y"`. -/
theorem folProof_consistent :
    ¬ AssertionEntails.entails maxEFlatTable FOLFormula.top (.varEq "x" "y") := by
  intro hent
  have h := folProof_maxEFlatTable_sound hent []
    (fun v ↦ if v = "x" then .num 0 else .num 1) trivial
  simp [FOLFormula.semEval] at h

end ConsistencyModel

end Papers.arxiv_2211_15261

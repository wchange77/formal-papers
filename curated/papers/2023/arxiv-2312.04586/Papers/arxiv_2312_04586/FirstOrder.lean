module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Divyam Pahuja, Alvin Tang, Klim Tsoutsman,
   "Automated SELinux RBAC Policy Verification Using SMT", arXiv:2312.04586,
   https://arxiv.org/abs/2312.04586. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_04586.Defs
public import Mathlib.ModelTheory.Basic
public import Mathlib.ModelTheory.Syntax
public import Mathlib.ModelTheory.Semantics
public import Mathlib.ModelTheory.Satisfiability
public import CslibFrontier.Logics.FirstOrder.Basic
import Mathlib.Tactic.Common
import Mathlib.Tactic.FinCases

/-!
# First-Order SMT-LIB Encoding of SELinux RBAC Policies

This module embeds the multi-sorted SMT-LIB formalization of SELinux RBAC from Section 3 and
Appendix A of Pahuja, Tang, and Tsoutsman, *Automated SELinux RBAC Policy Verification Using SMT*
(`arXiv:2312.04586`, `main.tex:106-143`, `main.tex:324-376`) into Mathlib's `FirstOrder.Language`
framework (`Mathlib.ModelTheory.*`) using the first-order closure and atomic combinators from
`CslibFrontier.Logics.FirstOrder.Basic` (`Cslib.Logic.FO`).

## Main definitions

* `Papers.arxiv_2312_04586.selinuxLang`: the first-order signature containing context-element
  constants (`User`, `Role`, `Type`, `Class`, `Permission`, `Int`), unary UID functions
  (`user-id`, `role-id`, `type-id`), unary sort predicates, binary context-relationship predicates,
  and 4-ary access-vector predicates (`av-allow`, `av-neverallow`, and `effective-allow`).
* `Papers.arxiv_2312_04586.literalUserIdSentence`,
  `Papers.arxiv_2312_04586.repairedUserIdSentence`,
  `Papers.arxiv_2312_04586.roleAttrInheritanceSentence`,
  `Papers.arxiv_2312_04586.srcTypeAttrInheritanceSentence`,
  `Papers.arxiv_2312_04586.tgtTypeAttrInheritanceSentence`,
  `Papers.arxiv_2312_04586.neverallowSupersedesSentence`,
  `Papers.arxiv_2312_04586.effectiveAllowDefSentence`: exact `FirstOrder.Language.Sentence`
  encodings of the Appendix A foundational assertions and their repairs.
* `Papers.arxiv_2312_04586.literalPolicyTheory`,
  `Papers.arxiv_2312_04586.repairedPolicyTheory`,
  `Papers.arxiv_2312_04586.overridePolicyTheory`: `FirstOrder.Language.Theory` translations of
  arbitrary `RBACPolicy` values.
* `Papers.arxiv_2312_04586.ModelCarrier`, `Papers.arxiv_2312_04586.OverrideModelCarrier`:
  canonical one-sorted `FirstOrder.Language.Structure` realizations built from multi-sorted
  `RBACInterpretation` and `OverrideInterpretation` models.

## Main results

* Realization equivalences (`realize_*`) characterizing every foundational and atomic sentence in
  arbitrary first-order structures.
* `Papers.arxiv_2312_04586.ModelCarrier.models_repairedPolicyTheory` and
  `Papers.arxiv_2312_04586.OverrideModelCarrier.models_overridePolicyTheory`: exact bridges from
  multi-sorted SELinux interpretations to `FirstOrder.Language.Theory.Model` and
  `FirstOrder.Language.Theory.IsSatisfiable`.
* `Papers.arxiv_2312_04586.derivedRoleHasType_realize` and
  `Papers.arxiv_2312_04586.derivedAvAllow_realize`: soundness of deductive closure across every
  first-order model of the translated policy theory.
-/

public section

universe u w

open FirstOrder Language

namespace Papers.arxiv_2312_04586

/-- Constant symbols in the SELinux SMT-LIB first-order language: declared context elements for
each of the five RBAC sorts plus integer literals for unique identifiers (`main.tex:114, 334-343`).
-/
inductive SELinuxConst (U R T C P : Type u) : Type u
  /-- Declared SELinux user constant (suffix `_u`). -/
  | user : U → SELinuxConst U R T C P
  /-- Declared SELinux role constant (suffix `_r`). -/
  | role : R → SELinuxConst U R T C P
  /-- Declared SELinux type or type-attribute constant (suffix `_t`). -/
  | type : T → SELinuxConst U R T C P
  /-- Declared SELinux object class constant (e.g., `file`, `dir`, `socket`). -/
  | cls : C → SELinuxConst U R T C P
  /-- Declared SELinux permission constant (e.g., `read`, `write`). -/
  | perm : P → SELinuxConst U R T C P
  /-- Integer numeral constant for UID assertions (e.g., `0` in `user-id root_u = 0`). -/
  | intLit : Int → SELinuxConst U R T C P

/-- Unary function symbols for unique identifiers (`main.tex:341-343`). -/
inductive SELinuxUnaryFun : Type
  /-- `user-id : User → Int`. -/
  | userId
  /-- `role-id : Role → Int`. -/
  | roleId
  /-- `type-id : Type → Int`. -/
  | typeId

/-- Unary sort-membership predicates relativizing the six SMT-LIB sorts (`User`, `Role`, `Type`,
`Class`, `Permission`, `Int`) inside one-sorted first-order logic (`main.tex:334-343`). -/
inductive SELinuxSortPred : Type
  /-- Membership in the `User` sort. -/
  | isUser
  /-- Membership in the `Role` sort. -/
  | isRole
  /-- Membership in the `Type` sort. -/
  | isType
  /-- Membership in the `Class` sort. -/
  | isClass
  /-- Membership in the `Permission` sort. -/
  | isPerm
  /-- Membership in the `Int` sort. -/
  | isInt

/-- Binary relation symbols for SELinux context relationships (`main.tex:351-354`). -/
inductive SELinuxBinRel : Type
  /-- `user-has-role (User Role) Bool`. -/
  | userHasRole
  /-- `role-has-type (Role Type) Bool`. -/
  | roleHasType
  /-- `type-has-attribute (Type Type) Bool`. -/
  | typeHasAttr
  /-- `role-has-attribute-role (Role Role) Bool`. -/
  | roleHasAttrRole

/-- Four-ary relation symbols for SELinux access-vector rules (`main.tex:357-358`, plus
`effectiveAllow` for the repaired override semantics of Section 3.3 and Section 4.2). -/
inductive SELinuxQuadRel : Type
  /-- Declared/propagated `av-allow (Type Type Class Permission) Bool`. -/
  | avAllow
  /-- Declared `av-neverallow (Type Type Class Permission) Bool`. -/
  | avNeverallow
  /-- Effective permission predicate (`av-allow ∧ ¬ av-neverallow`) in override semantics. -/
  | effectiveAllow

/-- First-order language (`Mathlib.ModelTheory.Basic`) for the SELinux RBAC SMT encoding over
declared symbol types `(U, R, T, C, P)`. -/
@[expose]
def selinuxLang (U R T C P : Type u) : FirstOrder.Language.{u, 0} where
  Functions
    | 0 => SELinuxConst U R T C P
    | 1 => ULift.{u} SELinuxUnaryFun
    | _ + 2 => PEmpty
  Relations
    | 1 => SELinuxSortPred
    | 2 => SELinuxBinRel
    | 4 => SELinuxQuadRel
    | _ => PEmpty

section StructureHelpers

/-- Interpretation of a constant symbol `c` in a `selinuxLang` structure `M`. -/
@[expose]
def interpConst (U R T C P : Type u) {M : Type w} [(selinuxLang U R T C P).Structure M]
    (c : SELinuxConst U R T C P) : M :=
  Structure.funMap (L := selinuxLang U R T C P) (n := 0) c ![]

/-- Interpretation of a unary UID function symbol `f` on `x : M`. -/
@[expose]
def funUid (U R T C P : Type u) {M : Type w} [(selinuxLang U R T C P).Structure M]
    (f : SELinuxUnaryFun) (x : M) : M :=
  Structure.funMap (L := selinuxLang U R T C P) (n := 1) (ULift.up f) ![x]

/-- Interpretation of a unary sort predicate `s` on `x : M`. -/
@[expose]
def relSort (U R T C P : Type u) {M : Type w} [(selinuxLang U R T C P).Structure M]
    (s : SELinuxSortPred) (x : M) : Prop :=
  Structure.RelMap (L := selinuxLang U R T C P) (n := 1) s ![x]

/-- Interpretation of a binary context relation `r` on `x y : M`. -/
@[expose]
def relBin (U R T C P : Type u) {M : Type w} [(selinuxLang U R T C P).Structure M]
    (r : SELinuxBinRel) (x y : M) : Prop :=
  Structure.RelMap (L := selinuxLang U R T C P) (n := 2) r ![x, y]

/-- Interpretation of a 4-ary access-vector relation `q` on `x₁ x₂ x₃ x₄ : M`. -/
@[expose]
def relQuad (U R T C P : Type u) {M : Type w} [(selinuxLang U R T C P).Structure M]
    (q : SELinuxQuadRel) (x₁ x₂ x₃ x₄ : M) : Prop :=
  Structure.RelMap (L := selinuxLang U R T C P) (n := 4) q ![x₁, x₂, x₃, x₄]

end StructureHelpers

section FormulaCombinators

variable {U R T C P : Type u} {α : Type*}

/-- Constant term in `selinuxLang`. -/
@[expose]
def constTerm (c : SELinuxConst U R T C P) : (selinuxLang U R T C P).Term α :=
  Constants.term (L := selinuxLang U R T C P) c

/-- Application of a unary UID function symbol in `selinuxLang`. -/
@[expose]
def unaryApp (f : SELinuxUnaryFun) (t : (selinuxLang U R T C P).Term α) :
    (selinuxLang U R T C P).Term α :=
  Functions.apply₁ (L := selinuxLang U R T C P) (ULift.up f) t

/-- Atomic sort-membership formula in `selinuxLang`. -/
@[expose]
def sortAtom (s : SELinuxSortPred) (t : (selinuxLang U R T C P).Term α) :
    (selinuxLang U R T C P).Formula α :=
  Relations.formula₁ (L := selinuxLang U R T C P) s t

/-- Atomic binary context-relationship formula in `selinuxLang`. -/
@[expose]
def binAtom (r : SELinuxBinRel) (t₁ t₂ : (selinuxLang U R T C P).Term α) :
    (selinuxLang U R T C P).Formula α :=
  Relations.formula₂ (L := selinuxLang U R T C P) r t₁ t₂

/-- Atomic 4-ary access-vector formula in `selinuxLang`. -/
@[expose]
def quadAtom (q : SELinuxQuadRel) (t₁ t₂ t₃ t₄ : (selinuxLang U R T C P).Term α) :
    (selinuxLang U R T C P).Formula α :=
  Relations.formula (L := selinuxLang U R T C P) (n := 4) q ![t₁, t₂, t₃, t₄]

/-- Realization of a constant term in any `selinuxLang` structure. -/
theorem realize_constTerm {M : Type w} [(selinuxLang U R T C P).Structure M]
    (v : α → M) (c : SELinuxConst U R T C P) :
    (constTerm (U := U) (R := R) (T := T) (C := C) (P := P) c).realize v =
      interpConst U R T C P (M := M) c := by
  change Structure.funMap (L := selinuxLang U R T C P) (n := 0) c _ =
    Structure.funMap (L := selinuxLang U R T C P) (n := 0) c ![]
  congr 1
  funext i
  exact Fin.elim0 i

/-- Realization of a unary UID function application in any `selinuxLang` structure. -/
theorem realize_unaryApp {M : Type w} [(selinuxLang U R T C P).Structure M]
    (v : α → M) (f : SELinuxUnaryFun) (t : (selinuxLang U R T C P).Term α) :
    (unaryApp f t).realize v = funUid U R T C P f (t.realize v) := by
  change Structure.funMap (L := selinuxLang U R T C P) (n := 1) (ULift.up f) _ =
    Structure.funMap (L := selinuxLang U R T C P) (n := 1) (ULift.up f) ![t.realize v]
  congr 1
  funext i
  fin_cases i
  rfl

/-- Realization of a unary sort atom in any `selinuxLang` structure. -/
theorem realize_sortAtom {M : Type w} [(selinuxLang U R T C P).Structure M]
    (v : α → M) (s : SELinuxSortPred) (t : (selinuxLang U R T C P).Term α) :
    (sortAtom s t).Realize v ↔ relSort U R T C P s (t.realize v) := by
  simp only [sortAtom, Relations.formula₁, Formula.Realize, relSort]
  refine iff_of_eq (congrArg (Structure.RelMap (L := selinuxLang U R T C P) (n := 1) s) ?_)
  funext i
  fin_cases i
  simp only [Term.realize_relabel, Function.comp_def, Sum.elim_inl]
  rfl

/-- Realization of a binary relation atom in any `selinuxLang` structure. -/
theorem realize_binAtom {M : Type w} [(selinuxLang U R T C P).Structure M]
    (v : α → M) (r : SELinuxBinRel) (t₁ t₂ : (selinuxLang U R T C P).Term α) :
    (binAtom r t₁ t₂).Realize v ↔ relBin U R T C P r (t₁.realize v) (t₂.realize v) := by
  simp only [binAtom, Relations.formula₂, Formula.Realize, relBin]
  refine iff_of_eq (congrArg (Structure.RelMap (L := selinuxLang U R T C P) (n := 2) r) ?_)
  funext i
  fin_cases i <;>
    simp only [Term.realize_relabel, Function.comp_def, Sum.elim_inl] <;>
    rfl

/-- Realization of a 4-ary access-vector atom in any `selinuxLang` structure. -/
theorem realize_quadAtom {M : Type w} [(selinuxLang U R T C P).Structure M]
    (v : α → M) (q : SELinuxQuadRel) (t₁ t₂ t₃ t₄ : (selinuxLang U R T C P).Term α) :
    (quadAtom q t₁ t₂ t₃ t₄).Realize v ↔
      relQuad U R T C P q (t₁.realize v) (t₂.realize v) (t₃.realize v) (t₄.realize v) := by
  simp only [quadAtom, Formula.Realize, relQuad]
  refine iff_of_eq (congrArg (Structure.RelMap (L := selinuxLang U R T C P) (n := 4) q) ?_)
  funext i
  fin_cases i <;>
    simp only [Term.realize_relabel, Function.comp_def, Sum.elim_inl] <;>
    rfl

end FormulaCombinators

section SentencesAndTheories

variable {U R T C P : Type u}

/-- Ground sentence asserting `c` belongs to sort `s`. -/
def constSortSentence (s : SELinuxSortPred) (c : SELinuxConst U R T C P) :
    (selinuxLang U R T C P).Sentence :=
  sortAtom s (constTerm c)

/-- Ground sentence asserting two constants are unequal (`¬ (c₁ = c₂)`). -/
def constNeSentence (c₁ c₂ : SELinuxConst U R T C P) : (selinuxLang U R T C P).Sentence :=
  (Term.equal (constTerm c₁) (constTerm c₂)).not

/-- Ground sentence asserting `f(c) = intLit z` (e.g., `(= (user-id root_u) 0)`). -/
def uidEqSentence (f : SELinuxUnaryFun) (c : SELinuxConst U R T C P) (z : Int) :
    (selinuxLang U R T C P).Sentence :=
  Term.equal (unaryApp f (constTerm c)) (constTerm (SELinuxConst.intLit z))

/-- Ground sentence `(assert (user-has-role u r))`. -/
def userHasRoleSentence (u : U) (r : R) : (selinuxLang U R T C P).Sentence :=
  binAtom .userHasRole (constTerm (.user u)) (constTerm (.role r))

/-- Ground sentence `(assert (role-has-type r t))`. -/
def roleHasTypeSentence (r : R) (t : T) : (selinuxLang U R T C P).Sentence :=
  binAtom .roleHasType (constTerm (.role r)) (constTerm (.type t))

/-- Ground sentence `(assert (role-has-attribute-role r₁ r₂))`. -/
def roleHasAttrRoleSentence (r₁ r₂ : R) : (selinuxLang U R T C P).Sentence :=
  binAtom .roleHasAttrRole (constTerm (.role r₁)) (constTerm (.role r₂))

/-- Ground sentence `(assert (type-has-attribute t₁ t₂))`. -/
def typeHasAttrSentence (t₁ t₂ : T) : (selinuxLang U R T C P).Sentence :=
  binAtom .typeHasAttr (constTerm (.type t₁)) (constTerm (.type t₂))

/-- Ground sentence `(assert (av-allow st tt c p))`. -/
def avAllowSentence (st tt : T) (c : C) (p : P) : (selinuxLang U R T C P).Sentence :=
  quadAtom .avAllow (constTerm (.type st)) (constTerm (.type tt))
    (constTerm (.cls c)) (constTerm (.perm p))

/-- Ground sentence `(assert (av-neverallow st tt c p))`. -/
def avNeverallowSentence (st tt : T) (c : C) (p : P) : (selinuxLang U R T C P).Sentence :=
  quadAtom .avNeverallow (constTerm (.type st)) (constTerm (.type tt))
    (constTerm (.cls c)) (constTerm (.perm p))

/-- Ground sentence `(assert (effective-allow st tt c p))`. -/
def effectiveAllowSentence (st tt : T) (c : C) (p : P) : (selinuxLang U R T C P).Sentence :=
  quadAtom .effectiveAllow (constTerm (.type st)) (constTerm (.type tt))
    (constTerm (.cls c)) (constTerm (.perm p))

/-- Helper building the literal Appendix A UID assertion
`(assert (not (exists ((x S) (y S)) (= (f x) (f y)))))` (`main.tex:120, 346-348`). -/
noncomputable def literalUidSentence (s : SELinuxSortPred) (f : SELinuxUnaryFun) :
    (selinuxLang U R T C P).Sentence :=
  (Cslib.Logic.FO.closeEx (L := selinuxLang U R T C P) (Fin 2)
    (Cslib.Logic.FO.rel₁ (L := selinuxLang U R T C P) s (0 : Fin 2) ⊓
      Cslib.Logic.FO.rel₁ (L := selinuxLang U R T C P) s (1 : Fin 2) ⊓
      Term.equal (unaryApp f (.var (0 : Fin 2))) (unaryApp f (.var (1 : Fin 2))))).not

/-- Literal user-ID assertion from Section 3.1 (`main.tex:120`) and Appendix A (`main.tex:346`). -/
noncomputable def literalUserIdSentence : (selinuxLang U R T C P).Sentence :=
  literalUidSentence .isUser .userId

/-- Literal role-ID assertion from Appendix A (`main.tex:347`). -/
noncomputable def literalRoleIdSentence : (selinuxLang U R T C P).Sentence :=
  literalUidSentence .isRole .roleId

/-- Literal type-ID assertion from Appendix A (`main.tex:348`). -/
noncomputable def literalTypeIdSentence : (selinuxLang U R T C P).Sentence :=
  literalUidSentence .isType .typeId

/-- Helper building the repaired UID uniqueness assertion
`(assert (not (exists ((x S) (y S)) (and (not (= x y)) (= (f x) (f y))))))`. -/
noncomputable def repairedUidSentence (s : SELinuxSortPred) (f : SELinuxUnaryFun) :
    (selinuxLang U R T C P).Sentence :=
  (Cslib.Logic.FO.closeEx (L := selinuxLang U R T C P) (Fin 2)
    (Cslib.Logic.FO.rel₁ (L := selinuxLang U R T C P) s (0 : Fin 2) ⊓
      Cslib.Logic.FO.rel₁ (L := selinuxLang U R T C P) s (1 : Fin 2) ⊓
      (Cslib.Logic.FO.varEq (L := selinuxLang U R T C P) (0 : Fin 2) (1 : Fin 2)).not ⊓
      Term.equal (unaryApp f (.var (0 : Fin 2))) (unaryApp f (.var (1 : Fin 2))))).not

/-- Repaired user-ID injectivity sentence. -/
noncomputable def repairedUserIdSentence : (selinuxLang U R T C P).Sentence :=
  repairedUidSentence .isUser .userId

/-- Repaired role-ID injectivity sentence. -/
noncomputable def repairedRoleIdSentence : (selinuxLang U R T C P).Sentence :=
  repairedUidSentence .isRole .roleId

/-- Repaired type-ID injectivity sentence. -/
noncomputable def repairedTypeIdSentence : (selinuxLang U R T C P).Sentence :=
  repairedUidSentence .isType .typeId

/-- Appendix A role-attribute inheritance axiom (`main.tex:361-363`):
`∀ r₁ r₂ t, role-has-type r₂ t ∧ role-has-attribute-role r₁ r₂ → role-has-type r₁ t`. -/
noncomputable def roleAttrInheritanceSentence : (selinuxLang U R T C P).Sentence :=
  Cslib.Logic.FO.closeAll (L := selinuxLang U R T C P) (Fin 3)
    ((Cslib.Logic.FO.rel₁ (L := selinuxLang U R T C P) SELinuxSortPred.isRole (0 : Fin 3) ⊓
      Cslib.Logic.FO.rel₁ (L := selinuxLang U R T C P) SELinuxSortPred.isRole (1 : Fin 3) ⊓
      Cslib.Logic.FO.rel₁ (L := selinuxLang U R T C P) SELinuxSortPred.isType (2 : Fin 3) ⊓
      Cslib.Logic.FO.rel₂ (L := selinuxLang U R T C P) SELinuxBinRel.roleHasType
        (1 : Fin 3) (2 : Fin 3) ⊓
      Cslib.Logic.FO.rel₂ (L := selinuxLang U R T C P) SELinuxBinRel.roleHasAttrRole
        (0 : Fin 3) (1 : Fin 3)) ⟹
      Cslib.Logic.FO.rel₂ (L := selinuxLang U R T C P) SELinuxBinRel.roleHasType
        (0 : Fin 3) (2 : Fin 3))

/-- Appendix A source-type attribute inheritance axiom (`main.tex:364-366`):
`∀ t₁ t₂ tt c p, type-has-attribute t₁ t₂ ∧ av-allow t₂ tt c p → av-allow t₁ tt c p`. -/
noncomputable def srcTypeAttrInheritanceSentence : (selinuxLang U R T C P).Sentence :=
  Cslib.Logic.FO.closeAll (L := selinuxLang U R T C P) (Fin 5)
    ((Cslib.Logic.FO.rel₁ (L := selinuxLang U R T C P) SELinuxSortPred.isType (0 : Fin 5) ⊓
      Cslib.Logic.FO.rel₁ (L := selinuxLang U R T C P) SELinuxSortPred.isType (1 : Fin 5) ⊓
      Cslib.Logic.FO.rel₁ (L := selinuxLang U R T C P) SELinuxSortPred.isType (2 : Fin 5) ⊓
      Cslib.Logic.FO.rel₁ (L := selinuxLang U R T C P) SELinuxSortPred.isClass (3 : Fin 5) ⊓
      Cslib.Logic.FO.rel₁ (L := selinuxLang U R T C P) SELinuxSortPred.isPerm (4 : Fin 5) ⊓
      Cslib.Logic.FO.rel₂ (L := selinuxLang U R T C P) SELinuxBinRel.typeHasAttr
        (0 : Fin 5) (1 : Fin 5) ⊓
      quadAtom .avAllow (.var (1 : Fin 5)) (.var (2 : Fin 5))
        (.var (3 : Fin 5)) (.var (4 : Fin 5))) ⟹
      quadAtom .avAllow (.var (0 : Fin 5)) (.var (2 : Fin 5))
        (.var (3 : Fin 5)) (.var (4 : Fin 5)))

/-- Appendix A target-type attribute inheritance axiom (`main.tex:367-369`):
`∀ st t₁ t₂ c p, type-has-attribute t₁ t₂ ∧ av-allow st t₂ c p → av-allow st t₁ c p`. -/
noncomputable def tgtTypeAttrInheritanceSentence : (selinuxLang U R T C P).Sentence :=
  Cslib.Logic.FO.closeAll (L := selinuxLang U R T C P) (Fin 5)
    ((Cslib.Logic.FO.rel₁ (L := selinuxLang U R T C P) SELinuxSortPred.isType (0 : Fin 5) ⊓
      Cslib.Logic.FO.rel₁ (L := selinuxLang U R T C P) SELinuxSortPred.isType (1 : Fin 5) ⊓
      Cslib.Logic.FO.rel₁ (L := selinuxLang U R T C P) SELinuxSortPred.isType (2 : Fin 5) ⊓
      Cslib.Logic.FO.rel₁ (L := selinuxLang U R T C P) SELinuxSortPred.isClass (3 : Fin 5) ⊓
      Cslib.Logic.FO.rel₁ (L := selinuxLang U R T C P) SELinuxSortPred.isPerm (4 : Fin 5) ⊓
      Cslib.Logic.FO.rel₂ (L := selinuxLang U R T C P) SELinuxBinRel.typeHasAttr
        (1 : Fin 5) (2 : Fin 5) ⊓
      quadAtom .avAllow (.var (0 : Fin 5)) (.var (2 : Fin 5))
        (.var (3 : Fin 5)) (.var (4 : Fin 5))) ⟹
      quadAtom .avAllow (.var (0 : Fin 5)) (.var (1 : Fin 5))
        (.var (3 : Fin 5)) (.var (4 : Fin 5)))

/-- Appendix A `neverallow` axiom (`main.tex:372-374`):
`∀ st tt c p, (av-allow st tt c p ∧ av-neverallow st tt c p) → ¬ av-allow st tt c p`. -/
noncomputable def neverallowSupersedesSentence : (selinuxLang U R T C P).Sentence :=
  Cslib.Logic.FO.closeAll (L := selinuxLang U R T C P) (Fin 4)
    ((Cslib.Logic.FO.rel₁ (L := selinuxLang U R T C P) SELinuxSortPred.isType (0 : Fin 4) ⊓
      Cslib.Logic.FO.rel₁ (L := selinuxLang U R T C P) SELinuxSortPred.isType (1 : Fin 4) ⊓
      Cslib.Logic.FO.rel₁ (L := selinuxLang U R T C P) SELinuxSortPred.isClass (2 : Fin 4) ⊓
      Cslib.Logic.FO.rel₁ (L := selinuxLang U R T C P) SELinuxSortPred.isPerm (3 : Fin 4) ⊓
      (quadAtom .avAllow (.var (0 : Fin 4)) (.var (1 : Fin 4))
        (.var (2 : Fin 4)) (.var (3 : Fin 4)) ⊓
       quadAtom .avNeverallow (.var (0 : Fin 4)) (.var (1 : Fin 4))
        (.var (2 : Fin 4)) (.var (3 : Fin 4)))) ⟹
      (quadAtom .avAllow (.var (0 : Fin 4)) (.var (1 : Fin 4))
        (.var (2 : Fin 4)) (.var (3 : Fin 4))).not)

/-- Repaired override-semantics axiom for Section 3.3 (`main.tex:138`) and Section 4.2
(`main.tex:215`): `∀ st tt c p, effective-allow st tt c p ↔ av-allow st tt c p ∧ ¬ av-neverallow
st tt c p`. -/
noncomputable def effectiveAllowDefSentence : (selinuxLang U R T C P).Sentence :=
  Cslib.Logic.FO.closeAll (L := selinuxLang U R T C P) (Fin 4)
    ((Cslib.Logic.FO.rel₁ (L := selinuxLang U R T C P) SELinuxSortPred.isType (0 : Fin 4) ⊓
      Cslib.Logic.FO.rel₁ (L := selinuxLang U R T C P) SELinuxSortPred.isType (1 : Fin 4) ⊓
      Cslib.Logic.FO.rel₁ (L := selinuxLang U R T C P) SELinuxSortPred.isClass (2 : Fin 4) ⊓
      Cslib.Logic.FO.rel₁ (L := selinuxLang U R T C P) SELinuxSortPred.isPerm (3 : Fin 4)) ⟹
      (quadAtom .effectiveAllow (.var (0 : Fin 4)) (.var (1 : Fin 4))
        (.var (2 : Fin 4)) (.var (3 : Fin 4)) ⇔
      (quadAtom .avAllow (.var (0 : Fin 4)) (.var (1 : Fin 4))
        (.var (2 : Fin 4)) (.var (3 : Fin 4)) ⊓
       (quadAtom .avNeverallow (.var (0 : Fin 4)) (.var (1 : Fin 4))
        (.var (2 : Fin 4)) (.var (3 : Fin 4))).not)))

/-- Sort-typing assertions for every declared constant symbol. -/
def constSortTheory : (selinuxLang U R T C P).Theory :=
  { φ | (∃ u : U, φ = constSortSentence .isUser (.user u)) ∨
        (∃ r : R, φ = constSortSentence .isRole (.role r)) ∨
        (∃ t : T, φ = constSortSentence .isType (.type t)) ∨
        (∃ c : C, φ = constSortSentence .isClass (.cls c)) ∨
        (∃ p : P, φ = constSortSentence .isPerm (.perm p)) ∨
        (∃ z : Int, φ = constSortSentence .isInt (.intLit z)) }

/-- Background `Int`-numeral distinctness assertions (`intLit z₁ ≠ intLit z₂` for `z₁ ≠ z₂`). -/
def intDistinctTheory : (selinuxLang U R T C P).Theory :=
  { φ | ∃ z₁ z₂ : Int, z₁ ≠ z₂ ∧ φ = constNeSentence (.intLit z₁) (.intLit z₂) }

/-- Explicit UID assignment assertions (`user-id u = uId u`, `role-id r = rId r`,
`type-id t = tId t`) matching Section 3.1 (`main.tex:114`). -/
def uidAssignmentTheory (uId : U → Int) (rId : R → Int) (tId : T → Int) :
    (selinuxLang U R T C P).Theory :=
  { φ | (∃ u : U, φ = uidEqSentence .userId (.user u) (uId u)) ∨
        (∃ r : R, φ = uidEqSentence .roleId (.role r) (rId r)) ∨
        (∃ t : T, φ = uidEqSentence .typeId (.type t) (tId t)) }

/-- Literal Appendix A foundational prelude (`main.tex:333-375`) as a `FirstOrder.Language.Theory`.
-/
noncomputable def literalPreludeTheory : (selinuxLang U R T C P).Theory :=
  constSortTheory ∪
    {literalUserIdSentence, literalRoleIdSentence, literalTypeIdSentence,
      roleAttrInheritanceSentence, srcTypeAttrInheritanceSentence,
      tgtTypeAttrInheritanceSentence, neverallowSupersedesSentence}

/-- Repaired Appendix A foundational prelude replacing the contradictory UID assertions with
injectivity (`repairedUserIdSentence`, `repairedRoleIdSentence`, `repairedTypeIdSentence`). -/
noncomputable def repairedPreludeTheory : (selinuxLang U R T C P).Theory :=
  constSortTheory ∪ intDistinctTheory ∪
    {repairedUserIdSentence, repairedRoleIdSentence, repairedTypeIdSentence,
      roleAttrInheritanceSentence, srcTypeAttrInheritanceSentence,
      tgtTypeAttrInheritanceSentence, neverallowSupersedesSentence}

/-- Repaired override-semantics foundational prelude replacing the mutual-exclusion `neverallow`
rule with `effectiveAllowDefSentence`. -/
noncomputable def overridePreludeTheory : (selinuxLang U R T C P).Theory :=
  constSortTheory ∪ intDistinctTheory ∪
    {repairedUserIdSentence, repairedRoleIdSentence, repairedTypeIdSentence,
      roleAttrInheritanceSentence, srcTypeAttrInheritanceSentence,
      tgtTypeAttrInheritanceSentence, effectiveAllowDefSentence}

/-- Positive first-order assertions translated from an SELinux policy `pol` (`py.rs`,
Section 3 & Section 4.1, `main.tex:128-142, 209`). -/
def policyAssertionsTheory (pol : RBACPolicy U R T C P) : (selinuxLang U R T C P).Theory :=
  { φ | (∃ u r, pol.userHasRole u r ∧ φ = userHasRoleSentence u r) ∨
        (∃ r t, pol.roleHasType r t ∧ φ = roleHasTypeSentence r t) ∨
        (∃ r₁ r₂, pol.roleHasAttrRole r₁ r₂ ∧ φ = roleHasAttrRoleSentence r₁ r₂) ∨
        (∃ t₁ t₂, pol.typeHasAttr t₁ t₂ ∧ φ = typeHasAttrSentence t₁ t₂) ∨
        (∃ st tt c p, pol.avAllow st tt c p ∧ φ = avAllowSentence st tt c p) ∨
        (∃ st tt c p, pol.avNeverallow st tt c p ∧ φ = avNeverallowSentence st tt c p) }

/-- Full literal Appendix A SMT theory for a policy `pol`. -/
noncomputable def literalPolicyTheory (pol : RBACPolicy U R T C P) :
    (selinuxLang U R T C P).Theory :=
  literalPreludeTheory ∪ policyAssertionsTheory pol

/-- Full repaired Appendix A SMT theory for a policy `pol`. -/
noncomputable def repairedPolicyTheory (pol : RBACPolicy U R T C P) :
    (selinuxLang U R T C P).Theory :=
  repairedPreludeTheory ∪ policyAssertionsTheory pol

/-- Full repaired Appendix A SMT theory for a policy `pol` together with explicit UID assignments.
-/
noncomputable def repairedPolicyWithUidsTheory (pol : RBACPolicy U R T C P)
    (uId : U → Int) (rId : R → Int) (tId : T → Int) : (selinuxLang U R T C P).Theory :=
  repairedPolicyTheory pol ∪ uidAssignmentTheory uId rId tId

/-- Full override-semantics SMT theory for a policy `pol`. -/
noncomputable def overridePolicyTheory (pol : RBACPolicy U R T C P) :
    (selinuxLang U R T C P).Theory :=
  overridePreludeTheory ∪ policyAssertionsTheory pol

/-- Membership of user sort-typing sentence in `constSortTheory`. -/
theorem mem_constSortTheory_user (u : U) :
    constSortSentence (U := U) (R := R) (T := T) (C := C) (P := P) .isUser (.user u) ∈
      constSortTheory := Or.inl ⟨u, rfl⟩

/-- Membership of role sort-typing sentence in `constSortTheory`. -/
theorem mem_constSortTheory_role (r : R) :
    constSortSentence (U := U) (R := R) (T := T) (C := C) (P := P) .isRole (.role r) ∈
      constSortTheory := Or.inr (Or.inl ⟨r, rfl⟩)

/-- Membership of type sort-typing sentence in `constSortTheory`. -/
theorem mem_constSortTheory_type (t : T) :
    constSortSentence (U := U) (R := R) (T := T) (C := C) (P := P) .isType (.type t) ∈
      constSortTheory := Or.inr (Or.inr (Or.inl ⟨t, rfl⟩))

/-- Membership of class sort-typing sentence in `constSortTheory`. -/
theorem mem_constSortTheory_cls (c : C) :
    constSortSentence (U := U) (R := R) (T := T) (C := C) (P := P) .isClass (.cls c) ∈
      constSortTheory := Or.inr (Or.inr (Or.inr (Or.inl ⟨c, rfl⟩)))

/-- Membership of permission sort-typing sentence in `constSortTheory`. -/
theorem mem_constSortTheory_perm (p : P) :
    constSortSentence (U := U) (R := R) (T := T) (C := C) (P := P) .isPerm (.perm p) ∈
      constSortTheory := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, rfl⟩))))

/-- Subset inclusion `constSortTheory ⊆ literalPreludeTheory`. -/
theorem constSortTheory_subset_literalPreludeTheory :
    (constSortTheory : (selinuxLang U R T C P).Theory) ⊆ literalPreludeTheory :=
  Set.subset_union_left

/-- Subset inclusion `literalPreludeTheory ⊆ literalPolicyTheory pol`. -/
theorem literalPreludeTheory_subset_literalPolicyTheory (pol : RBACPolicy U R T C P) :
    (literalPreludeTheory : (selinuxLang U R T C P).Theory) ⊆ literalPolicyTheory pol :=
  Set.subset_union_left

/-- Membership of `literalUserIdSentence` in `literalPreludeTheory`. -/
theorem mem_literalPreludeTheory_userId :
    literalUserIdSentence (U := U) (R := R) (T := T) (C := C) (P := P) ∈ literalPreludeTheory :=
  Or.inr (Or.inl rfl)

/-- Membership of `literalRoleIdSentence` in `literalPreludeTheory`. -/
theorem mem_literalPreludeTheory_roleId :
    literalRoleIdSentence (U := U) (R := R) (T := T) (C := C) (P := P) ∈ literalPreludeTheory :=
  Or.inr (Or.inr (Or.inl rfl))

/-- Membership of `literalTypeIdSentence` in `literalPreludeTheory`. -/
theorem mem_literalPreludeTheory_typeId :
    literalTypeIdSentence (U := U) (R := R) (T := T) (C := C) (P := P) ∈ literalPreludeTheory :=
  Or.inr (Or.inr (Or.inr (Or.inl rfl)))

/-- Subset inclusion `constSortTheory ⊆ repairedPreludeTheory`. -/
theorem constSortTheory_subset_repairedPreludeTheory :
    (constSortTheory : (selinuxLang U R T C P).Theory) ⊆ repairedPreludeTheory :=
  Set.subset_union_left.trans Set.subset_union_left

/-- Subset inclusion `repairedPreludeTheory ⊆ repairedPolicyTheory pol`. -/
theorem repairedPreludeTheory_subset_repairedPolicyTheory (pol : RBACPolicy U R T C P) :
    (repairedPreludeTheory : (selinuxLang U R T C P).Theory) ⊆ repairedPolicyTheory pol :=
  Set.subset_union_left

/-- Subset inclusion `policyAssertionsTheory pol ⊆ repairedPolicyTheory pol`. -/
theorem policyAssertionsTheory_subset_repairedPolicyTheory (pol : RBACPolicy U R T C P) :
    policyAssertionsTheory pol ⊆ repairedPolicyTheory pol :=
  Set.subset_union_right

/-- Subset inclusion `repairedPolicyTheory pol ⊆ repairedPolicyWithUidsTheory pol ...`. -/
theorem repairedPolicyTheory_subset_withUids (pol : RBACPolicy U R T C P)
    (uId : U → Int) (rId : R → Int) (tId : T → Int) :
    repairedPolicyTheory pol ⊆ repairedPolicyWithUidsTheory pol uId rId tId :=
  Set.subset_union_left

/-- Subset inclusion `uidAssignmentTheory ... ⊆ repairedPolicyWithUidsTheory pol ...`. -/
theorem uidAssignmentTheory_subset_withUids (pol : RBACPolicy U R T C P)
    (uId : U → Int) (rId : R → Int) (tId : T → Int) :
    uidAssignmentTheory (U := U) (R := R) (T := T) (C := C) (P := P) uId rId tId ⊆
      repairedPolicyWithUidsTheory pol uId rId tId :=
  Set.subset_union_right

/-- Membership of `repairedUserIdSentence` in `repairedPreludeTheory`. -/
theorem mem_repairedPreludeTheory_userId :
    repairedUserIdSentence (U := U) (R := R) (T := T) (C := C) (P := P) ∈ repairedPreludeTheory :=
  Or.inr (Or.inl rfl)

/-- Membership of `srcTypeAttrInheritanceSentence` in `repairedPreludeTheory`. -/
theorem mem_repairedPreludeTheory_srcTypeAttr :
    srcTypeAttrInheritanceSentence (U := U) (R := R) (T := T) (C := C) (P := P) ∈
      repairedPreludeTheory :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))

/-- Membership of `tgtTypeAttrInheritanceSentence` in `repairedPreludeTheory`. -/
theorem mem_repairedPreludeTheory_tgtTypeAttr :
    tgtTypeAttrInheritanceSentence (U := U) (R := R) (T := T) (C := C) (P := P) ∈
      repairedPreludeTheory :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))

/-- Membership of `neverallowSupersedesSentence` in `repairedPreludeTheory`. -/
theorem mem_repairedPreludeTheory_neverallow :
    neverallowSupersedesSentence (U := U) (R := R) (T := T) (C := C) (P := P) ∈
      repairedPreludeTheory :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))

/-- Subset inclusion `constSortTheory ⊆ overridePreludeTheory`. -/
theorem constSortTheory_subset_overridePreludeTheory :
    (constSortTheory : (selinuxLang U R T C P).Theory) ⊆ overridePreludeTheory :=
  Set.subset_union_left.trans Set.subset_union_left

/-- Subset inclusion `overridePreludeTheory ⊆ overridePolicyTheory pol`. -/
theorem overridePreludeTheory_subset_overridePolicyTheory (pol : RBACPolicy U R T C P) :
    (overridePreludeTheory : (selinuxLang U R T C P).Theory) ⊆ overridePolicyTheory pol :=
  Set.subset_union_left

/-- Subset inclusion `policyAssertionsTheory pol ⊆ overridePolicyTheory pol`. -/
theorem policyAssertionsTheory_subset_overridePolicyTheory (pol : RBACPolicy U R T C P) :
    policyAssertionsTheory pol ⊆ overridePolicyTheory pol :=
  Set.subset_union_right

/-- Membership of `effectiveAllowDefSentence` in `overridePreludeTheory`. -/
theorem mem_overridePreludeTheory_effectiveAllowDef :
    effectiveAllowDefSentence (U := U) (R := R) (T := T) (C := C) (P := P) ∈
      overridePreludeTheory :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))

/-- Membership of a user-UID assertion in `uidAssignmentTheory`. -/
theorem mem_uidAssignmentTheory_user (uId : U → Int) (rId : R → Int) (tId : T → Int) (u : U) :
    uidEqSentence (U := U) (R := R) (T := T) (C := C) (P := P) .userId (.user u) (uId u) ∈
      uidAssignmentTheory uId rId tId := Or.inl ⟨u, rfl⟩

/-- Membership of a `neverallow` assertion in `policyAssertionsTheory pol`. -/
theorem mem_policyAssertionsTheory_avNeverallow {pol : RBACPolicy U R T C P}
    {st tt : T} {c : C} {p : P} (h : pol.avNeverallow st tt c p) :
    avNeverallowSentence (U := U) (R := R) (T := T) (C := C) (P := P) st tt c p ∈
      policyAssertionsTheory pol :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨st, tt, c, p, h, rfl⟩))))

/-- Membership of an `allow` assertion in `policyAssertionsTheory pol`. -/
theorem mem_policyAssertionsTheory_avAllow {pol : RBACPolicy U R T C P}
    {st tt : T} {c : C} {p : P} (h : pol.avAllow st tt c p) :
    avAllowSentence (U := U) (R := R) (T := T) (C := C) (P := P) st tt c p ∈
      policyAssertionsTheory pol :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨st, tt, c, p, h, rfl⟩))))

/-- Membership of a `typeHasAttr` assertion in `policyAssertionsTheory pol`. -/
theorem mem_policyAssertionsTheory_typeHasAttr {pol : RBACPolicy U R T C P}
    {t₁ t₂ : T} (h : pol.typeHasAttr t₁ t₂) :
    typeHasAttrSentence (U := U) (R := R) (T := T) (C := C) (P := P) t₁ t₂ ∈
      policyAssertionsTheory pol :=
  Or.inr (Or.inr (Or.inr (Or.inl ⟨t₁, t₂, h, rfl⟩)))

end SentencesAndTheories

section RealizationLemmas

variable {U R T C P : Type u} {M : Type w} [(selinuxLang U R T C P).Structure M]

/-- Realization of `Cslib.Logic.FO.rel₁` specialized to `SELinuxSortPred`. -/
theorem realize_fo_rel₁ {V : Type*} (v : V → M) (s : SELinuxSortPred) (i : V) :
    (Cslib.Logic.FO.rel₁ (L := selinuxLang U R T C P) s i).Realize v ↔
      relSort U R T C P s (v i) := by
  simpa only [relSort] using Cslib.Logic.FO.realize_rel₁ (L := selinuxLang U R T C P) v s i

/-- Realization of `Cslib.Logic.FO.rel₂` specialized to `SELinuxBinRel`. -/
theorem realize_fo_rel₂ {V : Type*} (v : V → M) (r : SELinuxBinRel) (i j : V) :
    (Cslib.Logic.FO.rel₂ (L := selinuxLang U R T C P) r i j).Realize v ↔
      relBin U R T C P r (v i) (v j) := by
  simpa only [relBin] using Cslib.Logic.FO.realize_rel₂ (L := selinuxLang U R T C P) v r i j

/-- Realization of `constSortSentence`. -/
theorem realize_constSortSentence (s : SELinuxSortPred) (c : SELinuxConst U R T C P) :
    M ⊨ constSortSentence (U := U) (R := R) (T := T) (C := C) (P := P) s c ↔
      relSort U R T C P s (interpConst U R T C P (M := M) c) := by
  simp only [Sentence.Realize, constSortSentence, realize_sortAtom, realize_constTerm]

/-- Realization of `constNeSentence`. -/
theorem realize_constNeSentence (c₁ c₂ : SELinuxConst U R T C P) :
    M ⊨ constNeSentence (U := U) (R := R) (T := T) (C := C) (P := P) c₁ c₂ ↔
      interpConst U R T C P (M := M) c₁ ≠ interpConst U R T C P (M := M) c₂ := by
  simp only [Sentence.Realize, constNeSentence, Formula.realize_not, Formula.realize_equal,
    realize_constTerm]

/-- Realization of `uidEqSentence`. -/
theorem realize_uidEqSentence (f : SELinuxUnaryFun) (c : SELinuxConst U R T C P) (z : Int) :
    M ⊨ uidEqSentence (U := U) (R := R) (T := T) (C := C) (P := P) f c z ↔
      funUid U R T C P f (interpConst U R T C P (M := M) c) =
        interpConst U R T C P (M := M) (.intLit z) := by
  simp only [Sentence.Realize, uidEqSentence, Formula.realize_equal, realize_unaryApp,
    realize_constTerm]

/-- Realization of `userHasRoleSentence`. -/
theorem realize_userHasRoleSentence (u : U) (r : R) :
    M ⊨ userHasRoleSentence (U := U) (R := R) (T := T) (C := C) (P := P) u r ↔
      relBin U R T C P .userHasRole
        (interpConst U R T C P (M := M) (.user u))
        (interpConst U R T C P (M := M) (.role r)) := by
  simp only [Sentence.Realize, userHasRoleSentence, realize_binAtom, realize_constTerm]

/-- Realization of `roleHasTypeSentence`. -/
theorem realize_roleHasTypeSentence (r : R) (t : T) :
    M ⊨ roleHasTypeSentence (U := U) (R := R) (T := T) (C := C) (P := P) r t ↔
      relBin U R T C P .roleHasType
        (interpConst U R T C P (M := M) (.role r))
        (interpConst U R T C P (M := M) (.type t)) := by
  simp only [Sentence.Realize, roleHasTypeSentence, realize_binAtom, realize_constTerm]

/-- Realization of `roleHasAttrRoleSentence`. -/
theorem realize_roleHasAttrRoleSentence (r₁ r₂ : R) :
    M ⊨ roleHasAttrRoleSentence (U := U) (R := R) (T := T) (C := C) (P := P) r₁ r₂ ↔
      relBin U R T C P .roleHasAttrRole
        (interpConst U R T C P (M := M) (.role r₁))
        (interpConst U R T C P (M := M) (.role r₂)) := by
  simp only [Sentence.Realize, roleHasAttrRoleSentence, realize_binAtom, realize_constTerm]

/-- Realization of `typeHasAttrSentence`. -/
theorem realize_typeHasAttrSentence (t₁ t₂ : T) :
    M ⊨ typeHasAttrSentence (U := U) (R := R) (T := T) (C := C) (P := P) t₁ t₂ ↔
      relBin U R T C P .typeHasAttr
        (interpConst U R T C P (M := M) (.type t₁))
        (interpConst U R T C P (M := M) (.type t₂)) := by
  simp only [Sentence.Realize, typeHasAttrSentence, realize_binAtom, realize_constTerm]

/-- Realization of `avAllowSentence`. -/
theorem realize_avAllowSentence (st tt : T) (c : C) (p : P) :
    M ⊨ avAllowSentence (U := U) (R := R) (T := T) (C := C) (P := P) st tt c p ↔
      relQuad U R T C P .avAllow
        (interpConst U R T C P (M := M) (.type st))
        (interpConst U R T C P (M := M) (.type tt))
        (interpConst U R T C P (M := M) (.cls c))
        (interpConst U R T C P (M := M) (.perm p)) := by
  simp only [Sentence.Realize, avAllowSentence, realize_quadAtom, realize_constTerm]

/-- Realization of `avNeverallowSentence`. -/
theorem realize_avNeverallowSentence (st tt : T) (c : C) (p : P) :
    M ⊨ avNeverallowSentence (U := U) (R := R) (T := T) (C := C) (P := P) st tt c p ↔
      relQuad U R T C P .avNeverallow
        (interpConst U R T C P (M := M) (.type st))
        (interpConst U R T C P (M := M) (.type tt))
        (interpConst U R T C P (M := M) (.cls c))
        (interpConst U R T C P (M := M) (.perm p)) := by
  simp only [Sentence.Realize, avNeverallowSentence, realize_quadAtom, realize_constTerm]

/-- Realization of `effectiveAllowSentence`. -/
theorem realize_effectiveAllowSentence (st tt : T) (c : C) (p : P) :
    M ⊨ effectiveAllowSentence (U := U) (R := R) (T := T) (C := C) (P := P) st tt c p ↔
      relQuad U R T C P .effectiveAllow
        (interpConst U R T C P (M := M) (.type st))
        (interpConst U R T C P (M := M) (.type tt))
        (interpConst U R T C P (M := M) (.cls c))
        (interpConst U R T C P (M := M) (.perm p)) := by
  simp only [Sentence.Realize, effectiveAllowSentence, realize_quadAtom, realize_constTerm]

/-- Realization of `literalUidSentence`. -/
theorem realize_literalUidSentence (s : SELinuxSortPred) (f : SELinuxUnaryFun) :
    M ⊨ literalUidSentence (U := U) (R := R) (T := T) (C := C) (P := P) s f ↔
      ¬ ∃ x y : M,
        relSort U R T C P s x ∧
        relSort U R T C P s y ∧
        funUid U R T C P f x = funUid U R T C P f y := by
  simp only [literalUidSentence, Sentence.realize_not, Cslib.Logic.FO.realize_closeEx,
    Formula.realize_inf, realize_fo_rel₁, Formula.realize_equal, realize_unaryApp,
    Term.realize_var]
  constructor
  · intro h ⟨x, y, hx, hy, hEq⟩
    exact h ⟨![x, y], ⟨hx, hy⟩, hEq⟩
  · intro h ⟨v, ⟨h0, h1⟩, hEq⟩
    exact h ⟨v 0, v 1, h0, h1, hEq⟩

/-- Realization of `literalUserIdSentence`. -/
theorem realize_literalUserIdSentence :
    M ⊨ literalUserIdSentence (U := U) (R := R) (T := T) (C := C) (P := P) ↔
      ¬ ∃ x y : M, relSort U R T C P .isUser x ∧ relSort U R T C P .isUser y ∧
        funUid U R T C P .userId x = funUid U R T C P .userId y :=
  realize_literalUidSentence .isUser .userId

/-- Realization of `literalRoleIdSentence`. -/
theorem realize_literalRoleIdSentence :
    M ⊨ literalRoleIdSentence (U := U) (R := R) (T := T) (C := C) (P := P) ↔
      ¬ ∃ x y : M, relSort U R T C P .isRole x ∧ relSort U R T C P .isRole y ∧
        funUid U R T C P .roleId x = funUid U R T C P .roleId y :=
  realize_literalUidSentence .isRole .roleId

/-- Realization of `literalTypeIdSentence`. -/
theorem realize_literalTypeIdSentence :
    M ⊨ literalTypeIdSentence (U := U) (R := R) (T := T) (C := C) (P := P) ↔
      ¬ ∃ x y : M, relSort U R T C P .isType x ∧ relSort U R T C P .isType y ∧
        funUid U R T C P .typeId x = funUid U R T C P .typeId y :=
  realize_literalUidSentence .isType .typeId

/-- Realization of `repairedUidSentence`. -/
theorem realize_repairedUidSentence (s : SELinuxSortPred) (f : SELinuxUnaryFun) :
    M ⊨ repairedUidSentence (U := U) (R := R) (T := T) (C := C) (P := P) s f ↔
      ¬ ∃ x y : M,
        relSort U R T C P s x ∧
        relSort U R T C P s y ∧
        x ≠ y ∧
        funUid U R T C P f x = funUid U R T C P f y := by
  simp only [repairedUidSentence, Sentence.realize_not, Cslib.Logic.FO.realize_closeEx,
    Formula.realize_inf, realize_fo_rel₁, Formula.realize_not, Cslib.Logic.FO.realize_varEq,
    Formula.realize_equal, realize_unaryApp, Term.realize_var]
  constructor
  · intro h ⟨x, y, hx, hy, hne, hEq⟩
    exact h ⟨![x, y], ⟨⟨hx, hy⟩, hne⟩, hEq⟩
  · intro h ⟨v, ⟨⟨h0, h1⟩, hne⟩, hEq⟩
    exact h ⟨v 0, v 1, h0, h1, hne, hEq⟩

/-- Realization of `repairedUserIdSentence`. -/
theorem realize_repairedUserIdSentence :
    M ⊨ repairedUserIdSentence (U := U) (R := R) (T := T) (C := C) (P := P) ↔
      ¬ ∃ x y : M, relSort U R T C P .isUser x ∧ relSort U R T C P .isUser y ∧ x ≠ y ∧
        funUid U R T C P .userId x = funUid U R T C P .userId y :=
  realize_repairedUidSentence .isUser .userId

/-- Realization of `roleAttrInheritanceSentence`. -/
theorem realize_roleAttrInheritanceSentence :
    M ⊨ roleAttrInheritanceSentence (U := U) (R := R) (T := T) (C := C) (P := P) ↔
      ∀ r₁ r₂ t : M,
        relSort U R T C P .isRole r₁ →
        relSort U R T C P .isRole r₂ →
        relSort U R T C P .isType t →
        relBin U R T C P .roleHasType r₂ t →
        relBin U R T C P .roleHasAttrRole r₁ r₂ →
        relBin U R T C P .roleHasType r₁ t := by
  simp only [roleAttrInheritanceSentence, Cslib.Logic.FO.realize_closeAll,
    Formula.realize_imp, Formula.realize_inf, realize_fo_rel₁, realize_fo_rel₂]
  constructor
  · intro h r₁ r₂ t hr₁ hr₂ ht hrt hattr
    exact h ![r₁, r₂, t] ⟨⟨⟨⟨hr₁, hr₂⟩, ht⟩, hrt⟩, hattr⟩
  · intro h v ⟨⟨⟨⟨hr₁, hr₂⟩, ht⟩, hrt⟩, hattr⟩
    exact h (v 0) (v 1) (v 2) hr₁ hr₂ ht hrt hattr

/-- Realization of `srcTypeAttrInheritanceSentence`. -/
theorem realize_srcTypeAttrInheritanceSentence :
    M ⊨ srcTypeAttrInheritanceSentence (U := U) (R := R) (T := T) (C := C) (P := P) ↔
      ∀ t₁ t₂ tt c p : M,
        relSort U R T C P .isType t₁ →
        relSort U R T C P .isType t₂ →
        relSort U R T C P .isType tt →
        relSort U R T C P .isClass c →
        relSort U R T C P .isPerm p →
        relBin U R T C P .typeHasAttr t₁ t₂ →
        relQuad U R T C P .avAllow t₂ tt c p →
        relQuad U R T C P .avAllow t₁ tt c p := by
  simp only [srcTypeAttrInheritanceSentence, Cslib.Logic.FO.realize_closeAll,
    Formula.realize_imp, Formula.realize_inf, realize_fo_rel₁, realize_fo_rel₂,
    realize_quadAtom, Term.realize_var]
  constructor
  · intro h t₁ t₂ tt c p ht₁ ht₂ htt hc hp hattr hall
    exact h ![t₁, t₂, tt, c, p] ⟨⟨⟨⟨⟨⟨ht₁, ht₂⟩, htt⟩, hc⟩, hp⟩, hattr⟩, hall⟩
  · intro h v ⟨⟨⟨⟨⟨⟨ht₁, ht₂⟩, htt⟩, hc⟩, hp⟩, hattr⟩, hall⟩
    exact h (v 0) (v 1) (v 2) (v 3) (v 4) ht₁ ht₂ htt hc hp hattr hall

/-- Realization of `tgtTypeAttrInheritanceSentence`. -/
theorem realize_tgtTypeAttrInheritanceSentence :
    M ⊨ tgtTypeAttrInheritanceSentence (U := U) (R := R) (T := T) (C := C) (P := P) ↔
      ∀ st t₁ t₂ c p : M,
        relSort U R T C P .isType st →
        relSort U R T C P .isType t₁ →
        relSort U R T C P .isType t₂ →
        relSort U R T C P .isClass c →
        relSort U R T C P .isPerm p →
        relBin U R T C P .typeHasAttr t₁ t₂ →
        relQuad U R T C P .avAllow st t₂ c p →
        relQuad U R T C P .avAllow st t₁ c p := by
  simp only [tgtTypeAttrInheritanceSentence, Cslib.Logic.FO.realize_closeAll,
    Formula.realize_imp, Formula.realize_inf, realize_fo_rel₁, realize_fo_rel₂,
    realize_quadAtom, Term.realize_var]
  constructor
  · intro h st t₁ t₂ c p hst ht₁ ht₂ hc hp hattr hall
    exact h ![st, t₁, t₂, c, p] ⟨⟨⟨⟨⟨⟨hst, ht₁⟩, ht₂⟩, hc⟩, hp⟩, hattr⟩, hall⟩
  · intro h v ⟨⟨⟨⟨⟨⟨hst, ht₁⟩, ht₂⟩, hc⟩, hp⟩, hattr⟩, hall⟩
    exact h (v 0) (v 1) (v 2) (v 3) (v 4) hst ht₁ ht₂ hc hp hattr hall

/-- Realization of `neverallowSupersedesSentence`. -/
theorem realize_neverallowSupersedesSentence :
    M ⊨ neverallowSupersedesSentence (U := U) (R := R) (T := T) (C := C) (P := P) ↔
      ∀ st tt c p : M,
        relSort U R T C P .isType st →
        relSort U R T C P .isType tt →
        relSort U R T C P .isClass c →
        relSort U R T C P .isPerm p →
        relQuad U R T C P .avAllow st tt c p →
        relQuad U R T C P .avNeverallow st tt c p →
        False := by
  simp only [neverallowSupersedesSentence, Cslib.Logic.FO.realize_closeAll,
    Formula.realize_imp, Formula.realize_inf, Formula.realize_not, realize_fo_rel₁,
    realize_quadAtom, Term.realize_var]
  constructor
  · intro h st tt c p hst htt hc hp hall hnev
    exact h ![st, tt, c, p] ⟨⟨⟨⟨hst, htt⟩, hc⟩, hp⟩, ⟨hall, hnev⟩⟩ hall
  · intro h v ⟨⟨⟨⟨hst, htt⟩, hc⟩, hp⟩, ⟨hall, hnev⟩⟩ _
    exact h (v 0) (v 1) (v 2) (v 3) hst htt hc hp hall hnev

/-- Realization of `effectiveAllowDefSentence`. -/
theorem realize_effectiveAllowDefSentence :
    M ⊨ effectiveAllowDefSentence (U := U) (R := R) (T := T) (C := C) (P := P) ↔
      ∀ st tt c p : M,
        relSort U R T C P .isType st →
        relSort U R T C P .isType tt →
        relSort U R T C P .isClass c →
        relSort U R T C P .isPerm p →
        (relQuad U R T C P .effectiveAllow st tt c p ↔
          relQuad U R T C P .avAllow st tt c p ∧
          ¬ relQuad U R T C P .avNeverallow st tt c p) := by
  simp only [effectiveAllowDefSentence, Cslib.Logic.FO.realize_closeAll,
    Formula.realize_imp, Formula.realize_inf, Formula.realize_iff, Formula.realize_not,
    realize_fo_rel₁, realize_quadAtom, Term.realize_var]
  constructor
  · intro h st tt c p hst htt hc hp
    exact h ![st, tt, c, p] ⟨⟨⟨hst, htt⟩, hc⟩, hp⟩
  · intro h v ⟨⟨⟨hst, htt⟩, hc⟩, hp⟩
    exact h (v 0) (v 1) (v 2) (v 3) hst htt hc hp

/-- In any first-order model of `constSortTheory`, `roleAttrInheritanceSentence`, and
`policyAssertionsTheory pol`, every `pol.derivedRoleHasType r t` holds in `M`. -/
theorem derivedRoleHasType_realize {pol : RBACPolicy U R T C P}
    (hsort : M ⊨ (constSortTheory : (selinuxLang U R T C P).Theory))
    (hinh : M ⊨ roleAttrInheritanceSentence (U := U) (R := R) (T := T) (C := C) (P := P))
    (hpol : M ⊨ policyAssertionsTheory pol) {r : R} {t : T}
    (h : pol.derivedRoleHasType r t) :
    M ⊨ roleHasTypeSentence (U := U) (R := R) (T := T) (C := C) (P := P) r t := by
  have hinh' := (realize_roleAttrInheritanceSentence (M := M)).1 hinh
  refine pol.derivedRoleHasType_minimal
    (S := fun r' t' ↦ M ⊨ roleHasTypeSentence (U := U) (R := R) (T := T) (C := C) (P := P) r' t')
    ?_ ?_ h
  · intro r' t' hrt
    exact hpol.realize_of_mem _ (Or.inr (Or.inl ⟨r', t', hrt, rfl⟩))
  · intro r₁ r₂ t' hS hattr
    have hr₁ : relSort U R T C P .isRole (interpConst U R T C P (M := M) (.role r₁)) :=
      (realize_constSortSentence .isRole (.role r₁)).1
        (hsort.realize_of_mem _ (Or.inr (Or.inl ⟨r₁, rfl⟩)))
    have hr₂ : relSort U R T C P .isRole (interpConst U R T C P (M := M) (.role r₂)) :=
      (realize_constSortSentence .isRole (.role r₂)).1
        (hsort.realize_of_mem _ (Or.inr (Or.inl ⟨r₂, rfl⟩)))
    have ht' : relSort U R T C P .isType (interpConst U R T C P (M := M) (.type t')) :=
      (realize_constSortSentence .isType (.type t')).1
        (hsort.realize_of_mem _ (Or.inr (Or.inr (Or.inl ⟨t', rfl⟩))))
    have hattr' := (realize_roleHasAttrRoleSentence r₁ r₂).1
      (hpol.realize_of_mem _ (Or.inr (Or.inr (Or.inl ⟨r₁, r₂, hattr, rfl⟩))))
    have hS' := (realize_roleHasTypeSentence r₂ t').1 hS
    exact (realize_roleHasTypeSentence r₁ t').2 (hinh' _ _ _ hr₁ hr₂ ht' hS' hattr')

/-- In any first-order model of `constSortTheory`, both type-attribute inheritance axioms, and
`policyAssertionsTheory pol`, every `pol.derivedAvAllow st tt c p` holds in `M`. -/
theorem derivedAvAllow_realize {pol : RBACPolicy U R T C P}
    (hsort : M ⊨ (constSortTheory : (selinuxLang U R T C P).Theory))
    (hsrc : M ⊨ srcTypeAttrInheritanceSentence (U := U) (R := R) (T := T) (C := C) (P := P))
    (htgt : M ⊨ tgtTypeAttrInheritanceSentence (U := U) (R := R) (T := T) (C := C) (P := P))
    (hpol : M ⊨ policyAssertionsTheory pol) {st tt : T} {c : C} {p : P}
    (h : pol.derivedAvAllow st tt c p) :
    M ⊨ avAllowSentence (U := U) (R := R) (T := T) (C := C) (P := P) st tt c p := by
  have hsrc' := (realize_srcTypeAttrInheritanceSentence (M := M)).1 hsrc
  have htgt' := (realize_tgtTypeAttrInheritanceSentence (M := M)).1 htgt
  have hisT : ∀ x : T, relSort U R T C P .isType (interpConst U R T C P (M := M) (.type x)) :=
    fun x ↦ (realize_constSortSentence .isType (.type x)).1
      (hsort.realize_of_mem _ (Or.inr (Or.inr (Or.inl ⟨x, rfl⟩))))
  have hisC : ∀ x : C, relSort U R T C P .isClass (interpConst U R T C P (M := M) (.cls x)) :=
    fun x ↦ (realize_constSortSentence .isClass (.cls x)).1
      (hsort.realize_of_mem _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, rfl⟩)))))
  have hisP : ∀ x : P, relSort U R T C P .isPerm (interpConst U R T C P (M := M) (.perm x)) :=
    fun x ↦ (realize_constSortSentence .isPerm (.perm x)).1
      (hsort.realize_of_mem _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, rfl⟩))))))
  refine pol.derivedAvAllow_minimal
    (A := fun s t c' p' ↦ M ⊨ avAllowSentence (U := U) (R := R) (T := T) (C := C) (P := P)
      s t c' p')
    ?_ ?_ ?_ h
  · intro s t c' p' hall
    exact hpol.realize_of_mem _
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨s, t, c', p', hall, rfl⟩)))))
  · intro t₁ t₂ tt' c' p' hattr hA
    have hattr' := (realize_typeHasAttrSentence t₁ t₂).1
      (hpol.realize_of_mem _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨t₁, t₂, hattr, rfl⟩)))))
    have hA' := (realize_avAllowSentence t₂ tt' c' p').1 hA
    exact (realize_avAllowSentence t₁ tt' c' p').2
      (hsrc' _ _ _ _ _ (hisT t₁) (hisT t₂) (hisT tt') (hisC c') (hisP p') hattr' hA')
  · intro st' t₁ t₂ c' p' hattr hA
    have hattr' := (realize_typeHasAttrSentence t₁ t₂).1
      (hpol.realize_of_mem _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨t₁, t₂, hattr, rfl⟩)))))
    have hA' := (realize_avAllowSentence st' t₂ c' p').1 hA
    exact (realize_avAllowSentence st' t₁ c' p').2
      (htgt' _ _ _ _ _ (hisT st') (hisT t₁) (hisT t₂) (hisC c') (hisP p') hattr' hA')

end RealizationLemmas

section CanonicalModels

variable {U R T C P : Type u}

/-- Disjoint union of the five SELinux context sorts and `Int`, serving as the one-sorted domain
of canonical `selinuxLang` structures. -/
inductive SELinuxDomain (U R T C P : Type u) : Type u
  /-- Element of the `User` sort. -/
  | user : U → SELinuxDomain U R T C P
  /-- Element of the `Role` sort. -/
  | role : R → SELinuxDomain U R T C P
  /-- Element of the `Type` sort. -/
  | type : T → SELinuxDomain U R T C P
  /-- Element of the `Class` sort. -/
  | cls : C → SELinuxDomain U R T C P
  /-- Element of the `Permission` sort. -/
  | perm : P → SELinuxDomain U R T C P
  /-- Element of the `Int` sort. -/
  | intVal : Int → SELinuxDomain U R T C P

instance : Nonempty (SELinuxDomain U R T C P) := ⟨.intVal 0⟩

/-- Carrier wrapper indexing a `selinuxLang` structure by a multi-sorted `RBACInterpretation`. -/
@[ext]
structure ModelCarrier (I : RBACInterpretation U R T C P) : Type u where
  /-- Underlying tagged element of `SELinuxDomain`. -/
  val : SELinuxDomain U R T C P

instance (I : RBACInterpretation U R T C P) : Nonempty (ModelCarrier I) := ⟨⟨.intVal 0⟩⟩

/-- Canonical `FirstOrder.Language.Structure` on `ModelCarrier I` induced by `I`. -/
instance instStructureModelCarrier (I : RBACInterpretation U R T C P) :
    (selinuxLang U R T C P).Structure (ModelCarrier I) where
  funMap {n} f v :=
    match n, f with
    | 0, .user u => ⟨.user u⟩
    | 0, .role r => ⟨.role r⟩
    | 0, .type t => ⟨.type t⟩
    | 0, .cls c => ⟨.cls c⟩
    | 0, .perm p => ⟨.perm p⟩
    | 0, .intLit z => ⟨.intVal z⟩
    | 1, ⟨.userId⟩ =>
        match (v 0).val with
        | .user u => ⟨.intVal (I.userId u)⟩
        | _ => ⟨.intVal 0⟩
    | 1, ⟨.roleId⟩ =>
        match (v 0).val with
        | .role r => ⟨.intVal (I.roleId r)⟩
        | _ => ⟨.intVal 0⟩
    | 1, ⟨.typeId⟩ =>
        match (v 0).val with
        | .type t => ⟨.intVal (I.typeId t)⟩
        | _ => ⟨.intVal 0⟩
    | _ + 2, f => PEmpty.elim f
  RelMap {n} r v :=
    match n, r with
    | 1, .isUser => ∃ u, (v 0).val = .user u
    | 1, .isRole => ∃ r, (v 0).val = .role r
    | 1, .isType => ∃ t, (v 0).val = .type t
    | 1, .isClass => ∃ c, (v 0).val = .cls c
    | 1, .isPerm => ∃ p, (v 0).val = .perm p
    | 1, .isInt => ∃ z, (v 0).val = .intVal z
    | 2, .userHasRole => ∃ u r, (v 0).val = .user u ∧ (v 1).val = .role r ∧ I.userHasRole u r
    | 2, .roleHasType => ∃ r t, (v 0).val = .role r ∧ (v 1).val = .type t ∧ I.roleHasType r t
    | 2, .typeHasAttr => ∃ t₁ t₂, (v 0).val = .type t₁ ∧ (v 1).val = .type t₂ ∧ I.typeHasAttr t₁ t₂
    | 2, .roleHasAttrRole =>
        ∃ r₁ r₂, (v 0).val = .role r₁ ∧ (v 1).val = .role r₂ ∧ I.roleHasAttrRole r₁ r₂
    | 4, .avAllow =>
        ∃ st tt c p, (v 0).val = .type st ∧ (v 1).val = .type tt ∧
          (v 2).val = .cls c ∧ (v 3).val = .perm p ∧ I.avAllow st tt c p
    | 4, .avNeverallow =>
        ∃ st tt c p, (v 0).val = .type st ∧ (v 1).val = .type tt ∧
          (v 2).val = .cls c ∧ (v 3).val = .perm p ∧ I.avNeverallow st tt c p
    | 4, .effectiveAllow =>
        ∃ st tt c p, (v 0).val = .type st ∧ (v 1).val = .type tt ∧
          (v 2).val = .cls c ∧ (v 3).val = .perm p ∧
          I.avAllow st tt c p ∧ ¬ I.avNeverallow st tt c p
    | 0, r => PEmpty.elim r
    | 3, r => PEmpty.elim r
    | _ + 5, r => PEmpty.elim r

namespace ModelCarrier

/-- Evaluation of `interpConst` in `ModelCarrier I` on a user constant. -/
@[simp]
theorem interpConst_user (I : RBACInterpretation U R T C P) (u : U) :
    interpConst U R T C P (M := ModelCarrier I) (.user u) = ⟨.user u⟩ := by rfl

/-- Evaluation of `interpConst` in `ModelCarrier I` on a role constant. -/
@[simp]
theorem interpConst_role (I : RBACInterpretation U R T C P) (r : R) :
    interpConst U R T C P (M := ModelCarrier I) (.role r) = ⟨.role r⟩ := by rfl

/-- Evaluation of `interpConst` in `ModelCarrier I` on a type constant. -/
@[simp]
theorem interpConst_type (I : RBACInterpretation U R T C P) (t : T) :
    interpConst U R T C P (M := ModelCarrier I) (.type t) = ⟨.type t⟩ := by rfl

/-- Evaluation of `interpConst` in `ModelCarrier I` on a class constant. -/
@[simp]
theorem interpConst_cls (I : RBACInterpretation U R T C P) (c : C) :
    interpConst U R T C P (M := ModelCarrier I) (.cls c) = ⟨.cls c⟩ := by rfl

/-- Evaluation of `interpConst` in `ModelCarrier I` on a permission constant. -/
@[simp]
theorem interpConst_perm (I : RBACInterpretation U R T C P) (p : P) :
    interpConst U R T C P (M := ModelCarrier I) (.perm p) = ⟨.perm p⟩ := by rfl

/-- Evaluation of `interpConst` in `ModelCarrier I` on an integer literal constant. -/
@[simp]
theorem interpConst_intLit (I : RBACInterpretation U R T C P) (z : Int) :
    interpConst U R T C P (M := ModelCarrier I) (.intLit z) = ⟨.intVal z⟩ := by rfl

/-- Sort predicate characterization for `isUser` in `ModelCarrier I`. -/
theorem relSort_isUser_iff (I : RBACInterpretation U R T C P) (x : ModelCarrier I) :
    relSort U R T C P .isUser x ↔ ∃ u, x.val = .user u := by rfl

/-- Sort predicate characterization for `isRole` in `ModelCarrier I`. -/
theorem relSort_isRole_iff (I : RBACInterpretation U R T C P) (x : ModelCarrier I) :
    relSort U R T C P .isRole x ↔ ∃ r, x.val = .role r := by rfl

/-- Sort predicate characterization for `isType` in `ModelCarrier I`. -/
theorem relSort_isType_iff (I : RBACInterpretation U R T C P) (x : ModelCarrier I) :
    relSort U R T C P .isType x ↔ ∃ t, x.val = .type t := by rfl

/-- Sort predicate characterization for `isClass` in `ModelCarrier I`. -/
theorem relSort_isClass_iff (I : RBACInterpretation U R T C P) (x : ModelCarrier I) :
    relSort U R T C P .isClass x ↔ ∃ c, x.val = .cls c := by rfl

/-- Sort predicate characterization for `isPerm` in `ModelCarrier I`. -/
theorem relSort_isPerm_iff (I : RBACInterpretation U R T C P) (x : ModelCarrier I) :
    relSort U R T C P .isPerm x ↔ ∃ p, x.val = .perm p := by rfl

/-- Binary relation characterization for `userHasRole` in `ModelCarrier I`. -/
theorem relBin_userHasRole_iff (I : RBACInterpretation U R T C P) (x y : ModelCarrier I) :
    relBin U R T C P .userHasRole x y ↔
      ∃ u r, x.val = .user u ∧ y.val = .role r ∧ I.userHasRole u r := by rfl

/-- Binary relation characterization for `roleHasType` in `ModelCarrier I`. -/
theorem relBin_roleHasType_iff (I : RBACInterpretation U R T C P) (x y : ModelCarrier I) :
    relBin U R T C P .roleHasType x y ↔
      ∃ r t, x.val = .role r ∧ y.val = .type t ∧ I.roleHasType r t := by rfl

/-- Binary relation characterization for `typeHasAttr` in `ModelCarrier I`. -/
theorem relBin_typeHasAttr_iff (I : RBACInterpretation U R T C P) (x y : ModelCarrier I) :
    relBin U R T C P .typeHasAttr x y ↔
      ∃ t₁ t₂, x.val = .type t₁ ∧ y.val = .type t₂ ∧ I.typeHasAttr t₁ t₂ := by rfl

/-- 4-ary relation characterization for `avAllow` in `ModelCarrier I`. -/
theorem relQuad_avAllow_iff (I : RBACInterpretation U R T C P)
    (x₁ x₂ x₃ x₄ : ModelCarrier I) :
    relQuad U R T C P .avAllow x₁ x₂ x₃ x₄ ↔
      ∃ st tt c p, x₁.val = .type st ∧ x₂.val = .type tt ∧
        x₃.val = .cls c ∧ x₄.val = .perm p ∧ I.avAllow st tt c p := by rfl

/-- Every `ModelCarrier I` satisfies `constSortTheory`. -/
theorem models_constSortTheory (I : RBACInterpretation U R T C P) :
    ModelCarrier I ⊨ (constSortTheory : (selinuxLang U R T C P).Theory) := by
  refine ⟨fun φ hφ ↦ ?_⟩
  rcases hφ with ⟨u, rfl⟩ | ⟨r, rfl⟩ | ⟨t, rfl⟩ | ⟨c, rfl⟩ | ⟨p, rfl⟩ | ⟨z, rfl⟩
  · exact (realize_constSortSentence .isUser (.user u)).2 ⟨u, rfl⟩
  · exact (realize_constSortSentence .isRole (.role r)).2 ⟨r, rfl⟩
  · exact (realize_constSortSentence .isType (.type t)).2 ⟨t, rfl⟩
  · exact (realize_constSortSentence .isClass (.cls c)).2 ⟨c, rfl⟩
  · exact (realize_constSortSentence .isPerm (.perm p)).2 ⟨p, rfl⟩
  · exact (realize_constSortSentence .isInt (.intLit z)).2 ⟨z, rfl⟩

/-- Every `ModelCarrier I` satisfies `intDistinctTheory`. -/
theorem models_intDistinctTheory (I : RBACInterpretation U R T C P) :
    ModelCarrier I ⊨ (intDistinctTheory : (selinuxLang U R T C P).Theory) := by
  refine ⟨fun φ hφ ↦ ?_⟩
  rcases hφ with ⟨z₁, z₂, hne, rfl⟩
  refine (realize_constNeSentence (.intLit z₁) (.intLit z₂)).2 ?_
  intro hEq
  exact hne (SELinuxDomain.intVal.inj (congrArg ModelCarrier.val hEq))

/-- Every `ModelCarrier I` satisfies `uidAssignmentTheory I.userId I.roleId I.typeId`. -/
theorem models_uidAssignmentTheory (I : RBACInterpretation U R T C P) :
    ModelCarrier I ⊨ (uidAssignmentTheory I.userId I.roleId I.typeId :
      (selinuxLang U R T C P).Theory) := by
  refine ⟨fun φ hφ ↦ ?_⟩
  rcases hφ with ⟨u, rfl⟩ | ⟨r, rfl⟩ | ⟨t, rfl⟩
  · exact (realize_uidEqSentence .userId (.user u) (I.userId u)).2 rfl
  · exact (realize_uidEqSentence .roleId (.role r) (I.roleId r)).2 rfl
  · exact (realize_uidEqSentence .typeId (.type t) (I.typeId t)).2 rfl

/-- If `I` satisfies `SatisfiesRepairedPrelude`, then `ModelCarrier I` models
`repairedPreludeTheory`. -/
theorem models_repairedPreludeTheory {I : RBACInterpretation U R T C P}
    (hpre : I.SatisfiesRepairedPrelude) :
    ModelCarrier I ⊨ (repairedPreludeTheory : (selinuxLang U R T C P).Theory) := by
  rcases (I.satisfiesRepairedPrelude_iff).1 hpre with ⟨huid, hinh, hnev⟩
  rcases (I.satisfiesRepairedUidAxioms_iff_injective).1 huid with ⟨hu, hr, ht⟩
  rcases (I.satisfiesInheritanceAxioms_iff).1 hinh with ⟨hrole, hsrc, htgt⟩
  refine ⟨fun φ hφ ↦ ?_⟩
  rcases hφ with (hsort | hint) | hax
  · exact (models_constSortTheory I).realize_of_mem φ hsort
  · exact (models_intDistinctTheory I).realize_of_mem φ hint
  · rcases hax with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine (realize_repairedUidSentence .isUser .userId).2 ?_
      rintro ⟨⟨x⟩, ⟨y⟩, ⟨u₁, rfl⟩, ⟨u₂, rfl⟩, hne, hEq⟩
      have huEq : u₁ = u₂ := hu (SELinuxDomain.intVal.inj (congrArg ModelCarrier.val hEq))
      exact hne (by rw [huEq])
    · refine (realize_repairedUidSentence .isRole .roleId).2 ?_
      rintro ⟨⟨x⟩, ⟨y⟩, ⟨r₁, rfl⟩, ⟨r₂, rfl⟩, hne, hEq⟩
      have hrEq : r₁ = r₂ := hr (SELinuxDomain.intVal.inj (congrArg ModelCarrier.val hEq))
      exact hne (by rw [hrEq])
    · refine (realize_repairedUidSentence .isType .typeId).2 ?_
      rintro ⟨⟨x⟩, ⟨y⟩, ⟨t₁, rfl⟩, ⟨t₂, rfl⟩, hne, hEq⟩
      have htEq : t₁ = t₂ := ht (SELinuxDomain.intVal.inj (congrArg ModelCarrier.val hEq))
      exact hne (by rw [htEq])
    · refine (realize_roleAttrInheritanceSentence).2 ?_
      rintro ⟨x₁⟩ ⟨x₂⟩ ⟨xt⟩ ⟨r₁, rfl⟩ ⟨r₂, rfl⟩ ⟨t, rfl⟩ hrt hattr
      rcases hrt with ⟨r₂', t', hr₂', ht', hrt'⟩
      rcases hattr with ⟨r₁', r₂'', hr₁', hr₂'', hattr'⟩
      cases hr₁'; cases hr₂'; cases hr₂''; cases ht'
      exact ⟨r₁, t, rfl, rfl, hrole r₁ r₂ t ⟨hrt', hattr'⟩⟩
    · refine (realize_srcTypeAttrInheritanceSentence).2 ?_
      rintro ⟨x₁⟩ ⟨x₂⟩ ⟨xtt⟩ ⟨xc⟩ ⟨xp⟩ ⟨t₁, rfl⟩ ⟨t₂, rfl⟩ ⟨tt, rfl⟩ ⟨c, rfl⟩ ⟨p, rfl⟩ hattr hall
      rcases hattr with ⟨a, b, ha, hb, hattr'⟩
      rcases hall with ⟨s, tt', c', p', hs, htt', hc', hp', hall'⟩
      cases ha; cases hb; cases hs; cases htt'; cases hc'; cases hp'
      exact ⟨t₁, tt, c, p, rfl, rfl, rfl, rfl, hsrc t₁ t₂ tt c p ⟨hattr', hall'⟩⟩
    · refine (realize_tgtTypeAttrInheritanceSentence).2 ?_
      rintro ⟨xst⟩ ⟨x₁⟩ ⟨x₂⟩ ⟨xc⟩ ⟨xp⟩ ⟨st, rfl⟩ ⟨t₁, rfl⟩ ⟨t₂, rfl⟩ ⟨c, rfl⟩ ⟨p, rfl⟩ hattr hall
      rcases hattr with ⟨a, b, ha, hb, hattr'⟩
      rcases hall with ⟨s, tt', c', p', hs, htt', hc', hp', hall'⟩
      cases ha; cases hb; cases hs; cases htt'; cases hc'; cases hp'
      exact ⟨st, t₁, c, p, rfl, rfl, rfl, rfl, htgt st t₁ t₂ c p ⟨hattr', hall'⟩⟩
    · refine (realize_neverallowSupersedesSentence).2 ?_
      rintro ⟨xst⟩ ⟨xtt⟩ ⟨xc⟩ ⟨xp⟩ ⟨st, rfl⟩ ⟨tt, rfl⟩ ⟨c, rfl⟩ ⟨p, rfl⟩ hall hnev'
      rcases hall with ⟨s, t, c', p', hs, ht', hc', hp', hall'⟩
      rcases hnev' with ⟨s₂, t₂, c₂, p₂, hs₂, ht₂, hc₂, hp₂, hnev''⟩
      cases hs; cases ht'; cases hc'; cases hp'
      cases hs₂; cases ht₂; cases hc₂; cases hp₂
      exact (I.satisfiesNeverallowAxiom_iff_disjoint.1 hnev) st tt c p ⟨hall', hnev''⟩

/-- If `I` satisfies `pol`, then `ModelCarrier I` models `policyAssertionsTheory pol`. -/
theorem models_policyAssertionsTheory {I : RBACInterpretation U R T C P}
    {pol : RBACPolicy U R T C P} (hpol : I.SatisfiesPolicy pol) :
    ModelCarrier I ⊨ policyAssertionsTheory pol := by
  rcases (I.satisfiesPolicy_iff pol).1 hpol with ⟨hur, hrt, hrar, hta, hall, hnev⟩
  refine ⟨fun φ hφ ↦ ?_⟩
  rcases hφ with ⟨u, r, h, rfl⟩ | ⟨r, t, h, rfl⟩ | ⟨r₁, r₂, h, rfl⟩ |
    ⟨t₁, t₂, h, rfl⟩ | ⟨st, tt, c, p, h, rfl⟩ | ⟨st, tt, c, p, h, rfl⟩
  · exact (realize_userHasRoleSentence u r).2 ⟨u, r, rfl, rfl, hur u r h⟩
  · exact (realize_roleHasTypeSentence r t).2 ⟨r, t, rfl, rfl, hrt r t h⟩
  · exact (realize_roleHasAttrRoleSentence r₁ r₂).2 ⟨r₁, r₂, rfl, rfl, hrar r₁ r₂ h⟩
  · exact (realize_typeHasAttrSentence t₁ t₂).2 ⟨t₁, t₂, rfl, rfl, hta t₁ t₂ h⟩
  · exact (realize_avAllowSentence st tt c p).2 ⟨st, tt, c, p, rfl, rfl, rfl, rfl, hall st tt c p h⟩
  · exact (realize_avNeverallowSentence st tt c p).2
      ⟨st, tt, c, p, rfl, rfl, rfl, rfl, hnev st tt c p h⟩

/-- Bridge from a multi-sorted interpretation satisfying the repaired prelude and `pol` to a
`FirstOrder.Language.Theory.Model` of `repairedPolicyTheory pol`. -/
theorem models_repairedPolicyTheory {I : RBACInterpretation U R T C P} {pol : RBACPolicy U R T C P}
    (hpre : I.SatisfiesRepairedPrelude) (hpol : I.SatisfiesPolicy pol) :
    ModelCarrier I ⊨ repairedPolicyTheory pol := by
  refine ⟨fun φ hφ ↦ ?_⟩
  rcases hφ with h₁ | h₂
  · exact (models_repairedPreludeTheory hpre).realize_of_mem φ h₁
  · exact (models_policyAssertionsTheory hpol).realize_of_mem φ h₂

/-- Bridge including explicit UID assignment axioms. -/
theorem models_repairedPolicyWithUidsTheory {I : RBACInterpretation U R T C P}
    {pol : RBACPolicy U R T C P}
    (hpre : I.SatisfiesRepairedPrelude) (hpol : I.SatisfiesPolicy pol) :
    ModelCarrier I ⊨ repairedPolicyWithUidsTheory pol I.userId I.roleId I.typeId := by
  refine ⟨fun φ hφ ↦ ?_⟩
  rcases hφ with h₁ | h₂
  · exact (models_repairedPolicyTheory hpre hpol).realize_of_mem φ h₁
  · exact (models_uidAssignmentTheory I).realize_of_mem φ h₂

/-- Semantic bridge to `FirstOrder.Language.Theory.IsSatisfiable`: any interpretation satisfying
the repaired prelude and `pol` witnesses first-order satisfiability of `repairedPolicyTheory pol`.
-/
theorem isSatisfiable_repairedPolicyTheory {I : RBACInterpretation U R T C P}
    {pol : RBACPolicy U R T C P}
    (hpre : I.SatisfiesRepairedPrelude) (hpol : I.SatisfiesPolicy pol) :
    (repairedPolicyTheory pol).IsSatisfiable := by
  have _ : ModelCarrier I ⊨ repairedPolicyTheory pol := models_repairedPolicyTheory hpre hpol
  exact Theory.Model.isSatisfiable (ModelCarrier I)

end ModelCarrier

/-- Carrier wrapper indexing a `selinuxLang` structure by an `OverrideInterpretation`. -/
@[ext]
structure OverrideModelCarrier (I : OverrideInterpretation U R T C P) : Type u where
  /-- Underlying tagged element of `SELinuxDomain`. -/
  val : SELinuxDomain U R T C P

instance (I : OverrideInterpretation U R T C P) : Nonempty (OverrideModelCarrier I) :=
  ⟨⟨.intVal 0⟩⟩

/-- Canonical `FirstOrder.Language.Structure` on `OverrideModelCarrier I`. -/
instance instStructureOverrideModelCarrier (I : OverrideInterpretation U R T C P) :
    (selinuxLang U R T C P).Structure (OverrideModelCarrier I) where
  funMap {n} f v :=
    match n, f with
    | 0, .user u => ⟨.user u⟩
    | 0, .role r => ⟨.role r⟩
    | 0, .type t => ⟨.type t⟩
    | 0, .cls c => ⟨.cls c⟩
    | 0, .perm p => ⟨.perm p⟩
    | 0, .intLit z => ⟨.intVal z⟩
    | 1, ⟨.userId⟩ =>
        match (v 0).val with
        | .user u => ⟨.intVal (I.userId u)⟩
        | _ => ⟨.intVal 0⟩
    | 1, ⟨.roleId⟩ =>
        match (v 0).val with
        | .role r => ⟨.intVal (I.roleId r)⟩
        | _ => ⟨.intVal 0⟩
    | 1, ⟨.typeId⟩ =>
        match (v 0).val with
        | .type t => ⟨.intVal (I.typeId t)⟩
        | _ => ⟨.intVal 0⟩
    | _ + 2, f => PEmpty.elim f
  RelMap {n} r v :=
    match n, r with
    | 1, .isUser => ∃ u, (v 0).val = .user u
    | 1, .isRole => ∃ r, (v 0).val = .role r
    | 1, .isType => ∃ t, (v 0).val = .type t
    | 1, .isClass => ∃ c, (v 0).val = .cls c
    | 1, .isPerm => ∃ p, (v 0).val = .perm p
    | 1, .isInt => ∃ z, (v 0).val = .intVal z
    | 2, .userHasRole => ∃ u r, (v 0).val = .user u ∧ (v 1).val = .role r ∧ I.userHasRole u r
    | 2, .roleHasType => ∃ r t, (v 0).val = .role r ∧ (v 1).val = .type t ∧ I.roleHasType r t
    | 2, .typeHasAttr => ∃ t₁ t₂, (v 0).val = .type t₁ ∧ (v 1).val = .type t₂ ∧ I.typeHasAttr t₁ t₂
    | 2, .roleHasAttrRole =>
        ∃ r₁ r₂, (v 0).val = .role r₁ ∧ (v 1).val = .role r₂ ∧ I.roleHasAttrRole r₁ r₂
    | 4, .avAllow =>
        ∃ st tt c p, (v 0).val = .type st ∧ (v 1).val = .type tt ∧
          (v 2).val = .cls c ∧ (v 3).val = .perm p ∧ I.avAllow st tt c p
    | 4, .avNeverallow =>
        ∃ st tt c p, (v 0).val = .type st ∧ (v 1).val = .type tt ∧
          (v 2).val = .cls c ∧ (v 3).val = .perm p ∧ I.avNeverallow st tt c p
    | 4, .effectiveAllow =>
        ∃ st tt c p, (v 0).val = .type st ∧ (v 1).val = .type tt ∧
          (v 2).val = .cls c ∧ (v 3).val = .perm p ∧ I.effectiveAllow st tt c p
    | 0, r => PEmpty.elim r
    | 3, r => PEmpty.elim r
    | _ + 5, r => PEmpty.elim r

namespace OverrideModelCarrier

/-- Bridge from an `OverrideInterpretation` satisfying the override prelude and `pol` to a
`FirstOrder.Language.Theory.Model` of `overridePolicyTheory pol`. -/
theorem models_overridePolicyTheory {I : OverrideInterpretation U R T C P}
    {pol : RBACPolicy U R T C P}
    (hpre : I.SatisfiesOverridePrelude) (hpol : I.toRBACInterpretation.SatisfiesPolicy pol) :
    OverrideModelCarrier I ⊨ overridePolicyTheory pol := by
  rcases (I.satisfiesOverridePrelude_iff).1 hpre with ⟨huid, hinh, heff⟩
  rcases (I.toRBACInterpretation.satisfiesRepairedUidAxioms_iff_injective).1 huid with ⟨hu, hr, ht⟩
  rcases (I.toRBACInterpretation.satisfiesInheritanceAxioms_iff).1 hinh with ⟨hrole, hsrc, htgt⟩
  rcases (I.toRBACInterpretation.satisfiesPolicy_iff pol).1 hpol with
    ⟨hur, hrt, hrar, hta, hall, hnev⟩
  refine ⟨fun φ hφ ↦ ?_⟩
  rcases hφ with ((hsort | hint) | hax) | hpol'
  · rcases hsort with ⟨u, rfl⟩ | ⟨r, rfl⟩ | ⟨t, rfl⟩ | ⟨c, rfl⟩ | ⟨p, rfl⟩ | ⟨z, rfl⟩
    · exact (realize_constSortSentence .isUser (.user u)).2 ⟨u, rfl⟩
    · exact (realize_constSortSentence .isRole (.role r)).2 ⟨r, rfl⟩
    · exact (realize_constSortSentence .isType (.type t)).2 ⟨t, rfl⟩
    · exact (realize_constSortSentence .isClass (.cls c)).2 ⟨c, rfl⟩
    · exact (realize_constSortSentence .isPerm (.perm p)).2 ⟨p, rfl⟩
    · exact (realize_constSortSentence .isInt (.intLit z)).2 ⟨z, rfl⟩
  · rcases hint with ⟨z₁, z₂, hne, rfl⟩
    refine (realize_constNeSentence (.intLit z₁) (.intLit z₂)).2 ?_
    intro hEq
    exact hne (SELinuxDomain.intVal.inj (congrArg OverrideModelCarrier.val hEq))
  · rcases hax with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine (realize_repairedUidSentence .isUser .userId).2 ?_
      rintro ⟨⟨x⟩, ⟨y⟩, ⟨u₁, rfl⟩, ⟨u₂, rfl⟩, hne, hEq⟩
      have huEq : u₁ = u₂ := hu (SELinuxDomain.intVal.inj (congrArg OverrideModelCarrier.val hEq))
      exact hne (by rw [huEq])
    · refine (realize_repairedUidSentence .isRole .roleId).2 ?_
      rintro ⟨⟨x⟩, ⟨y⟩, ⟨r₁, rfl⟩, ⟨r₂, rfl⟩, hne, hEq⟩
      have hrEq : r₁ = r₂ := hr (SELinuxDomain.intVal.inj (congrArg OverrideModelCarrier.val hEq))
      exact hne (by rw [hrEq])
    · refine (realize_repairedUidSentence .isType .typeId).2 ?_
      rintro ⟨⟨x⟩, ⟨y⟩, ⟨t₁, rfl⟩, ⟨t₂, rfl⟩, hne, hEq⟩
      have htEq : t₁ = t₂ := ht (SELinuxDomain.intVal.inj (congrArg OverrideModelCarrier.val hEq))
      exact hne (by rw [htEq])
    · refine (realize_roleAttrInheritanceSentence).2 ?_
      rintro ⟨x₁⟩ ⟨x₂⟩ ⟨xt⟩ ⟨r₁, rfl⟩ ⟨r₂, rfl⟩ ⟨t, rfl⟩ hrt' hattr'
      rcases hrt' with ⟨r₂', t', hr₂', ht', hrt''⟩
      rcases hattr' with ⟨r₁', r₂'', hr₁', hr₂'', hattr''⟩
      cases hr₁'; cases hr₂'; cases hr₂''; cases ht'
      exact ⟨r₁, t, rfl, rfl, hrole r₁ r₂ t ⟨hrt'', hattr''⟩⟩
    · refine (realize_srcTypeAttrInheritanceSentence).2 ?_
      rintro ⟨x₁⟩ ⟨x₂⟩ ⟨xtt⟩ ⟨xc⟩ ⟨xp⟩ ⟨t₁, rfl⟩ ⟨t₂, rfl⟩ ⟨tt, rfl⟩ ⟨c, rfl⟩ ⟨p, rfl⟩ hattr' hall'
      rcases hattr' with ⟨a, b, ha, hb, hattr''⟩
      rcases hall' with ⟨s, tt', c', p', hs, htt', hc', hp', hall''⟩
      cases ha; cases hb; cases hs; cases htt'; cases hc'; cases hp'
      exact ⟨t₁, tt, c, p, rfl, rfl, rfl, rfl, hsrc t₁ t₂ tt c p ⟨hattr'', hall''⟩⟩
    · refine (realize_tgtTypeAttrInheritanceSentence).2 ?_
      rintro ⟨xst⟩ ⟨x₁⟩ ⟨x₂⟩ ⟨xc⟩ ⟨xp⟩ ⟨st, rfl⟩ ⟨t₁, rfl⟩ ⟨t₂, rfl⟩ ⟨c, rfl⟩ ⟨p, rfl⟩ hattr' hall'
      rcases hattr' with ⟨a, b, ha, hb, hattr''⟩
      rcases hall' with ⟨s, tt', c', p', hs, htt', hc', hp', hall''⟩
      cases ha; cases hb; cases hs; cases htt'; cases hc'; cases hp'
      exact ⟨st, t₁, c, p, rfl, rfl, rfl, rfl, htgt st t₁ t₂ c p ⟨hattr'', hall''⟩⟩
    · refine (realize_effectiveAllowDefSentence).2 ?_
      rintro ⟨xst⟩ ⟨xtt⟩ ⟨xc⟩ ⟨xp⟩ ⟨st, rfl⟩ ⟨tt, rfl⟩ ⟨c, rfl⟩ ⟨p, rfl⟩
      constructor
      · rintro ⟨s, t, c', p', hs, ht', hc', hp', he⟩
        cases hs; cases ht'; cases hc'; cases hp'
        rcases (heff st tt c p).1 he with ⟨ha, hn⟩
        refine ⟨⟨st, tt, c, p, rfl, rfl, rfl, rfl, ha⟩, ?_⟩
        rintro ⟨s₂, t₂, c₂, p₂, hs₂, ht₂, hc₂, hp₂, hn'⟩
        cases hs₂; cases ht₂; cases hc₂; cases hp₂
        exact hn hn'
      · rintro ⟨⟨s, t, c', p', hs, ht', hc', hp', ha⟩, hnot⟩
        cases hs; cases ht'; cases hc'; cases hp'
        refine ⟨st, tt, c, p, rfl, rfl, rfl, rfl, (heff st tt c p).2 ⟨ha, fun hn ↦ ?_⟩⟩
        exact hnot ⟨st, tt, c, p, rfl, rfl, rfl, rfl, hn⟩
  · rcases hpol' with ⟨u, r, h, rfl⟩ | ⟨r, t, h, rfl⟩ | ⟨r₁, r₂, h, rfl⟩ |
      ⟨t₁, t₂, h, rfl⟩ | ⟨st, tt, c, p, h, rfl⟩ | ⟨st, tt, c, p, h, rfl⟩
    · exact (realize_userHasRoleSentence u r).2 ⟨u, r, rfl, rfl, hur u r h⟩
    · exact (realize_roleHasTypeSentence r t).2 ⟨r, t, rfl, rfl, hrt r t h⟩
    · exact (realize_roleHasAttrRoleSentence r₁ r₂).2 ⟨r₁, r₂, rfl, rfl, hrar r₁ r₂ h⟩
    · exact (realize_typeHasAttrSentence t₁ t₂).2 ⟨t₁, t₂, rfl, rfl, hta t₁ t₂ h⟩
    · exact (realize_avAllowSentence st tt c p).2
        ⟨st, tt, c, p, rfl, rfl, rfl, rfl, hall st tt c p h⟩
    · exact (realize_avNeverallowSentence st tt c p).2
        ⟨st, tt, c, p, rfl, rfl, rfl, rfl, hnev st tt c p h⟩

/-- Any `OverrideInterpretation` satisfying the override prelude and `pol` witnesses
first-order satisfiability of `overridePolicyTheory pol`. -/
theorem isSatisfiable_overridePolicyTheory {I : OverrideInterpretation U R T C P}
    {pol : RBACPolicy U R T C P}
    (hpre : I.SatisfiesOverridePrelude) (hpol : I.toRBACInterpretation.SatisfiesPolicy pol) :
    (overridePolicyTheory pol).IsSatisfiable := by
  have _ : OverrideModelCarrier I ⊨ overridePolicyTheory pol :=
    models_overridePolicyTheory hpre hpol
  exact Theory.Model.isSatisfiable (OverrideModelCarrier I)

end OverrideModelCarrier

end CanonicalModels

end Papers.arxiv_2312_04586

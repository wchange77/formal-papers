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

public import Mathlib.Logic.Relation
import Mathlib.Tactic.Common

/-!
# SELinux RBAC Policy Syntax, Operational Semantics, and Multi-Sorted Interpretations

This module formalizes the core SELinux Role-Based Access Control (RBAC) and Type Enforcement (TE)
objects from Section 3 and Appendix A of Divyam Pahuja, Alvin Tang, and Klim Tsoutsman,
*Automated SELinux RBAC Policy Verification Using SMT* (`arXiv:2312.04586`, `main.tex:106-143`,
`main.tex:324-376`).

## Main definitions

* `Papers.arxiv_2312_04586.RBACPolicy`: syntactic SELinux RBAC policy over five context-element
  sorts (users, roles, types, classes, permissions), storing context relationships
  (`userHasRole`, `roleHasType`, `roleHasAttrRole`, `typeHasAttr`) and access-vector rules
  (`avAllow`, `avNeverallow`).
* `Papers.arxiv_2312_04586.RBACPolicy.derivedRoleHasType`,
  `Papers.arxiv_2312_04586.RBACPolicy.derivedAvAllow`: deductive closures of role-type and
  access-vector allow relations under attribute-role and type-attribute inheritance using
  `Relation.ReflTransGen`.
* `Papers.arxiv_2312_04586.RBACPolicy.ConflictFree`: absence of any `(st, tt, c, p)`
  simultaneously derivable by `allow` (under type-attribute inheritance) and forbidden by
  `neverallow`.
* `Papers.arxiv_2312_04586.RBACInterpretation`: multi-sorted SMT-LIB interpretation of the five
  context sorts, integer unique identifiers (`userId`, `roleId`, `typeId : _ → Int`), context
  relationships, and access-vector predicates.
* `Papers.arxiv_2312_04586.RBACInterpretation.SatisfiesLiteralUidAxioms`,
  `Papers.arxiv_2312_04586.RBACInterpretation.SatisfiesRepairedUidAxioms`,
  `Papers.arxiv_2312_04586.RBACInterpretation.SatisfiesInheritanceAxioms`,
  `Papers.arxiv_2312_04586.RBACInterpretation.SatisfiesNeverallowAxiom`,
  `Papers.arxiv_2312_04586.RBACInterpretation.SatisfiesRepairedPrelude`,
  `Papers.arxiv_2312_04586.RBACInterpretation.SatisfiesPolicy`: semantic counterparts of the
  Appendix A foundational SMT axioms and translated policy assertions.
* `Papers.arxiv_2312_04586.OverrideInterpretation`: extended interpretation separating declared
  `avAllow`/`avNeverallow` rules from `effectiveAllow` (where `neverallow` supersedes `allow`
  without introducing unsatisfiability, matching the prose semantics of Section 3.3 and
  Section 4.2).

## Main results

* `Papers.arxiv_2312_04586.RBACPolicy.derivedRoleHasType_minimal` and
  `Papers.arxiv_2312_04586.RBACPolicy.derivedAvAllow_minimal`: least-closure (Herbrand minimality)
  characterization of role-type and access-vector attribute inheritance.
* `Papers.arxiv_2312_04586.RBACInterpretation.roleHasType_of_reflTransGen` and
  `Papers.arxiv_2312_04586.RBACInterpretation.avAllow_of_reflTransGen_both`: multi-step
  hierarchical inheritance in any model of the Appendix A inheritance axioms.
* `Papers.arxiv_2312_04586.RBACPolicy.herbrandInterpretation_satisfiesRepairedPrelude` and
  `Papers.arxiv_2312_04586.RBACPolicy.overrideHerbrandInterpretation_satisfies`: canonical
  minimal-model constructions under conflict-free and superseding semantics.
-/

public section

universe u

namespace Papers.arxiv_2312_04586

/-- Syntactic SELinux RBAC and Type Enforcement policy over five discrete context sorts:
users `U`, roles `R`, types `T`, classes `C`, and permissions `P` (Section 3, `main.tex:111-143`,
Appendix A, `main.tex:333-375`). -/
@[ext]
structure RBACPolicy (U R T C P : Type u) where
  /-- Assignment of roles to users (`user ... roles ...`, `user-has-role`). -/
  userHasRole : U → R → Prop
  /-- Assignment of types to roles (`role ... types ...`, `role-has-type`). -/
  roleHasType : R → T → Prop
  /-- Membership of a role in an attribute role (`roleattribute`, `role-has-attribute-role`). -/
  roleHasAttrRole : R → R → Prop
  /-- Membership of a type in a type attribute (`typeattribute`, `type-has-attribute`). -/
  typeHasAttr : T → T → Prop
  /-- Declared `allow` access-vector rules (`av-allow`). -/
  avAllow : T → T → C → P → Prop
  /-- Declared `neverallow` access-vector rules (`av-neverallow`). -/
  avNeverallow : T → T → C → P → Prop

namespace RBACPolicy

variable {U R T C P : Type u}

/-- The empty SELinux policy with no context relationships or access-vector rules. -/
def empty : RBACPolicy U R T C P where
  userHasRole := fun _ _ ↦ False
  roleHasType := fun _ _ ↦ False
  roleHasAttrRole := fun _ _ ↦ False
  typeHasAttr := fun _ _ ↦ False
  avAllow := fun _ _ _ _ ↦ False
  avNeverallow := fun _ _ _ _ ↦ False

instance : Inhabited (RBACPolicy U R T C P) := ⟨empty⟩

/-- Role-type membership derived by propagating `roleHasType` backwards along arbitrary finite
chains of `roleHasAttrRole` links (matching Appendix A, `main.tex:361-363`). -/
def derivedRoleHasType (pol : RBACPolicy U R T C P) (r : R) (t : T) : Prop :=
  ∃ r', Relation.ReflTransGen pol.roleHasAttrRole r r' ∧ pol.roleHasType r' t

/-- Access-vector `allow` relation derived by propagating `avAllow` backwards along arbitrary
finite chains of `typeHasAttr` links in both source and target positions (matching Appendix A,
`main.tex:364-369`). -/
def derivedAvAllow (pol : RBACPolicy U R T C P) (st tt : T) (c : C) (p : P) : Prop :=
  ∃ st' tt', Relation.ReflTransGen pol.typeHasAttr st st' ∧
    Relation.ReflTransGen pol.typeHasAttr tt tt' ∧ pol.avAllow st' tt' c p

/-- Effective `allow` permission under superseding semantics: derivably allowed and not forbidden
by a `neverallow` rule (Section 3.3, `main.tex:138`, and Section 4.2, `main.tex:215`). -/
def effectiveAvAllow (pol : RBACPolicy U R T C P) (st tt : T) (c : C) (p : P) : Prop :=
  pol.derivedAvAllow st tt c p ∧ ¬ pol.avNeverallow st tt c p

/-- A user `u` can access resource `(tt, c, p)` under policy `pol` if `u` holds some role `r`
associated with some type `st` that is derivably allowed `(tt, c, p)`. -/
def userCanAccess (pol : RBACPolicy U R T C P) (u : U) (tt : T) (c : C) (p : P) : Prop :=
  ∃ r st, pol.userHasRole u r ∧ pol.derivedRoleHasType r st ∧ pol.derivedAvAllow st tt c p

/-- A policy is conflict-free if no access vector `(st, tt, c, p)` is both derivably allowed
(through declared `allow` rules and type-attribute inheritance) and marked `neverallow`. -/
def ConflictFree (pol : RBACPolicy U R T C P) : Prop :=
  ∀ st tt c p, pol.derivedAvAllow st tt c p → ¬ pol.avNeverallow st tt c p

/-- Characterization of `derivedRoleHasType`. -/
theorem derivedRoleHasType_iff {pol : RBACPolicy U R T C P} {r : R} {t : T} :
    pol.derivedRoleHasType r t ↔
      ∃ r', Relation.ReflTransGen pol.roleHasAttrRole r r' ∧ pol.roleHasType r' t := Iff.rfl

/-- Characterization of `derivedAvAllow`. -/
theorem derivedAvAllow_iff {pol : RBACPolicy U R T C P} {st tt : T} {c : C} {p : P} :
    pol.derivedAvAllow st tt c p ↔
      ∃ st' tt', Relation.ReflTransGen pol.typeHasAttr st st' ∧
        Relation.ReflTransGen pol.typeHasAttr tt tt' ∧ pol.avAllow st' tt' c p := Iff.rfl

/-- Characterization of `effectiveAvAllow`. -/
theorem effectiveAvAllow_iff {pol : RBACPolicy U R T C P} {st tt : T} {c : C} {p : P} :
    pol.effectiveAvAllow st tt c p ↔
      pol.derivedAvAllow st tt c p ∧ ¬ pol.avNeverallow st tt c p := Iff.rfl

/-- Characterization of `userCanAccess`. -/
theorem userCanAccess_iff {pol : RBACPolicy U R T C P} {u : U} {tt : T} {c : C} {p : P} :
    pol.userCanAccess u tt c p ↔
      ∃ r st, pol.userHasRole u r ∧ pol.derivedRoleHasType r st ∧
        pol.derivedAvAllow st tt c p := Iff.rfl

/-- Characterization of `ConflictFree`. -/
theorem conflictFree_iff {pol : RBACPolicy U R T C P} :
    pol.ConflictFree ↔
      ∀ st tt c p, pol.derivedAvAllow st tt c p → ¬ pol.avNeverallow st tt c p := Iff.rfl

/-- Every declared `roleHasType` assignment belongs to `derivedRoleHasType`. -/
theorem derivedRoleHasType_of_base {pol : RBACPolicy U R T C P} {r : R} {t : T}
    (h : pol.roleHasType r t) : pol.derivedRoleHasType r t :=
  ⟨r, Relation.ReflTransGen.refl, h⟩

/-- `derivedRoleHasType` is closed under single-step `roleHasAttrRole` inheritance. -/
theorem derivedRoleHasType_of_attr {pol : RBACPolicy U R T C P} {r₁ r₂ : R} {t : T}
    (hrel : pol.roleHasAttrRole r₁ r₂) (h : pol.derivedRoleHasType r₂ t) :
    pol.derivedRoleHasType r₁ t := by
  rcases h with ⟨r₃, hr, ht⟩
  exact ⟨r₃, Relation.ReflTransGen.head hrel hr, ht⟩

/-- `derivedRoleHasType` is the least relation containing `pol.roleHasType` and closed under the
Appendix A role-attribute inheritance axiom (`main.tex:361-363`). -/
theorem derivedRoleHasType_minimal {pol : RBACPolicy U R T C P} {S : R → T → Prop}
    (hbase : ∀ r t, pol.roleHasType r t → S r t)
    (hstep : ∀ r₁ r₂ t, S r₂ t → pol.roleHasAttrRole r₁ r₂ → S r₁ t)
    {r : R} {t : T} (h : pol.derivedRoleHasType r t) : S r t := by
  rcases h with ⟨r', hr, ht⟩
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl => exact hbase r' t ht
  | head hstep' _ ih => exact hstep _ _ t ih hstep'

/-- Every declared `avAllow` rule belongs to `derivedAvAllow`. -/
theorem derivedAvAllow_of_base {pol : RBACPolicy U R T C P} {st tt : T} {c : C} {p : P}
    (h : pol.avAllow st tt c p) : pol.derivedAvAllow st tt c p :=
  ⟨st, tt, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl, h⟩

/-- `derivedAvAllow` is closed under source-type attribute inheritance (`main.tex:364-366`). -/
theorem derivedAvAllow_of_src_attr {pol : RBACPolicy U R T C P} {t₁ t₂ tt : T} {c : C} {p : P}
    (hattr : pol.typeHasAttr t₁ t₂) (h : pol.derivedAvAllow t₂ tt c p) :
    pol.derivedAvAllow t₁ tt c p := by
  rcases h with ⟨st', tt', hst, htt, hall⟩
  exact ⟨st', tt', Relation.ReflTransGen.head hattr hst, htt, hall⟩

/-- `derivedAvAllow` is closed under target-type attribute inheritance (`main.tex:367-369`). -/
theorem derivedAvAllow_of_tgt_attr {pol : RBACPolicy U R T C P} {st t₁ t₂ : T} {c : C} {p : P}
    (hattr : pol.typeHasAttr t₁ t₂) (h : pol.derivedAvAllow st t₂ c p) :
    pol.derivedAvAllow st t₁ c p := by
  rcases h with ⟨st', tt', hst, htt, hall⟩
  exact ⟨st', tt', hst, Relation.ReflTransGen.head hattr htt, hall⟩

/-- `derivedAvAllow` is the least relation containing `pol.avAllow` and closed under both
source- and target-type attribute inheritance (`main.tex:364-369`). -/
theorem derivedAvAllow_minimal {pol : RBACPolicy U R T C P} {A : T → T → C → P → Prop}
    (hbase : ∀ st tt c p, pol.avAllow st tt c p → A st tt c p)
    (hsrc : ∀ t₁ t₂ tt c p, pol.typeHasAttr t₁ t₂ → A t₂ tt c p → A t₁ tt c p)
    (htgt : ∀ st t₁ t₂ c p, pol.typeHasAttr t₁ t₂ → A st t₂ c p → A st t₁ c p)
    {st tt : T} {c : C} {p : P} (h : pol.derivedAvAllow st tt c p) : A st tt c p := by
  rcases h with ⟨st', tt', hst, htt, hall⟩
  have hright : A st' tt c p := by
    induction htt using Relation.ReflTransGen.head_induction_on with
    | refl => exact hbase st' tt' c p hall
    | head hstep _ ih => exact htgt st' _ _ c p hstep ih
  induction hst using Relation.ReflTransGen.head_induction_on with
  | refl => exact hright
  | head hstep _ ih => exact hsrc _ _ tt c p hstep ih

/-- Under a policy with empty `typeHasAttr`, `derivedAvAllow` coincides with declared `avAllow`. -/
theorem derivedAvAllow_iff_of_no_typeAttr {pol : RBACPolicy U R T C P}
    (hno : ∀ t₁ t₂, ¬ pol.typeHasAttr t₁ t₂) (st tt : T) (c : C) (p : P) :
    pol.derivedAvAllow st tt c p ↔ pol.avAllow st tt c p := by
  constructor
  · intro h
    refine pol.derivedAvAllow_minimal (A := pol.avAllow) (fun _ _ _ _ ha ↦ ha) ?_ ?_ h
    · intro t₁ t₂ _ _ _ hattr; exact False.elim (hno t₁ t₂ hattr)
    · intro _ t₁ t₂ _ _ hattr; exact False.elim (hno t₁ t₂ hattr)
  · exact derivedAvAllow_of_base

/-- Under a policy with empty `roleHasAttrRole`, `derivedRoleHasType` coincides with
`roleHasType`. -/
theorem derivedRoleHasType_iff_of_no_roleAttr {pol : RBACPolicy U R T C P}
    (hno : ∀ r₁ r₂, ¬ pol.roleHasAttrRole r₁ r₂) (r : R) (t : T) :
    pol.derivedRoleHasType r t ↔ pol.roleHasType r t := by
  constructor
  · intro h
    refine pol.derivedRoleHasType_minimal (S := pol.roleHasType) (fun _ _ hr ↦ hr) ?_ h
    intro r₁ r₂ _ _ hattr; exact False.elim (hno r₁ r₂ hattr)
  · exact derivedRoleHasType_of_base

/-- Any policy with no `neverallow` rules is automatically conflict-free. -/
theorem conflictFree_of_no_neverallow {pol : RBACPolicy U R T C P}
    (hno : ∀ st tt c p, ¬ pol.avNeverallow st tt c p) : pol.ConflictFree :=
  fun st tt c p _ ↦ hno st tt c p

end RBACPolicy

/-- Multi-sorted semantic interpretation of the SELinux RBAC SMT-LIB signature
(`main.tex:333-358`): five context sorts (`U`, `R`, `T`, `C`, `P`), integer UID maps into `Int`,
context-relationship predicates, and access-vector predicates. -/
@[ext]
structure RBACInterpretation (U R T C P : Type u) where
  /-- Unique integer identifier for each user (`user-id : User → Int`). -/
  userId : U → Int
  /-- Unique integer identifier for each role (`role-id : Role → Int`). -/
  roleId : R → Int
  /-- Unique integer identifier for each type (`type-id : Type → Int`). -/
  typeId : T → Int
  /-- Interpretation of `user-has-role`. -/
  userHasRole : U → R → Prop
  /-- Interpretation of `role-has-type`. -/
  roleHasType : R → T → Prop
  /-- Interpretation of `role-has-attribute-role`. -/
  roleHasAttrRole : R → R → Prop
  /-- Interpretation of `type-has-attribute`. -/
  typeHasAttr : T → T → Prop
  /-- Interpretation of `av-allow`. -/
  avAllow : T → T → C → P → Prop
  /-- Interpretation of `av-neverallow`. -/
  avNeverallow : T → T → C → P → Prop

namespace RBACInterpretation

variable {U R T C P : Type u}

/-- Literal UID uniqueness assertions from Section 3.1 (`main.tex:120`) and Appendix A
(`main.tex:346-348`), omitting the distinctness guard `x ≠ y`. -/
def SatisfiesLiteralUidAxioms (I : RBACInterpretation U R T C P) : Prop :=
  (¬ ∃ u₁ u₂ : U, I.userId u₁ = I.userId u₂) ∧
  (¬ ∃ r₁ r₂ : R, I.roleId r₁ = I.roleId r₂) ∧
  (¬ ∃ t₁ t₂ : T, I.typeId t₁ = I.typeId t₂)

/-- Repaired UID uniqueness assertions enforcing that distinct context elements of the same sort
never share an integer identifier (`x ≠ y → id x ≠ id y`). -/
def SatisfiesRepairedUidAxioms (I : RBACInterpretation U R T C P) : Prop :=
  (¬ ∃ u₁ u₂ : U, u₁ ≠ u₂ ∧ I.userId u₁ = I.userId u₂) ∧
  (¬ ∃ r₁ r₂ : R, r₁ ≠ r₂ ∧ I.roleId r₁ = I.roleId r₂) ∧
  (¬ ∃ t₁ t₂ : T, t₁ ≠ t₂ ∧ I.typeId t₁ = I.typeId t₂)

/-- Equivalence between `SatisfiesRepairedUidAxioms` and injectivity of the three ID functions. -/
theorem satisfiesRepairedUidAxioms_iff_injective (I : RBACInterpretation U R T C P) :
    I.SatisfiesRepairedUidAxioms ↔
      Function.Injective I.userId ∧ Function.Injective I.roleId ∧ Function.Injective I.typeId := by
  unfold SatisfiesRepairedUidAxioms Function.Injective
  constructor
  · rintro ⟨hu, hr, ht⟩
    refine ⟨fun a b hab ↦ ?_, fun a b hab ↦ ?_, fun a b hab ↦ ?_⟩
    · by_contra hne; exact hu ⟨a, b, hne, hab⟩
    · by_contra hne; exact hr ⟨a, b, hne, hab⟩
    · by_contra hne; exact ht ⟨a, b, hne, hab⟩
  · rintro ⟨hu, hr, ht⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨a, b, hne, hab⟩; exact hne (hu hab)
    · rintro ⟨a, b, hne, hab⟩; exact hne (hr hab)
    · rintro ⟨a, b, hne, hab⟩; exact hne (ht hab)

/-- Context-relationship and attribute inheritance axioms from Appendix A (`main.tex:361-369`). -/
def SatisfiesInheritanceAxioms (I : RBACInterpretation U R T C P) : Prop :=
  (∀ r₁ r₂ t, I.roleHasType r₂ t ∧ I.roleHasAttrRole r₁ r₂ → I.roleHasType r₁ t) ∧
  (∀ t₁ t₂ tt c p, I.typeHasAttr t₁ t₂ ∧ I.avAllow t₂ tt c p → I.avAllow t₁ tt c p) ∧
  (∀ st t₁ t₂ c p, I.typeHasAttr t₁ t₂ ∧ I.avAllow st t₂ c p → I.avAllow st t₁ c p)

/-- Literal `neverallow` axiom from Appendix A (`main.tex:372-374`):
`(av-allow st tt c p ∧ av-neverallow st tt c p) → ¬ av-allow st tt c p`. -/
def SatisfiesNeverallowAxiom (I : RBACInterpretation U R T C P) : Prop :=
  ∀ st tt c p, (I.avAllow st tt c p ∧ I.avNeverallow st tt c p) → ¬ I.avAllow st tt c p

/-- The literal Appendix A `neverallow` axiom is logically equivalent to mutual exclusion between
`avAllow` and `avNeverallow`. -/
theorem satisfiesNeverallowAxiom_iff_disjoint (I : RBACInterpretation U R T C P) :
    I.SatisfiesNeverallowAxiom ↔ ∀ st tt c p, ¬ (I.avAllow st tt c p ∧ I.avNeverallow st tt c p) :=
  ⟨fun h st tt c p hp ↦ h st tt c p hp hp.1, fun h st tt c p hp _ ↦ h st tt c p hp⟩

/-- Full literal Appendix A foundational prelude (`main.tex:346-374`). -/
def SatisfiesLiteralPrelude (I : RBACInterpretation U R T C P) : Prop :=
  I.SatisfiesLiteralUidAxioms ∧ I.SatisfiesInheritanceAxioms ∧ I.SatisfiesNeverallowAxiom

/-- Repaired Appendix A foundational prelude (injective UIDs + inheritance + `neverallow`). -/
def SatisfiesRepairedPrelude (I : RBACInterpretation U R T C P) : Prop :=
  I.SatisfiesRepairedUidAxioms ∧ I.SatisfiesInheritanceAxioms ∧ I.SatisfiesNeverallowAxiom

/-- Semantic satisfaction of all positive assertions translated from an SELinux policy `pol`
(Section 3 & Section 4.1, `main.tex:128-142`, `main.tex:209`). -/
def SatisfiesPolicy (I : RBACInterpretation U R T C P) (pol : RBACPolicy U R T C P) : Prop :=
  (∀ u r, pol.userHasRole u r → I.userHasRole u r) ∧
  (∀ r t, pol.roleHasType r t → I.roleHasType r t) ∧
  (∀ r₁ r₂, pol.roleHasAttrRole r₁ r₂ → I.roleHasAttrRole r₁ r₂) ∧
  (∀ t₁ t₂, pol.typeHasAttr t₁ t₂ → I.typeHasAttr t₁ t₂) ∧
  (∀ st tt c p, pol.avAllow st tt c p → I.avAllow st tt c p) ∧
  (∀ st tt c p, pol.avNeverallow st tt c p → I.avNeverallow st tt c p)

/-- Effective user-level access in an interpretation `I`. -/
def userCanAccess (I : RBACInterpretation U R T C P) (u : U) (tt : T) (c : C) (p : P) : Prop :=
  ∃ r st, I.userHasRole u r ∧ I.roleHasType r st ∧ I.avAllow st tt c p

/-- Characterization of `SatisfiesLiteralUidAxioms`. -/
theorem satisfiesLiteralUidAxioms_iff (I : RBACInterpretation U R T C P) :
    I.SatisfiesLiteralUidAxioms ↔
      (¬ ∃ u₁ u₂ : U, I.userId u₁ = I.userId u₂) ∧
      (¬ ∃ r₁ r₂ : R, I.roleId r₁ = I.roleId r₂) ∧
      (¬ ∃ t₁ t₂ : T, I.typeId t₁ = I.typeId t₂) := Iff.rfl

/-- Characterization of `SatisfiesInheritanceAxioms`. -/
theorem satisfiesInheritanceAxioms_iff (I : RBACInterpretation U R T C P) :
    I.SatisfiesInheritanceAxioms ↔
      (∀ r₁ r₂ t, I.roleHasType r₂ t ∧ I.roleHasAttrRole r₁ r₂ → I.roleHasType r₁ t) ∧
      (∀ t₁ t₂ tt c p, I.typeHasAttr t₁ t₂ ∧ I.avAllow t₂ tt c p → I.avAllow t₁ tt c p) ∧
      (∀ st t₁ t₂ c p, I.typeHasAttr t₁ t₂ ∧ I.avAllow st t₂ c p → I.avAllow st t₁ c p) := Iff.rfl

/-- Characterization of `SatisfiesLiteralPrelude`. -/
theorem satisfiesLiteralPrelude_iff (I : RBACInterpretation U R T C P) :
    I.SatisfiesLiteralPrelude ↔
      I.SatisfiesLiteralUidAxioms ∧ I.SatisfiesInheritanceAxioms ∧
        I.SatisfiesNeverallowAxiom := Iff.rfl

/-- Characterization of `SatisfiesRepairedPrelude`. -/
theorem satisfiesRepairedPrelude_iff (I : RBACInterpretation U R T C P) :
    I.SatisfiesRepairedPrelude ↔
      I.SatisfiesRepairedUidAxioms ∧ I.SatisfiesInheritanceAxioms ∧
        I.SatisfiesNeverallowAxiom := Iff.rfl

/-- Characterization of `SatisfiesPolicy`. -/
theorem satisfiesPolicy_iff (I : RBACInterpretation U R T C P) (pol : RBACPolicy U R T C P) :
    I.SatisfiesPolicy pol ↔
      (∀ u r, pol.userHasRole u r → I.userHasRole u r) ∧
      (∀ r t, pol.roleHasType r t → I.roleHasType r t) ∧
      (∀ r₁ r₂, pol.roleHasAttrRole r₁ r₂ → I.roleHasAttrRole r₁ r₂) ∧
      (∀ t₁ t₂, pol.typeHasAttr t₁ t₂ → I.typeHasAttr t₁ t₂) ∧
      (∀ st tt c p, pol.avAllow st tt c p → I.avAllow st tt c p) ∧
      (∀ st tt c p, pol.avNeverallow st tt c p → I.avNeverallow st tt c p) := Iff.rfl

/-- Characterization of `RBACInterpretation.userCanAccess`. -/
theorem userCanAccess_iff (I : RBACInterpretation U R T C P) {u : U} {tt : T} {c : C} {p : P} :
    I.userCanAccess u tt c p ↔
      ∃ r st, I.userHasRole u r ∧ I.roleHasType r st ∧ I.avAllow st tt c p := Iff.rfl

/-- Multi-step role-attribute inheritance in any interpretation satisfying the Appendix A
inheritance axioms. -/
theorem roleHasType_of_reflTransGen {I : RBACInterpretation U R T C P}
    (hinh : I.SatisfiesInheritanceAxioms) {r₁ r₂ : R} {t : T}
    (hchain : Relation.ReflTransGen I.roleHasAttrRole r₁ r₂) (ht : I.roleHasType r₂ t) :
    I.roleHasType r₁ t := by
  induction hchain using Relation.ReflTransGen.head_induction_on with
  | refl => exact ht
  | head hstep _ ih => exact hinh.1 _ _ t ⟨ih, hstep⟩

/-- Multi-step source-type attribute inheritance in any interpretation satisfying the Appendix A
inheritance axioms. -/
theorem avAllow_of_reflTransGen_src {I : RBACInterpretation U R T C P}
    (hinh : I.SatisfiesInheritanceAxioms) {t₁ t₂ tt : T} {c : C} {p : P}
    (hchain : Relation.ReflTransGen I.typeHasAttr t₁ t₂) (hall : I.avAllow t₂ tt c p) :
    I.avAllow t₁ tt c p := by
  induction hchain using Relation.ReflTransGen.head_induction_on with
  | refl => exact hall
  | head hstep _ ih => exact hinh.2.1 _ _ tt c p ⟨hstep, ih⟩

/-- Multi-step target-type attribute inheritance in any interpretation satisfying the Appendix A
inheritance axioms. -/
theorem avAllow_of_reflTransGen_tgt {I : RBACInterpretation U R T C P}
    (hinh : I.SatisfiesInheritanceAxioms) {st t₁ t₂ : T} {c : C} {p : P}
    (hchain : Relation.ReflTransGen I.typeHasAttr t₁ t₂) (hall : I.avAllow st t₂ c p) :
    I.avAllow st t₁ c p := by
  induction hchain using Relation.ReflTransGen.head_induction_on with
  | refl => exact hall
  | head hstep _ ih => exact hinh.2.2 st _ _ c p ⟨hstep, ih⟩

/-- Simultaneous multi-step source- and target-type attribute inheritance. -/
theorem avAllow_of_reflTransGen_both {I : RBACInterpretation U R T C P}
    (hinh : I.SatisfiesInheritanceAxioms) {st₁ st₂ tt₁ tt₂ : T} {c : C} {p : P}
    (hsrc : Relation.ReflTransGen I.typeHasAttr st₁ st₂)
    (htgt : Relation.ReflTransGen I.typeHasAttr tt₁ tt₂)
    (hall : I.avAllow st₂ tt₂ c p) : I.avAllow st₁ tt₁ c p :=
  avAllow_of_reflTransGen_src hinh hsrc (avAllow_of_reflTransGen_tgt hinh htgt hall)

/-- User-level access propagates along role-attribute and type-attribute hierarchies. -/
theorem userCanAccess_of_hierarchy {I : RBACInterpretation U R T C P}
    (hinh : I.SatisfiesInheritanceAxioms) {u : U} {r₁ r₂ : R} {st₁ st₂ tt₁ tt₂ : T}
    {c : C} {p : P} (hur : I.userHasRole u r₁)
    (hr : Relation.ReflTransGen I.roleHasAttrRole r₁ r₂)
    (hrt : I.roleHasType r₂ st₁)
    (hs : Relation.ReflTransGen I.typeHasAttr st₁ st₂)
    (ht : Relation.ReflTransGen I.typeHasAttr tt₁ tt₂)
    (hall : I.avAllow st₂ tt₂ c p) :
    I.userCanAccess u tt₁ c p :=
  ⟨r₁, st₁, hur, roleHasType_of_reflTransGen hinh hr hrt,
    avAllow_of_reflTransGen_both hinh hs ht hall⟩

/-- Every interpretation satisfying `pol` and the inheritance axioms contains `derivedRoleHasType`.
-/
theorem derivedRoleHasType_le {I : RBACInterpretation U R T C P} {pol : RBACPolicy U R T C P}
    (hinh : I.SatisfiesInheritanceAxioms) (hpol : I.SatisfiesPolicy pol)
    {r : R} {t : T} (h : pol.derivedRoleHasType r t) : I.roleHasType r t :=
  pol.derivedRoleHasType_minimal (fun r' t' hrt ↦ hpol.2.1 r' t' hrt)
    (fun r₁ r₂ t' hS hattr ↦ hinh.1 r₁ r₂ t' ⟨hS, hpol.2.2.1 r₁ r₂ hattr⟩) h

/-- Every interpretation satisfying `pol` and the inheritance axioms contains `derivedAvAllow`. -/
theorem derivedAvAllow_le {I : RBACInterpretation U R T C P} {pol : RBACPolicy U R T C P}
    (hinh : I.SatisfiesInheritanceAxioms) (hpol : I.SatisfiesPolicy pol)
    {st tt : T} {c : C} {p : P} (h : pol.derivedAvAllow st tt c p) : I.avAllow st tt c p :=
  pol.derivedAvAllow_minimal
    (fun s t c' p' ha ↦ hpol.2.2.2.2.1 s t c' p' ha)
    (fun t₁ t₂ tt' c' p' hattr ha ↦ hinh.2.1 t₁ t₂ tt' c' p' ⟨hpol.2.2.2.1 t₁ t₂ hattr, ha⟩)
    (fun st' t₁ t₂ c' p' hattr ha ↦ hinh.2.2 st' t₁ t₂ c' p' ⟨hpol.2.2.2.1 t₁ t₂ hattr, ha⟩) h

/-- Every interpretation satisfying `pol` and the inheritance axioms preserves `userCanAccess`. -/
theorem userCanAccess_le {I : RBACInterpretation U R T C P} {pol : RBACPolicy U R T C P}
    (hinh : I.SatisfiesInheritanceAxioms) (hpol : I.SatisfiesPolicy pol)
    {u : U} {tt : T} {c : C} {p : P} (h : pol.userCanAccess u tt c p) :
    I.userCanAccess u tt c p := by
  rcases h with ⟨r, st, hur, hrt, hall⟩
  exact ⟨r, st, hpol.1 u r hur, derivedRoleHasType_le hinh hpol hrt,
    derivedAvAllow_le hinh hpol hall⟩

end RBACInterpretation

namespace RBACPolicy

variable {U R T C P : Type u}

/-- Canonical minimal (Herbrand) interpretation of a policy `pol` given explicit UID maps
`uId`, `rId`, `tId`. Its `roleHasType` and `avAllow` relations are the exact deductive closures
`derivedRoleHasType` and `derivedAvAllow`, while all other predicates match `pol` verbatim. -/
@[expose, simps]
def herbrandInterpretation (pol : RBACPolicy U R T C P)
    (uId : U → Int) (rId : R → Int) (tId : T → Int) : RBACInterpretation U R T C P where
  userId := uId
  roleId := rId
  typeId := tId
  userHasRole := pol.userHasRole
  roleHasType := pol.derivedRoleHasType
  roleHasAttrRole := pol.roleHasAttrRole
  typeHasAttr := pol.typeHasAttr
  avAllow := pol.derivedAvAllow
  avNeverallow := pol.avNeverallow

/-- The Herbrand interpretation always satisfies the Appendix A inheritance axioms. -/
theorem herbrandInterpretation_satisfiesInheritance (pol : RBACPolicy U R T C P)
    (uId : U → Int) (rId : R → Int) (tId : T → Int) :
    (pol.herbrandInterpretation uId rId tId).SatisfiesInheritanceAxioms := by
  refine ⟨?_, ?_, ?_⟩
  · intro r₁ r₂ t ⟨hrt, hattr⟩
    exact pol.derivedRoleHasType_of_attr hattr hrt
  · intro t₁ t₂ tt c p ⟨hattr, hall⟩
    exact pol.derivedAvAllow_of_src_attr hattr hall
  · intro st t₁ t₂ c p ⟨hattr, hall⟩
    exact pol.derivedAvAllow_of_tgt_attr hattr hall

/-- The Herbrand interpretation always satisfies all positive policy assertions of `pol`. -/
theorem herbrandInterpretation_satisfiesPolicy (pol : RBACPolicy U R T C P)
    (uId : U → Int) (rId : R → Int) (tId : T → Int) :
    (pol.herbrandInterpretation uId rId tId).SatisfiesPolicy pol :=
  ⟨fun _ _ h ↦ h, fun _ _ h ↦ pol.derivedRoleHasType_of_base h, fun _ _ h ↦ h, fun _ _ h ↦ h,
    fun _ _ _ _ h ↦ pol.derivedAvAllow_of_base h, fun _ _ _ _ h ↦ h⟩

/-- When `pol` is conflict-free and the UID maps are injective, the Herbrand interpretation
satisfies the full repaired Appendix A foundational prelude. -/
theorem herbrandInterpretation_satisfiesRepairedPrelude (pol : RBACPolicy U R T C P)
    {uId : U → Int} {rId : R → Int} {tId : T → Int}
    (hu : Function.Injective uId) (hr : Function.Injective rId) (ht : Function.Injective tId)
    (hcf : pol.ConflictFree) :
    (pol.herbrandInterpretation uId rId tId).SatisfiesRepairedPrelude := by
  refine ⟨?_, pol.herbrandInterpretation_satisfiesInheritance uId rId tId, ?_⟩
  · exact (RBACInterpretation.satisfiesRepairedUidAxioms_iff_injective _).2 ⟨hu, hr, ht⟩
  · intro st tt c p ⟨hall, hnev⟩ _
    exact hcf st tt c p hall hnev

end RBACPolicy

/-- Extended SELinux RBAC interpretation separating declared `avAllow` / `avNeverallow` rules from
effective permissions `effectiveAllow`, realizing the prose superseding semantics of Section 3.3
(`main.tex:138`) and Section 4.2 (`main.tex:215`) without making policies with overlapping `allow`
and `neverallow` rules unsatisfiable. -/
@[ext]
structure OverrideInterpretation (U R T C P : Type u) extends RBACInterpretation U R T C P where
  /-- Effective permission predicate where `neverallow` supersedes `allow`. -/
  effectiveAllow : T → T → C → P → Prop

namespace OverrideInterpretation

variable {U R T C P : Type u}

/-- Superseding-semantics foundational axioms: injective UIDs, context/type-attribute inheritance,
and `effectiveAllow st tt c p ↔ avAllow st tt c p ∧ ¬ avNeverallow st tt c p`. -/
def SatisfiesOverridePrelude (I : OverrideInterpretation U R T C P) : Prop :=
  I.toRBACInterpretation.SatisfiesRepairedUidAxioms ∧
  I.toRBACInterpretation.SatisfiesInheritanceAxioms ∧
  (∀ st tt c p, I.effectiveAllow st tt c p ↔ I.avAllow st tt c p ∧ ¬ I.avNeverallow st tt c p)

/-- Characterization of `SatisfiesOverridePrelude`. -/
theorem satisfiesOverridePrelude_iff (I : OverrideInterpretation U R T C P) :
    I.SatisfiesOverridePrelude ↔
      I.toRBACInterpretation.SatisfiesRepairedUidAxioms ∧
      I.toRBACInterpretation.SatisfiesInheritanceAxioms ∧
      (∀ st tt c p,
        I.effectiveAllow st tt c p ↔ I.avAllow st tt c p ∧ ¬ I.avNeverallow st tt c p) := Iff.rfl

/-- In any override model, `avNeverallow` strictly supersedes `avAllow` on `effectiveAllow`. -/
theorem neverallow_supersedes_effectiveAllow {I : OverrideInterpretation U R T C P}
    (hpre : I.SatisfiesOverridePrelude) {st tt : T} {c : C} {p : P}
    (hnev : I.avNeverallow st tt c p) : ¬ I.effectiveAllow st tt c p := by
  intro heff
  exact ((hpre.2.2 st tt c p).1 heff).2 hnev

end OverrideInterpretation

namespace RBACPolicy

variable {U R T C P : Type u}

/-- Canonical Herbrand model under override semantics (`effectiveAllow = derivedAvAllow ∧
¬ avNeverallow`), valid for every policy `pol` regardless of `allow`/`neverallow` overlap. -/
@[expose, simps]
def overrideHerbrandInterpretation (pol : RBACPolicy U R T C P)
    (uId : U → Int) (rId : R → Int) (tId : T → Int) : OverrideInterpretation U R T C P where
  userId := uId
  roleId := rId
  typeId := tId
  userHasRole := pol.userHasRole
  roleHasType := pol.derivedRoleHasType
  roleHasAttrRole := pol.roleHasAttrRole
  typeHasAttr := pol.typeHasAttr
  avAllow := pol.derivedAvAllow
  avNeverallow := pol.avNeverallow
  effectiveAllow := pol.effectiveAvAllow

/-- For any policy `pol` (even containing overlapping `allow` and `neverallow` rules) and injective
UID maps, `overrideHerbrandInterpretation` satisfies both the override prelude and `pol`. -/
theorem overrideHerbrandInterpretation_satisfies (pol : RBACPolicy U R T C P)
    {uId : U → Int} {rId : R → Int} {tId : T → Int}
    (hu : Function.Injective uId) (hr : Function.Injective rId) (ht : Function.Injective tId) :
    (pol.overrideHerbrandInterpretation uId rId tId).SatisfiesOverridePrelude ∧
      (pol.overrideHerbrandInterpretation uId rId tId).toRBACInterpretation.SatisfiesPolicy pol :=
  ⟨⟨(RBACInterpretation.satisfiesRepairedUidAxioms_iff_injective _).2 ⟨hu, hr, ht⟩,
    pol.herbrandInterpretation_satisfiesInheritance uId rId tId,
    fun _ _ _ _ ↦ Iff.rfl⟩,
   pol.herbrandInterpretation_satisfiesPolicy uId rId tId⟩

end RBACPolicy

end Papers.arxiv_2312_04586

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

public import Papers.arxiv_2312_04586.FirstOrder
import Mathlib.Tactic.Common

/-!
# Soundness, Completeness, and Statement Discrepancies of the SELinux SMT Encoding

This module proves the core logical properties of the SELinux RBAC SMT-LIB formalization from
Sections 2.3, 3, 4, 6, and Appendix A of Pahuja, Tang, and Tsoutsman, *Automated SELinux RBAC
Policy Verification Using SMT* (`arXiv:2312.04586`, `main.tex:91-218, 305-376`).

## Main results

* **Literal UID uniqueness refutation (Section 3.1, `main.tex:120`; Appendix A,
  `main.tex:346-348`)**: `literalUserIdAxiom_false_of_nonempty`,
  `literalPreludeTheory_not_isSatisfiable_of_nonempty_user`, and
  `literalPolicyTheory_not_isSatisfiable_of_nonempty_user` show that omitting `u₁ ≠ u₂` makes the
  literal foundational prelude unsatisfiable whenever any sort is inhabited.
* **Repaired UID collision detection**: `repairedUid_detects_user_collision` proves that the
  repaired injectivity axiom detects two distinct users assigned the same integer UID.
* **Section 4.2 `allow`/`neverallow` refutation and exact repairs (`main.tex:215, 372-374`)**:
  `allow_and_neverallow_not_isSatisfiable` and `inherited_allow_and_neverallow_not_isSatisfiable`
  refute the Section 4.2 prose claim that translated policies with overlapping `allow` and
  `neverallow` rules remain satisfiable under the Appendix A axiom.
  `repairedPolicyTheory_isSatisfiable_iff_conflictFree` establishes the exact equivalence with
  `RBACPolicy.ConflictFree`, while `overridePolicyTheory_isSatisfiable` and
  `overridePolicyTheory_neverallow_supersedes` validate the superseding `effectiveAllow` semantics.
* **Verification soundness, completeness, incremental solving, and finite unsat cores**:
  `isSatisfiable_of_subset`, `exists_finite_unsat_core`, `ground_denial_not_isSatisfiable_iff`,
  `leastPrivilege_not_isSatisfiable_iff`, and `openWorld_positive_allow_isSatisfiable`.
* **Non-degenerate intended-domain witnesses (Section 3 running examples, `main.tex:114-142`)**:
  `section3Example_isSatisfiable`, `section3Example_role_inheritance`, and
  `section3Conflict_witness`.
-/

public section

universe u w

open FirstOrder Language

namespace Papers.arxiv_2312_04586

section LiteralUidDisproofs

variable {U R T C P : Type u}

/-- Refutation of the literal user-ID uniqueness assertion (`main.tex:120, 346`): on any
interpretation with a nonempty `User` sort, `SatisfiesLiteralUidAxioms` is false by reflexivity
`userId u = userId u`. -/
theorem literalUserIdAxiom_false_of_nonempty [hU : Nonempty U]
    (I : RBACInterpretation U R T C P) : ¬ I.SatisfiesLiteralUidAxioms := by
  intro h
  rcases hU with ⟨u⟩
  exact (I.satisfiesLiteralUidAxioms_iff.1 h).1 ⟨u, u, rfl⟩

/-- Refutation of the literal role-ID uniqueness assertion (`main.tex:347`) on any nonempty
`Role` sort. -/
theorem literalRoleIdAxiom_false_of_nonempty [hR : Nonempty R]
    (I : RBACInterpretation U R T C P) : ¬ I.SatisfiesLiteralUidAxioms := by
  intro h
  rcases hR with ⟨r⟩
  exact (I.satisfiesLiteralUidAxioms_iff.1 h).2.1 ⟨r, r, rfl⟩

/-- Refutation of the literal type-ID uniqueness assertion (`main.tex:348`) on any nonempty
`Type` sort. -/
theorem literalTypeIdAxiom_false_of_nonempty [hT : Nonempty T]
    (I : RBACInterpretation U R T C P) : ¬ I.SatisfiesLiteralUidAxioms := by
  intro h
  rcases hT with ⟨t⟩
  exact (I.satisfiesLiteralUidAxioms_iff.1 h).2.2 ⟨t, t, rfl⟩

/-- First-order refutation of the literal Appendix A prelude (`main.tex:346`) whenever `User` is
nonempty: `literalPreludeTheory` has no first-order model. -/
theorem literalPreludeTheory_not_isSatisfiable_of_nonempty_user [hU : Nonempty U] :
    ¬ (literalPreludeTheory (U := U) (R := R) (T := T) (C := C) (P := P)).IsSatisfiable := by
  intro hsat
  rcases hsat with ⟨M⟩
  rcases hU with ⟨u⟩
  have hsort : M ⊨ constSortSentence (U := U) (R := R) (T := T) (C := C) (P := P)
      .isUser (.user u) :=
    Theory.Model.realize_of_mem (M := M) (T := literalPreludeTheory) _
      (constSortTheory_subset_literalPreludeTheory (mem_constSortTheory_user u))
  have hlit : M ⊨ literalUserIdSentence (U := U) (R := R) (T := T) (C := C) (P := P) :=
    Theory.Model.realize_of_mem (M := M) (T := literalPreludeTheory) _
      mem_literalPreludeTheory_userId
  have hu : relSort U R T C P .isUser (interpConst U R T C P (M := M) (.user u)) :=
    (realize_constSortSentence .isUser (.user u)).1 hsort
  have hno := (realize_literalUserIdSentence (M := M)).1 hlit
  exact hno ⟨interpConst U R T C P (M := M) (.user u),
    interpConst U R T C P (M := M) (.user u), hu, hu, rfl⟩

/-- First-order refutation of `literalPreludeTheory` whenever `Role` is nonempty (`main.tex:347`).
-/
theorem literalPreludeTheory_not_isSatisfiable_of_nonempty_role [hR : Nonempty R] :
    ¬ (literalPreludeTheory (U := U) (R := R) (T := T) (C := C) (P := P)).IsSatisfiable := by
  intro hsat
  rcases hsat with ⟨M⟩
  rcases hR with ⟨r⟩
  have hsort : M ⊨ constSortSentence (U := U) (R := R) (T := T) (C := C) (P := P)
      .isRole (.role r) :=
    Theory.Model.realize_of_mem (M := M) (T := literalPreludeTheory) _
      (constSortTheory_subset_literalPreludeTheory (mem_constSortTheory_role r))
  have hlit : M ⊨ literalRoleIdSentence (U := U) (R := R) (T := T) (C := C) (P := P) :=
    Theory.Model.realize_of_mem (M := M) (T := literalPreludeTheory) _
      mem_literalPreludeTheory_roleId
  have hr : relSort U R T C P .isRole (interpConst U R T C P (M := M) (.role r)) :=
    (realize_constSortSentence .isRole (.role r)).1 hsort
  have hno := (realize_literalRoleIdSentence (M := M)).1 hlit
  exact hno ⟨interpConst U R T C P (M := M) (.role r),
    interpConst U R T C P (M := M) (.role r), hr, hr, rfl⟩

/-- First-order refutation of `literalPreludeTheory` whenever `Type` is nonempty (`main.tex:348`).
-/
theorem literalPreludeTheory_not_isSatisfiable_of_nonempty_type [hT : Nonempty T] :
    ¬ (literalPreludeTheory (U := U) (R := R) (T := T) (C := C) (P := P)).IsSatisfiable := by
  intro hsat
  rcases hsat with ⟨M⟩
  rcases hT with ⟨t⟩
  have hsort : M ⊨ constSortSentence (U := U) (R := R) (T := T) (C := C) (P := P)
      .isType (.type t) :=
    Theory.Model.realize_of_mem (M := M) (T := literalPreludeTheory) _
      (constSortTheory_subset_literalPreludeTheory (mem_constSortTheory_type t))
  have hlit : M ⊨ literalTypeIdSentence (U := U) (R := R) (T := T) (C := C) (P := P) :=
    Theory.Model.realize_of_mem (M := M) (T := literalPreludeTheory) _
      mem_literalPreludeTheory_typeId
  have ht : relSort U R T C P .isType (interpConst U R T C P (M := M) (.type t)) :=
    (realize_constSortSentence .isType (.type t)).1 hsort
  have hno := (realize_literalTypeIdSentence (M := M)).1 hlit
  exact hno ⟨interpConst U R T C P (M := M) (.type t),
    interpConst U R T C P (M := M) (.type t), ht, ht, rfl⟩

/-- Consequently, `literalPolicyTheory pol` is unsatisfiable for every policy `pol` with at least
one declared user. -/
theorem literalPolicyTheory_not_isSatisfiable_of_nonempty_user [Nonempty U]
    (pol : RBACPolicy U R T C P) :
    ¬ (literalPolicyTheory pol).IsSatisfiable := fun hsat ↦
  literalPreludeTheory_not_isSatisfiable_of_nonempty_user (U := U) (R := R) (T := T) (C := C)
    (P := P) (hsat.mono (literalPreludeTheory_subset_literalPolicyTheory pol))

/-- Under the repaired user-ID injectivity axiom, assigning the same integer UID to two distinct
users (`constNeSentence (.user u₁) (.user u₂)`) yields an unsatisfiable theory, faithfully
realizing Section 3.1 (`main.tex:118-121`). -/
theorem repairedUid_detects_user_collision (pol : RBACPolicy U R T C P)
    (uId : U → Int) (rId : R → Int) (tId : T → Int)
    {u₁ u₂ : U} (hEq : uId u₁ = uId u₂) :
    ¬ (repairedPolicyWithUidsTheory pol uId rId tId ∪
      {constNeSentence (.user u₁) (.user u₂)}).IsSatisfiable := by
  intro hsat
  rcases hsat with ⟨M⟩
  have hM : M ⊨ repairedPolicyWithUidsTheory pol uId rId tId ∪
      {constNeSentence (.user u₁) (.user u₂)} := M.is_model
  have hpre : M ⊨ (repairedPreludeTheory : (selinuxLang U R T C P).Theory) :=
    Theory.Model.mono hM
      ((repairedPreludeTheory_subset_repairedPolicyTheory pol).trans
        ((repairedPolicyTheory_subset_withUids pol uId rId tId).trans Set.subset_union_left))
  have huid : M ⊨ uidAssignmentTheory (U := U) (R := R) (T := T) (C := C) (P := P)
      uId rId tId :=
    Theory.Model.mono hM
      ((uidAssignmentTheory_subset_withUids pol uId rId tId).trans Set.subset_union_left)
  have hneS : M ⊨ constNeSentence (U := U) (R := R) (T := T) (C := C) (P := P)
      (.user u₁) (.user u₂) :=
    hM.realize_of_mem _ (Or.inr rfl)
  have hu₁ : relSort U R T C P .isUser (interpConst U R T C P (M := M) (.user u₁)) :=
    (realize_constSortSentence .isUser (.user u₁)).1
      (hpre.realize_of_mem _
        (constSortTheory_subset_repairedPreludeTheory (mem_constSortTheory_user u₁)))
  have hu₂ : relSort U R T C P .isUser (interpConst U R T C P (M := M) (.user u₂)) :=
    (realize_constSortSentence .isUser (.user u₂)).1
      (hpre.realize_of_mem _
        (constSortTheory_subset_repairedPreludeTheory (mem_constSortTheory_user u₂)))
  have hne : interpConst U R T C P (M := M) (.user u₁) ≠
      interpConst U R T C P (M := M) (.user u₂) :=
    (realize_constNeSentence (.user u₁) (.user u₂)).1 hneS
  have heq₁ := (realize_uidEqSentence .userId (.user u₁) (uId u₁)).1
    (huid.realize_of_mem _ (mem_uidAssignmentTheory_user uId rId tId u₁))
  have heq₂ := (realize_uidEqSentence .userId (.user u₂) (uId u₂)).1
    (huid.realize_of_mem _ (mem_uidAssignmentTheory_user uId rId tId u₂))
  have hinj := (realize_repairedUserIdSentence (M := M)).1
    (hpre.realize_of_mem _ mem_repairedPreludeTheory_userId)
  refine hinj ⟨interpConst U R T C P (M := M) (.user u₁),
    interpConst U R T C P (M := M) (.user u₂), hu₁, hu₂, hne, ?_⟩
  rw [heq₁, heq₂, hEq]

end LiteralUidDisproofs

section NeverallowAndConflictFreeness

variable {U R T C P : Type u}

/-- In any model of `repairedPolicyTheory pol`, every `pol.derivedAvAllow st tt c p` is realized
as `avAllowSentence st tt c p`. -/
theorem derivedAvAllow_realize_of_repairedPolicy {pol : RBACPolicy U R T C P}
    {M : Type w} [(selinuxLang U R T C P).Structure M]
    (hM : M ⊨ repairedPolicyTheory pol) {st tt : T} {c : C} {p : P}
    (hall : pol.derivedAvAllow st tt c p) :
    M ⊨ avAllowSentence (U := U) (R := R) (T := T) (C := C) (P := P) st tt c p := by
  have hpre : M ⊨ (repairedPreludeTheory : (selinuxLang U R T C P).Theory) :=
    Theory.Model.mono hM (repairedPreludeTheory_subset_repairedPolicyTheory pol)
  have hpol : M ⊨ policyAssertionsTheory pol :=
    Theory.Model.mono hM (policyAssertionsTheory_subset_repairedPolicyTheory pol)
  have hsort : M ⊨ (constSortTheory : (selinuxLang U R T C P).Theory) :=
    Theory.Model.mono hpre constSortTheory_subset_repairedPreludeTheory
  have hsrc : M ⊨ srcTypeAttrInheritanceSentence (U := U) (R := R) (T := T) (C := C) (P := P) :=
    hpre.realize_of_mem _ mem_repairedPreludeTheory_srcTypeAttr
  have htgt : M ⊨ tgtTypeAttrInheritanceSentence (U := U) (R := R) (T := T) (C := C) (P := P) :=
    hpre.realize_of_mem _ mem_repairedPreludeTheory_tgtTypeAttr
  exact derivedAvAllow_realize hsort hsrc htgt hpol hall

/-- Refutation of the Section 4.2 prose claim (`main.tex:215`) under the Appendix A `neverallow`
rule (`main.tex:372-374`): if a policy derivably allows `(st, tt, c, p)` (directly or via
type-attribute inheritance) and also declares `neverallow` for `(st, tt, c, p)`, then the
translated policy theory alone (with zero user constraints) is unsatisfiable. -/
theorem inherited_allow_and_neverallow_not_isSatisfiable {pol : RBACPolicy U R T C P}
    {st tt : T} {c : C} {p : P}
    (hall : pol.derivedAvAllow st tt c p) (hnev : pol.avNeverallow st tt c p) :
    ¬ (repairedPolicyTheory pol).IsSatisfiable := by
  intro hsat
  rcases hsat with ⟨M⟩
  have hM : M ⊨ repairedPolicyTheory pol := M.is_model
  have hpre : M ⊨ (repairedPreludeTheory : (selinuxLang U R T C P).Theory) :=
    Theory.Model.mono hM (repairedPreludeTheory_subset_repairedPolicyTheory pol)
  have hpol : M ⊨ policyAssertionsTheory pol :=
    Theory.Model.mono hM (policyAssertionsTheory_subset_repairedPolicyTheory pol)
  have hsort : M ⊨ (constSortTheory : (selinuxLang U R T C P).Theory) :=
    Theory.Model.mono hpre constSortTheory_subset_repairedPreludeTheory
  have hneverAx :
      M ⊨ neverallowSupersedesSentence (U := U) (R := R) (T := T) (C := C) (P := P) :=
    hpre.realize_of_mem _ mem_repairedPreludeTheory_neverallow
  have hallowM : relQuad U R T C P .avAllow
      (interpConst U R T C P (M := M) (.type st))
      (interpConst U R T C P (M := M) (.type tt))
      (interpConst U R T C P (M := M) (.cls c))
      (interpConst U R T C P (M := M) (.perm p)) :=
    (realize_avAllowSentence st tt c p).1 (derivedAvAllow_realize_of_repairedPolicy hM hall)
  have hnevM : relQuad U R T C P .avNeverallow
      (interpConst U R T C P (M := M) (.type st))
      (interpConst U R T C P (M := M) (.type tt))
      (interpConst U R T C P (M := M) (.cls c))
      (interpConst U R T C P (M := M) (.perm p)) :=
    (realize_avNeverallowSentence st tt c p).1
      (hpol.realize_of_mem _ (mem_policyAssertionsTheory_avNeverallow hnev))
  have hst : relSort U R T C P .isType (interpConst U R T C P (M := M) (.type st)) :=
    (realize_constSortSentence .isType (.type st)).1
      (hsort.realize_of_mem _ (mem_constSortTheory_type st))
  have htt : relSort U R T C P .isType (interpConst U R T C P (M := M) (.type tt)) :=
    (realize_constSortSentence .isType (.type tt)).1
      (hsort.realize_of_mem _ (mem_constSortTheory_type tt))
  have hc : relSort U R T C P .isClass (interpConst U R T C P (M := M) (.cls c)) :=
    (realize_constSortSentence .isClass (.cls c)).1
      (hsort.realize_of_mem _ (mem_constSortTheory_cls c))
  have hp : relSort U R T C P .isPerm (interpConst U R T C P (M := M) (.perm p)) :=
    (realize_constSortSentence .isPerm (.perm p)).1
      (hsort.realize_of_mem _ (mem_constSortTheory_perm p))
  exact (realize_neverallowSupersedesSentence (M := M)).1 hneverAx _ _ _ _ hst htt hc hp
    hallowM hnevM

/-- Direct specialization: a policy asserting both `allow` and `neverallow` on the same
`(st, tt, c, p)` makes `repairedPolicyTheory pol` unsatisfiable without any user constraint. -/
theorem allow_and_neverallow_not_isSatisfiable {pol : RBACPolicy U R T C P}
    {st tt : T} {c : C} {p : P}
    (hall : pol.avAllow st tt c p) (hnev : pol.avNeverallow st tt c p) :
    ¬ (repairedPolicyTheory pol).IsSatisfiable :=
  inherited_allow_and_neverallow_not_isSatisfiable (pol.derivedAvAllow_of_base hall) hnev

/-- Exact characterization of first-order satisfiability for `repairedPolicyTheory pol`: given
injective integer UID assignments for the declared sorts, the translated Appendix A policy theory
is satisfiable if and only if `pol` is conflict-free. -/
theorem repairedPolicyTheory_isSatisfiable_iff_conflictFree (pol : RBACPolicy U R T C P)
    {uId : U → Int} {rId : R → Int} {tId : T → Int}
    (hu : Function.Injective uId) (hr : Function.Injective rId) (ht : Function.Injective tId) :
    (repairedPolicyTheory pol).IsSatisfiable ↔ pol.ConflictFree := by
  constructor
  · intro hsat
    exact pol.conflictFree_iff.2 fun st tt c p hall hnev ↦
      inherited_allow_and_neverallow_not_isSatisfiable hall hnev hsat
  · intro hcf
    exact ModelCarrier.isSatisfiable_repairedPolicyTheory
      (pol.herbrandInterpretation_satisfiesRepairedPrelude hu hr ht hcf)
      (pol.herbrandInterpretation_satisfiesPolicy uId rId tId)

/-- Exact characterization including explicit UID assignment assertions. -/
theorem repairedPolicyWithUidsTheory_isSatisfiable_iff_conflictFree (pol : RBACPolicy U R T C P)
    {uId : U → Int} {rId : R → Int} {tId : T → Int}
    (hu : Function.Injective uId) (hr : Function.Injective rId) (ht : Function.Injective tId) :
    (repairedPolicyWithUidsTheory pol uId rId tId).IsSatisfiable ↔ pol.ConflictFree := by
  constructor
  · intro hsat
    exact (repairedPolicyTheory_isSatisfiable_iff_conflictFree pol hu hr ht).1
      (hsat.mono (repairedPolicyTheory_subset_withUids pol uId rId tId))
  · intro hcf
    have hpre := pol.herbrandInterpretation_satisfiesRepairedPrelude hu hr ht hcf
    have hpol := pol.herbrandInterpretation_satisfiesPolicy uId rId tId
    have _ : ModelCarrier (pol.herbrandInterpretation uId rId tId) ⊨
        repairedPolicyWithUidsTheory pol uId rId tId :=
      ModelCarrier.models_repairedPolicyWithUidsTheory hpre hpol
    exact Theory.Model.isSatisfiable (ModelCarrier (pol.herbrandInterpretation uId rId tId))

/-- Under the repaired override (`effectiveAllow`) semantics, **every** policy `pol` (even with
overlapping `allow` and `neverallow` rules) has a satisfiable first-order theory whenever the
sorts embed into `Int`. -/
theorem overridePolicyTheory_isSatisfiable (pol : RBACPolicy U R T C P)
    {uId : U → Int} {rId : R → Int} {tId : T → Int}
    (hu : Function.Injective uId) (hr : Function.Injective rId) (ht : Function.Injective tId) :
    (overridePolicyTheory pol).IsSatisfiable := by
  rcases pol.overrideHerbrandInterpretation_satisfies hu hr ht with ⟨hpre, hpol⟩
  exact OverrideModelCarrier.isSatisfiable_overridePolicyTheory hpre hpol

/-- In every first-order model of `overridePolicyTheory pol`, `neverallow` strictly supersedes
`allow` on `effectiveAllow`. -/
theorem overridePolicyTheory_neverallow_supersedes {pol : RBACPolicy U R T C P}
    {M : Type w} [(selinuxLang U R T C P).Structure M] [hM : M ⊨ overridePolicyTheory pol]
    {st tt : T} {c : C} {p : P} (hnev : pol.avNeverallow st tt c p) :
    ¬ (M ⊨ effectiveAllowSentence (U := U) (R := R) (T := T) (C := C) (P := P) st tt c p) := by
  have hpre : M ⊨ (overridePreludeTheory : (selinuxLang U R T C P).Theory) :=
    Theory.Model.mono hM (overridePreludeTheory_subset_overridePolicyTheory pol)
  have hpol : M ⊨ policyAssertionsTheory pol :=
    Theory.Model.mono hM (policyAssertionsTheory_subset_overridePolicyTheory pol)
  have hsort : M ⊨ (constSortTheory : (selinuxLang U R T C P).Theory) :=
    Theory.Model.mono hpre constSortTheory_subset_overridePreludeTheory
  have heffAx := (realize_effectiveAllowDefSentence (M := M)).1
    (hpre.realize_of_mem _ mem_overridePreludeTheory_effectiveAllowDef)
  have hst : relSort U R T C P .isType (interpConst U R T C P (M := M) (.type st)) :=
    (realize_constSortSentence .isType (.type st)).1
      (hsort.realize_of_mem _ (mem_constSortTheory_type st))
  have htt : relSort U R T C P .isType (interpConst U R T C P (M := M) (.type tt)) :=
    (realize_constSortSentence .isType (.type tt)).1
      (hsort.realize_of_mem _ (mem_constSortTheory_type tt))
  have hc : relSort U R T C P .isClass (interpConst U R T C P (M := M) (.cls c)) :=
    (realize_constSortSentence .isClass (.cls c)).1
      (hsort.realize_of_mem _ (mem_constSortTheory_cls c))
  have hp : relSort U R T C P .isPerm (interpConst U R T C P (M := M) (.perm p)) :=
    (realize_constSortSentence .isPerm (.perm p)).1
      (hsort.realize_of_mem _ (mem_constSortTheory_perm p))
  have hnevM : relQuad U R T C P .avNeverallow
      (interpConst U R T C P (M := M) (.type st))
      (interpConst U R T C P (M := M) (.type tt))
      (interpConst U R T C P (M := M) (.cls c))
      (interpConst U R T C P (M := M) (.perm p)) :=
    (realize_avNeverallowSentence st tt c p).1
      (hpol.realize_of_mem _ (mem_policyAssertionsTheory_avNeverallow hnev))
  intro heff
  have heffM := (realize_effectiveAllowSentence st tt c p).1 heff
  exact ((heffAx _ _ _ _ hst htt hc hp).1 heffM).2 hnevM

/-- Under override semantics, unsatisfiability of `overridePolicyTheory pol ∪ C` implies that
the canonical Herbrand model of `pol` violates some constraint `φ ∈ C` (making precise the
repaired Section 4.2 claim at `main.tex:215`). -/
theorem overridePolicyTheory_unsat_implies_constraint_violation (pol : RBACPolicy U R T C P)
    {uId : U → Int} {rId : R → Int} {tId : T → Int}
    (hu : Function.Injective uId) (hr : Function.Injective rId) (ht : Function.Injective tId)
    (C : (selinuxLang U R T C P).Theory)
    (hunsat : ¬ (overridePolicyTheory pol ∪ C).IsSatisfiable) :
    ∃ φ ∈ C, ¬ (OverrideModelCarrier (pol.overrideHerbrandInterpretation uId rId tId) ⊨ φ) := by
  by_contra h
  push Not at h
  rcases pol.overrideHerbrandInterpretation_satisfies hu hr ht with ⟨hpre, hpol⟩
  have _ : OverrideModelCarrier (pol.overrideHerbrandInterpretation uId rId tId) ⊨
      overridePolicyTheory pol ∪ C := by
    refine ⟨fun φ hφ ↦ ?_⟩
    rcases hφ with h₁ | h₂
    · exact (OverrideModelCarrier.models_overridePolicyTheory hpre hpol).realize_of_mem φ h₁
    · exact h φ h₂
  exact hunsat (Theory.Model.isSatisfiable
    (OverrideModelCarrier (pol.overrideHerbrandInterpretation uId rId tId)))

end NeverallowAndConflictFreeness

section VerificationPipelineTheorems

variable {U R T C P : Type u}

/-- Incremental solving monotonicity (`main.tex:102`): satisfiability is downward closed under
subset of constraint theories. -/
theorem isSatisfiable_of_subset {T₁ T₂ : (selinuxLang U R T C P).Theory}
    (hsub : T₁ ⊆ T₂) (hsat : T₂.IsSatisfiable) : T₁.IsSatisfiable :=
  hsat.mono hsub

/-- Incremental solving monotonicity (`main.tex:102`): adding constraints preserves
unsatisfiability. -/
theorem not_isSatisfiable_of_subset {T₁ T₂ : (selinuxLang U R T C P).Theory}
    (hsub : T₁ ⊆ T₂) (hunsat : ¬ T₁.IsSatisfiable) : ¬ T₂.IsSatisfiable :=
  fun hsat ↦ hunsat (hsat.mono hsub)

/-- Finite unsatisfiability core theorem (Section 6, `main.tex:309`, via Mathlib's First-Order
Compactness Theorem): every unsatisfiable SELinux SMT theory admits a finite unsatisfiable core.
-/
theorem exists_finite_unsat_core {Th : (selinuxLang U R T C P).Theory}
    (hunsat : ¬ Th.IsSatisfiable) :
    ∃ core : Finset (selinuxLang U R T C P).Sentence,
      (core : (selinuxLang U R T C P).Theory) ⊆ Th ∧
      ¬ Theory.IsSatisfiable (core : (selinuxLang U R T C P).Theory) := by
  rw [Theory.isSatisfiable_iff_isFinitelySatisfiable] at hunsat
  unfold Theory.IsFinitelySatisfiable at hunsat
  push Not at hunsat
  exact hunsat

/-- Soundness and completeness for ground over-permissive checks (`main.tex:100`): for a
conflict-free policy `pol` on sorts embedding into `Int`, asserting `(not (av-allow st tt c p))`
produces `unsat` if and only if `(st, tt, c, p)` is derivably allowed by `pol`. -/
theorem ground_denial_not_isSatisfiable_iff (pol : RBACPolicy U R T C P)
    {uId : U → Int} {rId : R → Int} {tId : T → Int}
    (hu : Function.Injective uId) (hr : Function.Injective rId) (ht : Function.Injective tId)
    (hcf : pol.ConflictFree) (st tt : T) (c : C) (p : P) :
    ¬ (repairedPolicyTheory pol ∪ {(avAllowSentence st tt c p).not}).IsSatisfiable ↔
      pol.derivedAvAllow st tt c p := by
  constructor
  · intro hunsat
    by_contra hnot
    have hpre := pol.herbrandInterpretation_satisfiesRepairedPrelude hu hr ht hcf
    have hpol := pol.herbrandInterpretation_satisfiesPolicy uId rId tId
    have _ : ModelCarrier (pol.herbrandInterpretation uId rId tId) ⊨
        repairedPolicyTheory pol ∪ {(avAllowSentence st tt c p).not} := by
      refine ⟨fun φ hφ ↦ ?_⟩
      rcases hφ with h₁ | rfl
      · exact (ModelCarrier.models_repairedPolicyTheory hpre hpol).realize_of_mem φ h₁
      · rw [Sentence.realize_not, realize_avAllowSentence, ModelCarrier.relQuad_avAllow_iff]
        rintro ⟨s, t', c', p', hs, ht', hc', hp', hall⟩
        cases SELinuxDomain.type.inj hs
        cases SELinuxDomain.type.inj ht'
        cases SELinuxDomain.cls.inj hc'
        cases SELinuxDomain.perm.inj hp'
        exact hnot hall
    exact hunsat (Theory.Model.isSatisfiable
      (ModelCarrier (pol.herbrandInterpretation uId rId tId)))
  · intro hall hsat
    rcases hsat with ⟨M⟩
    have hM : M ⊨ repairedPolicyTheory pol ∪ {(avAllowSentence st tt c p).not} := M.is_model
    have hallowM := derivedAvAllow_realize_of_repairedPolicy
      (Theory.Model.mono hM Set.subset_union_left) hall
    have hdenyM : M ⊨ (avAllowSentence (U := U) (R := R) (T := T) (C := C) (P := P)
        st tt c p).not :=
      hM.realize_of_mem _ (Or.inr rfl)
    exact ((Sentence.realize_not M).1 hdenyM) hallowM

/-- Universal least-privilege constraint sentence generalizing Section 5.1 (`main.tex:253-257`):
no type `t` outside attribute `attr` may be granted `(tt, c, p)`. -/
noncomputable def leastPrivilegeSentence (attr tt : T) (c : C) (p : P) :
    (selinuxLang U R T C P).Sentence :=
  Cslib.Logic.FO.closeAll (L := selinuxLang U R T C P) (Fin 1)
    ((Cslib.Logic.FO.rel₁ (L := selinuxLang U R T C P) SELinuxSortPred.isType (0 : Fin 1) ⊓
      (binAtom .typeHasAttr (.var (0 : Fin 1)) (constTerm (.type attr))).not) ⟹
      (quadAtom .avAllow (.var (0 : Fin 1)) (constTerm (.type tt))
        (constTerm (.cls c)) (constTerm (.perm p))).not)

/-- Realization of `leastPrivilegeSentence`. -/
theorem realize_leastPrivilegeSentence {M : Type w} [(selinuxLang U R T C P).Structure M]
    (attr tt : T) (c : C) (p : P) :
    M ⊨ leastPrivilegeSentence (U := U) (R := R) (T := T) (C := C) (P := P) attr tt c p ↔
      ∀ x : M, relSort U R T C P .isType x →
        ¬ relBin U R T C P .typeHasAttr x (interpConst U R T C P (M := M) (.type attr)) →
        ¬ relQuad U R T C P .avAllow x (interpConst U R T C P (M := M) (.type tt))
            (interpConst U R T C P (M := M) (.cls c))
            (interpConst U R T C P (M := M) (.perm p)) := by
  simp only [leastPrivilegeSentence, Cslib.Logic.FO.realize_closeAll, Formula.realize_imp,
    Formula.realize_inf, Formula.realize_not, realize_fo_rel₁, realize_binAtom, realize_quadAtom,
    realize_constTerm, Term.realize_var]
  constructor
  · intro h x hx hnot hall
    exact h ![x] ⟨hx, hnot⟩ hall
  · intro h v ⟨hx, hnot⟩ hall
    exact h (v 0) hx hnot hall

/-- Closed-world attribute exclusion assertions stating that every type `t` not satisfying
`allowed t` does not belong to attribute `attr`. -/
def attrExclusionTheory (attr : T) (allowed : T → Prop) : (selinuxLang U R T C P).Theory :=
  { φ | ∃ t : T, ¬ allowed t ∧ φ = (typeHasAttrSentence t attr).not }

/-- Exact soundness and completeness of universal least-privilege verification with closed-world
attribute exclusion: for a conflict-free policy `pol` whose declared `attr` membership coincides
with `allowed`, the combined SMT theory is unsatisfiable if and only if some disallowed type `st`
is derivably granted `(tt, c, p)`. -/
theorem leastPrivilege_not_isSatisfiable_iff (pol : RBACPolicy U R T C P)
    {uId : U → Int} {rId : R → Int} {tId : T → Int}
    (hu : Function.Injective uId) (hr : Function.Injective rId) (ht : Function.Injective tId)
    (hcf : pol.ConflictFree) (attr tt : T) (c : C) (p : P) (allowed : T → Prop)
    (hmem : ∀ t, pol.typeHasAttr t attr ↔ allowed t) :
    ¬ (repairedPolicyTheory pol ∪ attrExclusionTheory attr allowed ∪
        {leastPrivilegeSentence attr tt c p}).IsSatisfiable ↔
      ∃ st, ¬ allowed st ∧ pol.derivedAvAllow st tt c p := by
  constructor
  · intro hunsat
    by_contra hno
    push Not at hno
    have hpre := pol.herbrandInterpretation_satisfiesRepairedPrelude hu hr ht hcf
    have hpol := pol.herbrandInterpretation_satisfiesPolicy uId rId tId
    let I := pol.herbrandInterpretation uId rId tId
    have _ : ModelCarrier I ⊨ repairedPolicyTheory pol ∪ attrExclusionTheory attr allowed ∪
        {leastPrivilegeSentence attr tt c p} := by
      refine ⟨fun φ hφ ↦ ?_⟩
      rcases hφ with (h₁ | h₂) | rfl
      · exact (ModelCarrier.models_repairedPolicyTheory hpre hpol).realize_of_mem φ h₁
      · rcases h₂ with ⟨t, hnot, rfl⟩
        rw [Sentence.realize_not, realize_typeHasAttrSentence, ModelCarrier.relBin_typeHasAttr_iff]
        rintro ⟨t₁, t₂, ht₁, ht₂, hattr⟩
        cases SELinuxDomain.type.inj ht₁
        cases SELinuxDomain.type.inj ht₂
        exact hnot ((hmem t).1 hattr)
      · rw [realize_leastPrivilegeSentence]
        rintro ⟨x⟩ ⟨st, rfl⟩ hnotAttr hall
        rcases (ModelCarrier.relQuad_avAllow_iff I _ _ _ _).1 hall with
          ⟨s, t', c', p', hs, ht', hc', hp', hall'⟩
        cases SELinuxDomain.type.inj hs
        cases SELinuxDomain.type.inj ht'
        cases SELinuxDomain.cls.inj hc'
        cases SELinuxDomain.perm.inj hp'
        have hnotAllowed : ¬ allowed st := fun hallow ↦
          hnotAttr ((ModelCarrier.relBin_typeHasAttr_iff I _ _).2
            ⟨st, attr, rfl, rfl, (hmem st).2 hallow⟩)
        exact hno st hnotAllowed hall'
    exact hunsat (Theory.Model.isSatisfiable (ModelCarrier I))
  · rintro ⟨st, hnotAllow, hall⟩ hsat
    rcases hsat with ⟨M⟩
    have hM : M ⊨ repairedPolicyTheory pol ∪ attrExclusionTheory attr allowed ∪
        {leastPrivilegeSentence attr tt c p} := M.is_model
    have hMpol : M ⊨ repairedPolicyTheory pol :=
      Theory.Model.mono hM (Set.subset_union_left.trans Set.subset_union_left)
    have hsort : M ⊨ (constSortTheory : (selinuxLang U R T C P).Theory) :=
      Theory.Model.mono hMpol
        (constSortTheory_subset_repairedPreludeTheory.trans
          (repairedPreludeTheory_subset_repairedPolicyTheory pol))
    have hallM := (realize_avAllowSentence st tt c p).1
      (derivedAvAllow_realize_of_repairedPolicy hMpol hall)
    have hnotAttrS : M ⊨ (typeHasAttrSentence (U := U) (R := R) (T := T) (C := C) (P := P)
        st attr).not :=
      hM.realize_of_mem _ (Or.inl (Or.inr ⟨st, hnotAllow, rfl⟩))
    have hnotAttr : ¬ relBin U R T C P .typeHasAttr
        (interpConst U R T C P (M := M) (.type st))
        (interpConst U R T C P (M := M) (.type attr)) := by
      rw [Sentence.realize_not, realize_typeHasAttrSentence] at hnotAttrS
      exact hnotAttrS
    have hlpS : M ⊨ leastPrivilegeSentence (U := U) (R := R) (T := T) (C := C) (P := P)
        attr tt c p :=
      hM.realize_of_mem _ (Or.inr rfl)
    have hst : relSort U R T C P .isType (interpConst U R T C P (M := M) (.type st)) :=
      (realize_constSortSentence .isType (.type st)).1
        (hsort.realize_of_mem _ (mem_constSortTheory_type st))
    exact (realize_leastPrivilegeSentence attr tt c p).1 hlpS _ hst hnotAttr hallM

/-- Open-world over-restrictive subtlety (`main.tex:100`): for any `neverallow`-free policy `pol`
on sorts embedding into `Int`, adding any positive requirement `avAllowSentence st tt c p` always
remains satisfiable in open-world first-order logic, because a model may universally interpret
`avAllow` as `True`. Detecting missing `allow` rules therefore requires closed-world completion or
a `neverallow` axiom. -/
theorem openWorld_positive_allow_isSatisfiable (pol : RBACPolicy U R T C P)
    {uId : U → Int} {rId : R → Int} {tId : T → Int}
    (hu : Function.Injective uId) (hr : Function.Injective rId) (ht : Function.Injective tId)
    (hnoNev : ∀ s t c' p', ¬ pol.avNeverallow s t c' p') (st tt : T) (c : C) (p : P) :
    (repairedPolicyTheory pol ∪ {avAllowSentence st tt c p}).IsSatisfiable := by
  let I : RBACInterpretation U R T C P :=
    { userId := uId
      roleId := rId
      typeId := tId
      userHasRole := fun _ _ ↦ True
      roleHasType := fun _ _ ↦ True
      roleHasAttrRole := pol.roleHasAttrRole
      typeHasAttr := pol.typeHasAttr
      avAllow := fun _ _ _ _ ↦ True
      avNeverallow := fun _ _ _ _ ↦ False }
  have hpre : I.SatisfiesRepairedPrelude :=
    I.satisfiesRepairedPrelude_iff.2
      ⟨(I.satisfiesRepairedUidAxioms_iff_injective).2 ⟨hu, hr, ht⟩,
       I.satisfiesInheritanceAxioms_iff.2
         ⟨fun _ _ _ _ ↦ trivial, fun _ _ _ _ _ _ ↦ trivial, fun _ _ _ _ _ _ ↦ trivial⟩,
       I.satisfiesNeverallowAxiom_iff_disjoint.2 (fun _ _ _ _ h ↦ h.2)⟩
  have hpol : I.SatisfiesPolicy pol :=
    (I.satisfiesPolicy_iff pol).2
      ⟨fun _ _ _ ↦ trivial, fun _ _ _ ↦ trivial, fun _ _ h ↦ h, fun _ _ h ↦ h,
       fun _ _ _ _ _ ↦ trivial, fun s t c' p' h ↦ False.elim (hnoNev s t c' p' h)⟩
  have _ : ModelCarrier I ⊨ repairedPolicyTheory pol ∪ {avAllowSentence st tt c p} := by
    refine ⟨fun φ hφ ↦ ?_⟩
    rcases hφ with h₁ | rfl
    · exact (ModelCarrier.models_repairedPolicyTheory hpre hpol).realize_of_mem φ h₁
    · exact (realize_avAllowSentence st tt c p).2 ⟨st, tt, c, p, rfl, rfl, rfl, rfl, trivial⟩
  exact Theory.Model.isSatisfiable (ModelCarrier I)

end VerificationPipelineTheorems

section Section3NonVacuityWitnesses

/-- Concrete users from Section 3 (`main.tex:114, 128`). -/
inductive Sec3User : Type
  /-- `root_u` with UID `0` (`main.tex:114`). -/
  | root_u
  /-- `system_u` (`main.tex:128`). -/
  | system_u
  deriving DecidableEq, Inhabited

/-- Concrete roles from Section 3 (`main.tex:128, 130`). -/
inductive Sec3Role : Type
  /-- `sysadm_r` (`main.tex:128, 130`). -/
  | sysadm_r
  /-- Attribute role `role_list_1` (`main.tex:130`). -/
  | role_list_1
  /-- Standard unprivileged role `user_r`. -/
  | user_r
  deriving DecidableEq, Inhabited

/-- Concrete types from Section 3 (`main.tex:130, 142`). -/
inductive Sec3Type : Type
  /-- `sysadm_t` (`main.tex:142`). -/
  | sysadm_t
  /-- `shadow_t` (`main.tex:142`). -/
  | shadow_t
  /-- `tmp_t` (`main.tex:130`). -/
  | tmp_t
  /-- Unprivileged type `public_t`. -/
  | public_t
  deriving DecidableEq, Inhabited

/-- Concrete classes from Section 3 (`main.tex:118, 142`). -/
inductive Sec3Class : Type
  /-- `file` (`main.tex:118, 142`). -/
  | file
  /-- `dir` (`main.tex:118`). -/
  | dir
  /-- `socket` (`main.tex:118`). -/
  | socket
  deriving DecidableEq, Inhabited

/-- Concrete permissions from Section 3 (`main.tex:142`). -/
inductive Sec3Perm : Type
  /-- `read` (`main.tex:142`). -/
  | read
  /-- `write`. -/
  | write
  deriving DecidableEq, Inhabited

/-- Injective user-ID map for `Sec3User` (`root_u ↦ 0`, matching `main.tex:114`). -/
def sec3UserId : Sec3User → Int
  | .root_u => 0
  | .system_u => 1

/-- Injective role-ID map for `Sec3Role`. -/
def sec3RoleId : Sec3Role → Int
  | .sysadm_r => 0
  | .role_list_1 => 1
  | .user_r => 2

/-- Injective type-ID map for `Sec3Type`. -/
def sec3TypeId : Sec3Type → Int
  | .sysadm_t => 0
  | .shadow_t => 1
  | .tmp_t => 2
  | .public_t => 3

/-- Concrete multi-element policy instantiating all running examples from Section 3
(`main.tex:114-142`): `user-has-role system_u sysadm_r`, `role-has-attribute-role sysadm_r
role_list_1`, `role-has-type role_list_1 tmp_t`, `allow sysadm_t shadow_t : file read`, and
`neverallow public_t shadow_t : file write`. -/
def section3ExamplePolicy : RBACPolicy Sec3User Sec3Role Sec3Type Sec3Class Sec3Perm where
  userHasRole u r := u = .system_u ∧ r = .sysadm_r
  roleHasType r t := (r = .role_list_1 ∧ t = .tmp_t) ∨ (r = .sysadm_r ∧ t = .sysadm_t)
  roleHasAttrRole r₁ r₂ := r₁ = .sysadm_r ∧ r₂ = .role_list_1
  typeHasAttr _ _ := False
  avAllow st tt c p := st = .sysadm_t ∧ tt = .shadow_t ∧ c = .file ∧ p = .read
  avNeverallow st tt c p := st = .public_t ∧ tt = .shadow_t ∧ c = .file ∧ p = .write

/-- Verification of the Section 3.2 attribute-role inheritance example (`main.tex:130`):
`sysadm_r` inherits `tmp_t` through `role_list_1`. -/
theorem section3Example_role_inheritance :
    section3ExamplePolicy.derivedRoleHasType .sysadm_r .tmp_t :=
  section3ExamplePolicy.derivedRoleHasType_iff.2
    ⟨.role_list_1, Relation.ReflTransGen.single ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩

/-- Unconditional non-degenerate `ConflictFree` witness on `section3ExamplePolicy`. -/
theorem section3Example_conflictFree : section3ExamplePolicy.ConflictFree := by
  refine section3ExamplePolicy.conflictFree_iff.2 fun st tt c p hall hnev ↦ ?_
  have hbase : section3ExamplePolicy.avAllow st tt c p :=
    (section3ExamplePolicy.derivedAvAllow_iff_of_no_typeAttr (fun _ _ h ↦ h) st tt c p).1 hall
  rcases hbase with ⟨hst, _, _, _⟩
  rcases hnev with ⟨hst', _, _, _⟩
  rw [hst] at hst'
  cases hst'

/-- Unconditional joint-hypothesis non-vacuity witness: `section3ExamplePolicy` with injective
UIDs (`user-id root_u = 0`) has a satisfiable repaired first-order SMT theory. -/
theorem section3Example_isSatisfiable :
    (repairedPolicyWithUidsTheory section3ExamplePolicy
      sec3UserId sec3RoleId sec3TypeId).IsSatisfiable := by
  have hu : Function.Injective sec3UserId := by
    intro a b h; cases a <;> cases b <;> first | rfl | cases h
  have hr : Function.Injective sec3RoleId := by
    intro a b h; cases a <;> cases b <;> first | rfl | cases h
  have ht : Function.Injective sec3TypeId := by
    intro a b h; cases a <;> cases b <;> first | rfl | cases h
  exact (repairedPolicyWithUidsTheory_isSatisfiable_iff_conflictFree
    section3ExamplePolicy hu hr ht).2 section3Example_conflictFree

/-- Concrete policy with overlapping `allow` and `neverallow` rules on `(sysadm_t, shadow_t, file,
read)`, witnessing the divergence between Appendix A mutual exclusion and Section 4.2 override
semantics (`main.tex:215, 372-374`). -/
def section3ConflictPolicy : RBACPolicy Sec3User Sec3Role Sec3Type Sec3Class Sec3Perm where
  userHasRole u r := u = .system_u ∧ r = .sysadm_r
  roleHasType r t := r = .sysadm_r ∧ t = .sysadm_t
  roleHasAttrRole _ _ := False
  typeHasAttr _ _ := False
  avAllow st tt c p := st = .sysadm_t ∧ tt = .shadow_t ∧ c = .file ∧ p = .read
  avNeverallow st tt c p := st = .sysadm_t ∧ tt = .shadow_t ∧ c = .file ∧ p = .read

/-- Joint witness showing `section3ConflictPolicy` is unsatisfiable under the Appendix A
`neverallow` axiom (`main.tex:372-374`) yet satisfiable under the repaired override semantics. -/
theorem section3Conflict_witness :
    ¬ (repairedPolicyTheory section3ConflictPolicy).IsSatisfiable ∧
      (overridePolicyTheory section3ConflictPolicy).IsSatisfiable := by
  have hu : Function.Injective sec3UserId := by
    intro a b h; cases a <;> cases b <;> first | rfl | cases h
  have hr : Function.Injective sec3RoleId := by
    intro a b h; cases a <;> cases b <;> first | rfl | cases h
  have ht : Function.Injective sec3TypeId := by
    intro a b h; cases a <;> cases b <;> first | rfl | cases h
  exact ⟨allow_and_neverallow_not_isSatisfiable ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩,
    overridePolicyTheory_isSatisfiable section3ConflictPolicy hu hr ht⟩

end Section3NonVacuityWitnesses

end Papers.arxiv_2312_04586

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

public import Papers.arxiv_2312_04586.Soundness
import Mathlib.Tactic.Common

/-!
# Case Study: Android 11 Policy Misconfiguration (CVE-2021-0691)

This module formalizes the Android 11 SELinux misconfiguration case study (CVE-2021-0691) from
Section 5.1 and Appendix B of Pahuja, Tang, and Tsoutsman, *Automated SELinux RBAC Policy
Verification Using SMT* (`arXiv:2312.04586`, `main.tex:223-262`, `main.tex:380-414`).

## Main definitions

* `Papers.arxiv_2312_04586.AndroidUser`, `AndroidRole`, `AndroidType`, `AndroidClass`,
  `AndroidPerm`: security context sorts for `system_app.te` (`system_app_t`, `installd_t`,
  `recovery_t`, `apk_data_file_t`, `adb_data_file_list`, `incremental_control_file_t`, and the
  literal target `adb_data_file_t`).
* `Papers.arxiv_2312_04586.android11PatchedPolicy` and
  `Papers.arxiv_2312_04586.android11VulnerablePolicy`: the patched (least-privilege) and
  vulnerable (CVE-2021-0691) SELinux policies.
* `Papers.arxiv_2312_04586.appendixBLiteralConstraint` and
  `Papers.arxiv_2312_04586.android11RepairedConstraint`: the literal inverted constraint printed
  at `main.tex:255-256, 410-411` and the repaired least-privilege specification.

## Main results

* `Papers.arxiv_2312_04586.appendixB_literal_inverted_unsat_without_systemApp`: with the
  target typo corrected to `apk_data_file_t`, the literal inverted constraint (`type-has-attribute
  t adb_data_file_list → ¬ av-allow t ...`) is already unsatisfiable on `android11PatchedPolicy`
  because `installd_t` inherits write permission from `adb_data_file_list`.
* `Papers.arxiv_2312_04586.appendixB_literal_typo_sat_even_with_systemApp`: with the literal
  target name `adb_data_file_t ≠ apk_data_file_t`, the Appendix B constraint remains satisfiable
  even on the vulnerable policy.
* `Papers.arxiv_2312_04586.android11_openWorld_repairedConstraint_sat`: even after repairing
  both the target name and the missing negation, open-world SMT without closed-world attribute
  exclusion remains satisfiable on the vulnerable policy.
* `Papers.arxiv_2312_04586.android11_vulnerable_not_isSatisfiable` and
  `Papers.arxiv_2312_04586.android11_patched_isSatisfiable`: with closed-world attribute
  exclusion for `adb_data_file_list`, the vulnerable policy is unsatisfiable (detecting
  CVE-2021-0691) while the patched policy is satisfiable and still grants `installd_t` and
  `recovery_t` write access to `apk_data_file_t`.
-/

public section

open FirstOrder Language

namespace Papers.arxiv_2312_04586

/-- SELinux users for the Android 11 case study. -/
inductive AndroidUser : Type
  /-- Default Android SELinux user `u`. -/
  | u_user
  /-- System administrator user `system_u`. -/
  | system_u
  deriving DecidableEq, Inhabited

/-- SELinux roles for the Android 11 case study. -/
inductive AndroidRole : Type
  /-- Process role `r`. -/
  | r_role
  /-- Object role `object_r`. -/
  | object_r
  deriving DecidableEq, Inhabited

/-- SELinux types and type attributes appearing in Section 5.1 and Appendix B
(`main.tex:232-257, 388-412`). -/
inductive AndroidType : Type
  /-- System application domain `system_app_t` (`main.tex:240, 388`). -/
  | system_app_t
  /-- Android installer domain `installd_t` (`main.tex:242, 389`). -/
  | installd_t
  /-- Android recovery domain `recovery_t` (`main.tex:242, 390`). -/
  | recovery_t
  /-- Target OTA APK file type `apk_data_file_t` (`main.tex:240, 396`). -/
  | apk_data_file_t
  /-- Type attribute `adb_data_file_list` grouping authorized writers (`main.tex:244, 393`). -/
  | adb_data_file_list
  /-- Incremental OTA control file type `incremental_control_file_t` (`main.tex:233`). -/
  | incremental_control_file_t
  /-- Distinct constant `adb_data_file_t` as literally spelled in `main.tex:256, 411`. -/
  | adb_data_file_t
  deriving DecidableEq, Inhabited

/-- SELinux object classes for the Android 11 case study (`main.tex:232-233, 396`). -/
inductive AndroidClass : Type
  /-- Object class `file`. -/
  | file
  /-- Object class `dir`. -/
  | dir
  deriving DecidableEq, Inhabited

/-- SELinux permissions for the Android 11 case study (`main.tex:232-233, 396`). -/
inductive AndroidPerm : Type
  /-- Permission `write`. -/
  | write
  /-- Permission `read`. -/
  | read
  deriving DecidableEq, Inhabited

/-- Injective integer UID assignment on `AndroidUser`. -/
def androidUserId : AndroidUser → Int
  | .u_user => 0
  | .system_u => 1

/-- Injective integer UID assignment on `AndroidRole`. -/
def androidRoleId : AndroidRole → Int
  | .r_role => 0
  | .object_r => 1

/-- Injective integer UID assignment on `AndroidType`. -/
def androidTypeId : AndroidType → Int
  | .system_app_t => 0
  | .installd_t => 1
  | .recovery_t => 2
  | .apk_data_file_t => 3
  | .adb_data_file_list => 4
  | .incremental_control_file_t => 5
  | .adb_data_file_t => 6

/-- Injectivity of `androidUserId`. -/
theorem androidUserId_injective : Function.Injective androidUserId := by
  intro a b h; cases a <;> cases b <;> first | rfl | cases h

/-- Injectivity of `androidRoleId`. -/
theorem androidRoleId_injective : Function.Injective androidRoleId := by
  intro a b h; cases a <;> cases b <;> first | rfl | cases h

/-- Injectivity of `androidTypeId`. -/
theorem androidTypeId_injective : Function.Injective androidTypeId := by
  intro a b h; cases a <;> cases b <;> first | rfl | cases h

/-- Predicate identifying the authorized `/data/incremental` writers in `adb_data_file_list`
(`main.tex:242-251, 399-400`): `installd_t` and `recovery_t` (together with the attribute itself
as the authorized rule source). -/
def android11Allowed (t : AndroidType) : Prop :=
  t = .installd_t ∨ t = .recovery_t ∨ t = .adb_data_file_list

/-- Predicate for the strict member types of `adb_data_file_list` (`installd_t` and `recovery_t`)
declared in `main.tex:249-250, 399-400`. -/
def android11AttrMembers (t : AndroidType) : Prop :=
  t = .installd_t ∨ t = .recovery_t

/-- Patched Android 11 SELinux policy (matching Appendix B `main.tex:387-401` without the
over-permissive `system_app_t` write rule): `installd_t` and `recovery_t` belong to
`adb_data_file_list`, and `adb_data_file_list` is allowed `file write` on `apk_data_file_t`. -/
def android11PatchedPolicy :
    RBACPolicy AndroidUser AndroidRole AndroidType AndroidClass AndroidPerm where
  userHasRole u r := u = .u_user ∧ r = .r_role
  roleHasType r t := r = .r_role ∧ (t = .system_app_t ∨ t = .installd_t ∨ t = .recovery_t)
  roleHasAttrRole _ _ := False
  typeHasAttr t a :=
    (t = .installd_t ∨ t = .recovery_t ∨ t = .adb_data_file_list) ∧ a = .adb_data_file_list
  avAllow st tt c p :=
    st = .adb_data_file_list ∧ tt = .apk_data_file_t ∧ c = .file ∧ p = .write
  avNeverallow _ _ _ _ := False

/-- Vulnerable Android 11 SELinux policy exhibiting CVE-2021-0691 (`main.tex:232-233, 240` plus
Appendix B `main.tex:396-400`): extends `android11PatchedPolicy` with the over-permissive rules
`allow system_app apk_data_file : file write` and `allow system_app incremental_control_file :
file read`. -/
def android11VulnerablePolicy :
    RBACPolicy AndroidUser AndroidRole AndroidType AndroidClass AndroidPerm where
  userHasRole := android11PatchedPolicy.userHasRole
  roleHasType := android11PatchedPolicy.roleHasType
  roleHasAttrRole := android11PatchedPolicy.roleHasAttrRole
  typeHasAttr := android11PatchedPolicy.typeHasAttr
  avAllow st tt c p :=
    (st = .adb_data_file_list ∧ tt = .apk_data_file_t ∧ c = .file ∧ p = .write) ∨
    (st = .system_app_t ∧ tt = .apk_data_file_t ∧ c = .file ∧ p = .write) ∨
    (st = .system_app_t ∧ tt = .incremental_control_file_t ∧ c = .file ∧ p = .read)
  avNeverallow _ _ _ _ := False

/-- Literal constraint printed in Section 5.1 (`main.tex:255-256`) and Appendix B
(`main.tex:410-411`), parameterized by the target type `tgt` (either `.apk_data_file_t` or the
literally printed `.adb_data_file_t`):
`∀ t : Type, type-has-attribute t adb_data_file_list → ¬ av-allow t tgt file write`. -/
noncomputable def appendixBLiteralConstraint (tgt : AndroidType) :
    (selinuxLang AndroidUser AndroidRole AndroidType AndroidClass AndroidPerm).Sentence :=
  Cslib.Logic.FO.closeAll
    (L := selinuxLang AndroidUser AndroidRole AndroidType AndroidClass AndroidPerm) (Fin 1)
    ((Cslib.Logic.FO.rel₁
        (L := selinuxLang AndroidUser AndroidRole AndroidType AndroidClass AndroidPerm)
        SELinuxSortPred.isType (0 : Fin 1) ⊓
      binAtom .typeHasAttr (.var (0 : Fin 1)) (constTerm (.type .adb_data_file_list))) ⟹
      (quadAtom .avAllow (.var (0 : Fin 1)) (constTerm (.type tgt))
        (constTerm (.cls .file)) (constTerm (.perm .write))).not)

/-- Realization of `appendixBLiteralConstraint`. -/
theorem realize_appendixBLiteralConstraint {M : Type*}
    [(selinuxLang AndroidUser AndroidRole AndroidType AndroidClass AndroidPerm).Structure M]
    (tgt : AndroidType) :
    M ⊨ appendixBLiteralConstraint tgt ↔
      ∀ x : M,
        relSort AndroidUser AndroidRole AndroidType AndroidClass AndroidPerm .isType x →
        relBin AndroidUser AndroidRole AndroidType AndroidClass AndroidPerm .typeHasAttr x
          (interpConst AndroidUser AndroidRole AndroidType AndroidClass AndroidPerm (M := M)
            (.type .adb_data_file_list)) →
        ¬ relQuad AndroidUser AndroidRole AndroidType AndroidClass AndroidPerm .avAllow x
            (interpConst AndroidUser AndroidRole AndroidType AndroidClass AndroidPerm (M := M)
              (.type tgt))
            (interpConst AndroidUser AndroidRole AndroidType AndroidClass AndroidPerm (M := M)
              (.cls .file))
            (interpConst AndroidUser AndroidRole AndroidType AndroidClass AndroidPerm (M := M)
              (.perm .write)) := by
  simp only [appendixBLiteralConstraint, Cslib.Logic.FO.realize_closeAll, Formula.realize_imp,
    Formula.realize_inf, Formula.realize_not, realize_fo_rel₁, realize_binAtom, realize_quadAtom,
    realize_constTerm, Term.realize_var]
  constructor
  · intro h x hx hattr hall
    exact h ![x] ⟨hx, hattr⟩ hall
  · intro h v ⟨hx, hattr⟩ hall
    exact h (v 0) hx hattr hall

/-- Repaired least-privilege constraint for Section 5.1 (`main.tex:253-257`):
no type `t` outside `adb_data_file_list` may write `apk_data_file_t`. -/
noncomputable def android11RepairedConstraint :
    (selinuxLang AndroidUser AndroidRole AndroidType AndroidClass AndroidPerm).Sentence :=
  leastPrivilegeSentence .adb_data_file_list .apk_data_file_t .file .write

/-- Under `android11PatchedPolicy`, `installd_t` inherits write permission on `apk_data_file_t`
from `adb_data_file_list`. -/
theorem android11_patched_installd_allowed :
    android11PatchedPolicy.derivedAvAllow .installd_t .apk_data_file_t .file .write :=
  android11PatchedPolicy.derivedAvAllow_of_src_attr ⟨Or.inl rfl, rfl⟩
    (android11PatchedPolicy.derivedAvAllow_of_base ⟨rfl, rfl, rfl, rfl⟩)

/-- Under `android11PatchedPolicy`, `recovery_t` inherits write permission on `apk_data_file_t`
from `adb_data_file_list`. -/
theorem android11_patched_recovery_allowed :
    android11PatchedPolicy.derivedAvAllow .recovery_t .apk_data_file_t .file .write :=
  android11PatchedPolicy.derivedAvAllow_of_src_attr ⟨Or.inr (Or.inl rfl), rfl⟩
    (android11PatchedPolicy.derivedAvAllow_of_base ⟨rfl, rfl, rfl, rfl⟩)

/-- Formalization Note (Appendix B inverted implication, `main.tex:255-256, 410-411`): when the
target typo is resolved to `apk_data_file_t`, the literal Appendix B constraint (which omits `not`
before `type_has_attribute`) is already unsatisfiable on `android11PatchedPolicy` (with zero
`system_app_t` vulnerability), because `installd_t` belongs to `adb_data_file_list` and inherits
`av-allow installd_t apk_data_file_t file write`. -/
theorem appendixB_literal_inverted_unsat_without_systemApp :
    ¬ (repairedPolicyTheory android11PatchedPolicy ∪
      {appendixBLiteralConstraint .apk_data_file_t}).IsSatisfiable := by
  intro hsat
  rcases hsat with ⟨M⟩
  have hM : M ⊨ repairedPolicyTheory android11PatchedPolicy ∪
      {appendixBLiteralConstraint .apk_data_file_t} := M.is_model
  have hMpol : M ⊨ repairedPolicyTheory android11PatchedPolicy :=
    Theory.Model.mono hM Set.subset_union_left
  have hpol : M ⊨ policyAssertionsTheory android11PatchedPolicy :=
    Theory.Model.mono hMpol
      (policyAssertionsTheory_subset_repairedPolicyTheory android11PatchedPolicy)
  have hsort : M ⊨ (constSortTheory :
      (selinuxLang AndroidUser AndroidRole AndroidType AndroidClass AndroidPerm).Theory) :=
    Theory.Model.mono hMpol
      (constSortTheory_subset_repairedPreludeTheory.trans
        (repairedPreludeTheory_subset_repairedPolicyTheory android11PatchedPolicy))
  have hallM := (realize_avAllowSentence .installd_t .apk_data_file_t .file .write).1
    (derivedAvAllow_realize_of_repairedPolicy hMpol android11_patched_installd_allowed)
  have hattrM : relBin AndroidUser AndroidRole AndroidType AndroidClass AndroidPerm .typeHasAttr
      (interpConst AndroidUser AndroidRole AndroidType AndroidClass AndroidPerm (M := M)
        (.type .installd_t))
      (interpConst AndroidUser AndroidRole AndroidType AndroidClass AndroidPerm (M := M)
        (.type .adb_data_file_list)) :=
    (realize_typeHasAttrSentence AndroidType.installd_t AndroidType.adb_data_file_list).1
      (hpol.realize_of_mem _
        (mem_policyAssertionsTheory_typeHasAttr (t₁ := AndroidType.installd_t)
          (t₂ := AndroidType.adb_data_file_list) ⟨Or.inl rfl, rfl⟩))
  have hinst : relSort AndroidUser AndroidRole AndroidType AndroidClass AndroidPerm .isType
      (interpConst AndroidUser AndroidRole AndroidType AndroidClass AndroidPerm (M := M)
        (.type .installd_t)) :=
    (realize_constSortSentence .isType (.type AndroidType.installd_t)).1
      (hsort.realize_of_mem _ (mem_constSortTheory_type AndroidType.installd_t))
  have hcon : M ⊨ appendixBLiteralConstraint .apk_data_file_t :=
    hM.realize_of_mem _ (Or.inr rfl)
  exact (realize_appendixBLiteralConstraint .apk_data_file_t).1 hcon _ hinst hattrM hallM

/-- Formalization Note (Appendix B target typo, `main.tex:256, 411`): with the literal distinct
constant `adb_data_file_t` in the constraint rather than `apk_data_file_t`, the vulnerable
Android 11 policy plus the literal constraint is satisfiable (failing to flag CVE-2021-0691). -/
theorem appendixB_literal_typo_sat_even_with_systemApp :
    (repairedPolicyTheory android11VulnerablePolicy ∪
      {appendixBLiteralConstraint .adb_data_file_t}).IsSatisfiable := by
  have hcf : android11VulnerablePolicy.ConflictFree :=
    android11VulnerablePolicy.conflictFree_of_no_neverallow (fun _ _ _ _ h ↦ h)
  have hpre := android11VulnerablePolicy.herbrandInterpretation_satisfiesRepairedPrelude
    androidUserId_injective androidRoleId_injective androidTypeId_injective hcf
  have hpol := android11VulnerablePolicy.herbrandInterpretation_satisfiesPolicy
    androidUserId androidRoleId androidTypeId
  let I := android11VulnerablePolicy.herbrandInterpretation
    androidUserId androidRoleId androidTypeId
  have _ : ModelCarrier I ⊨ repairedPolicyTheory android11VulnerablePolicy ∪
      {appendixBLiteralConstraint .adb_data_file_t} := by
    refine ⟨fun φ hφ ↦ ?_⟩
    rcases hφ with h₁ | rfl
    · exact (ModelCarrier.models_repairedPolicyTheory hpre hpol).realize_of_mem φ h₁
    · rw [realize_appendixBLiteralConstraint]
      rintro ⟨x⟩ ⟨st, rfl⟩ _ hall
      rcases (ModelCarrier.relQuad_avAllow_iff I _ _ _ _).1 hall with
        ⟨s, tt, c, p, hs, htt, hc, hp, hall'⟩
      cases SELinuxDomain.type.inj hs
      cases SELinuxDomain.type.inj htt
      cases SELinuxDomain.cls.inj hc
      cases SELinuxDomain.perm.inj hp
      rcases (android11VulnerablePolicy.derivedAvAllow_iff).1 hall' with
        ⟨st', tt', _, htt', hbase⟩
      have httEq : tt' = .adb_data_file_t := by
        cases htt' using Relation.ReflTransGen.head_induction_on with
        | refl => rfl
        | head hstep _ =>
            rcases hstep with ⟨hleft, _⟩
            rcases hleft with h | h | h <;> cases h
      subst httEq
      rcases hbase with ⟨_, h, _, _⟩ | ⟨_, h, _, _⟩ | ⟨_, h, _, _⟩ <;> cases h
  exact Theory.Model.isSatisfiable (ModelCarrier I)

/-- Formalization Note (open-world attribute membership, `main.tex:246-259`): even after fixing
both the target name (`apk_data_file_t`) and the inverted implication (`android11RepairedConstraint`
with `¬ type-has-attribute`), omitting closed-world exclusion `¬ type-has-attribute system_app_t
adb_data_file_list` leaves the vulnerable policy satisfiable by assigning `typeHasAttr _ _ = True`.
-/
theorem android11_openWorld_repairedConstraint_sat :
    (repairedPolicyTheory android11VulnerablePolicy ∪
      {android11RepairedConstraint}).IsSatisfiable := by
  let I : RBACInterpretation AndroidUser AndroidRole AndroidType AndroidClass AndroidPerm :=
    { userId := androidUserId
      roleId := androidRoleId
      typeId := androidTypeId
      userHasRole := android11VulnerablePolicy.userHasRole
      roleHasType := android11VulnerablePolicy.roleHasType
      roleHasAttrRole := fun _ _ ↦ False
      typeHasAttr := fun _ _ ↦ True
      avAllow := fun _ _ _ _ ↦ True
      avNeverallow := fun _ _ _ _ ↦ False }
  have hpre : I.SatisfiesRepairedPrelude :=
    I.satisfiesRepairedPrelude_iff.2
      ⟨(I.satisfiesRepairedUidAxioms_iff_injective).2
         ⟨androidUserId_injective, androidRoleId_injective, androidTypeId_injective⟩,
       I.satisfiesInheritanceAxioms_iff.2
         ⟨fun _ _ _ ⟨_, h⟩ ↦ False.elim h, fun _ _ _ _ _ _ ↦ trivial,
          fun _ _ _ _ _ _ ↦ trivial⟩,
       I.satisfiesNeverallowAxiom_iff_disjoint.2 (fun _ _ _ _ h ↦ h.2)⟩
  have hpol : I.SatisfiesPolicy android11VulnerablePolicy :=
    (I.satisfiesPolicy_iff android11VulnerablePolicy).2
      ⟨fun _ _ h ↦ h, fun _ _ h ↦ h, fun _ _ h ↦ h, fun _ _ _ ↦ trivial,
       fun _ _ _ _ _ ↦ trivial, fun _ _ _ _ h ↦ h⟩
  have _ : ModelCarrier I ⊨ repairedPolicyTheory android11VulnerablePolicy ∪
      {android11RepairedConstraint} := by
    refine ⟨fun φ hφ ↦ ?_⟩
    rcases hφ with h₁ | rfl
    · exact (ModelCarrier.models_repairedPolicyTheory hpre hpol).realize_of_mem φ h₁
    · rw [android11RepairedConstraint, realize_leastPrivilegeSentence]
      rintro ⟨x⟩ ⟨st, rfl⟩ hnotAttr _
      exact hnotAttr ((ModelCarrier.relBin_typeHasAttr_iff I _ _).2
        ⟨st, .adb_data_file_list, rfl, rfl, trivial⟩)
  exact Theory.Model.isSatisfiable (ModelCarrier I)

/-- Repaired Android 11 CVE-2021-0691 detection theorem (Section 5.1, `main.tex:259`):
under the repaired least-privilege constraint and closed-world exclusion for `adb_data_file_list`,
`android11VulnerablePolicy` is unsatisfiable (`unsat`), formally detecting the over-permissive
`system_app_t` write rule. -/
theorem android11_vulnerable_not_isSatisfiable :
    ¬ (repairedPolicyTheory android11VulnerablePolicy ∪
        attrExclusionTheory .adb_data_file_list android11Allowed ∪
        {android11RepairedConstraint}).IsSatisfiable := by
  have hcf : android11VulnerablePolicy.ConflictFree :=
    android11VulnerablePolicy.conflictFree_of_no_neverallow (fun _ _ _ _ h ↦ h)
  have hmem : ∀ t : AndroidType,
      android11VulnerablePolicy.typeHasAttr t .adb_data_file_list ↔ android11Allowed t := by
    intro t
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, rfl⟩⟩
  refine (leastPrivilege_not_isSatisfiable_iff android11VulnerablePolicy
    androidUserId_injective androidRoleId_injective androidTypeId_injective
    hcf .adb_data_file_list .apk_data_file_t .file .write android11Allowed hmem).2 ?_
  refine ⟨.system_app_t, ?_,
    android11VulnerablePolicy.derivedAvAllow_of_base (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))⟩
  rintro (h | h | h) <;> cases h

/-- Repaired Android 11 patch verification theorem (Section 5.1, `main.tex:261`):
removing the over-permissive `system_app_t` write rule yields a satisfiable (`sat`) SMT theory
under the exact same least-privilege specification and closed-world attribute exclusion. -/
theorem android11_patched_isSatisfiable :
    (repairedPolicyTheory android11PatchedPolicy ∪
        attrExclusionTheory .adb_data_file_list android11Allowed ∪
        {android11RepairedConstraint}).IsSatisfiable := by
  have hcf : android11PatchedPolicy.ConflictFree :=
    android11PatchedPolicy.conflictFree_of_no_neverallow (fun _ _ _ _ h ↦ h)
  have hmem : ∀ t : AndroidType,
      android11PatchedPolicy.typeHasAttr t .adb_data_file_list ↔ android11Allowed t := by
    intro t
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, rfl⟩⟩
  by_contra hunsat
  rcases (leastPrivilege_not_isSatisfiable_iff android11PatchedPolicy
    androidUserId_injective androidRoleId_injective androidTypeId_injective
    hcf .adb_data_file_list .apk_data_file_t .file .write android11Allowed hmem).1 hunsat with
    ⟨st, hnotAllow, hall⟩
  rcases (android11PatchedPolicy.derivedAvAllow_iff).1 hall with
    ⟨st', tt', hst', _, hbase⟩
  rcases hbase with ⟨hstEq, _, _, _⟩
  subst hstEq
  have hallow : android11Allowed st := by
    cases hst' using Relation.ReflTransGen.head_induction_on with
    | refl => exact Or.inr (Or.inr rfl)
    | head hstep _ => exact hstep.1
  exact hnotAllow hallow

end Papers.arxiv_2312_04586

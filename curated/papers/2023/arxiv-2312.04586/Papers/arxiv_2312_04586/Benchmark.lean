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
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Common

/-!
# Synthetic Benchmark Policy Family (Section 5.2 and Appendix C)

This module formalizes the parametric synthetic SELinux RBAC benchmark family from Section 5.2 and
Appendix C of Pahuja, Tang, and Tsoutsman, *Automated SELinux RBAC Policy Verification Using SMT*
(`arXiv:2312.04586`, `main.tex:263-304`, `main.tex:417-499`).

## Main definitions

* `Papers.arxiv_2312_04586.BenchmarkUser`, `BenchmarkRole`, `BenchmarkType`, `BenchmarkClass`,
  `BenchmarkPerm`: finite sorts parameterized by `n : ℕ` (`n` users, `n` roles, `2n` types
  consisting of `role_type_i` and `type_i`, `n` classes, and `3n` permissions `class_i_perm_j`).
* `Papers.arxiv_2312_04586.benchmarkPolicy`: the `n`-parameterized SELinux benchmark policy
  (`main.tex:267, 426-460`).
* `Papers.arxiv_2312_04586.benchmarkConstraint`: the `FirstOrder.Language.Sentence` encoding of
  the Python/Z3 benchmark constraint (`main.tex:476-497`).

## Main results

* `card_benchmarkUser`, `card_benchmarkRole`, `card_benchmarkType`, `card_benchmarkClass`,
  `card_benchmarkPerm`: exact sort cardinalities matching Section 5.2 (`main.tex:267`).
* `benchmark_isSatisfiable`: for every `n ≥ 1`, the repaired SMT theory of `benchmarkPolicy n`
  with explicit injective UIDs and `benchmarkConstraint n hn` is satisfiable (`main.tex:267`).
* `benchmark_literalPrelude_not_isSatisfiable`: for every `n ≥ 1`, under the literal Appendix A
  UID prelude (`main.tex:346-348`), the benchmark theory is unsatisfiable.
* `benchmark_two_isSatisfiable`, `benchmark_two_access_allowed`, and
  `benchmark_two_cross_denied`: explicit verification of the `n = 2` Appendix C example
  (`main.tex:420-498`).
-/

public section

open FirstOrder Language

namespace Papers.arxiv_2312_04586

/-- User sort of the size-`n` synthetic benchmark (`user_0`, …, `user_{n-1}`). -/
abbrev BenchmarkUser (n : ℕ) : Type := Fin n

/-- Role sort of the size-`n` synthetic benchmark (`role_0`, …, `role_{n-1}`). -/
abbrev BenchmarkRole (n : ℕ) : Type := Fin n

/-- Type sort of the size-`n` synthetic benchmark: `Sum.inl i` represents `role_type_i` and
`Sum.inr i` represents `type_i` (`2n` types total, `main.tex:267, 445-452`). -/
abbrev BenchmarkType (n : ℕ) : Type := Fin n ⊕ Fin n

/-- Class sort of the size-`n` synthetic benchmark (`class_0`, …, `class_{n-1}`). -/
abbrev BenchmarkClass (n : ℕ) : Type := Fin n

/-- Permission sort of the size-`n` synthetic benchmark: `(i, j)` represents `class_i_perm_j`
(3 permissions per class, `3n` permissions total, `main.tex:267, 431-442`). -/
abbrev BenchmarkPerm (n : ℕ) : Type := Fin n × Fin 3

/-- Injective UID map on `BenchmarkUser n`. -/
def benchmarkUserId (n : ℕ) (u : BenchmarkUser n) : Int := (u.val : Int)

/-- Injective UID map on `BenchmarkRole n`. -/
def benchmarkRoleId (n : ℕ) (r : BenchmarkRole n) : Int := (r.val : Int)

/-- Injective UID map on `BenchmarkType n` sending `role_type_i ↦ 2i` and `type_i ↦ 2i + 1`. -/
def benchmarkTypeId (n : ℕ) : BenchmarkType n → Int
  | .inl i => (2 * i.val : Int)
  | .inr i => (2 * i.val + 1 : Int)

/-- Injectivity of `benchmarkUserId n`. -/
theorem benchmarkUserId_injective (n : ℕ) : Function.Injective (benchmarkUserId n) := by
  intro a b h
  have hv : a.val = b.val := by
    have h' : (a.val : Int) = (b.val : Int) := h
    omega
  exact Fin.ext hv

/-- Injectivity of `benchmarkRoleId n`. -/
theorem benchmarkRoleId_injective (n : ℕ) : Function.Injective (benchmarkRoleId n) := by
  intro a b h
  have hv : a.val = b.val := by
    have h' : (a.val : Int) = (b.val : Int) := h
    omega
  exact Fin.ext hv

/-- Injectivity of `benchmarkTypeId n`. -/
theorem benchmarkTypeId_injective (n : ℕ) : Function.Injective (benchmarkTypeId n) := by
  intro a b h
  cases a with
  | inl i =>
      cases b with
      | inl j =>
          have h' : (2 * i.val : Int) = (2 * j.val : Int) := h
          exact congrArg Sum.inl (Fin.ext (by omega))
      | inr j =>
          have h' : (2 * i.val : Int) = (2 * j.val + 1 : Int) := h
          omega
  | inr i =>
      cases b with
      | inl j =>
          have h' : (2 * i.val + 1 : Int) = (2 * j.val : Int) := h
          omega
      | inr j =>
          have h' : (2 * i.val + 1 : Int) = (2 * j.val + 1 : Int) := h
          exact congrArg Sum.inr (Fin.ext (by omega))

/-- Cardinality of `BenchmarkUser n` is `n` (`main.tex:267`). -/
theorem card_benchmarkUser (n : ℕ) : Fintype.card (BenchmarkUser n) = n :=
  Fintype.card_fin n

/-- Cardinality of `BenchmarkRole n` is `n` (`main.tex:267`). -/
theorem card_benchmarkRole (n : ℕ) : Fintype.card (BenchmarkRole n) = n :=
  Fintype.card_fin n

/-- Cardinality of `BenchmarkType n` is `2 * n` (`main.tex:267`). -/
theorem card_benchmarkType (n : ℕ) : Fintype.card (BenchmarkType n) = 2 * n := by
  rw [Fintype.card_sum, Fintype.card_fin, two_mul]

/-- Cardinality of `BenchmarkClass n` is `n` (`main.tex:267`). -/
theorem card_benchmarkClass (n : ℕ) : Fintype.card (BenchmarkClass n) = n :=
  Fintype.card_fin n

/-- Cardinality of `BenchmarkPerm n` is `3 * n` (`main.tex:267`). -/
theorem card_benchmarkPerm (n : ℕ) : Fintype.card (BenchmarkPerm n) = 3 * n := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]

/-- Total count of the six benchmark component groups (`n` classes + `n` roles + `n` users + `n`
rule groups + `2n` types = `6n`, yielding `12000` statements at `n = 2000`, `main.tex:267, 301`).
-/
theorem benchmark_component_total (n : ℕ) :
    Fintype.card (BenchmarkClass n) + Fintype.card (BenchmarkRole n) +
      Fintype.card (BenchmarkUser n) + n + Fintype.card (BenchmarkType n) = 6 * n := by
  rw [Fintype.card_fin, card_benchmarkType]
  omega

/-- Parametric synthetic SELinux RBAC benchmark policy for arbitrary `n : ℕ`
(`main.tex:267, 426-460`):
* `user_i` has role `role_i`,
* `role_i` has type `role_type_i` (`Sum.inl i`),
* `allow role_type_i type_i : class_i { class_i_perm_0, class_i_perm_1, class_i_perm_2 }`. -/
def benchmarkPolicy (n : ℕ) :
    RBACPolicy (BenchmarkUser n) (BenchmarkRole n) (BenchmarkType n)
      (BenchmarkClass n) (BenchmarkPerm n) where
  userHasRole u r := u = r
  roleHasType r t := t = .inl r
  roleHasAttrRole _ _ := False
  typeHasAttr _ _ := False
  avAllow st tt c p := ∃ i : Fin n, st = .inl i ∧ tt = .inr i ∧ c = i ∧ p.1 = i
  avNeverallow _ _ _ _ := False

/-- Every `benchmarkPolicy n` is conflict-free. -/
theorem benchmarkPolicy_conflictFree (n : ℕ) : (benchmarkPolicy n).ConflictFree :=
  (benchmarkPolicy n).conflictFree_of_no_neverallow (fun _ _ _ _ h ↦ h)

/-- First-order sentence encoding the Appendix C Z3 benchmark constraint (`main.tex:476-497`) for
any `n > 0`:
`∀ u r t, user_has_role(u, role_0) ∧ user_has_role(u, r) ∧ role_has_type(r, t) →
av_allow(t, type_0, class_0, class_0_perm_0)`. -/
noncomputable def benchmarkConstraint (n : ℕ) (hn : 0 < n) :
    (selinuxLang (BenchmarkUser n) (BenchmarkRole n) (BenchmarkType n)
      (BenchmarkClass n) (BenchmarkPerm n)).Sentence :=
  Cslib.Logic.FO.closeAll
    (L := selinuxLang (BenchmarkUser n) (BenchmarkRole n) (BenchmarkType n)
      (BenchmarkClass n) (BenchmarkPerm n)) (Fin 3)
    ((Cslib.Logic.FO.rel₁
        (L := selinuxLang (BenchmarkUser n) (BenchmarkRole n) (BenchmarkType n)
          (BenchmarkClass n) (BenchmarkPerm n))
        SELinuxSortPred.isUser (0 : Fin 3) ⊓
      Cslib.Logic.FO.rel₁
        (L := selinuxLang (BenchmarkUser n) (BenchmarkRole n) (BenchmarkType n)
          (BenchmarkClass n) (BenchmarkPerm n))
        SELinuxSortPred.isRole (1 : Fin 3) ⊓
      Cslib.Logic.FO.rel₁
        (L := selinuxLang (BenchmarkUser n) (BenchmarkRole n) (BenchmarkType n)
          (BenchmarkClass n) (BenchmarkPerm n))
        SELinuxSortPred.isType (2 : Fin 3) ⊓
      binAtom .userHasRole (.var (0 : Fin 3)) (constTerm (.role ⟨0, hn⟩)) ⊓
      Cslib.Logic.FO.rel₂
        (L := selinuxLang (BenchmarkUser n) (BenchmarkRole n) (BenchmarkType n)
          (BenchmarkClass n) (BenchmarkPerm n))
        SELinuxBinRel.userHasRole (0 : Fin 3) (1 : Fin 3) ⊓
      Cslib.Logic.FO.rel₂
        (L := selinuxLang (BenchmarkUser n) (BenchmarkRole n) (BenchmarkType n)
          (BenchmarkClass n) (BenchmarkPerm n))
        SELinuxBinRel.roleHasType (1 : Fin 3) (2 : Fin 3)) ⟹
      quadAtom .avAllow (.var (2 : Fin 3)) (constTerm (.type (.inr ⟨0, hn⟩)))
        (constTerm (.cls ⟨0, hn⟩)) (constTerm (.perm (⟨0, hn⟩, 0))))

/-- Exact realization characterization of `benchmarkConstraint n hn`. -/
theorem realize_benchmarkConstraint {n : ℕ} (hn : 0 < n) {M : Type*}
    [(selinuxLang (BenchmarkUser n) (BenchmarkRole n) (BenchmarkType n)
      (BenchmarkClass n) (BenchmarkPerm n)).Structure M] :
    M ⊨ benchmarkConstraint n hn ↔
      ∀ u r t : M,
        relSort (BenchmarkUser n) (BenchmarkRole n) (BenchmarkType n)
          (BenchmarkClass n) (BenchmarkPerm n) .isUser u →
        relSort (BenchmarkUser n) (BenchmarkRole n) (BenchmarkType n)
          (BenchmarkClass n) (BenchmarkPerm n) .isRole r →
        relSort (BenchmarkUser n) (BenchmarkRole n) (BenchmarkType n)
          (BenchmarkClass n) (BenchmarkPerm n) .isType t →
        relBin (BenchmarkUser n) (BenchmarkRole n) (BenchmarkType n)
          (BenchmarkClass n) (BenchmarkPerm n) .userHasRole u
          (interpConst (BenchmarkUser n) (BenchmarkRole n) (BenchmarkType n)
            (BenchmarkClass n) (BenchmarkPerm n) (M := M) (.role ⟨0, hn⟩)) →
        relBin (BenchmarkUser n) (BenchmarkRole n) (BenchmarkType n)
          (BenchmarkClass n) (BenchmarkPerm n) .userHasRole u r →
        relBin (BenchmarkUser n) (BenchmarkRole n) (BenchmarkType n)
          (BenchmarkClass n) (BenchmarkPerm n) .roleHasType r t →
        relQuad (BenchmarkUser n) (BenchmarkRole n) (BenchmarkType n)
          (BenchmarkClass n) (BenchmarkPerm n) .avAllow t
          (interpConst (BenchmarkUser n) (BenchmarkRole n) (BenchmarkType n)
            (BenchmarkClass n) (BenchmarkPerm n) (M := M) (.type (.inr ⟨0, hn⟩)))
          (interpConst (BenchmarkUser n) (BenchmarkRole n) (BenchmarkType n)
            (BenchmarkClass n) (BenchmarkPerm n) (M := M) (.cls ⟨0, hn⟩))
          (interpConst (BenchmarkUser n) (BenchmarkRole n) (BenchmarkType n)
            (BenchmarkClass n) (BenchmarkPerm n) (M := M) (.perm (⟨0, hn⟩, 0))) := by
  simp only [benchmarkConstraint, Cslib.Logic.FO.realize_closeAll, Formula.realize_imp,
    Formula.realize_inf, realize_fo_rel₁, realize_fo_rel₂, realize_binAtom, realize_quadAtom,
    realize_constTerm, Term.realize_var]
  constructor
  · intro h u r t hu hr ht hur0 hur hrt
    exact h ![u, r, t] ⟨⟨⟨⟨⟨hu, hr⟩, ht⟩, hur0⟩, hur⟩, hrt⟩
  · intro h v ⟨⟨⟨⟨⟨hu, hr⟩, ht⟩, hur0⟩, hur⟩, hrt⟩
    exact h (v 0) (v 1) (v 2) hu hr ht hur0 hur hrt

/-- Main synthetic benchmark theorem (Section 5.2, `main.tex:267`, Appendix C, `main.tex:417-499`):
for every `n ≥ 1`, the repaired SMT theory of `benchmarkPolicy n` together with its explicit UIDs
and `benchmarkConstraint n hn` is satisfiable (`sat`). -/
theorem benchmark_isSatisfiable (n : ℕ) (hn : 0 < n) :
    (repairedPolicyWithUidsTheory (benchmarkPolicy n)
        (benchmarkUserId n) (benchmarkRoleId n) (benchmarkTypeId n) ∪
      {benchmarkConstraint n hn}).IsSatisfiable := by
  have hpre := (benchmarkPolicy n).herbrandInterpretation_satisfiesRepairedPrelude
    (benchmarkUserId_injective n) (benchmarkRoleId_injective n) (benchmarkTypeId_injective n)
    (benchmarkPolicy_conflictFree n)
  have hpol := (benchmarkPolicy n).herbrandInterpretation_satisfiesPolicy
    (benchmarkUserId n) (benchmarkRoleId n) (benchmarkTypeId n)
  let I := (benchmarkPolicy n).herbrandInterpretation
    (benchmarkUserId n) (benchmarkRoleId n) (benchmarkTypeId n)
  have _ : ModelCarrier I ⊨
      repairedPolicyWithUidsTheory (benchmarkPolicy n)
          (benchmarkUserId n) (benchmarkRoleId n) (benchmarkTypeId n) ∪
        {benchmarkConstraint n hn} := by
    refine ⟨fun φ hφ ↦ ?_⟩
    rcases hφ with h₁ | rfl
    · exact (ModelCarrier.models_repairedPolicyWithUidsTheory hpre hpol).realize_of_mem φ h₁
    · rw [realize_benchmarkConstraint hn]
      rintro ⟨xu⟩ ⟨xr⟩ ⟨xt⟩ ⟨u, rfl⟩ ⟨r, rfl⟩ ⟨t, rfl⟩ hur0 hur hrt
      rcases (ModelCarrier.relBin_userHasRole_iff I _ _).1 hur0 with ⟨u₁, r₁, hu₁, hr₁, hEq0⟩
      rcases (ModelCarrier.relBin_userHasRole_iff I _ _).1 hur with ⟨u₂, r₂, hu₂, hr₂, hEq1⟩
      rcases (ModelCarrier.relBin_roleHasType_iff I _ _).1 hrt with ⟨r₃, t₃, hr₃, ht₃, hrt'⟩
      cases SELinuxDomain.user.inj hu₁
      cases SELinuxDomain.role.inj hr₁
      cases SELinuxDomain.user.inj hu₂
      cases SELinuxDomain.role.inj hr₂
      cases SELinuxDomain.role.inj hr₃
      cases SELinuxDomain.type.inj ht₃
      have huEq : u = ⟨0, hn⟩ := hEq0
      have hrEq : r = ⟨0, hn⟩ := huEq ▸ hEq1.symm
      have hrtBase : (benchmarkPolicy n).roleHasType r t :=
        ((benchmarkPolicy n).derivedRoleHasType_iff_of_no_roleAttr (fun _ _ h ↦ h) r t).1 hrt'
      have htEq : t = .inl ⟨0, hn⟩ := hrEq ▸ hrtBase
      refine (ModelCarrier.relQuad_avAllow_iff I _ _ _ _).2
        ⟨t, .inr ⟨0, hn⟩, ⟨0, hn⟩, (⟨0, hn⟩, 0), rfl, rfl, rfl, rfl, ?_⟩
      exact (benchmarkPolicy n).derivedAvAllow_of_base ⟨⟨0, hn⟩, htEq, rfl, rfl, rfl⟩
  exact Theory.Model.isSatisfiable (ModelCarrier I)

/-- Under the literal un-repaired Appendix A UID prelude (`main.tex:346-348`), the synthetic
benchmark is unsatisfiable for every `n ≥ 1`. -/
theorem benchmark_literalPrelude_not_isSatisfiable (n : ℕ) (hn : 0 < n) :
    ¬ (literalPolicyTheory (benchmarkPolicy n) ∪ {benchmarkConstraint n hn}).IsSatisfiable := by
  have _ : Nonempty (BenchmarkUser n) := ⟨⟨0, hn⟩⟩
  exact not_isSatisfiable_of_subset Set.subset_union_left
    (literalPolicyTheory_not_isSatisfiable_of_nonempty_user (benchmarkPolicy n))

/-- Concrete instantiation for the Appendix C `n = 2` example (`main.tex:420-498`): satisfiable
under the repaired prelude. -/
theorem benchmark_two_isSatisfiable :
    (repairedPolicyWithUidsTheory (benchmarkPolicy 2)
        (benchmarkUserId 2) (benchmarkRoleId 2) (benchmarkTypeId 2) ∪
      {benchmarkConstraint 2 (by omega)}).IsSatisfiable :=
  benchmark_isSatisfiable 2 (by omega)

/-- In the Appendix C `n = 2` benchmark, `user_0` can access `(type_0, class_0, class_0_perm_0)`.
-/
theorem benchmark_two_access_allowed :
    (benchmarkPolicy 2).userCanAccess 0 (.inr 0) 0 (0, 0) :=
  (benchmarkPolicy 2).userCanAccess_iff.2
    ⟨0, .inl 0, rfl, (benchmarkPolicy 2).derivedRoleHasType_of_base rfl,
      (benchmarkPolicy 2).derivedAvAllow_of_base ⟨0, rfl, rfl, rfl, rfl⟩⟩

/-- In the Appendix C `n = 2` benchmark, `user_0` is isolated from `(type_1, class_1,
class_1_perm_0)`. -/
theorem benchmark_two_cross_denied :
    ¬ (benchmarkPolicy 2).userCanAccess 0 (.inr 1) 1 (1, 0) := by
  intro h
  rcases (benchmarkPolicy 2).userCanAccess_iff.1 h with ⟨r, st, hur, hrt, hall⟩
  have hr : (0 : Fin 2) = r := hur
  subst hr
  have hrtBase : (benchmarkPolicy 2).roleHasType 0 st :=
    ((benchmarkPolicy 2).derivedRoleHasType_iff_of_no_roleAttr (fun _ _ h' ↦ h') 0 st).1 hrt
  have hst : st = .inl 0 := hrtBase
  subst hst
  have hallBase : (benchmarkPolicy 2).avAllow (.inl 0) (.inr 1) 1 (1, 0) :=
    ((benchmarkPolicy 2).derivedAvAllow_iff_of_no_typeAttr
      (fun _ _ h' ↦ h') (.inl 0) (.inr 1) 1 (1, 0)).1 hall
  rcases hallBase with ⟨i, hi1, hi2, _, _⟩
  have h0 : (0 : Fin 2) = i := Sum.inl.inj hi1
  have h1 : (1 : Fin 2) = i := Sum.inr.inj hi2
  have h01 : (0 : Fin 2) = 1 := h0.trans h1.symm
  cases h01

end Papers.arxiv_2312_04586

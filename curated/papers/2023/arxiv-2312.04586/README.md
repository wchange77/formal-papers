# Automated SELinux RBAC Policy Verification Using SMT (`arXiv:2312.04586`)

Lean 4 (`v4.36.0`) formalization of the SELinux Role-Based Access Control (RBAC) and Type
Enforcement (TE) SMT-LIB logic model, policy verification soundness and completeness theorems,
Android 11 (CVE-2021-0691) case study, and parametric synthetic benchmark family from Divyam
Pahuja, Alvin Tang, and Klim Tsoutsman, *Automated SELinux RBAC Policy Verification Using SMT*
(`arXiv:2312.04586`).

## Source & Attribution

- **Title**: *Automated SELinux RBAC Policy Verification Using SMT*
- **Author(s)**: Divyam Pahuja, Alvin Tang, Klim Tsoutsman
- **Copyright**: Copyright © 2023 Divyam Pahuja, Alvin Tang, Klim Tsoutsman (`\copyrightyear{2023}`)
- **Source**: https://arxiv.org/abs/2312.04586 (`arXiv:2312.04586`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All logical and mathematical components of `arXiv:2312.04586` (`main.tex`) are formalized unconditionally under standard Lean axioms in `namespace Papers.arxiv_2312_04586`, built directly on Mathlib's `FirstOrder.Language` (`Mathlib.ModelTheory.*`), `Relation.ReflTransGen` (`Mathlib.Logic.Relation`), and the first-order closure and atomic combinators from `CslibFrontier.Logics.FirstOrder.Basic` (`Cslib.Logic.FO`).

- **In scope and formalized**:
  - Multi-sorted SELinux RBAC policy syntax, deductive attribute closures, and SMT-LIB interpretations (Section 3 & Appendix A, `main.tex:106-143, 324-376`).
  - First-order SMT-LIB signature, foundational prelude theories, policy translation, soundness and completeness for over-permissive ground denials and closed-world universal least-privilege constraints, incremental solving monotonicity, and finite unsatisfiability core existence via First-Order Compactness (Sections 2.3, 4.2, 6, `main.tex:91-105, 211-218, 305-310`).
  - Android 11 CVE-2021-0691 case study (Section 5.1 & Appendix B, `main.tex:223-262, 380-414`), including formal verification of both vulnerability detection and patch soundness.
  - Parametric synthetic benchmark family for arbitrary `n : ℕ` (Section 5.2 & Appendix C, `main.tex:263-304, 417-499`), exact sort cardinalities, satisfiability for all `n ≥ 1`, and concrete `n = 2` verification.
- **Outside formalization scope**: the Rust/C `checkpolicy`/`libsepol` parser implementation details (Section 4.1) and empirical Z3 wall-clock timing measurements on Apple M2 hardware (Section 5.2, Figure 2).

## Module Structure

| Module | Contents |
| :--- | :--- |
| [Papers/arxiv_2312_04586.lean](Papers/arxiv_2312_04586/) | Root re-export module for `Papers.arxiv_2312_04586`. |
| [Defs.lean](Papers/arxiv_2312_04586/Defs.lean) | `RBACPolicy`, `derivedRoleHasType`, `derivedAvAllow`, `ConflictFree`, `RBACInterpretation`, `OverrideInterpretation`, Herbrand minimality, and canonical minimal models. |
| [FirstOrder.lean](Papers/arxiv_2312_04586/FirstOrder.lean) | `selinuxLang` (`FirstOrder.Language`), Appendix A sentences built with `Cslib.Logic.FO`, `literalPolicyTheory`, `repairedPolicyTheory`, `overridePolicyTheory`, realization equivalences, and `ModelCarrier` / `OverrideModelCarrier` bridges to `Theory.IsSatisfiable`. |
| [Soundness.lean](Papers/arxiv_2312_04586/Soundness.lean) | Literal UID refutations, repaired UID collision detection, Section 4.2 `allow`/`neverallow` refutation and exact repairs (`ConflictFree` equivalence and override semantics), incremental monotonicity, finite unsat cores, ground-denial and least-privilege soundness/completeness, and Section 3 non-vacuity witnesses. |
| [AndroidCaseStudy.lean](Papers/arxiv_2312_04586/AndroidCaseStudy.lean) | Android 11 CVE-2021-0691 sorts, `android11PatchedPolicy`, `android11VulnerablePolicy`, Appendix B discrepancy witnesses, open-world subtlety witness, and repaired CVE detection / patch verification theorems. |
| [Benchmark.lean](Papers/arxiv_2312_04586/Benchmark.lean) | Parametric `benchmarkPolicy n`, `benchmarkConstraint n hn`, sort cardinalities (`n`, `n`, `2n`, `n`, `3n`, total `6n`), satisfiability for all `n ≥ 1`, literal-prelude unsatisfiability, and `n = 2` isolation checks. |

## Source-to-Lean Correspondence

| Compiled source (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2312_04586` |
| :--- | :--- |
| §3.1 Context elements & UIDs (`main.tex:111-125`), App. A (`main.tex:333-349`) | `SELinuxConst`, `SELinuxUnaryFun`, `SELinuxSortPred`, `selinuxLang`, `literalUserIdSentence`, `repairedUserIdSentence`, `satisfiesRepairedUidAxioms_iff_injective`, `repairedUid_detects_user_collision` |
| §3.2 Context relationships & attribute hierarchies (`main.tex:126-131`), App. A (`main.tex:350-370`) | `RBACPolicy`, `derivedRoleHasType`, `derivedAvAllow`, `derivedRoleHasType_minimal`, `derivedAvAllow_minimal`, `roleHasType_of_reflTransGen`, `avAllow_of_reflTransGen_both`, `roleAttrInheritanceSentence`, `srcTypeAttrInheritanceSentence`, `tgtTypeAttrInheritanceSentence`, `derivedRoleHasType_realize`, `derivedAvAllow_realize` |
| §3.3 Access vector rules & `neverallow` (`main.tex:132-143`), App. A (`main.tex:356-359, 371-375`) | `RBACInterpretation.SatisfiesNeverallowAxiom`, `satisfiesNeverallowAxiom_iff_disjoint`, `neverallowSupersedesSentence`, `OverrideInterpretation`, `effectiveAllowDefSentence`, `section3Example_role_inheritance`, `section3Example_isSatisfiable` |
| §2.3 & §4.2 SMT verification, incremental solving & `neverallow` soundness (`main.tex:100-102, 211-218`) | `repairedPolicyTheory_isSatisfiable_iff_conflictFree`, `repairedPolicyWithUidsTheory_isSatisfiable_iff_conflictFree`, `overridePolicyTheory_isSatisfiable`, `overridePolicyTheory_neverallow_supersedes`, `overridePolicyTheory_unsat_implies_constraint_violation`, `isSatisfiable_of_subset`, `not_isSatisfiable_of_subset`, `ground_denial_not_isSatisfiable_iff`, `leastPrivilege_not_isSatisfiable_iff`, `openWorld_positive_allow_isSatisfiable` |
| §6 Unsatisfiability core (`main.tex:309`) | `exists_finite_unsat_core` |
| §5.1 & App. B Android 11 CVE-2021-0691 (`main.tex:223-262, 380-414`) | `android11PatchedPolicy`, `android11VulnerablePolicy`, `android11_patched_installd_allowed`, `android11_patched_recovery_allowed`, `android11_vulnerable_not_isSatisfiable`, `android11_patched_isSatisfiable` |
| §5.2 & App. C Synthetic benchmark (`main.tex:263-304, 417-499`) | `benchmarkPolicy`, `benchmarkConstraint`, `card_benchmarkUser`, `card_benchmarkRole`, `card_benchmarkType`, `card_benchmarkClass`, `card_benchmarkPerm`, `benchmark_component_total`, `benchmark_isSatisfiable`, `benchmark_two_isSatisfiable`, `benchmark_two_access_allowed`, `benchmark_two_cross_denied` |

## Formalization Notes

During formalization of `arXiv:2312.04586`, four precise statement discrepancies in the compiled SMT-LIB formulas and prose claims of `main.tex` were identified, formally witnessed under standard Lean axioms, and paired with sharp repairs:

1. **UID uniqueness assertions omit distinctness (`main.tex:120, 346-348`)**: The printed assertions `(not (exists ((u1 User) (u2 User)) (= (user-id u1) (user-id u2))))` (and analogously for `Role` and `Type`) omit `(not (= u1 u2))`. Whenever the corresponding sort is inhabited, setting `u1 = u2` satisfies `(= (user-id u1) (user-id u2))` by reflexivity, making the literal foundational prelude unsatisfiable on every nonempty domain. This is proved in `Papers.arxiv_2312_04586.literalUserIdAxiom_false_of_nonempty`, `Papers.arxiv_2312_04586.literalRoleIdAxiom_false_of_nonempty`, `Papers.arxiv_2312_04586.literalTypeIdAxiom_false_of_nonempty`, `Papers.arxiv_2312_04586.literalPreludeTheory_not_isSatisfiable_of_nonempty_user`, `Papers.arxiv_2312_04586.literalPreludeTheory_not_isSatisfiable_of_nonempty_role`, `Papers.arxiv_2312_04586.literalPreludeTheory_not_isSatisfiable_of_nonempty_type`, `Papers.arxiv_2312_04586.literalPolicyTheory_not_isSatisfiable_of_nonempty_user`, and `Papers.arxiv_2312_04586.benchmark_literalPrelude_not_isSatisfiable`. Restoring the distinctness guard `x ≠ y` (`repairedUserIdSentence`, `repairedRoleIdSentence`, `repairedTypeIdSentence`) is equivalent to injectivity (`satisfiesRepairedUidAxioms_iff_injective`) and detects genuine UID collisions (`repairedUid_detects_user_collision`).

2. **Appendix A `neverallow` axiom vs. Section 4.2 satisfiability claim (`main.tex:215, 372-374`)**: Appendix A encodes `neverallow` superseding `allow` via `(av-allow st tt c p ∧ av-neverallow st tt c p) → ¬ (av-allow st tt c p)`, which is logically equivalent to mutual exclusion `¬ (av-allow st tt c p ∧ av-neverallow st tt c p)` (`RBACInterpretation.satisfiesNeverallowAxiom_iff_disjoint`). Consequently, if a policy asserts both `allow` (directly or via type-attribute inheritance) and `neverallow` for the same `(st, tt, c, p)`, the translated policy theory alone is unsatisfiable even with zero user constraints (`Papers.arxiv_2312_04586.allow_and_neverallow_not_isSatisfiable`, `Papers.arxiv_2312_04586.inherited_allow_and_neverallow_not_isSatisfiable`, and concrete witness `Papers.arxiv_2312_04586.section3Conflict_witness`), contradicting the prose statement in Section 4.2 (`main.tex:215`) that translated policy statements are always satisfiable even when `allow` and `neverallow` overlap. Two exact resolutions are formalized:
   - Under the Appendix A axiom (matching SELinux `checkpolicy` compile-time checking), `repairedPolicyTheory pol` is satisfiable if and only if `pol.ConflictFree` (`repairedPolicyTheory_isSatisfiable_iff_conflictFree`, `repairedPolicyWithUidsTheory_isSatisfiable_iff_conflictFree`).
   - Separating declared rules from an `effective-allow` predicate defined by `effective-allow ↔ av-allow ∧ ¬ av-neverallow` (`OverrideInterpretation`, `effectiveAllowDefSentence`) makes `overridePolicyTheory pol` unconditionally satisfiable for every policy (`overridePolicyTheory_isSatisfiable`), guarantees that `neverallow` supersedes `allow` (`overridePolicyTheory_neverallow_supersedes`), and ensures that any unsatisfiability with user constraints `C` arises from a violation of `C` (`overridePolicyTheory_unsat_implies_constraint_violation`).

3. **Android 11 Appendix B constraint inversion, target typo, and open-world attribute membership (`main.tex:246-259, 388-412`)**: The printed constraint in Section 5.1 (`main.tex:255-256`) and Appendix B (`main.tex:410-411`) reads `(forall (t Type) (=> (type_has_attribute t adb_data_file_list) (not (av-allow t adb_data_file_t file write))))`, which (i) omits `not` in the antecedent, thereby forbidding members *inside* `adb_data_file_list` rather than outside it, and (ii) names `adb_data_file_t`/`adb-data_file_t` instead of `apk_data_file_t`. When the target is `apk_data_file_t`, the inverted constraint is already unsatisfiable on `android11PatchedPolicy` without the vulnerable `system_app_t` rule (`Papers.arxiv_2312_04586.appendixB_literal_inverted_unsat_without_systemApp`); conversely, with a distinct target `adb_data_file_t`, it remains satisfiable even on `android11VulnerablePolicy` (`Papers.arxiv_2312_04586.appendixB_literal_typo_sat_even_with_systemApp`). Furthermore, even after repairing both the target name and the missing negation, open-world first-order logic allows setting `type-has-attribute system_app_t adb_data_file_list = true`, leaving the vulnerable policy satisfiable unless closed-world attribute exclusion is asserted (`Papers.arxiv_2312_04586.android11_openWorld_repairedConstraint_sat`). With the repaired least-privilege constraint (`android11RepairedConstraint`) and closed-world exclusion (`attrExclusionTheory`), `android11VulnerablePolicy` is unsatisfiable (`android11_vulnerable_not_isSatisfiable`) while `android11PatchedPolicy` is satisfiable (`android11_patched_isSatisfiable`).

4. **Open-world over-restrictive checks (`main.tex:100`)**: On any `neverallow`-free policy, adding a positive requirement `(assert (av-allow st tt c p))` is always satisfiable in open-world first-order logic (`Papers.arxiv_2312_04586.openWorld_positive_allow_isSatisfiable`), so detecting missing `allow` permissions requires closed-world completion of `av-allow` or an explicit `neverallow` rule.

## Upstream Declarations Used

- `Mathlib.Logic.Relation`: `Relation.ReflTransGen`, `Relation.ReflTransGen.head_induction_on`, `Relation.ReflTransGen.single`.
- `Mathlib.ModelTheory.{Basic, Syntax, Semantics, Satisfiability}`: `FirstOrder.Language`, `FirstOrder.Language.Structure`, `FirstOrder.Language.Term`, `FirstOrder.Language.Formula`, `FirstOrder.Language.Sentence`, `FirstOrder.Language.Theory`, `FirstOrder.Language.Theory.Model`, `FirstOrder.Language.Theory.IsSatisfiable`, `FirstOrder.Language.Theory.Model.isSatisfiable`, `FirstOrder.Language.Theory.IsSatisfiable.mono`, and the First-Order Compactness Theorem `FirstOrder.Language.Theory.isSatisfiable_iff_isFinitelySatisfiable`.
- `CslibFrontier.Logics.FirstOrder.Basic`: `Cslib.Logic.FO.closeAll`, `Cslib.Logic.FO.closeEx`, `Cslib.Logic.FO.rel₁`, `Cslib.Logic.FO.rel₂`, `Cslib.Logic.FO.varEq`, and their realization lemmas `realize_closeAll`, `realize_closeEx`, `realize_rel₁`, `realize_rel₂`, `realize_varEq`.
- `Mathlib.Data.Fintype.{Sum, Prod}`: `Fintype.card`, `Fintype.card_fin`, `Fintype.card_sum`, `Fintype.card_prod`.

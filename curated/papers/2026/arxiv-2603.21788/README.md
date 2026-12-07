# Formalization of *Why does it fail? Explanation of verification failures* (`arXiv:2603.21788`)

This package formalizes Lars-Henrik Eriksson, *"Why does it fail? Explanation of verification
failures"* (`arXiv:2603.21788`) in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom or megatheorem axioms.

## Source & Attribution

- **Title**: *Why does it fail? Explanation of verification failures*
- **Author(s)**: Lars-Henrik Eriksson
- **Copyright**: Copyright © 2026 Lars-Henrik Eriksson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.21788 (`arXiv:2603.21788v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live inside `namespace Papers.arxiv_2603_21788` across the six modules under
[`Papers/arxiv_2603_21788/`](Papers/arxiv_2603_21788/). The formalization reuses
`Cslib.Logic.PL.Literal` / `Cslib.Logic.PL.Literal.eval` (via
`CslibFrontier.Logics.Propositional.CNF`) for propositional literals and Mathlib's
`Relation.TransGen` for transitive predicate dependency in the 5-tier syntactic interest ordering.

| Module | Contents | Source sections |
| :--- | :--- | :--- |
| [`Logic.lean`](Papers/arxiv_2603_21788/Logic.lean) | Many-sorted FOL with finite domains & equality, predicate definitions, quantifier-eliminating & `n`-ary disjunction flattening `rewriteStep`/`ground`, verification-condition semantics | Section 2 (`main.tex:99-130`), Def. `rewrite` (`main.tex:208-219`) |
| [`Explanation.lean`](Papers/arxiv_2603_21788/Explanation.lean) | Phase-1 `explChoices`/`explDet`/`intr` & fuel-bounded evaluators (`explChoicesFuel`/`intrFuel`), Table 1 soundness & algebraic properties, Examples 1–4, iterative fault exclusion | Section 3 (`main.tex:132-255`), Section 5 (`main.tex:513-517`) |
| [`ExplanationTree.lean`](Papers/arxiv_2603_21788/ExplanationTree.lean) | Predicate definition systems (`DefSystem`), transitive dependency (`PredDepends`), 5-tier `syntacticInterest`, Phase-2 explanation trees (`ExplSubtree`/`ExplTree`/`ExplSubtree.ValidFrom`/`ExplTree.Valid`) & soundness | Section 3 (`main.tex:252`), Section 4 (`main.tex:372-380, 396-438`) |
| [`Provenance.lean`](Papers/arxiv_2603_21788/Provenance.lean) | `L`-alternate interpretations (`alternate`), `IsProvenance` & `exists_provenance_iff`, recursive `Y`/`Y_¬` (`provenancePos`, `provenanceNeg`, `provenanceTheory`) soundness/non-emptiness, completeness counterexample, Appendix A graph-coloring example | Appendix A (`main.tex:553-607`) |
| [`RailwayModel.lean`](Papers/arxiv_2603_21788/RailwayModel.lean) | Section 4 railway interlocking signature, track layout, domain/bridge/interlocking definitions, 5-tier interest equivalence (`railAtomIntr_eq_syntacticInterest`), intact verification proof (`railway_intact_vc_holds`), non-vacuity (`railway_intact_nonvacuous`), faulty counterexample (`railway_faulty_vc_fails`) | Section 4 (`main.tex:257-380`) |
| [`RailwayTrace.lean`](Papers/arxiv_2603_21788/RailwayTrace.lean) | All 11 Phase-1 node explanation calculations, Phase-2 explanation trees `railExplTree` (Figure 2) & `railExplTreeAlt` (Figure 3) with validity proofs, Section 6 provenance comparisons | Section 4 (`main.tex:382-464`), Section 5 (`main.tex:471-508`), Section 6 (`main.tex:532-534`) |

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2603_21788` |
| :--- | :--- |
| Many-sorted finite-domain FOL, definitions, interpretations, satisfaction (`main.tex:104-120`) | `Signature`, `Term`, `PredAtom`, `GroundAtom`, `PredLit`, `GroundLit`, `Formula`, `PredicateDef`, `Interpretation`, `evalB`, `Sat`, `SatSet`, `Satisfiable`, `Unsatisfiable`, `Valid`, `Entails`, `EntailsSet`, `sat_not_iff`, `predicateDef_toFormula_sat_iff` |
| Logical consequence & verification problem (`main.tex:124-130`) | `entails_iff_valid_imp`, `entails_iff_unsat_not_imp`, `entails_iff_unsat_and_not`, `verification_iff_unsat`, `not_valid_and_not_does_not_imply_entails` |
| Grounding / quantifier elimination (`main.tex:126-128, 208-219`) | `flattenOr`, `rewriteStep`, `ground`, `evalB_rewriteStep`, `weight_rewriteStep_lt`, `evalB_ground`, `ground_isPropositional`, `freeVars_ground` |
| Definition `expl` & `intr` and Table 1 (`main.tex:164-240`) | `intr`, `explChoices`, `explDet`, `explDet_mem_explChoices`, `explChoices_nonempty`, `mem_explChoices_nonempty`, `mem_explChoices_sat`, `mem_explChoices_intr_eq`, `intr_and_comm`, `intr_and_assoc`, `explChoices_and_comm`, `explChoices_and_assoc`, `intr_conjListNe_perm`, `explChoices_conjListNe_perm`, `expl_constant_interest_sufficient` |
| Example 1 & `false-false` least-interest contrast (`main.tex:138-142, 242-250`) | `ex1Sig`, `ex1Formula`, `ex1Interp`, `example1_formula_sat`, `example1_expl`, `intrMaxFF`, `explChoicesMaxFF`, `example1_maxFF_contrast` |
| Examples 2–4 (`main.tex:146-160`) | `example2_true_false_and`, `example3_true_true_eq`, `example3_true_true_gt`, `example4_false_false_eq`, `example4_false_false_gt` |
| Phase-2 explanation trees & 5-tier syntactic interest (`main.tex:252, 372-380, 396, 438`) | `DefSystem`, `PredDependsOne`, `PredDepends`, `IsFreePred`, `syntacticInterest`, `syntacticInterest_{eq,free,dep_free,dep_defined_only,no_dep}`, `ExplSubtree`, `ExplTree`, `DefSystem.unfoldLit`, `ExplSubtree.ValidFrom`, `ExplSubtree.ValidListFrom`, `ExplSubtree.Valid`, `ExplTree.Valid`, `ExplSubtree.valid_all_literals_sat`, `ExplTree.valid_all_literals_sat` |
| Railway interlocking model, intact verification & faulty counterexample (`main.tex:259-380`) | `railSig`, `railIntactDefs`, `railFaultyDefs`, `railVC`, `railAxPt21`, `railAxPt22`, `railAtomIntr_eq_syntacticInterest`, `railway_intact_vc_holds`, `railway_intact_nonvacuous`, `railFaultyInterp`, `railway_faulty_vc_fails` |
| Railway explanation tree calculations & Figures 2–3 (`main.tex:382-464, 471-508`) | `railExpl_vc`, `railExpl_proceed_si21`, `railExpl_green21_faulty`, `railExpl_not_red21`, `railExpl_not_safe_rt2131`, `railExpl_not_unoccupied_rt2131`, `railExpl_occupied_track1`, `railExpl_not_safe_rt2133`, `railExpl_not_pointsok_rt2133`, `railExpl_not_left_pt21`, `railExpl_not_routelocked_rt2133`, `railExplTree`, `railExplTree_valid`, `railExplTreeAlt`, `railExplTreeAlt_valid` |
| Iterative fault exclusion (`main.tex:513-517`) | `iterative_fault_exclusion_explains_second` |
| Section 6 railway provenance comparisons (`main.tex:532-534`) | `railProvenance_not_unoccupied_rt2131`, `railProvenance_not_left21_and`, `railProvenance_not_left21_or` |
| Appendix A: `L`-alternate & Provenance (`main.tex:560-568`) | `alternate`, `IsProvenance`, `no_provenance_of_alternate_sat`, `exists_provenance_iff` |
| Appendix A: Definition `Y` / `Y_¬` & properties (`main.tex:568-592`) | `provenanceAux`, `provenancePos`, `provenanceNeg`, `provenanceTheory`, `atom_true_and_alternate_false`, `atom_false_and_alternate_true`, `provenanceNeg_and_falseFs_nonempty`, `provenanceAux_sound_and_nonempty`, `provenancePos_sound`, `provenancePos_nonempty`, `provenanceNeg_sound`, `provenanceNeg_nonempty`, `provenanceTheory_sound`, `provenanceTheory_nonempty`, `provenanceTheory_not_all_provenances` |
| Appendix A: Graph-coloring example (`main.tex:594-607`) | `graphSig`, `graphTheory`, `graphInterp`, `graphTargetLit`, `graphModel_sat_theory`, `graphModel_provenanceTheory`, `graphModel_provenances_valid` |

## Formalization Notes

1. **Verification-condition unsatisfiability notation (`main.tex:130`, `arXiv:2603.21788`)**:
   Section 2 (`main.tex:124`) defines $\models R$ to mean validity of $R$ (true in every
   interpretation), while `main.tex:130` writes that $P, D \models R$ "is the same as
   $\not\models P \land D \land \neg R$". In fact, non-validity of $P \land D \land \neg R$ only
   asserts the existence of *some* interpretation falsifying $P \land D \land \neg R$, whereas
   $P, D \models R$ is equivalent to *unsatisfiability* of $P \land D \land \neg R$ (i.e.,
   $\models \neg(P \land D \land \neg R)$). `Papers.arxiv_2603_21788.verification_iff_unsat`
   proves the intended equivalence with unsatisfiability, and
   `Papers.arxiv_2603_21788.not_valid_and_not_does_not_imply_entails` exhibits a concrete
   counterexample showing that $\neg\mathrm{Valid}(P \land D \land \neg R)$ does not imply
   $P, D \models R$.

2. **Soundness vs. completeness of the provenance function $\mathcal{Y}(\mathcal{T})$
   (`main.tex:568`, `arXiv:2603.21788`)**:
   Appendix A states that $\mathcal{Y}(\mathcal{T})$ "gives the set of all provenances of
   $\mathcal{L}$". We prove in `Papers.arxiv_2603_21788.provenanceTheory_sound` and
   `Papers.arxiv_2603_21788.provenanceTheory_nonempty` that whenever $\mathbb{M} \models
   \mathcal{T}$ and $\mathbb{M}^{\mathcal{L}} \not\models \mathcal{T}$, every element of
   $\mathcal{Y}(\mathcal{T})$ is indeed a valid provenance for $\mathcal{L}$ and
   $\mathcal{Y}(\mathcal{T})$ is nonempty. However, $\mathcal{Y}(\mathcal{T})$ does not in general
   enumerate all provenances (not even all inclusion-minimal provenances): in
   `Papers.arxiv_2603_21788.provenanceTheory_not_all_provenances`, for the 3-atom theory
   $\mathcal{T} = \{a \to b,\; b \to c\}$, $\mathbb{M} = \{a, b, c\}$, and $\mathcal{L} = c$,
   $\mathcal{Y}(\mathcal{T}) = \{\{b\}\}$ omits the valid, inclusion-minimal provenance $\{a\}$
   because $a \to b$ remains true in $\mathbb{M}^c$.

3. **Minor typographical details in the Section 4 and Section 6 worked examples
   (`main.tex:365, 423-424, 495-496, 532, 534`, `arXiv:2603.21788`)**:
   - At `main.tex:365`, the `si22` disjunct of `proceed(s)` prints `¬red21` instead of `¬red22`
     (written `¬red(si22)` in the unfolded display at `main.tex:388`); `proceedBody` uses
     `¬red22`, under which `Papers.arxiv_2603_21788.railway_intact_vc_holds` holds universally.
   - In Figures 2 and 3 (`main.tex:423-424, 495-496`), `¬pointsok(rt2133)` is drawn beneath
     `¬routelocked(rt2133)`, whereas the definition of `routelocked` (`main.tex:367`) references
     only `lock21`/`left21` (`Papers.arxiv_2603_21788.railExpl_not_routelocked_rt2133` gives
     `{{¬left21}}`). Both `¬routelocked(rt2133)` and `¬pointsok(rt2133)` (as well as
     `inconflict(rt2133)`) are equal-interest tier-3 alternatives in
     `Papers.arxiv_2603_21788.railExpl_not_safe_rt2133`. Accordingly, `railExplTree` (Figure 2)
     and `railExplTreeAlt` (Figure 3) formalize the two valid explanation branches
     (`¬safe(rt2133) → ¬pointsok(rt2133) → ¬left(pt21) → ¬left21` and
     `¬safe(rt2133) → ¬routelocked(rt2133) → ¬left21`), both verified by `railExplTree_valid` and
     `railExplTreeAlt_valid` (with `railExplTreeAlt` developing `¬red21` before `green21` per
     `main.tex:469` so the cut-off `green21` leaf follows an earlier expansion of `green21`).
   - At `main.tex:532`, flattening the conjunction in `safe(rt2131)` under the $\mathcal{Y}_\neg$
     rule (`main.tex:573`) yields the four-element provenance
     `{¬safe(rt2131), routelocked(rt2131), pointsok(rt2131), ¬inconflict(rt2131)}`
     (`Papers.arxiv_2603_21788.railProvenance_not_unoccupied_rt2131`), grouping
     `routelocked(rt2131)` and `pointsok(rt2131)` as separate conjuncts rather than a single
     conjunction formula.
   - At `main.tex:534`, applying $\mathcal{Y}$ to the Section 4 axiom `¬(left21 ∧ right21)`
     (`main.tex:358`) yields `{{right21}}` directly
     (`Papers.arxiv_2603_21788.railProvenance_not_left21_and`), while applying $\mathcal{Y}$ to
     the disjunctive form `¬left21 ∨ ¬right21` via `rewriteStep` yields the logically equivalent
     `{{¬¬right21}}` (`Papers.arxiv_2603_21788.railProvenance_not_left21_or`).

4. **Section 4 railway layout completion (`main.tex:262, 267, 290-291, 345-368`,
   `arXiv:2603.21788`)**:
   The external image file `railway.png` referenced at `main.tex:262` is not part of the TeX
   source, and `main.tex:267` mentions 8 routes in Figure 1 while printing ellipses (`...`) in
   `partof`, `occupied`, `proceed`, and `routelocked` (`main.tex:290-291, 364-367`) and giving no
   explicit formulas for `connectsto`, `leftbranch`, `rightbranch`, `before`, `ahead`, `inrear`,
   `green22`, and `red22`. Rather than inventing unprinted signals (`si31–si34`, `si41`, `si42`)
   and their interlocking definitions, `RailwayModel.lean` models the track layout minimally using
   the two explicitly printed signals (`si21`, `si22`) and six routes (`rt2131`, `rt2133`, `rt2231`,
   `rt2233`, plus auxiliary routes `rt32`, `rt34` modeling the `lock32`/`lock34` routes entered
   from `track1`/`track2` over `pt21` and `north` with `partof` and `before` disjoint per
   `main.tex:279-280`), preserving every explicitly written `main.tex` definition, the universal
   intact verification theorem `railway_intact_vc_holds`, the faulty counterexample
   `railway_faulty_vc_fails`, and all 11 explanation steps.

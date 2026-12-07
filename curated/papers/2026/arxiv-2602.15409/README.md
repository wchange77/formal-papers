# Hennessy-Milner Logic in CSLib, the Lean Computer Science Library

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of all definitions, lemmas, theorems, corollaries, applications, and sharpness claims in *Hennessy-Milner Logic in CSLib, the Lean Computer Science Library* (`arXiv:2602.15409`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Hennessy-Milner Logic in CSLib, the Lean Computer Science Library*
- **Author(s)**: Fabrizio Montesi, Marco Peressotti, Alexandre Rademaker
- **Copyright**: Copyright © 2026 Fabrizio Montesi, Marco Peressotti, Alexandre Rademaker (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.15409 (`arXiv:2602.15409`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The formalization builds directly on CSLib's canonical labelled transition system, bisimulation, and CCS APIs (`Cslib.LTS`, `Cslib.LTS.image`, `Cslib.LTS.ImageFinite`, `Cslib.LTS.IsHomBisimulation`, `Cslib.LTS.HomBisimilarity`, and `Cslib.CCS.lts`).

Following Sections 3 and 4 of `arXiv:2602.15409`, we formalize the universe-polymorphic negation-free, atom-free syntax of Hennessy-Milner Logic (`Proposition`), syntactic De Morgan negation (`Proposition.neg`), the inductive satisfaction relation (`Satisfies`), the compositional denotational semantics (`Proposition.denotation`), state theories (`theory`), and theory equivalence (`TheoryEq`), and prove all metatheoretical results including semantic equivalence (`thm:sem-equiv`), bisimulation invariance (`thm:bisim-inv` and `cor:bisim-theory`), and the Hennessy-Milner theorem equating theory equivalence with strong bisimilarity for image-finite LTSs (`lem:theoryeq-bisim` and `thm:hm`).

Upstream `Cslib.Foundations.Semantics.LTS.Bisimulation` generalizes homogeneous bisimulation and bisimilarity to heterogeneous pairs of LTSs (`IsBisimulation lts₁ lts₂` and `Bisimilarity lts₁ lts₂`), exposing the single-LTS specializations as `Cslib.LTS.IsHomBisimulation` and `Cslib.LTS.HomBisimilarity`; our signatures use these canonical upstream predicates directly. Likewise, upstream `Cslib.Logics.HML.Basic` later refactored HML as a specialization of general polyadic modal logic (`Cslib.Logic.Modal`) with atomic propositions and primitive negation; `CslibBridge.lean` proves a bidirectional satisfaction-preserving translation establishing that the paper's negation-free HML and upstream `Cslib.Logics.HML.Basic` (at `Atom := Empty`) induce the exact same theory-equivalence relation on every LTS.

## Module Structure

- `Papers/arxiv_2602_15409/Defs.lean`: HML syntax (`Proposition`), syntactic negation (`Proposition.neg`), finite conjunction (`Proposition.conjunction`), inductive satisfaction (`Satisfies`), negation correctness (`neg_satisfies`), denotational semantics (`Proposition.denotation`), theories (`theory`, `TheoryEq`), and distinguishing propositions (`not_theoryEq_satisfies`).
- `Papers/arxiv_2602_15409/Metatheory.lean`: Semantic equivalence (`satisfies_mem_denotation`), bisimulation invariance (`bisimulation_satisfies`, `bisimulation_theoryEq`), and the Hennessy-Milner theorem (`theoryEq_isBisimulation`, `theoryEq_eq_bisimilarity`).
- `Papers/arxiv_2602_15409/Applications.lean`: Application to CSLib's CCS (`ccs_theoryEq_eq_bisimilarity`), unconditional image-finiteness of constant-free CCS (`ccs_constFree_imageFinite`), concrete CCS intended-domain witnesses (`ccs_branchEarly_not_bisimilar_branchLate`, `ccs_choice_idem_distinct_theoryEq`), and the infinite-branching counterexample demonstrating sharpness of image-finiteness (`chainOrLoopLTS`, `theoryEq_ne_bisimilarity_of_not_imageFinite`).
- `Papers/arxiv_2602_15409/CslibBridge.lean`: Bidirectional semantic equivalence between the paper's negation-free HML and upstream `Cslib.Logics.HML.Basic` (`satisfies_iff_cslibHML`, `cslibHML_satisfies_iff`, `theoryEq_eq_cslibHML`).
- `Papers/arxiv_2602_15409.lean`: Root re-export umbrella module.

## Source-to-Lean Correspondence

All line numbers refer to `main.tex` (`arXiv:2602.15409`).

| Source item (`main.tex`) | Lean declaration |
| :--- | :--- |
| Definition: Labelled Transition System (`main.tex:118-122`) | `Cslib.LTS` (reused from `Cslib.Foundations.Semantics.LTS.Basic`) |
| Definition: Image of a state (`main.tex:124-131`) | `Cslib.LTS.image` (reused from `Cslib.Foundations.Semantics.LTS.Basic`) |
| Definition: Image-Finiteness (`main.tex:133-136`) | `Cslib.LTS.ImageFinite` (reused from `Cslib.Foundations.Semantics.LTS.Basic`) |
| Definition: Bisimulation and Bisimilarity (`main.tex:138-146`) | `Cslib.LTS.IsHomBisimulation`, `Cslib.LTS.HomBisimilarity` (reused from `Cslib.Foundations.Semantics.LTS.Bisimulation`) |
| Section 3.1: HML Propositions (`main.tex:155-170`) | `Papers.arxiv_2602_15409.Proposition` |
| Section 3.1: Syntactic negation (`main.tex:177-180`) | `Papers.arxiv_2602_15409.Proposition.neg` |
| Section 3.2: Satisfaction relation (`main.tex:185-205`) | `Papers.arxiv_2602_15409.Satisfies` |
| Section 3.2: Correctness of negation (`main.tex:212`) | `Papers.arxiv_2602_15409.neg_satisfies` |
| Section 3.3: Denotational semantics (`main.tex:218-236`) | `Papers.arxiv_2602_15409.Proposition.denotation` |
| Definition: Theory and Theory Equivalence (`main.tex:242-256`) | `Papers.arxiv_2602_15409.theory`, `Papers.arxiv_2602_15409.TheoryEq` |
| Section 3.4: Distinguishing proposition (`main.tex:260-262`) | `Papers.arxiv_2602_15409.not_theoryEq_satisfies` |
| Theorem `thm:sem-equiv` (Semantic Equivalence, `main.tex:274-283`) | `Papers.arxiv_2602_15409.satisfies_mem_denotation` |
| Theorem `thm:bisim-inv` (Bisimulation Invariance, `main.tex:299-308`) | `Papers.arxiv_2602_15409.bisimulation_satisfies` |
| Corollary `cor:bisim-theory` (Bisimulation implies Theory Equivalence, `main.tex:312-319`) | `Papers.arxiv_2602_15409.bisimulation_theoryEq` |
| Section 4.3: Necessity of image-finiteness (`main.tex:323-324`) | `Papers.arxiv_2602_15409.chainOrLoopLTS_not_imageFinite`, `Papers.arxiv_2602_15409.theoryEq_ne_bisimilarity_of_not_imageFinite` |
| Lemma `lem:theoryeq-bisim` (`TheoryEq` is a bisimulation, `main.tex:327-335`) | `Papers.arxiv_2602_15409.theoryEq_isBisimulation` |
| Theorem `thm:hm` (Hennessy-Milner, `main.tex:345-353`) | `Papers.arxiv_2602_15409.theoryEq_eq_bisimilarity` |
| Section 4.3: CCS application (`main.tex:361-363`) | `Papers.arxiv_2602_15409.ccs_theoryEq_eq_bisimilarity` |

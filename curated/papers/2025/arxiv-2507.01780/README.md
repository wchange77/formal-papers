# LeanLTL: A unifying framework for linear temporal logics in Lean

Lean 4 formalization of Eric Vin, Kyle A. Miller, and Daniel J. Fremont, *LeanLTL: A unifying framework for linear temporal logics in Lean* (`arXiv:2507.01780`).

## Source & Attribution

- **Title**: *LeanLTL: A unifying framework for linear temporal logics in Lean*
- **Author(s)**: Eric Vin, Kyle A. Miller, Daniel J. Fremont
- **Copyright**: \Copyright{Eric Vin, Kyle A.\ Miller, and Daniel J.\ Fremont}
- **Source**: https://arxiv.org/abs/2507.01780 (`arXiv:2507.01780`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

All declarations live inside `namespace Papers.arxiv_2507_01780` and are exported via `Papers/arxiv_2507_01780.lean`. Everything is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### Module Structure

- `Papers/arxiv_2507_01780/Trace.lean` — Core `Trace` carrier (nonempty finite and infinite traces over `ℕ∞`), `toFun`, `head`, `Infinite` / `Finite`, `shift` / `shift?`, concrete trace constructors (`ofFn`, `ofOmegaSequence`, `ofList`, `singleton`, `map`), and equivalences with `Cslib.ωSequence σ` (`Trace.infiniteEquivOmegaSequence`) and nonempty lists (`Trace.finiteEquivNonemptyList`).
- `Papers/arxiv_2507_01780/TraceSet.lean` — Core `TraceSet` carrier, scoped satisfaction notation `t ⊨ p`, equivalence `TraceSet σ ≃ Set (Trace σ)`, propositional and temporal operators (`snext`, `wnext`, `sshift`, `wshift`, `untilOp`, `release`, `eventually`, `globally`), semantic entailment (`entail`, `entailInf`, `entailFin`), first-order `push_ltl` unfolding lemmas, Section 2 operator identities and fixed-point unfoldings, and time-induction principles (`globally_induction`, `globally_induction_inf`, `globally_of_snext_step`).
- `Papers/arxiv_2507_01780/TraceFun.lean` — Core `TraceFun` carrier, combinators (`of`, `const`, `none`, `shift`, `next`, `ofTraceSet`, `map`, `map₂`), strong and weak lifting (`sget`, `wget`, `toTraceSetStrong`, `toTraceSetWeak`), round-trip and separation theorems, duality laws, strong-before-weak binding precedence, and next-pushing equivalences (`snext_sget`, `wnext_wget`, `snext_sget_sget_const`, `wnext_wget_wget_const`).
- `Papers/arxiv_2507_01780/Embeddings.lean` — Inductive syntax, direct semantics, standalone non-circular semantics (`LTL.satOmega` on `Cslib.ωSequence`, `LTLf.satList` on nonempty `List`), translations to `TraceSet`, and equisatisfiability theorems (`LTL.equisat`, `LTL.satOmega_iff_toLeanLTL`, `LTLf.equisat`, `LTLf.satList_iff_toLeanLTL`), plus weak-next definability in LTLf and non-vacuity witnesses.
- `Papers/arxiv_2507_01780/Examples.lean` — Verification proofs for the Figure 1 nonlinear-arithmetic example (`teaser_nonlinear_arith`), the Section 1 real-arithmetic distance-to-car example (`distanceToCar_eventually_lt_100`), and the Figure 3 two-traffic-light intersection safety (`trafficLight_oneLightGreen`) and liveness (`trafficLight_globallyFinallyGreen`) properties, together with concrete non-vacuity witnesses.

## Source Correspondence

| Source Reference (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2507_01780.*`) |
| :--- | :--- |
| Section 1, lines 110–116 (Distance-to-Car LTLMT example) | `distanceToCarFormula`, `distanceToCar_eventually_lt_100`, `distanceToCar_nonvacuous` |
| Section 1, Figure 1 (`fig:teaser_example`, lines 136–146) | `teaserFormula`, `teaser_nonlinear_arith`, `teaser_antecedent_nonvacuous` |
| Section 2, lines 160–171 (LTL/LTLf operator identities) | `TraceSet.eventually_eq_ttrue_untilOp`, `TraceSet.globally_eq_not_eventually_not`, `TraceSet.wnext_eq_snext_or_not_snext_ttrue`, `TraceSet.release_eq_not_untilOp_not`, `TraceSet.sat_snext_iff_wnext_of_infinite` |
| Section 3.1 (`sec:core-types`, lines 183–203): `Trace` | `Trace`, `Trace.ext`, `Trace.toFun`, `Trace.Infinite`, `Trace.Finite`, `Trace.shift`, `Trace.shift?`, `Trace.infiniteEquivOmegaSequence`, `Trace.finiteEquivNonemptyList` |
| Section 3.1 (`sec:core-types`, lines 205–214): `TraceSet` | `TraceSet`, `TraceSet.equivSet`, `TraceSet.const`, `TraceSet.of`, `TraceSet.imp`, `TraceSet.snext`, `TraceSet.wnext`, `TraceSet.untilOp`, `TraceSet.release`, `TraceSet.eventually`, `TraceSet.globally` |
| Section 3.1 (`sec:core-types`, lines 216–233): `TraceFun` | `TraceFun`, `TraceFun.of`, `TraceFun.shift`, `TraceFun.ofTraceSet`, `TraceFun.sget`, `TraceFun.wget`, `TraceFun.toTraceSetStrong`, `TraceFun.toTraceSetWeak`, `TraceFun.toTraceSetStrong_ne_weak` |
| Section 3.2 (`sec:macro`, lines 234–262): semantic lifting laws | `TraceFun.sget_wget_eq_false_of_none`, `TraceFun.sget_wget_ne_wget_sget`, `TraceFun.snext_sget`, `TraceFun.wnext_wget`, `TraceFun.snext_sget_const`, `TraceFun.snext_sget_sget_const`, `TraceFun.wnext_wget_wget_const` |
| Section 3.3 (`sec:automation`, lines 264–278): `push_ltl` & induction | `TraceSet.sat_*_iff`, `TraceSet.globally_induction`, `TraceSet.globally_induction_inf`, `TraceSet.globally_of_snext_step` |
| Section 4, Figure 2 (`fig:embedding_code`, lines 280–312): LTL embedding | `LTL.Var`, `LTL.Trace`, `LTL.Formula`, `LTL.sat`, `LTL.satOmega`, `LTL.toLeanLTL`, `LTL.equisat`, `LTL.equisat_weak`, `LTL.satOmega_iff_toLeanLTL`, `LTL.equisat_nonvacuous` |
| Section 4, lines 131, 283–286: LTLf embedding | `LTLf.Var`, `LTLf.Trace`, `LTLf.Formula`, `LTLf.sat`, `LTLf.satList`, `LTLf.toLeanLTL`, `LTLf.equisat`, `LTLf.satList_iff_toLeanLTL`, `LTLf.sat_wnext_iff_snext_or_not_snext_top`, `LTLf.equisat_nonvacuous` |
| Section 4, Figure 3 (`fig:tl_example_code`, lines 314–356): Traffic lights | `TrafficLight.ExState`, `TrafficLight.globallyOneLightGreen`, `TrafficLight.globallyFinallyGreen`, `TrafficLight.trafficLight_infinite_and_oneLightGreen`, `TrafficLight.trafficLight_oneLightGreen`, `TrafficLight.trafficLight_globallyFinallyGreen`, `TrafficLight.trafficLight_nonvacuous` |

## Scope and Design Notes

- **LeanLTL macro syntax (Section 3.2)**: Rather than registering custom Lean `macro`/`syntax`/`elab` extensions or custom `simp` attributes, this formalization expresses the exact denotational semantics of `LLTL[...]` and `LLTLV[...]` through pure Lean combinators (`TraceSet.*`, `TraceFun.sget`, `TraceFun.wget`) and proves the semantic laws governing macro expansion (strong-before-weak binding precedence and pushing next operators into arrow lifts) as explicit theorems in `TraceFun.lean`.
- **Naming of reserved keywords**: Because `until` and `finally` are Lean 4 keywords, the corresponding operators are named `untilOp` and `eventually` in `TraceSet`, `LTL.Formula`, and `LTLf.Formula`.
- **Release argument-order convention (Section 2, line 164)**: `TraceSet.release p q` follows the prose definition in Section 2 of `arXiv:2507.01780` ("`p` is true up until and including the point where `q` is true; if `q` never becomes true, `p` must be true forever"), satisfying the duality `p.release q = (q.not.untilOp p.not).not`.
- **Traffic light example (Section 4, Figure 3)**: As noted in Section 4 ("we provide an abbreviated example ... shows a selection of these properties"), Figure 3 lists the initial green state and TL1 dynamics; `Examples.lean` completes the intersection specification with initial `¬ tl2Green`, the symmetric TL2 transition/queue/arrival/departure axioms, and the capacity condition `maxArrives < maxDeparts`, and includes a concrete 4-periodic trace witness (`TrafficLight.trafficLight_nonvacuous`) establishing joint satisfiability of all 14 assumptions.

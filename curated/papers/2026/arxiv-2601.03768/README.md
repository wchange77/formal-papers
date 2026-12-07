# Agentic Proof Automation: A Case Study (`arXiv:2601.03768`)

## Source & Attribution

- **Title**: *Agentic Proof Automation: A Case Study*
- **Author(s)**: Yichen Xu, Martin Odersky
- **Copyright**: Copyright © 2026 Yichen Xu, Martin Odersky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.03768 (`arXiv:2601.03768`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes in Lean 4 (`v4.36.0`) the formal calculus and metatheory of **System Capless** presented in Yichen Xu and Martin Odersky, *"Agentic Proof Automation: A Case Study"* (`arXiv:2601.03768`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

All formal definitions and theorems in the paper are covered:

1. **Appendix A (`fig:syntax`, `fig:all-typing`, `fig:reduction`)**: The complete abstract syntax, typing system (subcapturing, capture-bound subtyping, shape/existential subtyping, and all 11 typing rules), store-based evaluation contexts, and small-step reduction rules of System Capless in locally nameless representation with cofinite quantification.
2. **Syntactic and Logical-Relations Semantic Type Soundness (§2.2)**: Both syntactic preservation/progress/capability upper-bounding (`Soundness.lean`) and the full impredicative logical-relations soundness development (`LogicalRelation.lean`, `SemanticSoundness.lean`) proving the fundamental theorem and semantic adequacy (termination, no-stuck safety, and capability upper-bounding).
3. **Dual Operational Semantics and §2.3 Theorems (`EvalSemantics.lean`)**: Explicit capability-bearing heap model (`Memory`, `Memory.subsumes`, `Memory.masked_caps`), capability-tracked small-step semantics (`Step`), continuation-style big-step evaluation (`Eval`), a bridge to Appendix A's `Red`, and every theorem and helper lemma exhibited in §2.3 (`step_val_absurd`, `step_var_absurd`, `step_memory_monotonic`, `eval_ans_holds_post`, `step_preserves_eval`, `step_masked`, `eval_exists_answer`).
4. **Concrete Non-Degenerate Witnesses (`Examples.lean`)**: Instantiations over `Var = ℕ` exercising the dependent logger factory (§2.2), a 5-step capture-polymorphic identity program, existential packing and unpacking, a two-capability heap separation witness for `step_masked`, and an open capability-context store typing witness.

### Upstream Library Reuse

This formalization directly reuses the following upstream `Cslib` declarations:
- `Cslib.LambdaCalculus.LocallyNameless.Context` (association-list typing contexts `Env`, stores `Store`, and heap cell lists in `Memory`).
- `Cslib.Foundations.Data.HasFresh` (computable freshness for cofinite quantification and the `HasFresh ℕ` instance used in `Examples.lean`).
- `Cslib.Foundations.Relation.RelatesInSteps` (step-indexed reduction `RedSteps` and `type_safety_steps`).

## Module Structure

- Umbrella export: `Papers/arxiv_2601_03768.lean`
- `Papers/arxiv_2601_03768/Syntax.lean` — Abstract syntax (`fig:syntax`), opening, substitution, free variables, local closure.
- `Papers/arxiv_2601_03768/Opening.lean` — Opening/substitution commutation and local-closure preservation lemmas.
- `Papers/arxiv_2601_03768/FreeVars.lean` — Free-variable inclusion and equality bounds.
- `Papers/arxiv_2601_03768/WellFormed.lean` — Well-formedness of capture sets, bounds, types, and environments; weakening, narrowing, substitution.
- `Papers/arxiv_2601_03768/Subcapt.lean` — Subcapturing (`Subcapt`) and capture-bound subtyping (`SubBound`).
- `Papers/arxiv_2601_03768/Subtyping.lean` — Unified subtyping (`Sub`, `SubShape`, `SubExist`, `SubCaptTy`), weakening, narrowing, substitution, inversion.
- `Papers/arxiv_2601_03768/Typing.lean` — Typing judgment (`Typing`), weakening, narrowing, substitution, inversion, canonical forms.
- `Papers/arxiv_2601_03768/Reduction.lean` — Store, evaluation contexts (`EvalCtx`), reduction (`Red`, `RedStar`, `RedSteps`), `CapOnlyCtx`, `StoreTyping`.
- `Papers/arxiv_2601_03768/Soundness.lean` — Preservation, progress, dereference subcapturing, and syntactic type safety.
- `Papers/arxiv_2601_03768/EvalSemantics.lean` — `MemCell`, `Memory`, `Step`, `StepStar`, `Eval`, §2.3 theorems, and bridge to `Red`.
- `Papers/arxiv_2601_03768/Subst.lean` — Structural sizes and simultaneous closing substitution `msubst`.
- `Papers/arxiv_2601_03768/LogicalRelation.lean` — `ShapeDenot`, `SemEnv`, `interpBound`, `interpShape`, `interpCapt`, `interpExist`, agreement, and substitution laws.
- `Papers/arxiv_2601_03768/SemanticSoundness.lean` — `SemCtx`, `SemTyping`, `fundamental_subcapt`, `fundamental_subbound`, `fundamental_sub`, `fundamental_theorem`, `semantic_adequacy`, `semantic_adequacy_closed`.
- `Papers/arxiv_2601_03768/Examples.lean` — Concrete `Var = ℕ` witnesses establishing joint non-vacuity.

## Formalized Results

All public declarations live in `namespace Papers.arxiv_2601_03768`.

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| `fig:syntax` (`main.tex:993-1046`): syntax, values, answers, captures, types, contexts | `TmVar`, `Capture`, `CaptureSet`, `CaptureBound`, `ShapeType`, `CaptType`, `ExistType`, `Term`, `Term.IsVal`, `Term.IsAns`, `Binding`, `Env` | `Syntax.lean` |
| `fig:all-typing` (`main.tex:1126-1145`): subcapturing (`sc-trans`, `sc-var`, `sc-bound`, `sc-elem`, `sc-set`) & bound subtyping (`bs-set`, `bs-star`) | `Subcapt`, `SubBound` | `Subcapt.lean` |
| `fig:all-typing` (`main.tex:1147-1201`): subtyping (`top`, `refl`, `trans`, `tvar`, `fun`, `tfun`, `cfun`, `capt`, `exist`) | `Sub`, `SubShape`, `SubExist`, `SubCaptTy` | `Subtyping.lean` |
| `fig:all-typing` (`main.tex:1058-1124`): typing (`var`, `pack`, `sub`, `abs`, `app`, `tabs`, `tapp`, `cabs`, `capp`, `let`, `let-e`) | `Typing` | `Typing.lean` |
| `fig:reduction` (`main.tex:1217-1266`): store, evaluation contexts, reduction (`apply`, `tapply`, `capply`, `rename`, `rename-e`, `lift`) | `Store`, `EvalCtx`, `EvalCtx.fill`, `Red`, `RedStar`, `RedSteps` | `Reduction.lean` |
| §2.2 (`main.tex:361-375`): syntactic type safety & capability upper-bounding | `preservation`, `progress`, `app_deref_subcapt`, `tapp_deref_subcapt`, `capp_deref_subcapt`, `type_safety`, `type_safety_closed`, `type_safety_steps` | `Soundness.lean` |
| §2.2 (`main.tex:361-400`): logical-relations semantic type soundness (fundamental theorem & adequacy) | `ShapeDenot`, `SemEnv`, `interpShape`, `interpCapt`, `interpExist`, `SemCtx`, `SemTyping`, `fundamental_subcapt`, `fundamental_subbound`, `fundamental_sub`, `fundamental_theorem`, `semantic_adequacy`, `semantic_adequacy_closed` | `LogicalRelation.lean`, `SemanticSoundness.lean` |
| §2.2 (`main.tex:382-384`): dependent logger factory example | `loggerFactoryTerm`, `loggerFactoryType`, `example_logger_factory_typed`, `example_logger_factory_adequate` | `Examples.lean` |
| §2.3 (`main.tex:413-599`): dual operational semantics (`Memory`, `Step`, `Eval`, `masked_caps`) | `MemCell`, `Memory`, `Memory.subsumes`, `Memory.masked_caps`, `Step`, `StepStar`, `Eval`, `Step.toRed`, `StepStar.toRedStar` | `EvalSemantics.lean` |
| §2.3.1 (`main.tex:444-484`): helper lemmas (`step_val_absurd`, `step_var_absurd`, `step_memory_monotonic`, `eval_ans_holds_post`) | `step_val_absurd`, `step_var_absurd`, `step_memory_monotonic`, `eval_ans_holds_post` | `EvalSemantics.lean` |
| §2.3.1 (`main.tex:428-431`): `step_preserves_eval` | `step_preserves_eval` | `EvalSemantics.lean` |
| §2.3.2 (`main.tex:512-514`): `step_masked` | `step_masked`, `stepStar_masked`, `example_capability_masking_separation` | `EvalSemantics.lean`, `Examples.lean` |
| §2.3.4 (`main.tex:585-587`): `eval_exists_answer` | `eval_exists_answer`, `eval_exists_answer_steps` | `EvalSemantics.lean` |

## Representation and Scope Notes

1. **Capture application argument (`fig:syntax`, `main.tex:1008` vs. `fig:all-typing`, `main.tex:1104` / `fig:reduction`, `main.tex:1248`)**: While the grammar table in `fig:syntax` abbreviates capture application as `x[c]`, both the typing rule `capp` (`x[D]`) and the reduction rule `capply` (`x[C]`) take a capture set. Our `Term.capp` accordingly takes `CaptureSet Var`.
2. **Locally nameless cofinite representation**: Bound term, type, and capture variables use de Bruijn indices (`bvar`/`tbvar`/`cbvar`) and free variables use an abstract variable type `Var` with `[DecidableEq Var]` and `Cslib.HasFresh Var`. Cofinite quantification in `Typing.abs` (`∀ x ∉ L, Typing (insert (.tvar x) C) ...`) is equivalent to the paper's `C \ x` binder condition.
3. **Explicit well-formedness premises and store freshness**: The typing rules (`pack`, `abs`, `tabs`, `cabs`, `let`, `let-e`) carry standard explicit well-formedness premises so regularity (`Typing.wf`) holds uniformly. For open capability contexts `Γ₀`, syntactic multi-step safety (`type_safety`) tracks `StoreFresh Γ₀` so newly allocated store locations avoid ambient base-context names; for closed programs (`Γ₀ = []`), `StoreFresh []` holds unconditionally (`type_safety_closed`).
4. **Core Appendix A calculus in §2.3 dual semantics**: The paper's §2.3 case studies reference an extended mechanization that also includes mutable-reference operations (`read`/`write` in §2.3.2) and conditionals (`cond` in §2.3.4) outside Appendix A's grammar. Our `EvalSemantics` formalizes `Memory`, `Step`, `Eval`, and all §2.3 theorems faithfully over the complete core System Capless syntax of Appendix A augmented with explicit capability cells (`MemCell.cap`, `MemCell.maskedCap`, `step_invoke`, `eval_invoke`), preserving exact signature parity for `step_preserves_eval`, `step_masked`, `eval_exists_answer`, and all four §2.3.1 helper lemmas, alongside an exact projection (`Step.toRed`, `StepStar.toRedStar`) back to Appendix A's `Red` on pure value memories.

# Verifying C++ Dynamic Binding (`arXiv:2306.02073`)

This directory contains a complete Lean 4 formalization of Niels Mommen and Bart Jacobs,
*Verifying C++ Dynamic Binding* (`arXiv:2306.02073`), proved under standard Lean axioms.
All definitions, lemmas, the Main Soundness Lemma, Theorem 1 (Soundness), the Section 4
multiple-inheritance verification example (`S`, `T`, `N : S, T`), and compiling witnesses
for two statement-level clarifications in the source preprint are formalized inside
`namespace Papers.arxiv_2306_02073`.

## Source & Attribution

- **Title**: *Verifying C++ Dynamic Binding*
- **Author(s)**: Niels Mommen, Bart Jacobs
- **Copyright**: Copyright © 2023 Niels Mommen, Bart Jacobs (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.02073 (`arXiv:2306.02073`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

Entrypoint: `Papers/arxiv_2306_02073.lean` (re-exporting all 12 submodules below).

- `Papers/arxiv_2306_02073/Syntax.lean` — Abstract syntax (`ObjPtr`, `Val`, `AVal`, `Expr`,
  `Cmd`, `AExpr`, `Asn`, `Program`), resources and multiset heaps (`Resource`,
  `Heap := Multiset Resource`), `DirectBase`, `SubClass`, `ValidPtr`, `Downcast`,
  `Program.WellFormed`, capture-free simultaneous substitution, fuel-bounded leaf
  dynamic-type resources `dtype`, and public constructor/characterization API lemmas.
- `Papers/arxiv_2306_02073/SyntaxProps.lean` — Well-formed lookup uniqueness
  (`findClass`/`findPred`/`findMethod`), downcast uniqueness and transitivity, `dtype`
  base decomposition and monotonicity, and substitution lemmas (`substNewPost_subst_result`).
- `Papers/arxiv_2306_02073/Equivariance.lean` — Allocation-ID permutations (`renameId`),
  finite-support ID sets, fresh allocation IDs (`exists_fresh_id`), and equivariance of
  syntax, heaps, and `dtype`.
- `Papers/arxiv_2306_02073/Semantics.lean` — Mutually inductive big-step operational
  semantics (`EvalExpr`, `EvalExprs`, `EvalCmd`, `EvalCtor`, `EvalCtorBases`, `EvalDtor`,
  `EvalDtorBases`, covering all 14 rules of Appendix A) and coinductive divergence
  (`DivSet := OrderHom.gfp (divStepHom prog)`, `DivExpr`, `DivCmd`, `DivCtor`, `DivDtor`,
  and call-guarded coinduction `DivGuarded`).
- `Papers/arxiv_2306_02073/SemanticsProps.lean` — Equivariance under allocation-ID
  renaming and invariance under stripping unused `Resource.alloc` tokens for both
  big-step termination and coinductive divergence.
- `Papers/arxiv_2306_02073/Assertions.lean` — Assertion satisfaction `Sat`, least-fixpoint
  predicate interpretation `predInterp := OrderHom.lfp (predStep prog)`, **Lemma 1**
  (`asn_mono`), heap monotonicity, substitution/renaming lemmas, assertion weakening
  `AsnWeaken`, and **Lemma 2** (`asnWeaken_sound`).
- `Papers/arxiv_2306_02073/HContext.lean` — Semantic validity (`ValidExpr`, `ValidCmd`,
  `ValidCtor`, `ValidDtor`) and **Lemma 3** (`hcontext_expr_sound`, `hcontext_cmd_sound`).
- `Papers/arxiv_2306_02073/Logic.lean` — Mutually inductive Hoare proof rules (`HoareExpr`,
  `HoareCmd`, `HoareCtor`, `HoareDtor`), behavioral subtyping (`SpecDerives`,
  `MethodRefines`, `DtorRefines`), and class/program correctness (`ClassCorrect`,
  `ProgramCorrect`).
- `Papers/arxiv_2306_02073/Soundness.lean` — Coinductive proof of **Lemma 4**
  (`main_soundness_lemma`), semantic soundness corollaries (`hoareExpr_sound`,
  `hoareCmd_sound`, `hoareCtor_sound`, `hoareDtor_sound`), and **Theorem 1** (`soundness`).
- `Papers/arxiv_2306_02073/Examples.lean` — Complete Section 4 multiple-inheritance
  example (`nodeProg`: classes `S`, `T`, `N : S, T`) verifying dynamic dispatch during
  construction, behavioral subtyping, abstract predicate families (`sdyn`/`tdyn`,
  `Sok`/`Tok`), and polymorphic deletion (`nodeProg_wellFormed`, `nodeProg_correct`,
  `nodeProg_safe`).
- `Papers/arxiv_2306_02073/Counterexamples.lean` — Compiling counterexample (`stuckProg`,
  `literal_soundness_false`, `stuckProg_not_programCorrect`) witnessing the need for the
  `C' ∉ bases(C)` guard on upward `ADyntype` and `ValidPtr`/`Downcast` guards in `dyn`
  satisfaction.
- `Papers/arxiv_2306_02073/CounterexamplesDtor.lean` — Compiling counterexample
  (`dtorPostProg`, `literal_dtor_post_unverifiable`, `literal_hdelete_unsound`) witnessing
  the missing `[o/this, C/θ]` substitution on destructor postconditions.

## Mapping to Source Paper

All line numbers refer to `main.tex` (`arXiv:2306.02073`).

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Lemma 1 (`main.tex:989-992`) | `Papers.arxiv_2306_02073.asn_mono` | Source: $I \subseteq I'$. Lean: `{prog : Program} {I I' : PredInterp} (hsub : I ⊆ I') {P : Asn} {h : Heap}`. Matches 1:1 with no extra binders. | Source: $(I, h \models P) \Rightarrow (I', h \models P)$. Lean: `Sat prog I h P → Sat prog I' h P`. Exact match. | `PredInterp`, `Heap := Multiset Resource`, `Asn`, `Sat` (`Assertions.lean`) | Monotonicity proved by structural induction on `P.depth`; `Sat` for `Asn.dyn` includes the clarified `ValidPtr`/`Downcast` side condition (see Formalization Notes). | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Lemma 2 Soundness of assertion weakening (`main.tex:1012-1014`) | `Papers.arxiv_2306_02073.asnWeaken_sound` | Source: $P \Rightarrow_a Q$ and $h \models P$ (under implicit program well-formedness). Lean: `{prog : Program} (hwf : prog.WellFormed) {P Q : Asn} (hw : AsnWeaken prog P Q) {h : Heap} (hs : Satisfies prog h P)`. | Source: $h \models Q$. Lean: `Satisfies prog h Q`. Exact match. | `Program.WellFormed`, `AsnWeaken`, `Satisfies`, `predInterp := OrderHom.lfp (predStep prog)` (`Assertions.lean`) | `AsnWeaken.dynTypeJoin` carries the clarified `C' ∉ b :: bs` guard; `Sat` for `Asn.dyn` carries `ValidPtr`/`Downcast`. Jointly inhabited on `nodeProg` (`Examples.lean`). | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Lemma 3 Soundness of `HContext` (`main.tex:1051-1054`) | `Papers.arxiv_2306_02073.hcontext_expr_sound`, `Papers.arxiv_2306_02073.hcontext_cmd_sound` | Source: $\models \{P\}\ e\ \{Q\}$ and $\forall v.\ \models \{Q[v/\mathrm{result}]\}\ K[v]\ \{R\}$ (both expression and command contexts $K_e, K_c$). Lean: `{prog : Program} {P Q R : Asn} {e : Expr} {K : ExprCtx / CmdCtx} (he : ValidExpr prog P e Q) (hK : ∀ v, ValidExpr/ValidCmd prog (Q.subst varResult (.val v)) (K.plug (.val v)) R)`. | Source: $\models \{P\}\ K[e]\ \{R\}$. Lean: `ValidExpr prog P (K.plug e) R` / `ValidCmd prog P (K.plug e) R`. Exact match split cleanly across `ExprCtx` and `CmdCtx`. | `ExprCtx`, `CmdCtx`, `ValidExpr`, `ValidCmd`, `DivGuarded` (`HContext.lean`, `Semantics.lean`) | Uses `DivGuarded` coinduction up to finite structural steps; preserves full framing over arbitrary `h_f : Heap`. Non-vacuous via `nodeProg`. | `FAITHFUL` |
| Assumption (`main.tex:1059-1062`) & Lemma 4 Main Soundness Lemma (`main.tex:1064-1081`) | `Papers.arxiv_2306_02073.main_soundness_lemma` (corollaries `hoareExpr_sound`, `hoareCmd_sound`, `hoareCtor_sound`, `hoareDtor_sound`) | Source: $\vdash \text{program correct}$, $h \models P$, plus each of the 4 Hoare judgments and non-termination in $h + h_\mathrm{f}$ satisfying postcondition. Lean: `{prog : Program} (hprog : ProgramCorrect prog) (h h_f : Heap) (P Q : Asn) (hp : Satisfies prog h P)`. | Source: 4-way conjunction concluding $h + h_\mathrm{f}, s\ \mathrm{div}$ for expressions, commands, constructors, and destructors. Lean: exact 4-way conjunction over `DivExpr`, `DivCmd`, `DivCtor`, `DivDtor`. | `ProgramCorrect`, `HoareExpr`/`Cmd`/`Ctor`/`Dtor`, `Eval*`, `Div*`, `Satisfies` (`Logic.lean`, `Semantics.lean`, `Soundness.lean`) | Proved by mutual coinduction via `RawSExt` closed under allocation-ID equivariance and unused-`alloc` stripping (`SemanticsProps.lean`). Applies the two Formalization Notes repairs. | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Theorem 1 Soundness (`main.tex:554-557`) | `Papers.arxiv_2306_02073.soundness` | Source: $\vdash \text{program correct}$. Lean: `{prog : Program} (hprog : ProgramCorrect prog)`. Matches 1:1 with zero extra binders. | Source: executing the main command in the empty heap either terminates or diverges. Lean: `(∃ h', EvalCmd prog 0 prog.main h') ∨ DivCmd prog 0 prog.main`. Exact match. | `ProgramCorrect`, `EvalCmd`, `DivCmd` (`Soundness.lean`) | Jointly non-vacuous on `nodeProg` (`nodeProg_correct`, `nodeProg_safe` in `Examples.lean`) and `dtorPostProg` (`dtorPostProg_correct` in `CounterexamplesDtor.lean`). | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Section 4 Example proof outline (`main.tex:559-603`) | `Papers.arxiv_2306_02073.nodeProg`, `nodeProg_wellFormed`, `nodeProg_correct`, `nodeProg_safe` | Concrete multiple-inheritance program with classes `S`, `T`, and `N : S, T`, fields `target`/`source`, abstract predicates `sdyn`/`tdyn`/`Sok`/`Tok`, dynamic dispatch during construction, and polymorphic deletion. | Verifies `nodeProg.WellFormed`, `ProgramCorrect nodeProg`, and `(∃ h', EvalCmd nodeProg 0 nodeProg.main h') ∨ DivCmd nodeProg 0 nodeProg.main`. | `nodeProg`, `clsS`, `clsT`, `clsN`, `ProgramCorrect`, `soundness` (`Examples.lean`) | Reproduces the behavioral subtyping derivation (`main.tex:566-601`), `ADyntype` split/join, `AMovePred`, `AMoveCted`, `APredDef`, upcast, and polymorphic `delete`. | `FAITHFUL` |

## Formalization Notes

During formalization of `main.tex` (`arXiv:2306.02073`), two
statement-level clarifications were required for Lemma 2, Lemma 4, and Theorem 1 to hold.
Both clarifications are minimal, preserve the intended verification discipline (including the
entire Section 4 multiple-inheritance example), and are backed by compiling counterexample
witnesses under standard Lean axioms.

### 1. Guarding upward `ADyntype` and `dyn` satisfaction (`main.tex:292, 300-308, 781`)

- **Source statement**: In `main.tex:292` and `main.tex:781`, assertion satisfaction for dynamic
  type tokens is stated as $I, h \models o \mathrel{:_{\mathrm{dyn}}} C' \iff \mathrm{dtype}(o, C') \subseteq h$
  without requiring $o$ to be a valid subobject pointer admitting a downcast to $C'$. In
  `main.tex:300-308`, the bidirectional rule `ADyntype`
  $$o \mathrel{:_{\mathrm{dyn}}} C' \Longleftrightarrow \Asterisk_{B \in \mathrm{bases}(C)} o_B \mathrel{:_{\mathrm{dyn}}} C' \quad (o \mathrel{:_{\mathrm{st}}} C,\ \mathrm{bases}(C) \neq \emptyset)$$
  places no side condition $C' \notin \mathrm{bases}(C)$ on the upward (join) direction
  (unlike `AMoveCted` and `AMovePred`, which require $C' \neq C''$).
- **Discrepancy witness**: In `Papers/arxiv_2306_02073/Counterexamples.lean`, the 2-class
  well-formed program `stuckProg` (classes `B` and `C : B`, where `C()` stores `this` into
  `((B*) this)->owner`, `~B()` reads `y := this->owner` and dynamically calls `y->loop()`,
  and `main` runs `let c := new C() in delete c`) exploits the unguarded upward `ADyntype`
  rule with $C = \texttt{C}$, $\mathrm{bases}(\texttt{C}) = [\texttt{B}]$, and $C' = \texttt{B}$
  to rewrite `dyn(x_B, B)` into `dyn(x, B)`. This lets `~B()` pass the literal proof system
  (`stuckProg_literalProgramCorrect`), even though executing `stuckProg.main` from the empty
  heap reaches `(.alloc id "C")->loop()` in a heap containing only `dyn(x_B, B)` and gets
  stuck (`stuckProg_no_eval`, `stuckProg_no_div`). Theorem
  `Papers.arxiv_2306_02073.literal_soundness_false` formally refutes literal Theorem 1
  under standard Lean axioms.
- **Clarified repair**: In `Assertions.lean`, `Sat` for `Asn.dyn` requires
  `ValidPtr prog o ∧ ∃ o', Downcast o C o'` (matching `Asn.pred` and `Asn.cted`, and
  ensuring the `ODynamicDispatch` downcast premise holds), and `AsnWeaken.dynTypeJoin`
  requires `C' ∉ b :: bs`. Under this repair, `asnWeaken_sound` (Lemma 2),
  `main_soundness_lemma` (Lemma 4), and `soundness` (Theorem 1) hold unconditionally,
  `nodeProg` verifies cleanly, and `stuckProg` is rejected
  (`Papers.arxiv_2306_02073.stuckProg_not_programCorrect`).

### 2. Substituting `[o/this, C/θ]` into destructor postconditions (`main.tex:411, 420, 527` vs. `462, 959`)

- **Source statement**: Behavioral subtyping for destructors (`main.tex:462, 959`) explicitly
  substitutes `[o/this, D/θ]` and `[o'/this, D/θ]` into both the precondition `P` and the
  postcondition `Q`. However, `HDestruct` (`main.tex:411`), `HDelete` (`main.tex:420`), and
  the destructor verification obligation `P_0 = Q` (`main.tex:527`) omit this substitution on
  the postcondition `Q`.
- **Discrepancy witness**: In `Papers/arxiv_2306_02073/CounterexamplesDtor.lean`, the 1-class
  well-formed program `dtorPostProg` (class `B` with `~B()` specified by `req dyn(this, θ)`
  and `ens (θ = "B")`, and `main = let b := new B() in delete b`) terminates cleanly
  (`dtorPostProg_terminates`). Under literal `P_0 = Q` (`main.tex:527`), the free variable `θ`
  makes `~B()` unverifiable (`Papers.arxiv_2306_02073.literal_dtor_post_unverifiable`).
  Conversely, combining substituted destructor verification (`main.tex:462, 959`) with literal
  unsubstituted `HDelete` (`main.tex:420`, modeled by `LiteralDeleteHoareCmd`) derives
  `{true} dtorPostProg.main {false}` for the terminating program `dtorPostProg`
  (`Papers.arxiv_2306_02073.literal_hdelete_unsound`), refuting Lemma 4.
- **Clarified repair**: In `Logic.lean`, `HoareDtor.destruct`, `HoareCmd.delete`, and
  `DtorCorrect` uniformly apply `substDtor o C` (or `substDtor o C'`) to `cls.dtor.ens`,
  matching `main.tex:462, 959`. Under this repair, `dtorPostProg` is accepted
  (`dtorPostProg_correct`) and Lemma 4 and Theorem 1 hold unconditionally.

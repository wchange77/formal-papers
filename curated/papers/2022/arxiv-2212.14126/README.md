# Modular Termination Verification with a Higher-Order Concurrent Separation Logic (`arXiv:2212.14126`)

Lean 4 (`v4.36.0`) formalization of Justus Fasse and Bart Jacobs, *"Modular termination verification with a higher-order concurrent separation logic (Intermediate report)"* (`arXiv:2212.14126`).

All definitions, lemmas, theorems, program-logic rules, concurrent-stack specifications, and end-to-end total-correctness witnesses are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2212_14126`. In addition to formalizing every numbered definition, lemma, theorem, and figure from the paper (with a compiling counterexample and sharp repair for the `Case` clause of Figure 7), this formalization also proves both results left admitted in the paper's companion Coq development: well-foundedness of the Dershowitz–Manna multiset order (Section 2.3.1, via Mathlib's `Multiset.wellFounded_isDershowitzMannaLT`) and the HoCAP specification for `stack_pop` (Chapter 4, Figure 14).

## Source & Attribution

- **Title**: *Modular termination verification with a higher-order concurrent separation logic (Intermediate report)*
- **Author(s)**: Justus Fasse, Bart Jacobs
- **Copyright**: Copyright © 2022 Justus Fasse, Bart Jacobs (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.14126 (`arXiv:2212.14126`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
| :--- | :--- |
| [Papers/arxiv_2212_14126.lean](Papers/arxiv_2212_14126/) | Root export umbrella re-exporting all submodules |
| [Syntax.lean](Papers/arxiv_2212_14126/Syntax.lean) | HeapLang^< AST (`Val`, `Expr` with `Burn` & `AtomicBlock`), substitution (`Cslib.HasSubstitution`), finite-domain `Heap`, `State` (Figure 1), `Cfg` (Definition 1), evaluation contexts (Figure 5, `Cslib.HasContext`) |
| [Semantics.lean](Papers/arxiv_2212_14126/Semantics.lean) | Deterministic `BigStep` semantics for `AtomicBlock` (Figure 4), small-step `HeadStep` (Figure 3), `PrimStep`, `TpStep`, `Cslib.LTS` integration, and `Diverges` (Definition 2) |
| [Termination.lean](Papers/arxiv_2212_14126/Termination.lean) | Dershowitz–Manna multiset order & well-foundedness (Figure 12), `SizeLT` (Figure 11), `pseudoSize` (Figure 6), repaired `nbUnprotectedApps` (Figure 7), burn checks (Figures 8–10), **Lemma 1**, **Lemma 2**, **Theorem 1**, and compiling Figure 7 `Case` counterexamples |
| [ResourceAlgebra.lean](Papers/arxiv_2212_14126/ResourceAlgebra.lean) | Step-indexed resource algebras (`Multiset`, `Auth`, `HeapFrag`, `OneShot`, `GhostMap`, `MaskRA`, composite `HeapLangRes`) |
| [Logic.lean](Papers/arxiv_2212_14126/Logic.lean) | Step-indexed separation logic (`IProp`), BI rules, Löb induction, **Figure 18** later commuting rules (`later_sep_equiv`, `later_exists_equiv`), fancy updates (`fupd`), and impredicative invariants |
| [WeakestPrecondition.lean](Papers/arxiv_2212_14126/WeakestPrecondition.lean) | Step-indexed weakest precondition (`wp`), structural rules (`wp_bind`, `wp_atomic`, `wp_frame_r`), **Lemma 3** (`wp_burn`), pure/impure WP rules, and `wp_atomicBlock` |
| [Adequacy.lean](Papers/arxiv_2212_14126/Adequacy.lean) | Iris-style adequacy (`wp_adequacy`) and combined safe-termination (`safe_termination_of_wp_and_enoughBurns`) |
| [Mailbox.lean](Papers/arxiv_2212_14126/Mailbox.lean) | Call-permission hierarchy (Figure 13), linked-list representation `isList`, helping mailbox invariant (`offerInv`, `mailboxInv`, `isMailbox`), and HoCAP specs (`mkMailbox_spec`, `mailboxPut_spec`, `mailboxGet_spec`) |
| [ConcurrentStack.lean](Papers/arxiv_2212_14126/ConcurrentStack.lean) | Modified stack invariant `stackInv` & `isStack` (Figure 15), `newStackVal` & `newStack_spec` (Figure 14), `wp_stack_register`, `pushInnerVal` & `pushInner_spec` (Figure 16), and `stackPushVal` & `stackPush_spec` (Figures 14 & 17) |
| [ConcurrentStackPop.lean](Papers/arxiv_2212_14126/ConcurrentStackPop.lean) | `popInnerVal`, `stackPopVal`, atomic empty/non-empty pop blocks, Löb-inductive `popInner_spec`, and **Figure 14** `stackPop_spec` |
| [ClientWitness.lean](Papers/arxiv_2212_14126/ClientWitness.lean) | End-to-end concrete HeapLang^< client witness (`stackClientExpr`, `stackClient_wp`, `stackClient_safe_termination`) allocating a stack, pushing `#42`, and popping `SOME #42` |

## Upstream Mathlib & Cslib Reuse

- `Mathlib.Data.Multiset.DershowitzManna` (`Multiset.IsDershowitzMannaLT`, `Multiset.wellFounded_isDershowitzMannaLT`): establishes well-foundedness of the one-step multiset order `Mult1` / `Mult` (Figure 12), discharging the admitted well-foundedness assumption noted in Section 2.3.1.
- `Cslib.Foundations.Semantics.LTS.Basic` (`Cslib.LTS`, `Cslib.LTS.OmegaExecution`): wraps the thread-pool transition relation `TpStep` as `heapLangLTS : Cslib.LTS Cfg (List Observation)` and proves equivalence between `Diverges` (Definition 2) and existence of a `Cslib.LTS.OmegaExecution` (`diverges_iff_exists_omegaExecution`).
- `Cslib.Foundations.Syntax.HasSubstitution` & `Cslib.Foundations.Syntax.Context`: equips `Expr` with `Cslib.HasSubstitution` (`subst`) and `Ectx` with `Cslib.HasContext` (`Ectx.fill`).

## Source-to-Lean Theorem & Definition Index

| Source Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2212_14126.*`) |
| :--- | :--- |
| Figure 1 (`main.tex:178–192`): HeapLang^< state with call permissions | `CP`, `Heap`, `State`, `State.burnCallPerm` |
| Figure 2 (`main.tex:240–277`): HeapLang^< syntax (`Burn`, `AtomicBlock`) | `BaseLit`, `UnOp`, `BinOp`, `Binder`, `Val`, `Expr` |
| Figure 3 (`main.tex:280–329`): Impure & pure head steps | `HeadStep`, `PrimStep`, `TpStep` |
| Figure 4 (`main.tex:332–379`): `AtomicBlock` big-step semantics | `BigStep`, `bigStep_deterministic`, `bigStep_dom_eq`, `bigStep_prophs_eq` |
| Figure 5 (`main.tex:381–427`): Evaluation contexts | `Ectx`, `NonEmptyEctx`, `Ectx.fill` |
| Definition 1 (`main.tex:436–438`): Configuration | `Cfg` |
| Figure 6 (`main.tex:460–472`): `pseudo_size` | `pseudoSize` |
| Figure 7 (`main.tex:474–491`): `nb_unprotected_apps` | `nbUnprotectedApps` (repaired; literal version `nbUnprotectedAppsLiteral`) |
| Figures 8–10 (`main.tex:493–533`): `enough_burns_{expr,val,heap,cfg}` | `enoughBurnsExpr`, `enoughBurnsVal`, `enoughBurnsHeap`, `enoughBurnsCfg` |
| Definition 2 (`main.tex:539–542`): Infinite execution (`div ρ`) | `Diverges`, `diverges_iff_exists_omegaExecution` |
| Lemma 1 (`main.tex:557–559`): Pseudo size decreases | `headStep_pseudoSize_lt`, `headStep_pseudoSize_add_efs_lt` |
| Figure 11 (`main.tex:576–585`): Lexicographic program measure | `SizeLT`, `wellFounded_sizeLT`, `cfgSize` |
| Figure 12 (`main.tex:590–596`): Multiset order `mult1` / `mult` | `Mult1`, `Mult`, `mult_iff_isDershowitzMannaLT`, `wellFounded_mult` |
| Theorem 1 (`main.tex:599–601`): No infinite executions | `no_infinite_executions` |
| Lemma 2 (`main.tex:604–611`): Steps decrease size & preserve enough burns | `tpStep_sizeLT_and_enoughBurns` |
| Section 2 & 3 (`main.tex:203–206`): Adequacy & total correctness | `wp_adequacy`, `safe_termination_of_wp_and_enoughBurns` |
| Lemma 3 (`main.tex:650–656`): Weakest precondition of `Burn` | `wp_burn`, `wp_burn_wand` |
| Section 3.2 (`main.tex:664–667`): `AtomicBlock` WP rule | `wp_atomicBlock` |
| Figure 13 (`main.tex:824–840`): Call-permission ordering | `cpMailboxStep`, `cpPut`, `cpTry`, `cpSuccess`, `stackOpPrev`, `stackOp` |
| Figure 14 (`main.tex:703–724`): HoCAP specs for `new_stack`, `stack_push`, `stack_pop` | `newStack_spec`, `stackPush_spec`, `stackPop_spec` |
| Figure 15 (`main.tex:726–741`): Modified stack invariant `stack_inv` & `is_stack` | `stackInvBody`, `stackInv`, `isStack`, `isStack_dup` |
| Figure 16 (`main.tex:842–890`): `push_inner` code & proof | `pushInnerVal`, `enoughBurnsVal_pushInner`, `pushInner_spec` |
| Figure 17 (`main.tex:893–907`): `push` (`stack_push`) code & proof | `stackPushVal`, `enoughBurnsVal_stackPush`, `stackPush_spec` |
| Figure 18 (`main.tex:933–947`): Later commuting rules (`LaterExists`, `LaterSep`) | `later_exists_equiv`, `later_sep_equiv` |
| End-to-end client witness (joint non-vacuity) | `stackClientExpr`, `enoughBurnsExpr_stackClient`, `stackClient_wp`, `stackClient_safe_termination` |

## Formalization Notes

1. **`Case` clause of `nb_unprotected_apps` (Figure 7, `main.tex:474–491`, `arXiv:2212.14126`)**:
   In the printed Figure 7 definition of `nb_unprotected_apps`, `Case e e₁ e₂` returns `nb_unprotected_apps e + nb_unprotected_apps e₁ + nb_unprotected_apps e₂` without adding `1`, even though the `Case` reduction rule (HeapLang `CaseLS` / `CaseRS`) reduces `Case (Inl v) e₁ e₂` to `App e₁ v` (creating a fresh `App` node). Under the literal printed clause (`nbUnprotectedAppsLiteral`), the burn-free recursive closure
   `literalLoopFun := rec f(x) = Case (Inl #()) f #()`
   satisfies `enoughBurnsCfgLiteral literalLoopCfg0` (`counterexample_literal_enoughBurnsCfg`), increases `nbUnprotectedAppsLiteral` from `0` to `1` on the `CaseLS` step (`counterexample_literal_lemma2_false`), and loops indefinitely (`counterexample_literal_diverges`), falsifying the literal reading of Lemma 2 and Theorem 1 (`counterexample_literal_theorem1_false`). Adding `+ 1` to the `Case` branch of `nbUnprotectedApps` (`1 + nbUnprotectedApps e + nbUnprotectedApps e₁ + nbUnprotectedApps e₂`) is the sharp repair: under this repaired definition, Lemma 1 (`headStep_pseudoSize_lt`), Lemma 2 (`tpStep_sizeLT_and_enoughBurns`), and Theorem 1 (`no_infinite_executions`) all hold unconditionally.

2. **Minor typographical notes in figures (`arXiv:2212.14126`)**:
   - **Figure 4 (`main.tex:332–379`)**: The `Burn` big-step rule omits the side condition `0 ≤ n` (which is present in the small-step `Burn` rule of Figure 3 and Lemma 3), and Figure 4 elides pure `If`/`Pair`/`Fst`/`Snd`/`Inl`/`Inr` big-step rules that are used inside `AtomicBlock` in Chapter 4 (Figure 16). `BigStep` in `Semantics.lean` includes `0 ≤ n` and these standard pure constructors, and proves determinism (`bigStep_deterministic`).
   - **Figure 8 (`main.tex:493–514`) & Figure 10 (`main.tex:525–533`)**: The recursive closure case of Figure 8 prints `enough_burns_expr e = 0` where `nb_unprotected_apps e = 0` is meant (as explained in Section 2.3.1, `main.tex:566`), and Figure 10 prints `enough_burns_cfg ρ.state.heap` where `enough_burns_heap ρ.state` (Figure 9) is meant. `Termination.lean` formalizes the intended definitions.
   - **Figure 16 (`main.tex:842–890`) & Figure 17 (`main.tex:893–907`)**: As noted in Section 6.2 (`main.tex:981`), Figure 16 omits trivial `burn` instructions around `let:`/`;;` desugaring applications, and Figure 17 binds the stack parameter as `"p"` on line 895 while passing `"s"` on line 900. `ConcurrentStack.lean` and `ConcurrentStackPop.lean` include all required `burnZeroE` steps so `enoughBurnsVal = true` holds by `rfl` on every function value, and consistently bind `"s"` in `stackPushVal` and `stackPopVal`.

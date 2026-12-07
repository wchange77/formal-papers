# A Framework for the Automated Verification of Algebraic Effects and Handlers

Lean 4 formalization of Tiago Soares and Mário Pereira, *A Framework for the Automated Verification of Algebraic Effects and Handlers (extended version)* (`arXiv:2302.01265v1`).

This package formalizes the paper's protocol-based verification methodology for stateful algebraic effects and one-shot deep handlers, proves general soundness of the defunctionalized continuation verification conditions under standard Lean axioms, formalizes the complete Appendix A Cameleer-to-WhyML translation scheme (Figures 3–9) with unmodified-reference frame soundness, verifies the Section 2 mutable-reference (`Get`/`Set`) and Sections 3–4 `XCHG` case studies (all five WhyML verification conditions), and verifies the Section 5 / Figure 2 effectful Koda–Ruskey forest-coloring algorithm together with its exact 1-bit Gray-code enumeration theorem.

## Source & Attribution

- **Title**: *A Framework for the Automated Verification of Algebraic Effects and Handlers (extended version)*
- **Author(s)**: Tiago Soares, Mário Pereira
- **Copyright**: Copyright © 2023 Tiago Soares, Mário Pereira (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.01265 (`arXiv:2302.01265v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Libraries Reused

This formalization builds directly on canonical upstream carriers rather than reimplementing free monads, state transitions, or inference systems:

- **`Cslib.Foundations.Control.Monad.Free`** (`Cslib.FreeM`, `Cslib.FreeM.StateF`, `Cslib.FreeM.FreeState`, `Cslib.FreeM.foldFreeM`): stateful algebraic-effect computation trees (`EffComp`), deep-handler execution (`handleDeep`), Section 2 `create_env` equivalence with `FreeState.run'`, `FreeState.run`, and `FreeState.toStateM`, and Koda–Ruskey trace collection (`collectWith`).
- **`Cslib.Foundations.Logic.InferenceSystem.Defs`** (`Cslib.Logic.InferenceSystem`): formal registration of the 16-rule Appendix A Figure 9 translation system (`CameleerTransSystem`).
- **`CslibFrontier.DataStructure.StateTransition`** (`Cslib.DataStructure.StateTransitionSpec`, `Cslib.DataStructure.StateTransitionSpec.Hoare`): exact semantic equivalence between client protocol verification (`ClientWP` / `ClientVerifies`) and `StateTransitionSpec.Hoare`.

## Modules & Main Results

All declarations live under `namespace Papers.arxiv_2302_01265` and are re-exported by `Papers/arxiv_2302_01265.lean`.

| Module | Paper Coverage (`main.tex`) | Key Definitions & Theorems |
| :--- | :--- | :--- |
| `Defs.lean` | §§2–4 (`main.tex:443–965`) | `StateEff`, `EffComp`, `Protocol`, `Protocol.withFrame`, `ClientWP`, `ClientVerifies`, `Protocol.toStateTransitionSpec`, `DeepHandler`, `runBranch`, `handleDeep`, `ContSpec`, `BranchVerifies`, `handlerContSpec`, `DeepHandlerVerifies` |
| `Soundness.lean` | §§3–4 (`main.tex:552–965`) | `clientWP_iff_stateTransitionHoare`, `clientVerifies_iff_stateTransitionHoare`, `runBranch_sound`, `handleDeep_wp_sound`, `deepHandler_soundness`, `deepHandler_soundness_closed`, `deepHandler_soundness_with_frame`, `double_continue_fails_branchVerifies`, `double_continue_runtime_error`, `protocol_post_violation_breaks_handler_inv`, `nonTailResumptive_soundness_witness`, `aborting_handler_soundness_witness` |
| `Translation.lean` | Appendix A, Figs. 3–9 (`main.tex:1187–1404`) | `translateEffTy` ($\mathcal{T}$, Fig. 5), `unmodifiedState` ($\mathcal{O}$, Fig. 4), `combineTerms` ($\mathcal{S}$, Fig. 7), `translateProtocol` ($\mathcal{P}$, Fig. 8), `DefunTranslation` ($\mathcal{D}$, Fig. 6), `translateHandler` ($\mathcal{H}$, Fig. 3), `TransClause` / `TransExpr` / `TransDecl` (Fig. 9), `CameleerTransSystem`, `transExpr_refEnv_monotone`, `evalStoreStep_preserves_unmodified`, `evalStoreStep_unmodifiedState_holds`, `transDecl_effect_recorded`, `handlerTranslation_frame_soundness`, `transDecl_xchg_derivation` |
| `Examples.lean` | §§2–4 (`main.tex:443–965`) | `incComp`, `createEnvHandler`, `createEnvWithState`, `createEnvHandler_eq_freeState_run'`, `createEnvWithState_eq_freeState_run`, `createEnvWithState_eq_toStateM`, `incComp_spec`, `getSetProtocol`, `incEffClient_verifies`, `getSetServer_verifies`, `getSetServer_correct`, `XchgEff`, `xchgProtocol`, `xchgClient`, `xchgDoubleClient`, `xchgServerHandler`, `xchg_client_vc`, `xchg_client_hoare`, `xchg_double_client_verifies`, `xchg_server_vc1_normal`, `xchg_server_vc2_vc3_vc4_effect`, `xchg_server_verifies`, `xchg_server_soundness`, `xchg_server_eval`, `xchg_l942_literal_post_refuted`, `xchg_l942_repaired_post_verifies` |
| `KodaRuskey.lean` | §5, Fig. 2 (`main.tex:1038–1105`) | `Color`, `Forest`, `Bits`, `memForest`, `memStack`, `disjointForest`, `disjointStack`, `validNumsForest`, `coloringCount`, `evenForest`, `evenForest_eq_decide_mod_two`, `whiteForest`, `finalForest`, `anyForest`, `validColoring`, `unchanged`, `inverse`, `inverse_trans_unchanged`, `YieldEff`, `yieldHandler`, `enumEff`, `kodaRuskey`, `yieldProtocol`, `enumPost`, `enumEff_verifies`, `kodaRuskey_verifies`, `kodaRuskey_l1068_literal_requires_refuted` |
| `KodaRuskeyGray.lean` | §5, Fig. 2 (`main.tex:1038–1105`) | `collectWith`, `collectYields`, `DifferAtOneOn`, `IsGrayChainOn`, `collectWith_handleDeep_yieldHandler`, `collectWith_enumEff_ok`, `collectWith_of_clientWP`, `collectYields_all_yield_pre`, `kodaRuskey_enumerates_gray_code`, `sampleBranchingForest`, `kodaRuskey_nonvacuity_witness` |

## Formalization Notes

### Case-Study Specification Repairs

Two printed specification clauses in the source listings of `arXiv:2302.01265v1` differ from the paper's general translation rules and intended invariants; both are repaired cleanly in the formalization and accompanied by compiling counterexamples under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Section 4.4 `XCHG` continuation postcondition listing (`main.tex:940–942`, `arXiv:2302.01265v1`)**:
   - The printed WhyML listing for the `XCHG` server writes `post k reply old_state state result <-> state._p = 3 && result = init_p` (`main.tex:942`), whereas the handler invariant in `main.tex:928` (and the general Figure 3 translation rule $\mathcal{H}$) specifies `try_ensures !p = old !p && result = 42`, yielding `state._p = init_p && result = 42`.
   - `Papers.arxiv_2302_01265.xchg_l942_literal_post_refuted` proves (on `initP = 0, effP = 17, n = 42`) that Server VC 4 fails under the literal `main.tex:942` postcondition (`xchgLiteralL942ContSpec`).
   - `Papers.arxiv_2302_01265.xchg_l942_repaired_post_verifies`, `Papers.arxiv_2302_01265.xchg_server_verifies`, and `Papers.arxiv_2302_01265.xchg_server_soundness` prove all five `XCHG` verification conditions and operational soundness under the repaired Figure 3 formula.

2. **Section 5 / Figure 2 `protocol Yield` frame guard (`main.tex:1066–1070`, `arXiv:2302.01265v1`)**:
   - The `requires` clause of `protocol Yield` in Figure 2 (`main.tex:1067–1068`) prints `forall i. not mem_stack i baton -> bits[i] = old bits[i]`, omitting the conjunct `not mem_forest i f &&` that appears in `enum_eff`'s `ensures` clause immediately above (`main.tex:1061`). Because `enum_eff` flips nodes inside `f` between consecutive `Yield` operations, indices `i` with `mem_forest i f` and `not mem_stack i baton` do change from their entry value `old bits[i]`.
   - `Papers.arxiv_2302_01265.kodaRuskey_l1068_literal_requires_refuted` proves on the valid 1-node forest `N 0 E E`, `baton = []`, and `bits₀ = #[White]` (satisfying all three `enum_eff` preconditions: `validNumsForest`, `disjointStack`, and `whiteForest`) that `enumEff` fails `ClientWP` under the literal `main.tex:1068` precondition (`yieldProtocolLiteralL1068`) at the second `Yield`.
   - Adding the missing guard `¬ memForest i f → ¬ memStack i baton → bitAt bits i = bitAt oldBits i` in `yieldProtocol` restores complete verification of `enum_eff` (`Papers.arxiv_2302_01265.enumEff_verifies`), `koda_ruskey` (`Papers.arxiv_2302_01265.kodaRuskey_verifies`), and the full Gray-code enumeration theorem (`Papers.arxiv_2302_01265.kodaRuskey_enumerates_gray_code`, witnessed concretely on a 3-node branching forest by `Papers.arxiv_2302_01265.kodaRuskey_nonvacuity_witness`).

### Appendix A Translation-Rule Normalizations (`Papers/arxiv_2302_01265/Translation.lean`)

In formalizing the Appendix A Cameleer-to-WhyML translation scheme (Figures 3–9), `Translation.lean` normalizes several minor printing typos and binder/environment slips in the paper's inference rules so that the translation is well-scoped, monotone in the modified-reference environment, and aligned with the Section 4.4 `XCHG` translation and Figure 8 protocol signatures:

1. **Figure 3 handler translation `translateHandler` (`main.tex:1200–1204`)**:
   - The `ensures` clause for `gen_k` in Figure 3 prints `forall arg state. pre result arg state <-> E_post arg eff_state state result` (`main.tex:1203`), where `result` is the continuation being generated (of type `continuation (π₂(Σ(E_n))) τ`) and `arg` is the reply argument passed to `continue`, swapping the argument/reply binders expected by Figure 8's `post_E (arg : π₁(Σ(E))) (old_state : state) (state : S_τ) (reply : π₂(Σ(E)))`.
   - `Papers.arxiv_2302_01265.translateHandler` normalizes this predicate application to `post_<E>(x̄, eff_state, state, reply)`, passing the pattern-bound effect arguments `x̄` from `| E_n x̄ ->` as the first argument and the universally quantified `reply` as the last argument.

2. **Figure 5 effect-type translation `translateEffTy` (`main.tex:1229–1237`)**:
   - The second and third clauses of Figure 5 repeat the heading `\mathcal{T}(\tau_1 \to \tau_2 \to \tau_3) =` above the intended base cases `\mathcal{T}(\tau_1 \to \tau_2) = (\tau_1, \tau_2)` (`main.tex:1233`) and `\mathcal{T}(\tau) = (\mathtt{unit}, \tau)` (`main.tex:1236`). `Papers.arxiv_2302_01265.translateEffTy` implements the intended three-case recursive definition.

3. **Figure 9 printing omissions in `TransExpr` (`(TAppDefun)`, `(TTry)`, `(TSeq)`)**:
   - **`(TAppDefun)` (`main.tex:1336`)**: The conclusion prints `apply e_0 (e_2, e_3, ..., e_n)`, omitting the first argument `e_1` and the translation subscript `t` on the subexpressions. `TransExpr` normalizes this to `apply e_{0t} (e_{1t}, ..., e_{nt})`.
   - **`(TTry)` (`main.tex:1350`)**: The premise prints `0 < i ≤ n` (omitting `i = 0`, i.e., the try-body `e_0`), omits `e_{0t}` and the `t`-subscripts on `\overline{e_t}` in `\mathcal{H}`, and outputs `\mu_n` while passing `S_{vars} \setminus \mu_{n+1}` to `\mathcal{O}`. `TransExpr` normalizes `(TTry)` to translate `e_0` together with all handler branches (`0 ≤ i ≤ n`), pass `e_{0t}` and `\overline{e_t}` to `translateHandler`, and return the final threaded modified-reference set `\mu_{n+1}` consistently in both `unmodifiedState` and the judgment output.
   - **`(TSeq)` (`main.tex:1369`)**: The conclusion prints the untranslated `e_1 ; e_2` on the right-hand side instead of `e_{1t} ; e_{2t}`. `TransExpr` normalizes the conclusion to `e_{1t} ; e_{2t}`.

4. **Figure 9 `(TLetIn)` reference-environment threading (`TransExpr.tLetIn`, `main.tex:1377`)**:
   - When defining a local function (`\bar{x} \neq \epsilon`, i.e. `xs ≠ []`), `(TLetIn)` translates `e_1` starting from `\emptyset` to compute its body's modified references `\mu'` (`\mu_1`) for `\Delta' = \Delta[f \mapsto \mu']`, because defining `f` does not execute `e_1` yet. However, the printed premise for `e_2` (`main.tex:1377`) threads `\mu'` into `e_2` unconditionally, which drops the incoming `env.refEnv` and attributes `f`'s body effects before `f` is called.
   - `Papers.arxiv_2302_01265.TransExpr.tLetIn` normalizes this by keeping `env.refEnv` (rather than `\mu_1`) as the input reference environment for `e_2` when `xs ≠ []` (while threading `\mu_1` into `e_2` when `xs = []`, where `e_1` is evaluated immediately). This preserves modified-reference monotonicity (`Papers.arxiv_2302_01265.transExpr_refEnv_monotone`) and ensures `f`'s modified references are recorded only when `f` is actually applied via `(TApp)`.

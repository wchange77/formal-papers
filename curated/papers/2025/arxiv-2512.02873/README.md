# Symbolic ω-Automata with Obligations (`arXiv:2512.02873v1`)

Lean 4 formalization of Luca Di Stefano, *Symbolic ω-Automata with Obligations* (`arXiv:2512.02873v1`),
covering Sections 2–4 and Appendix A under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s.

All declarations live inside `namespace Papers.arxiv_2512_02873` and are re-exported by
[`Papers/arxiv_2512_02873.lean`](Papers/arxiv_2512_02873/).

## Source & Attribution

- **Title**: *Symbolic ω-Automata with Obligations*
- **Author(s)**: Luca Di Stefano
- **Copyright**: Copyright © 2025 Luca Di Stefano (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.02873v1 (`arXiv:2512.02873v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Scope |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2512_02873/Defs.lean) | Multi-sorted `Theory` and `Theory.ofFirstOrder` bridge, `Obligation` (product, overlap guard, list product), `EmersonLei` acceptance conditions, `ObligationAutomaton`, `ωAcceptor` instance, `stripObligations`, `prod`, `sum`, `sumEL` |
| [`Operations.lean`](Papers/arxiv_2512_02873/Operations.lean) | Non-commutativity of obligation products, Theorem 1 (product intersection, `language_prod_eq_inf`), sum theorems & `Fin` counterexample, Theorem 1 (obligation stripping, `thm_fragment_existential`), universal branching (`UniversalObligationAutomaton`, `RunDAG`, `AlternatingRun`), literal-"iff" universal counterexample, repaired universal Theorem 1 (obligation stripping) |
| [`Expressiveness.lean`](Papers/arxiv_2512_02873/Expressiveness.lean) | LIA over `ℤ` via `FirstOrder.Language`, Figure 1(b) incrementing automaton, Theorem 2 (`thm_finite`, including alternating symbolic separation and non-ω-regularity), Figures 1(a), 1(c), 2(a), 2(b), and 6 |
| [`NegativeObligations.lean`](Papers/arxiv_2512_02873/NegativeObligations.lean) | Appendix A `NegObligation` and `NegObligationAutomaton`, proofs of both Appendix A conjectures (`language_prod_eq_inf`, `thm_fragment`), Figure 5 negative-obligation complement |
| [`HOApp.lean`](Papers/arxiv_2512_02873/HOApp.lean) | Section 3 `HOApp` types & subtyping, Table 1 AST, Table 2 typing rules, Table 3 semantics & type soundness, multi-sorted `hoappTheory`, LTL `assume`/`guarantee` semantics, Section 4 VMT-LIB reduction, Section 3.5 / Figure 4 arbiter |

## Formalized Results

Note on compiled theorem numbering: in the source preprint (`main.tex`), the product-intersection theorem (`thmrep`, `main.tex:379-429`) and the obligation-stripping theorem (`thm`, `main.tex:498-521`) both compile as **Theorem 1** due to separate LaTeX counters, and the finite-automaton expressiveness theorem (`main.tex:523-574`) compiles as **Theorem 2**.

| Source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2512_02873.*`) | Notes |
| :--- | :--- | :--- |
| §2.1–§2.2 Theories, obligations, Emerson-Lei automata (`main.tex:207-315`) | `Theory`, `Theory.ofFirstOrder`, `Obligation`, `EmersonLei`, `ObligationAutomaton`, `ObligationAutomaton.instOmegaAcceptor` | Reuses `Cslib.ωSequence`, `Cslib.ωLanguage`, `Cslib.Automata.ωAcceptor`, `Mathlib`'s `FirstOrder.Language` |
| §2.3 Obligation product & non-commutativity (`main.tex:319-346`) | `Obligation.prod_semantics`, `Obligation.prod_semantically_comm`, `oblProd_not_comm_syntactic` | Proves exact guard+obligation semantics, semantic commutativity, and syntactic non-commutativity |
| **Theorem 1** (product intersection, §2, `main.tex:379-429`) | `ObligationAutomaton.language_prod_eq_inf` | Generalized from Büchi to arbitrary Emerson-Lei acceptance conditions |
| §2.3 Automaton sum (`main.tex:373-376`, `1132`) | `ObligationAutomaton.language_sum_eq_sup_of_isPositiveInf`, `ObligationAutomaton.language_sum_assume_guarantee`, `ObligationAutomaton.language_sumEL_eq_sup`, `ObligationAutomaton.sum_fin_counterexample` | Covers positive-`Inf` / Büchi sums, `B(¬α) ⊕ (A ⊗ B(φ))`, gated `sumEL`, and `Fin` subtlety |
| §2.4 Universal branching (`main.tex:432-485`) | `UniversalObligationAutomaton`, `ValidArc`, `validArc_iff_list_form`, `RunDAG`, `AlternatingRun`, `ObligationAutomaton.languageExistentialDAG_toUniversal`, `ObligationAutomaton.languageAlt_toUniversal` | Exact list-form arc characterization and existential-automaton embeddings |
| **Theorem 1** (obligation stripping, §2, `main.tex:498-521`) | `ObligationAutomaton.thm_fragment_existential`, `UniversalObligationAutomaton.universal_existentialDAG_fragment`, `UniversalObligationAutomaton.universal_alternating_fragment`, `UniversalObligationAutomaton.universal_iff_fragment_counterexample` | Unconditional for existential, existential-DAG, and alternating run-tree semantics; see Formalization Notes for literal "iff" DAG semantics |
| **Theorem 2** (strict expressiveness over LIA, §2, `main.tex:523-574`) | `incrementingAutomaton_language`, `no_finite_symbolic_recognizes_incrementing`, `no_finite_symbolic_alt_recognizes_incrementing`, `incrementingLang_not_omegaRegular`, `thm_finite` | Strictly separates finite obligation automata over LIA from finite (existential and alternating) symbolic ω-automata and `Cslib.ωLanguage.IsRegular` |
| Fig. 1(a) Infinite symbolic counter (`main.tex:576-589`) | `infiniteCounterAutomaton`, `infiniteCounterAutomaton_isSymbolic`, `infiniteCounterAutomaton_language` | Exact recognition of `incrementingLang` via infinitely many states `ℤ` |
| Fig. 1(c), Fig. 2(a)–(b), Fig. 6 (`main.tex:596-650`, `1465-1495`) | `incrementingComplAutomaton_proj_language`, `nonceComplAutomaton_proj_language`, `nonceUniversalTree_iff_injective` | Exact `x`-projections for auxiliary-variable automata and branch-local universal tree for `L_nonce` |
| §3.2–§3.3 `HOApp` syntax, subtyping, Tables 1–3 (`main.tex:879-1106`) | `HOAppType`, `instPartialOrderHOAppType`, `typeMax_eq_ite`, `HOAppExpr`, `HasType`, `HasTypeAssign`, `assign_subsumption_leak`, `evalVal`, `hasType_sound`, `hoappTheory` | Full typing judgement, denotational semantics, type soundness, and multi-sorted `Theory` instance |
| §3.4 `assume`/`guarantee` semantics (`main.tex:1109-1134`) | `evalLTL`, `evalLTL_of_hasType_bool`, `hoapp_guarantee_language`, `hoapp_assume_guarantee_language`, `hoapp_assume_guarantee_nonvacuous` | Exact language identities plus concrete non-vacuity witness on the arbiter |
| §3.5 / Fig. 4 Simple arbiter (`main.tex:1156-1194`) | `arbiterAutomaton`, `arbiterAutomaton_sink_unaccepting`, `arbiterAutomaton_nonempty` | Proves sink `s₂` is never visited by any accepting run and exhibits a concrete periodic accepting run |
| §4 VMT-LIB Emerson-Lei-to-LTL reduction (`main.tex:1346-1353`) | `emersonLeiToLTL`, `hasType_emersonLeiToLTL`, `emersonLei_satisfies_iff_evalLTL`, `emptiness_iff_vmt_model_check` | Exact equivalence between obligation-automaton emptiness and LTL model checking of `¬φ_Acc` |
| Appendix A Negative obligations & Fig. 5 (`main.tex:1402-1463`) | `NegObligation`, `NegObligationAutomaton`, `NegObligationAutomaton.language_prod_eq_inf`, `NegObligationAutomaton.thm_fragment`, `negOblIncrementingComplAutomaton_language` | Proves both Appendix A conjectures (product intersection and symbolic over-approximation) and verifies Fig. 5 directly over `x` |

## Formalization Notes

1. **Universal branching semantics and Theorem 1 (obligation stripping, `main.tex:457, 498-521`):**
   Section 2.4 defines a run DAG of a universal-branching obligation automaton by stating that an arc
   `((q, i), (q', i + 1))` belongs to the DAG *"if and only if"* there exists an enabled transition
   from `q` to `q'` whose guard and obligation hold (`main.tex:457`), while accepting a word when
   every branch in the run DAG is accepting. Under this literal "if and only if" reading
   (`UniversalObligationAutomaton.languageLiteralDAG`), stripping obligations from `A` to obtain
   `Â` can unblock a previously obligation-blocked non-accepting edge, causing a word accepted by `A`
   to acquire a new rejecting branch in `Â`. This is witnessed under all standing hypotheses (finite
   nonempty states, nonempty acceptance sets, Büchi acceptance) by the 2-state, 3-edge automaton in
   `UniversalObligationAutomaton.universal_iff_fragment_counterexample`, showing
   `¬ (A.languageLiteralDAG ≤ A.stripObligations.languageLiteralDAG)`. Replacing the literal
   "if and only if" condition with either existential-DAG ("only if") run semantics
   (`UniversalObligationAutomaton.languageExistentialDAG`) or standard alternating run-tree semantics
   (`UniversalObligationAutomaton.languageAlt`) restores Theorem 1 (obligation stripping) unconditionally
   (`UniversalObligationAutomaton.universal_existentialDAG_fragment` and
   `UniversalObligationAutomaton.universal_alternating_fragment`) and embeds existential obligation
   automata faithfully (`ObligationAutomaton.languageExistentialDAG_toUniversal` and
   `ObligationAutomaton.languageAlt_toUniversal`).

2. **Automaton sum with `Fin` acceptance conditions (`main.tex:373-376, 1132`):**
   For the disjoint-union sum `A₁ ⊕ A₂` with combined acceptance `Acc₁ ∨ Acc₂`, any run stays
   entirely inside either `A₁` or `A₂` and therefore never visits the other summand's acceptance
   sets. Whenever neither summand's acceptance condition holds on the empty acceptance trace — in
   particular for Büchi and all positive-`Inf` conditions (`EmersonLei.IsPositiveInf`), and for the
   `HOApp` assume-guarantee construction `B(¬α) ⊕ (A ⊗ B(φ))` with arbitrary Emerson-Lei `A` —
   disjoint union satisfies `ℒ(A₁ ⊕ A₂) = ℒ(A₁) ∪ ℒ(A₂)`
   (`ObligationAutomaton.language_sum_eq_sup_of_not_empty`,
   `ObligationAutomaton.language_sum_eq_sup_of_isPositiveInf`, and
   `ObligationAutomaton.language_sum_assume_guarantee`). When a summand contains a `Fin(k)` clause
   that holds vacuously on runs staying in the opposite component, the ungated formula `Acc₁ ∨ Acc₂`
   can accept strictly more words, as witnessed by `ObligationAutomaton.sum_fin_counterexample`.
   The gated variant `ObligationAutomaton.sumEL` (adding a component-indicator `Inf` guard to each
   disjunct) yields `ℒ(A₁ ⊕_EL A₂) = ℒ(A₁) ∪ ℒ(A₂)` for all Emerson-Lei conditions
   (`ObligationAutomaton.language_sumEL_eq_sup`).

3. **Assignment typing rule in Table 2 (`main.tex:1007, 1046`):**
   Table 2 writes the assignment rule as `lhs : τ, e : τ ⊢ lhs := e : ◇` alongside general
   subtyping subsumption `int ≤ real` and `bool ≤ ltl_t`. As witnessed by `assign_subsumption_leak`,
   applying subsumption to `lhs` would allow assigning a `real` literal to an `int` variable or an
   `ltl_t` formula to a `bool` variable. `HasTypeAssign` therefore requires `HasType Γ e (Γ x).toHOAppType`
   (matching the declared type of `lhs` without subsuming `lhs`, while still permitting `int ≤ real`
   subsumption on `e`), which makes Table 2 sound with respect to Table 3 (`hasType_sound`).

4. **Auxiliary variable `y` in Figures 1(c), 2(a), 2(b), and 6 (`main.tex:596-650, 1465-1495`):**
   Figures 1(c) and 2(a) introduce a second integer variable `y` to guess a violation index or a
   repeated value; projecting their languages onto `x` (`projX`) yields `incrementingLangᶜ` and
   `nonceLangᶜ` respectively (`incrementingComplAutomaton_proj_language`,
   `nonceComplAutomaton_proj_language`). Figure 2(b) and Figure 6 scope `y` branch-locally in the
   universal execution tree (`nonceUniversalTree_iff_injective`), whereas Appendix A Figure 5
   recognizes `incrementingLangᶜ` directly over `x` alone via negative obligations
   (`negOblIncrementingComplAutomaton_language`).

## Upstream Library Reuse

- **`Cslib`**: `Cslib.ωSequence` (`ωSequence.drop`, `ωSequence.tail`, `ωSequence.drop_drop`,
  `ωSequence.get_drop`), `Cslib.ωLanguage` (`ωLanguage.mem_ext`, `ωLanguage.notMem_bot`,
  `ωLanguage.IsRegular`, `ωLanguage.isRegular_iff`), `Cslib.Automata.ωAcceptor`, and
  `Cslib.Automata.NA.Buchi` (`NA.Buchi.language`).
- **`Mathlib`**: `FirstOrder.Language` (`Term`, `Formula`, `Term.realize`, `Formula.Realize`,
  `Language.Structure`), `Filter` (`atTop`, `frequently_atTop`, `eventually_atTop`),
  `Set.Infinite` / `Set.Finite`, `Fintype`, `PartialOrder`, and `ℝ` (`Mathlib.Basic.Real.Basic`).

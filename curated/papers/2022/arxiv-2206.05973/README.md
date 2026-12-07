# A Sahlqvist-style Correspondence Theorem for Linear-time Temporal Logic

Lean 4 formalization of Rui Li and Francesco Belardinelli, *A Sahlqvist-style Correspondence Theorem for Linear-time Temporal Logic* (`arXiv:2206.05973`). Every compiled definition, lemma, theorem, corollary, and example in the source paper is formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with three statement-level discrepancies clarified via compiling counterexamples and sharp repairs in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *A Sahlqvist-style Correspondence Theorem for Linear-time Temporal Logic*
- **Author(s)**: Rui Li, Francesco Belardinelli
- **Copyright**: Copyright © 2022 Rui Li, Francesco Belardinelli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.05973 (`arXiv:2206.05973`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper defines a Sahlqvist fragment for Linear-time Temporal Logic (`LTL`) by passing through an auxiliary temporal language `LTL'` equipped with explicit path-indexed bounded always operators $\widehat{G}_{s,s'}$ and existential path quantifiers $F_x$. Over path frames `(Path T, S, ≤, <)` induced by a transition system `T = (S, →)`, the formalization builds on:

- `Cslib.ωSequence` (`Cslib.Foundations.Data.OmegaSequence`) for infinite paths in a transition system;
- `FirstOrder.Language`, `FirstOrder.Language.Term`, `FirstOrder.Language.BoundedFormula`, and `FirstOrder.Language.Formula` (`Mathlib.ModelTheory`) for the first-order path-frame language `{S, ≤, <}` and model language `{S, ≤, <} ∪ {Q_q}`;
- `Cslib.Logic.SO.Formula` and `Cslib.Logic.ESO.varLanguage` (`CslibFrontier.Logics.SecondOrder`) for the second-order standard translation $\forall Q_1 \dots \forall Q_k \, ST_w(\phi)$ and second-order local correspondence.

All declarations live in `namespace Papers.arxiv_2206_05973` and are re-exported by `Papers/arxiv_2206_05973.lean`.

## Modules

| Module | Summary |
| :--- | :--- |
| `Papers.arxiv_2206_05973.Defs` | Transition systems, seriality, infinite paths (`Cslib.ωSequence`), subpath relations `≤`/`<` and successor `S`, first-order languages `pathLang`/`modelLang`, `LTL` and De Bruijn-indexed `LTL'` syntax/semantics, and the translation `τ : LTL → LTL'`. |
| `Papers.arxiv_2206_05973.StandardTranslation` | First-order standard translation `ST`, second-order standard translation (`Cslib.Logic.SO.Formula`), local correspondence, the Section 2.3 second-order correspondence lemma, and the counterexample separating state-lifted from path-based assignments. |
| `Papers.arxiv_2206_05973.Sahlqvist` | `LTL'` boxed formulas, accessibility relations $R_{\boxplus^n}$ and their first-order definitions, Boxed Formulas Lemma, positive/negative formulas, Monotonicity, Converse Monotonicity, `LTL`/`LTL'` untied and Sahlqvist fragments, and Section 4.1 translation preservation. |
| `Papers.arxiv_2206_05973.Correspondence` | Prenex witness extraction for untied formulas, minimal assignment and first-order predicate substitution, the repaired Main Lemma (`main_lemma_repaired`, `main_lemma_eventuallyFree`) alongside a counterexample to the literal $F_x$-independent formulation (`main_lemma_literal_counterexample`), and the `LTL'` and `LTL` Sahlqvist Correspondence Theorems. |
| `Papers.arxiv_2206_05973.Examples` | Section 4.3 example `¬(¬q U q)`, exact correspondence and serial 2-cycle counterexample for `¬(¬q U G q)`, and a nontrivial intended-domain correspondence witness (`¬(q ∧ ¬ X q)` $\leftrightarrow$ `w = S(w)`). |

## Main Results

| Source (`main.tex` in `arXiv:2206.05973`) | Lean declaration(s) in `Papers.arxiv_2206_05973` |
| :--- | :--- |
| Sec. 2.1–2.2 (`main.tex:201–295`): `LTL` & `LTL'` syntax, transition systems, paths, satisfaction, assignment | `TransitionSystem`, `TransitionSystem.IsSerial`, `Path`, `Path.Le`, `Path.Lt`, `Path.tail`, `LTL`, `LTLPrime`, `LTL.Sat`, `LTLPrime.Sat`, `LTL.evalSet`, `LTLPrime.evalSet` |
| Def. `\ref{translation}` (`main.tex:298–316`): translation `τ : LTL → LTL'` | `LTL.translateAt`, `LTL.translate` |
| Lemma `\ref{translation_lemma}` (`main.tex:326–343`): semantic equivalence of `φ` and `τ(φ)` | `LTL.sat_translateAt_iff`, `LTL.sat_translate_iff` |
| Def. `\ref{sttranslation}` (`main.tex:355–367`, `407–410`): standard translation `ST_w` | `LTLPrime.standardTranslation`, `LTLPrime.standardTranslationFormula`, `LTLPrime.realize_standardTranslation`, `LTL.standardTranslation`, `LTL.realize_standardTranslation` |
| Def. Correspondence (`main.tex:381–387`) & Lemma (`main.tex:392–399`): second-order local correspondence | `LTLPrime.secondOrderStandardTranslation`, `LocallyCorrespondsSO`, `LocallyCorrespondsFO`, `LTLLocallyCorrespondsFO`, `LTLPrime.locallyCorrespondsSO_secondOrderStandardTranslation`, `LTLPrime.exists_locallyCorrespondsSO_secondOrderStandardTranslation` |
| Def. `\ref{accessibility}` (`main.tex:426–440`): accessibility relation $R_{\boxplus^n}$ | `LTLPrime.IsBoxed`, `LTLPrime.accessRel`, `LTLPrime.accessFormula`, `LTLPrime.realize_accessFormula` |
| Lemma `\ref{boxed}` (`main.tex:443–458`): Boxed Formulas Lemma | `LTLPrime.sat_boxed_iff` |
| Sec. 3.2 (`main.tex:466–482`): positive/negative formulas, examples, and remark on $G N$ | `LTLPrime.IsPositive`, `LTLPrime.IsNegative`, `LTLPrime.sat_always_anti_of_isNegative`, `LTLPrime.section3_positive_negative_examples` |
| Lemma `\ref{monotonicity}` (`main.tex:484–494`): Monotonicity | `LTLPrime.sat_mono_of_isPositive`, `LTLPrime.evalSet_mono_of_isPositive` |
| Corollary `\ref{conversemonotonicity}` (`main.tex:496–504`): Converse Monotonicity | `LTLPrime.sat_anti_of_isNegative`, `LTLPrime.evalSet_anti_of_isNegative` |
| Def. `\ref{defSahlqvist}` & Remark (`main.tex:512–547`): `LTL` and `LTL'` untied and Sahlqvist formulas | `LTL.IsBoxed`, `LTL.IsPositive`, `LTL.IsNegative`, `LTL.IsUntied`, `LTL.IsSahlqvist`, `LTL.sat_eventually_iff_neg_bot_untilOp`, `LTL.isUntied_neg_bot_untilOp`, `LTLPrime.IsUntied`, `LTLPrime.IsSahlqvist` |
| Sec. 4.1 Lemmas (`main.tex:560–582`): translation preserves untied/Sahlqvist formulas and reduces `LTL` to `LTL'` | `LTL.isUntied_translate`, `LTL.isSahlqvist_translate`, `ltl_correspondence_of_ltlPrime_correspondence` |
| Def. Substitution & Minimal assignment (`main.tex:599–629`) | `LTLPrime.prenexCount`, `LTLPrime.prenexGuards`, `LTLPrime.minAssign` |
| Lemma `\ref{main}` (`main.tex:641–673`): Main Lemma | `main_lemma_repaired`, `main_lemma_eventuallyFree`, `main_lemma_literal_counterexample` |
| Theorem (`main.tex:679–766`): LTL' Sahlqvist Correspondence Theorem | `sahlqvistCorrespondentFO`, `sahlqvistCorrespondentFO_corresponds`, `ltlPrime_sahlqvist_correspondence`, `ltlPrime_sahlqvist_correspondence_so` |
| Corollary (`main.tex:772–773`): LTL Sahlqvist Correspondence Theorem | `ltlSahlqvistCorrespondentFO`, `ltlSahlqvistCorrespondentFO_corresponds`, `ltl_sahlqvist_correspondence`, `ltl_sahlqvist_correspondence_so` |
| Sec. 4.3 Example (`main.tex:778–791`, Eq. `\ref{example}`) | `notExistsGeFO`, `example_neg_neg_q_until_q`, `negNegUntilAlwaysCorrespondentFO`, `example_neg_neg_q_until_always_q`, `example_twoCycle_counterexample`, `witness_nontrivial_sahlqvist_correspondence` |

## Formalization Notes

Three statement-level discrepancies in `arXiv:2206.05973` (`main.tex`) were identified and resolved while formalizing the main correspondence theorems, which hold in full generality:

1. **Path-based vs. state-lifted assignments (`main.tex:242–243` vs. `main.tex:274–283`, `373–379`, `392–399`)**:
   In Section 2.2 (`main.tex:242–243`), the informal introduction describes lifting a state-based valuation $h : \mathrm{Prop} \to 2^S$ to paths via the initial state ($w \in h(q) \iff s_1 \in h(q)$), whereas Definition Assignment (`main.tex:276`), the second-order semantics $dom(Q) = h(q)$ (`main.tex:375–377`), and Definition Minimal Assignment (`main.tex:611`) treat assignments as path-based maps $h : \mathrm{Prop} \to 2^W$. If assignments were restricted to state-lifted valuations, the second-order correspondence lemma (`main.tex:392–399`) would fail: `Papers.arxiv_2206_05973.stateLifted_correspondence_counterexample` proves on the serial two-state system `twoStateBranchTS` (`0 → 0`, `0 → 1`, `1 → 1`) that $\phi = \neg(q \wedge \neg X q)$ holds at the path $w = (0, 0, 1, 1, \dots)$ under every state-lifted assignment (because $w_0 = 0 = (\mathbf{S}(w))_0$), while its second-order standard translation $\forall Q \subseteq W, ST_w(\tau(\phi))$ is false at $w$ (refuted by $Q = \{w\}$ since $w \neq \mathbf{S}(w)$). The formalization therefore uses path-based assignments `h : Atom → Set (Path T)`, consistent with `main.tex:276`, `375`, and `611`.

2. **Existential witness dependence in the Main Lemma (, `main.tex:641–650`, and Case 2 at `main.tex:758`)**:
   Lemma `\ref{main}` (`main.tex:641–650`) states that for an arbitrary `LTL'` untied formula $E$ satisfied at $w$ under some assignment $g$, a single minimal assignment $h_0$ satisfies $(\forall q, h_0(q) \subseteq h(q)) \iff [B]^h_w = 1$ for every assignment $h$. When $E$ contains an existential operator $F_x$ over a boxed formula, however, the minimal assignment depends on the chosen witness path $x \ge w$, so $\{h \mid [B]^h_w = 1\}$ is a union of principal filters rather than a single principal filter. `Papers.arxiv_2206_05973.main_lemma_literal_counterexample` proves on the serial two-state system `twoStateStepTS` (`0 → 1`, `1 → 1`) with $w_0 = (0, 1, 1, \dots)$ and $E = F_x q$ that all standing and local hypotheses of Lemma `\ref{main}` hold, yet no single assignment $h_0$ satisfies the biconditional for all $h$.
   - **Sharp repair**: `Papers.arxiv_2206_05973.main_lemma_repaired` proves the exact equivalence by prenexing the `F_x` quantifiers: $[B]^h_t = 1$ holds if and only if there exists a tuple `ys` of witness paths satisfying all `≤`-guards `E.prenexGuards hE t` such that `E.minAssign T hE t (Fin.append xs ys) q ⊆ h q` for all `q`.
   - **Exact literal specialization**: `Papers.arxiv_2206_05973.main_lemma_eventuallyFree` proves that when `E` contains no top-level `F_x` operators (`LTLPrime.IsEventuallyFree`), the witness tuple is empty and the literal single-$h_0$ biconditional holds unconditionally.
   - **Conjunction step of the Correspondence Theorem (`main.tex:758`)**: In Case 2 of the proof of the Correspondence Theorem (`E = E₁ ∧ E₂`), the paper invokes $h_0^1 \subseteq h_0$ to pass from $[Q_0^1/Q] ST_x(E_1)$ to $[Q_0/Q] ST_x(E_1)$, which need not hold when $E_1$ contains negative (antitone) subformulas. Our proof in `Papers.arxiv_2206_05973.Correspondence` extracts the full prenex tuple of boxed and negative obligations of $E$ jointly and applies `main_lemma_matrix` together with Converse Monotonicity (`LTLPrime.sat_anti_of_isNegative`) to the combined minimal assignment `h₀`, establishing both `ltlPrime_sahlqvist_correspondence` and `ltl_sahlqvist_correspondence` unconditionally.

3. **Section 4.3 example: $\neg(\neg q \, U \, q)$ vs. $\neg(\neg q \, U \, G q)$ (`main.tex:782–791`)**:
   Line 782 states $\varphi = \neg(\neg q \, U \, q)$, whose minimal predicate is $Q_0(x) \equiv (v = x)$ and whose local correspondent indeed reduces to $\neg \exists v, w \le v$ (, `main.tex:788`), which is false at every path of every transition system (`Papers.arxiv_2206_05973.example_neg_neg_q_until_q`). However, the displayed standard translation at `main.tex:785` and minimal predicate $Q_0(x) \equiv (v \le x)$ at `main.tex:786` correspond instead to $\varphi' = \neg(\neg q \, U \, G q)$. `Papers.arxiv_2206_05973.example_neg_neg_q_until_always_q` proves that the exact first-order local correspondent of $\varphi'$ is $\neg \exists v \, (w \le v \wedge \forall z \, (w \le z \wedge z < v \to \neg(v \le z)))$, which reduces to $\neg \exists v, w \le v$ whenever `≤` is antisymmetric on `Path T`. Without antisymmetry, the reduction fails: `Papers.arxiv_2206_05973.example_twoCycle_counterexample` proves that on the serial 2-cycle `twoCycleTS` (`0 ↔ 1`), $\varphi'$ is valid at every path under all assignments, whereas $\neg \exists v, w \le v$ is false at `alternatingPath`.

4. **Representation and minor notation notes**:
   - `LTL'` formulas are indexed by path-variable context depth `n : ℕ` (`LTLPrime Atom n`), with `boundedAlways s s' φ` carrying first-order path terms `s, s' : pathLang.Term (Fin n)` and binding a fresh De Bruijn path variable inside `G`, `F_x`, and `Ĝ_{s,s'}`. This captures the Variable Convention (`main.tex:317–322`) without capture or ad-hoc renaming, and lets `LTL.translateAt` handle arbitrarily nested `Until` operators under `G`, `F`, `X`, and `U`.
   - The `LTL` Until constructor is named `LTL.untilOp` to avoid colliding with Lean's `until` syntax keyword.
   - In Remark (`main.tex:529–531`), retrieving `F φ` inside the `LTL` untied grammar uses `(¬⊥) U φ` (`LTL.sat_eventually_iff_neg_bot_untilOp`, `LTL.isUntied_neg_bot_untilOp`), since `¬⊥` is literally an `LTL` negative formula semantically equivalent to `⊤`.
   - For the second-order correspondence statements (`LTLPrime.locallyCorrespondsSO_secondOrderStandardTranslation`, `ltlPrime_sahlqvist_correspondence_so`, `ltl_sahlqvist_correspondence_so`), `Cslib.Logic.SO.Formula` quantifies over a finite predicate vocabulary `[Finite Atom]` (`Atom : Type`), matching the paper's finite atom tuple $q_1, \dots, q_k$; `LTLPrime.exists_locallyCorrespondsSO_secondOrderStandardTranslation`, `ltlPrime_sahlqvist_correspondence`, and `ltl_sahlqvist_correspondence` additionally hold for an arbitrary universe-polymorphic `Atom : Type u` without finiteness or decidable equality assumptions.

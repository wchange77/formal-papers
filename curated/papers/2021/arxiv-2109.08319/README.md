# Formalization of `arXiv:2109.08319`

Lean 4 (`v4.36.0`) formalization of *Expressiveness of Extended Bounded Response LTL* by
Alessandro Cimatti, Luca Geatti, Nicola Gigante, Angelo Montanari, and Stefano Tonetta
(`arXiv:2109.08319`, DOI `10.4204/EPTCS.346.10`).

Every formalizable claim of the paper is formalized and proved in `namespace Papers.arxiv_2109_08319`
strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
`sorry`, zero custom axioms, and zero megatheorems. Two source statements in Section 4 (the
converse direction of Lemma 1 for nested releases, and the separation-bound constants in
Lemmas 2–4) admit concrete counterexamples; for both, this formalization proves public
counterexamples under standard Lean axioms together with sharp repaired formulations, and proves
the main separation results (Theorem 3 and Corollary 1) unconditionally for full `LTLEBR` (see
[Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *Expressiveness of Extended Bounded Response LTL*
- **Author(s)**: Alessandro Cimatti, Luca Geatti, Nicola Gigante, Angelo Montanari, Stefano Tonetta
- **Copyright**: Copyright © 2021 Alessandro Cimatti, Luca Geatti, Nicola Gigante, Angelo Montanari, Stefano Tonetta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.08319 (`arXiv:2109.08319v1`); DOI: https://doi.org/10.4204/EPTCS.346.10
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Reuse (`Cslib` / `CslibFrontier` / `Mathlib`)

All $\omega$-language, automata, safety, star-free, and first-order word-logic carriers are
reused directly from `Cslib` and `CslibFrontier`:

- `Cslib.ωSequence`, `Cslib.ωLanguage`, `Cslib.ωLanguage.IsRegular`,
  `Cslib.Automata.DA.Buchi`, `Cslib.Automata.NA.FinAcc`, `Cslib.Language.IsRegular`
  (`Cslib.Computability.Languages.OmegaRegularLanguage`,
  `Cslib.Computability.Languages.RegularLanguage`)
- `Cslib.ωLanguage.IsSafety` (`Cslib.Computability.Languages.SafetyLiveness`)
- `Cslib.Language.IsStarFree`, `Cslib.Language.StarFreeExpression`
  (`CslibFrontier.Computability.Languages.StarFree`)
- `Cslib.Logic.WordMSO.Formula`, `Cslib.Logic.WordMSO.FODefinable`,
  `Cslib.Logic.WordMSO.FODefinable.isStarFree` (McNaughton–Papert theorem,
  `CslibFrontier.Logics.SecondOrder.WordMSO.McNaughtonPapert`)

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2109_08319.lean` | Package umbrella re-exporting all 9 submodules |
| `Papers/arxiv_2109_08319/Defs.lean` | `LTLP`, finite/infinite semantics, `SafetyClass`, `CoSafetyClass`, `StarFreePlus`, `SafetySF`, `CoSafetySF`, `OmegaSF`, `SafetyLTL` |
| `Papers/arxiv_2109_08319/EBRDefs.lean` | `LTLEBRP`, `LTLEBR`, `LTLBP`, `CanLTLEBRP`, `CanLTLEBR`, repaired `FlatLTLEBR` and `NestedCanLTLEBR`, semantic classes, `semLTLEBR ⊆ semSafetyLTL` |
| `Papers/arxiv_2109_08319/StrictLTLP.lean` | Strict-operator `StrictLTLP`, unified finite/infinite `satOpt`, and `SafetyLTL` translation |
| `Papers/arxiv_2109_08319/Separation.lean` | Unified Gabbay separation theorem (`gabbay_separation`) for finite and infinite words, `semLTLP_eq_semLTL`, `semGAlpha_subset_semSafetyLTL` |
| `Papers/arxiv_2109_08319/AutomataSafety.lean` | Büchi-automaton safety/co-safety characterizations (`compl L = K * ⊤`), explicit Hintikka–Büchi regularity of `LTLP`, Sistla's safety theorems |
| `Papers/arxiv_2109_08319/StarFree.lean` | Proposition 1 (`prop_ltlfpsf_fin`, `prop_ltlfpsf_omega`) via `WordMSO` and McNaughton–Papert |
| `Papers/arxiv_2109_08319/Expressiveness.lean` | Theorem 1 (`th_normalformgalpha`, `th_normalformfalpha`), Theorem 2 (`th_ltlebrexpr`), `semLTLEBRP = semSafetyLTL = semCanLTLEBRP = SafetySF`, concrete equivalences |
| `Papers/arxiv_2109_08319/CanonicalForm.lean` | Remark 3 (`rem_ltlbp_window`), `semCanLTLEBR_subset_semLTLEBR`, Lemma 1 counterexample (`not_semLTLEBR_eq_semCanLTLEBR`), sharp repairs (`semFlatLTLEBR_eq_semCanLTLEBR`, `semLTLEBR_eq_semNestedCanLTLEBR`) |
| `Papers/arxiv_2109_08319/FutureSeparation.lean` | `phiG`, `witnessSeq`, Remarks 1–2, Lemmas 2–4 counterexamples and sharp repairs, full-`LTLEBR` barrier indistinguishability, Theorem 3, Corollary 1, `Fin 2` witnesses |

## Theorem and Definition Mapping

All declarations below reside in `namespace Papers.arxiv_2109_08319`.

| Paper item (`main.tex`) | Lean declaration(s) | Status |
| :--- | :--- | :--- |
| §2.1 `LTLP`, `LTL`, `LTLFP` (`main.tex:278-360`) | `LTLP`, `LTLP.sat`, `LTLP.models`, `LTLP.lang`, `LTLP.IsFuture`, `LTLP.IsPurePast`, `LTLP.finPastSat`, `LTLP.finLang` | Faithful |
| §2.1 Gabbay separation `⟦LTLP⟧ = ⟦LTL⟧` (`main.tex:377, 617, 747`) | `StrictLTLP.gabbay_separation`, `semLTLP_eq_semLTL` | Faithful |
| Definition 1 (`def:safelang`, `main.tex:419-439`) | `IsSafetyLang`, `IsCoSafetyLang`, `SafetyClass`, `CoSafetyClass` | Faithful |
| `Safety-LTL` & Sistla safety (`main.tex:441-445, 670-677`) | `SafetyLTL`, `isSafety_safetyLTL`, `semSafetyLTL_subset_inter_safety` | Faithful |
| Safety/co-safety `K · Σ^ω` characterization (`main.tex:447-450`) | `mem_safetyClass_iff_compl_eq_mul_top`, `mem_coSafetyClass_iff_eq_mul_top` | Faithful |
| Star-free classes `SF`, `SAFETY_sf`, `coSAFETY_sf`, `ωSF` (`main.tex:452-461`) | `StarFreePlus`, `SafetySF`, `CoSafetySF`, `IsOmegaStarFree`, `OmegaSF` | Faithful |
| Proposition 1 (`prop:ltlfpsf`, `main.tex:466-468`) | `prop_ltlfpsf_fin`, `prop_ltlfpsf_omega` | Faithful (`[Finite AP] [Nonempty AP]`) |
| Theorem 1 (`th:normalformgalpha`, `main.tex:477-481`) | `th_normalformgalpha`, `th_normalformfalpha` | Generalizes (`[Nonempty AP]`) |
| Definition 2 (`def:ltlebr`, `main.tex:498-527`) | `PurePastLayer`, `BoundedFutureLayer`, `FutureLayer`, `LTLEBRP`, `LTLEBR` | Faithful |
| Definition 3 (`def:ltlebrcanonform`, `main.tex:554-568`) | `CanLTLEBRP`, `semLTLEBRP_eq_semCanLTLEBRP` | Faithful |
| Theorem 2 (`th:ltlebrexpr`, `main.tex:609-612`) | `th_ltlebrexpr` | Generalizes (`[Nonempty AP]`) |
| §3.1 `⟦LTLEBRP⟧ = ⟦Safety-LTL⟧ = SAFETY_sf` (`main.tex:679-680, 718-723`) | `semLTLEBRP_eq_semSafetyLTL`, `semSafetyLTL_eq_safetySF`, `semLTLEBRP_eq_safetySF`, `semLTLEBR_subset_semSafetyLTL` | Faithful |
| §3.1 & §4.1 Concrete equivalences (`main.tex:661-664, 768, 779`) | `equiv_nested_release_past`, `equiv_phiG_past`, `equiv_phiG_release` | Faithful |
| Remark 1 (`rem:phiGnaturallang`, `main.tex:801-810`) | `phiG`, `mem_lang_phiG_iff`, `rem_phiG_natural` | Faithful (and exact `↔`) |
| Remark 2 (`rem:valuesijkmembership`, `main.tex:820-825, 972-983`) | `witnessSeq`, `rem_values_ijk_membership_pos`, `rem_values_ijk_membership_neg`, `rem_values_ijk_membership` | Faithful |
| §4.2 `LTLBP`, depth `D(α)`, Remark 3 (`main.tex:868-906`) | `LTLBP`, `LTLBP.depth`, `rem_ltlbp_window`, `ltlbp_congr_window` | Faithful |
| Lemma 1 (`lem:futureltlebrcanonform`, `main.tex:934-937`) | `semCanLTLEBR_subset_semLTLEBR`; counterexample `not_semLTLEBR_eq_semCanLTLEBR` (`nestedReleaseWitness`); sharp repairs `semFlatLTLEBR_eq_semCanLTLEBR`, `semLTLEBR_eq_semNestedCanLTLEBR` | Counterexample + sharp repairs (see Notes) |
| Lemma 2 (`lem:futureltlebrmapping`, `main.tex:1011-1028`) | Counterexample `counterexample_lem_futureltlebrmapping`; sharp repair `lem_futureltlebrmapping` | Counterexample + sharp repair (see Notes) |
| Lemma 3 (`lem:ltlbpunrec`, `main.tex:1108-1121`) | Counterexample `counterexample_lem_ltlbpunrec`; sharp repairs `lem_ltlbpunrec_at`, `lem_ltlbpunrec` | Counterexample + sharp repair (see Notes) |
| Lemma 4 (`lem:canonfutureltlunreac`, `main.tex:1307-1319`) | Counterexample `counterexample_lem_canonfutureltlunreac`; sharp repair `lem_canonfutureltlunreac` | Counterexample + sharp repair (see Notes) |
| Theorem 3 (`th:futureltlebrvssafetyltl`, `main.tex:1414-1453`) | `ltlebr_indistinguishable`, `phiG_not_mem_semLTLEBR`, `phiGOne_not_mem_semLTLEBR`, `th_futureltlebrvssafetyltl` | Generalizes (`[Nonempty AP]`, full `LTLEBR`) |
| Corollary 1 (`cor:futureltlebrvsltlebr`, `main.tex:1456-1459`) | `cor_futureltlebrvsltlebr` | Generalizes (`[Nonempty AP]`, full `LTLEBR`) |

## Formalization Notes

### 1. Canonical form of `LTLEBR` (Lemma 1, `lem:futureltlebrcanonform`, `main.tex:934-937`, `arXiv:2109.08319`)

In `arXiv:2109.08319`, Lemma 1 states `⟦LTLEBR⟧ = ⟦CanLTLEBR⟧`, where `CanLTLEBR` restricts every
release subformula to a single non-nested release `X^k(α R β)` with bounded-past arguments
`α, β ∈ LTLBP`.

- **Sound inclusion (`⟦CanLTLEBR⟧ ⊆ ⟦LTLEBR⟧`)**: The inclusion holds and is proved rigorously in
  `Papers.arxiv_2109_08319.semCanLTLEBR_subset_semLTLEBR` (via `CanLTLEBR.toFlatLTLEBR`,
  unrolling the initial prefix up to temporal depth and shifting `LTLBP` formulas forward into
  `BoundedFutureOnly`).
- **Counterexample to the converse (`⟦LTLEBR⟧ ⊈ ⟦CanLTLEBR⟧`)**: Over any alphabet with at least
  two atomic propositions (`[Nontrivial AP]`), the grammar of `LTLEBR` permits nested releases
  such as `nestedReleaseWitness p₁ p₂ := (p₁ ∧ ¬p₂) R ((¬p₁ ∧ p₂) R (p₁ ∨ p₂))`. Eliminating
  nested releases via the canonical-form rewrite of `LTLEBRP` introduces an unbounded `Once` (`O`)
  operator (`equiv_nested_release_past`), which is outside `LTLBP`. We prove in
  `Papers.arxiv_2109_08319.not_semLTLEBR_subset_semCanLTLEBR` and
  `Papers.arxiv_2109_08319.not_semLTLEBR_eq_semCanLTLEBR` (under standard Lean axioms) that
  `nestedReleaseWitness p₁ p₂` is not definable in `CanLTLEBR`.
- **Sharp repairs and impact on Theorem 3 / Corollary 1**:
  1. `Papers.arxiv_2109_08319.semFlatLTLEBR_eq_semCanLTLEBR` proves that `CanLTLEBR`
     characterizes exactly the flat-release fragment `FlatLTLEBR`.
  2. `Papers.arxiv_2109_08319.semLTLEBR_eq_semNestedCanLTLEBR` proves that allowing arbitrarily
     nested release chains (`ReleaseChain` / `NestedCanLTLEBR`) characterizes full `LTLEBR`
     exactly.
  3. Using `semLTLEBR_eq_semNestedCanLTLEBR` and a barrier-congruence argument on `ReleaseChain`,
     `Papers.arxiv_2109_08319.ltlebr_indistinguishable` and
     `Papers.arxiv_2109_08319.phiG_not_mem_semLTLEBR` establish the paper's main theorems
     (`th_futureltlebrvssafetyltl` and `cor_futureltlebrvsltlebr`) unconditionally for full
     `LTLEBR`.

### 2. Window-length separation bounds in Lemmas 2–4 (`main.tex:1011-1319`, `arXiv:2109.08319`)

An inclusive interval `σ_{[n-d, n]}` (`σ.extract (n - d) (n + 1)`) for a bounded-past formula of
temporal depth `d` has length `d + 1` (for `n ≥ d`), not `d`. Consequently, the literal separation
hypotheses `j ≥ i + d` and `k ≥ j + d` stated in Lemmas 2, 3, and 4 (`main.tex:1014, 1120, 1317`)
permit `j` and `k` to lie within a single `d + 1`-state window:

- **Counterexamples at `d = 1, m = 0, i = 1, j = 2, k = 3`**: Under `p₁ ≠ p₂`, the window
  `[{p₂}, {p₁}]` ending at `n' = 3` in `^{1,3}σ^2` does not occur anywhere in `^{1,1}σ^2`, so
  `⊥ R ¬(¬p₂ ∧ Y(¬p₁))` and `G(¬(¬p₂ ∧ Y(¬p₁)))` hold on `^{1,1}σ^2` and fail on `^{1,3}σ^2`.
  These counterexamples are proved under standard Lean axioms in
  `Papers.arxiv_2109_08319.counterexample_lem_futureltlebrmapping`,
  `Papers.arxiv_2109_08319.counterexample_lem_ltlbpunrec`, and
  `Papers.arxiv_2109_08319.counterexample_lem_canonfutureltlunreac`.
- **Sharp repairs**: Strengthening the spacing to `j ≥ i + d + 1` and `k ≥ j + d + 1` (keeping
  `i ≥ d` or `i ≥ m_ψ + d_ψ` sharp) restores all three lemmas, proved in
  `Papers.arxiv_2109_08319.lem_futureltlebrmapping`,
  `Papers.arxiv_2109_08319.lem_ltlbpunrec`, and
  `Papers.arxiv_2109_08319.lem_canonfutureltlunreac`. In addition, the `X`-shift step of
  Lemma 4 is proved directly at arbitrary start position `r` (`lem_ltlbpunrec_at`) rather than by
  dropping the first state `τ := σ_{[1,∞)}` (`main.tex:1376`), which would change the truth value
  of past formulas such as `X(Y ⊤)` at position `1`.

### 3. Standing alphabet and finite-word conventions

- **Nonempty atomic alphabet `[Nonempty AP]`**: In `LTLP` / `SafetyLTL` / `LTLEBRP` / `LTLEBR`,
  propositional formulas are generated from atomic propositions `p ∈ AP` without nullary `⊤`/`⊥`
  primitives, so Theorems 1, 2, 3 and Corollary 1 require `[Nonempty AP]`. For Theorem 3 and
  Corollary 1, `[Nonempty AP]` strictly generalizes the two-atom setting of `φ_G`: when `|AP| ≥ 2`
  (`Nontrivial AP`) the proof uses `phiG_not_mem_semLTLEBR`, and when `|AP| = 1` it uses the
  single-atom `Safety-LTL` witness `phiGOne p := G(p ∨ X G p)` (`phiGOne_not_mem_semLTLEBR`).
- **Finite alphabet `[Finite AP]` and nonempty finite words `StarFreePlus`**: Proposition 1
  (`prop_ltlfpsf_fin`, `prop_ltlfpsf_omega`) assumes `[Finite AP] [Nonempty AP]`, since
  McNaughton–Papert (`Cslib.Logic.WordMSO.FODefinable.isStarFree`) and finite-alphabet star-free
  expressions are formulated over the finite alphabet `Set AP`. Because `LTLP.finPastSat` evaluates
  pure-past formulas at the final position `w.length - 1` of a nonempty finite word, `semLTLFP`
  coincides with the class `StarFreePlus (Set AP)` of nonempty-word star-free languages.
- **Intended-domain non-vacuity**: `Papers.arxiv_2109_08319.witness_expressiveness_fin2`
  simultaneously instantiates the main equalities, strict separations, Lemma 1 disproof, and
  Remark 2 positive/negative membership witnesses on `Fin 2`.

# Chronology as a Consistency Invariant in Composable Information Systems (`arXiv:2601.03330v1`)

Lean 4 (`v4.36.0`) formalization of Anherutowa Calvo and Dante K. Calvo, *"Chronology as a Consistency Invariant in Composable Information Systems"* (`arXiv:2601.03330v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Chronology as a Consistency Invariant in Composable Information Systems*
- **Author(s)**: Anherutowa Calvo, Dante K. Calvo
- **Copyright**: Copyright © 2026 Anherutowa Calvo, Dante K. Calvo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.03330v1 (`arXiv:2601.03330v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Summary

This is a **partial formalization with formal refutations** under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- All definitions from Sections 2–6 and Section 8 are formalized on canonical Mathlib measurable spaces, measures, `EReal` extended logarithms (`ENNReal.log`), symmetric differences (`symmDiff`), and `Relation.TransGen` / `Relation.ReflTransGen`.
- All mathematically sound results from the preprint are proved in full:
  - **Theorem 2 (`thm:trace`, `main.tex:324-333`)**: Trace invariance of resulting record states, strong-influence witnesses, occurrence-level strong-influence graphs, and occurrence-level chronology under Mazurkiewicz trace equivalence (`theorem_trace_invariance`, `theorem_measured_trace_invariance`).
  - **Theorem 3 (`thm:unique`, `main.tex:336-344`)**: Unconditional minimality of `Chronology` among transitive extensions of strong influence (`chronology_le_of_isTrans`, `measuredChronology_le_of_isTrans`) and exact characterization of when `Chronology` is the unique minimal strict partial order (`chronology_isStrictOrder_iff_not_hasStrongCycle`, `chronology_unique_minimal_strictOrder`).
  - **Theorem 4 (`thm:clock`, `main.tex:357-368`)**: Monotonicity and strict monotonicity of the canonical information clock `I(R) = -log μ(F(R))` (`theorem_information_clock_monotone`).
  - **Example 1 (`main.tex:388-397`)**: Two-site commuting tightening system (`example1System`).
  - **Repaired Lemma 1 (`lem:binaryweak`, `main.tex:251-263`)**: Sharp binary witness lemma obtained by restricting the write-effect symmetric difference to worlds surviving `U_e(R)` (`binary_witness_weakInfluence_repaired`).
- Four compiled claims — **Lemma 1 (`lem:binaryweak`)**, **Lemma 2 (`lem:cycle_inconsistent`)**, **Theorem 1 (`thm:chronology`)**, and **Theorem 5 (`thm:taxonomy`)** — together with the monotone-tightening and strong-influence claims of **Example 2** do not hold under the paper's definitions and standing hypotheses; each is formally refuted by a compiling counterexample theorem under standard Lean axioms, paired with a non-degenerate standing-hypothesis non-vacuity theorem (`Papers.arxiv_2601_03330.standing_hypotheses_nonvacuity`).

## Refuted Key Results

All refutations retain every standing and local hypothesis of the compiled preprint (finite site set, positive σ-finite measure, monotone local tightening, non-vacuous diamond, both set-theoretic and measured global consistency, and both literal trace-equivalence and strengthened first-execution branch determinacy), and are verified under standard Lean axioms. Joint non-vacuity of the standing hypotheses on an acyclic system with nontrivial strong influence is established by `Papers.arxiv_2601_03330.standing_hypotheses_nonvacuity`.

- **Lemma 1 (`lem:binaryweak`, `main.tex:251-263`, `arXiv:2601.03330v1`)**: Formally disproved by `Papers.arxiv_2601_03330.refute_binary_witness_weakInfluence` (see `## Formalization Notes`). A sharp repaired version is proved as `Papers.arxiv_2601_03330.InformationSystem.binary_witness_weakInfluence_repaired`.
- **Lemma 2 (`lem:cycle_inconsistent`, `main.tex:266-274`, `arXiv:2601.03330v1`)**: Formally disproved by `Papers.arxiv_2601_03330.refute_cycle_inconsistent` (see `## Formalization Notes`).
- **Theorem 1 (`thm:chronology`, `main.tex:297-310`, `arXiv:2601.03330v1`)**: Formally disproved by `Papers.arxiv_2601_03330.refute_chronology_from_consistency` (see `## Formalization Notes`).
- **Theorem 5 (`thm:taxonomy`, `main.tex:371-383`, `arXiv:2601.03330v1`)**: Formally disproved by `Papers.arxiv_2601_03330.refute_escape_taxonomy` (see `## Formalization Notes`).
- **Example 2 (`main.tex:400-419`, `arXiv:2601.03330v1`)**: The claims that both events are monotone tightenings and exhibit a strong-influence cycle on `B = {0}` are formally disproved by `Papers.arxiv_2601_03330.example2_not_monotoneTightening`, `Papers.arxiv_2601_03330.example2_not_strongInfluence_ab`, and `Papers.arxiv_2601_03330.example2_not_strongInfluence_on_zero` (while `Papers.arxiv_2601_03330.example2_not_globalConsistency` confirms that executing `[a, b]` reaches the empty feasible set).

Downstream results not formalized (depend on refuted `lem:cycle_inconsistent` and `thm:chronology`): the unconditioned assertion in Theorem 3 (`thm:unique`, `main.tex:336-339`) that `≺` is a strict partial order under the hypotheses of Theorem 1 alone (since `cycleCounterexampleSystem` satisfies all hypotheses of Theorem 1 yet has `0 ≺ 0`, so no strict partial order extends `⇒`). The unconditional minimality clause of Theorem 3 (`Papers.arxiv_2601_03330.InformationSystem.chronology_le_of_isTrans`) and its exact characterization under acyclicity (`Papers.arxiv_2601_03330.InformationSystem.chronology_isStrictOrder_iff_not_hasStrongCycle`, `Papers.arxiv_2601_03330.InformationSystem.chronology_unique_minimal_strictOrder`) are formalized directly.

## Formalization Notes

1. **Lemma 1 (`lem:binaryweak`, `main.tex:251-263`, `arXiv:2601.03330v1`)**:
   In Definition 10 (`def:weakinf`, `main.tex:155-164`), weak influence compares the write effects `Δ_i(f; U_e(R)) = (U_e(R))_i \ (U_f(U_e(R)))_i` and `Δ_i(f; R) = R_i \ (U_f(R))_i`. The proof at `main.tex:261-262` takes `B := Δ_i(f; U_e(R)) ∆ Δ_i(f; R)` and asserts that `((U_f(R))_i ∩ B) ∆ ((U_f(U_e(R)))_i ∩ B)` has positive measure. However, if `e` and `f` eliminate the same worlds (for example, `U_e(R)_0 = U_f(R)_0 = R_0 ∩ {ω | ω.1 = false}` on `Ω = Bool × Bool` with counting measure, as in `lemma1CounterexampleSystem`), then `e` removes `{ω | ω.1 = true}` before `f` runs, so `Δ_0(f; R^(0)) = {ω | ω.1 = true}` whereas `Δ_0(f; U_e(R^(0))) = ∅` (hence `e → f` holds), yet `(U_f(R))_i = (U_f(U_e(R)))_i` for every state `R` and site `i`, making the post-`f` symmetric difference empty for every observable `B`. This is proved in `Papers.arxiv_2601_03330.refute_binary_witness_weakInfluence`. Restricting the positive-measure write-effect difference to worlds surviving `e`, i.e., `μ((Δ_i(f; U_e(R)) ∆ Δ_i(f; R)) ∩ (U_e(R))_i) > 0`, yields the exact sharp hypothesis proved in `Papers.arxiv_2601_03330.InformationSystem.binary_witness_weakInfluence_repaired`.

2. **Lemma 2 (`lem:cycle_inconsistent`, `main.tex:266-274`), Theorem 1 (`thm:chronology`, `main.tex:297-310`), and Theorem 5 (`thm:taxonomy`, `main.tex:371-383`, `arXiv:2601.03330v1`)**:
   The exclusivity condition of Definition 12 (`def:stronginf`, `main.tex:176-197`) requires only that the two post-`f` branches `C_f^0 = (U_f(R))_i ∩ B` and `C_f^1 = (U_f(U_e(R)))_i ∩ B` for a *single* edge `e ⇒ f` be disjoint. Along a cycle `e_1 ⇒ e_2 ⇒ ⋯ ⇒ e_k ⇒ e_1`, executing the events in any linear order assigns consistent ordering bits `(b_1, …, b_k)` (for `k = 2`, executing `[a, b]` yields `(b_1, b_2) = (1, 0)` and enforces `C_b^1 ∩ C_a^0`; executing `[b, a]` yields `(0, 1)` and enforces `C_b^0 ∩ C_a^1`), and neither exclusivity nor monotone tightening forces `C_b^1 ∩ C_a^0` or `C_b^0 ∩ C_a^1` to be empty. In `cycleCounterexampleSystem` (`Ω = Fin 3 × Bool`, counting measure, two sites, events `0 = a`, `1 = b` on site `0`, and independent event `2 = c` on site `1`):
   - `U_a` maps `Ω ↦ {0, 1} × Bool` and `{0, 2} × Bool ↦ {2} × Bool` (identity elsewhere);
   - `U_b` maps `Ω ↦ {0, 2} × Bool` and `{0, 1} × Bool ↦ {1} × Bool` (identity elsewhere);
   - `U_c` intersects site `1` with `Fin 3 × {false}`.
   All events are monotone local tightenings, `0 ⊥ 2` and `1 ⊥ 2` satisfy diamond non-vacuously, every reachable state has feasible set of cardinality at least `1` (satisfying both set-theoretic and measured GS), and `0 ⇒ 1 ⇒ 0` forms a strong-influence 2-cycle (`C_b^0 = {0, 2} × Bool`, `C_b^1 = {1} × Bool`, `C_a^0 = {0, 1} × Bool`, `C_a^1 = {2} × Bool`, with `C_b^1 ∩ C_a^0 = {1} × Bool ≠ ∅` and `C_b^0 ∩ C_a^1 = {2} × Bool ≠ ∅`).
   Regarding branch determinacy (Definition 16, `def:BD`, `main.tex:231-242`):
   - Under the literal trace-equivalence reading (`HasBranchDeterminacy`), diamond alone automatically implies (BD) (`HasDiamond.hasBranchDeterminacy`).
   - Under a strictly stronger first-execution reading (`HasStrongBranchDeterminacy`: for *every* schedule `h` with `f ∉ h`, with no trace-equivalence or duplicate-freedom restriction, executing `f` yields `C_f^0` if `e ∉ h` and `C_f^1` if `e ∈ h`), `cycleCounterexampleSystem` still satisfies (BD) in both set-theoretic and measured settings (`cycleCounterexample_hasStrongBranchDeterminacy`).
   - Under an unrestricted reading omitting `f ∉ h` (`HasUnrestrictedBranchDeterminacy`), monotone tightening forces `StrongInfluence` to be identically empty for every system, acyclic or cyclic (`HasUnrestrictedBranchDeterminacy.not_strongInfluence`, `HasMeasuredUnrestrictedBranchDeterminacy.not_measuredStrongInfluence`), because executing `w ++ [f, e, f]` always produces a subset of `C_f^0`.
   Consequently, `cycleCounterexampleSystem` simultaneously refutes Lemma 2 (`Papers.arxiv_2601_03330.refute_cycle_inconsistent`), Theorem 1 (`Papers.arxiv_2601_03330.refute_chronology_from_consistency`), and Theorem 5 (`Papers.arxiv_2601_03330.refute_escape_taxonomy`). Joint non-vacuity of all standing hypotheses on a non-degenerate acyclic system with nontrivial strong influence (`0 ⇒ 1`) is independently verified by `Papers.arxiv_2601_03330.standing_hypotheses_nonvacuity`.

3. **Example 2 (`main.tex:400-419`, `arXiv:2601.03330v1`)**:
   In the explicit piecewise definition at `main.tex:404-416`, `(U_a({0}))_1 = {1} ⊈ {0}` on the reachable state `{0} = (U_a(Ω))_1`, so `U_a` is not a monotone tightening (`Papers.arxiv_2601_03330.example2_not_monotoneTightening`). Moreover, `a ⇒ b` fails for every reachable state and every observable `B` (`Papers.arxiv_2601_03330.example2_not_strongInfluence_ab`), and no pair of events has an exclusive branch pair on the singleton observable `B = {0}` (`Papers.arxiv_2601_03330.example2_not_strongInfluence_on_zero`). The final observation that executing `[a, b]` reaches the empty feasible set does hold (`Papers.arxiv_2601_03330.example2_not_globalConsistency`).

4. **Extended-real convention for `informationContent` (`main.tex:349-368`)**:
   Since `μ` is assumed only σ-finite (`main.tex:69`), `μ(F(R))` may take the value `+∞`. Using Mathlib's `ENNReal.log : ℝ≥0∞ → EReal` with `I(R) := -ENNReal.log (μ (feasibleSet R))` assigns `I(R) = +∞` when `μ(F(R)) = 0` (matching `main.tex:354`) and `I(R) = -∞` when `μ(F(R)) = +∞`, under which both the non-strict and strict parts of Theorem 4 (`thm:clock`) hold unconditionally for every measure `μ`.

## Module Overview

- `Papers/arxiv_2601_03330/Defs.lean`: Core definitions and semantic API lemmas (Sections 2–6 and Section 8).
- `Papers/arxiv_2601_03330/SoundResults.lean`: Theorem 2 (`thm:trace`), Theorem 3 (`thm:unique`, unconditional minimality and acyclicity characterization), Theorem 4 (`thm:clock`), sharp repaired Lemma 1, counting-measure equivalence lemmas, and structural lemmas on strong influence, cycles, and branch determinacy.
- `Papers/arxiv_2601_03330/Examples.lean`: Example 1 (`main.tex:388-397`), standing-hypothesis non-vacuity witness (`standing_hypotheses_nonvacuity`), and Example 2 (`main.tex:400-419`) analysis and refutation.
- `Papers/arxiv_2601_03330/Refutations.lean`: Formal disproofs under standard Lean axioms of Lemma 1 (`lem:binaryweak`), Lemma 2 (`lem:cycle_inconsistent`), Theorem 1 (`thm:chronology`), and Theorem 5 (`thm:taxonomy`).
- `Papers/arxiv_2601_03330.lean`: Root export module.

## Source-to-Lean Correspondence

| Compiled source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2601_03330` | Status |
| :--- | :--- | :--- |
| Defs. 2–4 (`main.tex:75-92`) | `RecordState`, `feasibleSet`, `IsGloballyConsistent`, `IsMeasuredConsistent`, `NullEquiv` | Formalized |
| Defs. 5–6 (`main.tex:97-122`) | `LocalEvent`, `LocalEvent.IsMonotoneTightening`, `InformationSystem`, `execSeq`, `IsReachable` | Formalized |
| Defs. 7–8 (`main.tex:127-141`) | `Independent`, `HasDiamond`, `AdjIndepSwap`, `TraceEquiv` | Formalized |
| Defs. 9–14 (`main.tex:146-222`) | `writeEffect`, `WeakInfluence`, `MeasuredWeakInfluence`, `branchZero`, `branchOne`, `IsExclusiveBranchPair`, `StrongInfluence`, `MeasuredStrongInfluence`, `Chronology`, `HasStrongCycle` | Formalized |
| Defs. 15–16 (`main.tex:226-242`) | `GlobalConsistency`, `MeasuredGlobalConsistency`, `HasBranchDeterminacy`, `HasStrongBranchDeterminacy` (and measured variants) | Formalized |
| Lemma 1 (`lem:binaryweak`, `main.tex:251-263`) | `refute_binary_witness_weakInfluence`; sharp repair `InformationSystem.binary_witness_weakInfluence_repaired` | Refuted + repaired |
| Lemma 2 (`lem:cycle_inconsistent`, `main.tex:266-274`) | `refute_cycle_inconsistent` | Refuted |
| Theorem 1 (`thm:chronology`, `main.tex:297-310`) | `refute_chronology_from_consistency` | Refuted |
| Theorem 2 (`thm:trace`, `main.tex:324-333`) | `InformationSystem.theorem_trace_invariance`, `InformationSystem.theorem_measured_trace_invariance` | Formalized |
| Theorem 3 (`thm:unique`, `main.tex:336-344`) | `InformationSystem.chronology_le_of_isTrans`, `InformationSystem.chronology_isStrictOrder_iff_not_hasStrongCycle`, `InformationSystem.chronology_unique_minimal_strictOrder` | Minimality & acyclic characterization formalized; unconditioned strictness depends on refuted Theorem 1 |
| Def. 17 & Theorem 4 (`thm:clock`, `main.tex:349-368`) | `informationContent`, `InformationSystem.theorem_information_clock_monotone` | Formalized |
| Theorem 5 (`thm:taxonomy`, `main.tex:371-383`) | `refute_escape_taxonomy` | Refuted |
| Example 1 (`main.tex:388-397`) | `example1System`, `example1_monotoneTightening`, `example1_independent`, `example1_hasDiamond`, `example1_no_strongInfluence`, `example1_globalConsistency` | Formalized |
| Example 2 (`main.tex:400-419`) | `example2System`, `example2_not_monotoneTightening`, `example2_not_strongInfluence_ab`, `example2_not_strongInfluence_on_zero`, `example2_not_globalConsistency` | Discrepancies formally verified |

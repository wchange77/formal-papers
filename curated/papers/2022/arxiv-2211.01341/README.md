# A logical framework to model software development by multiple agents following a common specification

Lean 4 (`v4.36.0`) formalization of Section 3 of *A logical framework to model software development by multiple agents following a common specification* (`arXiv:2211.01341`) by Georgios V. Pitsiladis and Petros S. Stefaneas, verified strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A logical framework to model software development by multiple agents following a common specification*
- **Author(s)**: Georgios V. Pitsiladis, Petros S. Stefaneas
- **Copyright**: Copyright © 2022 Georgios V. Pitsiladis, Petros S. Stefaneas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.01341 (`arXiv:2211.01341`); DOI: https://doi.org/10.1093/logcom/exad030
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All definitions and theorems live inside `namespace Papers.arxiv_2211_01341` and reuse canonical upstream declarations from `Mathlib` (`Filter.Eventually` / `Filter.atTop`, `Preorder`, `OrderBot`, `AntisymmRel`, `CategoryTheory.Category`) and `Cslib` (`Cslib.Logic.Kleene.Value` for the three truth values `true`, `false`, `unknown`):

- `Papers/arxiv_2211_01341/Framework.lean` — limit predicates (`TrueInLimit`, `trueInLimit_and_iff`), semantical frameworks (`SemanticalFramework`, `Simulates`, `Bisimilar`, `ProgBisimilar`), three-valued truth assignments (`TruthAssignment`), possible worlds (`PossibleWorld`), specifications (`Specification`), program generators (`ProgramGenerator`), interaction sequences (`evidenceHistory`, `generatorOutput`, `prog`, `hyp`, `act`, `worldResponse`, `framework`, `truth`, `evidence`), logical languages (`lang`), local and global semantic entailment (`LocalEntails`, `GlobalEntails`), theories (`theory`), and locally/globally valid program sets (`localPrograms`, `validPrograms`, `validPrograms_subset_localPrograms`, `empty_notMem_validPrograms`).
- `Papers/arxiv_2211_01341/Maturity.lean` — `IsValid`, `IsCorrect`, `IsComplete`, `IsMature`, `AchievesMaturity`, and both theory characterization propositions (`theory_subset_trueHyps_of_isCorrect`, `theory_subset_lang_of_isCorrect`, `theory_eq_trueHyps_of_isMature`).
- `Papers/arxiv_2211_01341/Translation.lean` — `TranslationFunction`, `Translatable`, `TranslationFunction.id`, `TranslationFunction.comp`, `AgentStage` with its `CategoryTheory.Category` instance, the round-trip corollary (`roundTrip_prog_simulates`, `roundTrip_maps_theory`, `roundTrip_image_theory_subset`), the repaired Main Translatability Theorem (`translatable_or_translatable_of_isMature_of_disjoint`, `translatable_or_translatable_of_isMature`), and the Final Limit Corollary (`eventually_translatable_of_achievesMaturity`).
- `Papers/arxiv_2211_01341/Examples.lean` — concrete intended-domain non-vacuity witnesses over `List Bool` (`exists_evolving_mature_pair`, `exists_mutual_translation_roundTrip`, `exists_theory_not_subset_lang`), public counterexamples establishing the necessity of disjointness `P ∩ H ⊆ {[]}` (`exists_mature_not_translatable_of_overlap`, `exists_achievesMaturity_not_eventually_translatable_of_overlap`), and a sharpness witness for non-antisymmetric simulation preorders (`exists_nonantisymm_only_reverse_translatable`).

## Correspondence with Source (`main.tex`, `arXiv:2211.01341`)

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2211_01341.*`) |
| :--- | :--- |
| Limit notation (`main.tex:169-174`) | `TrueInLimit`, `trueInLimit_iff` |
| Limit conjunction remark (`main.tex:176-178`) | `trueInLimit_and_iff` |
| Semantical framework (`main.tex:192-194`) | `SemanticalFramework` |
| Simulation & bisimilarity notation (`main.tex:195-197`) | `SemanticalFramework.Simulates`, `Bisimilar`, `ProgBisimilar` |
| Truth assignment (`main.tex:205`) | `TruthAssignment` (over `Cslib.Logic.Kleene.Value`) |
| Possible world (`main.tex:217-219`) | `PossibleWorld` |
| Specification (`main.tex:230-232`) | `Specification` |
| Program generator & interaction (`main.tex:242-263`) | `ProgramGenerator`, `evidenceHistory`, `generatorOutput`, `worldResponse`, `generatorOutput_zero`, `generatorOutput_succ` |
| Language, entailment, theory (`main.tex:295-310`) | `lang`, `LocalEntails`, `GlobalEntails`, `theory`, `trueHyps` |
| Program sets & remark (`main.tex:316-326`) | `localPrograms`, `validPrograms`, `validPrograms_subset_localPrograms`, `empty_notMem_validPrograms` |
| Generator properties (`main.tex:336-347`) | `IsValid`, `IsCorrect`, `IsComplete`, `IsMature`, `AchievesMaturity` |
| Proposition 1 (`main.tex:349-354`) | `theory_subset_trueHyps_of_isCorrect`, `theory_subset_lang_of_isCorrect` |
| Proposition 2 (mature theories) (`main.tex:356-369`) | `theory_eq_trueHyps_of_isMature` |
| Translation definition (`main.tex:376-389`) | `TranslationFunction`, `Translatable` |
| Composition & category remark (`main.tex:399-402`) | `TranslationFunction.id`, `TranslationFunction.comp`, `AgentStage`, `instCategoryAgentStage` |
| Corollary 1 (round-trip) (`main.tex:404-410`) | `roundTrip_prog_simulates`, `roundTrip_maps_theory`, `roundTrip_image_theory_subset` |
| Main Theorem (`main.tex:412-436`) | `translatable_or_translatable_of_isMature_of_disjoint`, `translatable_or_translatable_of_isMature` (repaired; see below) |
| Final Corollary (`main.tex:442-447`) | `eventually_translatable_of_achievesMaturity` (repaired; see below) |

## Formalization Notes

1. **Disjointness of non-empty programs and hypotheses in the Main Theorem (`main.tex:412-414`) and Final Corollary (`main.tex:442-447`, `arXiv:2211.01341`).**
   Section 3 introduces programs `P ⊂ S` (`main.tex:186`, with `e ∈ P`) and hypotheses `H ⊂ S` (`main.tex:203`, with `u(e) = ?` at `main.tex:205`) as subsets of strings `S`, without explicitly stating that `P` and `H` share no non-empty strings. In the proof of the Main Theorem (`main.tex:418-435`), the translation function `f : P^{w₁,γ}_m ∪ L^{w₁,γ}_m → P ∪ H` is defined separately on `L^{w₁,γ}_m` and on `P^{w₁,γ}_m`, which implicitly requires `P^{w₁,γ}_m ∩ L^{w₁,γ}_m = ∅`. Without disjointness, both the literal Main Theorem and the literal Final Corollary fail, even for strict proper subsets `P, H ⊂ List Bool` over a finite alphabet, linear-order semantical frameworks, a two-world specification `K`, a single world `w₁ = w₂ = w ∈ K`, and generators that are mature in every world of `K` at every stage:
   - `Papers.arxiv_2211_01341.exists_mature_not_translatable_of_overlap` refutes the literal Main Theorem (`main.tex:412-414`) under all standing hypotheses of `main.tex`.
   - `Papers.arxiv_2211_01341.exists_achievesMaturity_not_eventually_translatable_of_overlap` refutes the literal Final Corollary (`main.tex:442-447`) under the same hypotheses.
   - Adding the sharp per-stage disjointness hypothesis `Disjoint (localPrograms w₁ γ m) (lang w₁ γ m)` and `Disjoint (localPrograms w₂ δ n) (lang w₂ δ n)` (which follows uniformly from `∀ x, x ∈ P → x ∈ H → x = []`, i.e. `P ∩ H ⊆ {e}`) repairs both results: `translatable_or_translatable_of_isMature_of_disjoint`, `translatable_or_translatable_of_isMature`, and `eventually_translatable_of_achievesMaturity`.

2. **Non-antisymmetric simulation preorders in the proof of the Main Theorem (`main.tex:193, 428-435`, `arXiv:2211.01341`).**
   A semantical framework requires the simulation relation `≼_sim` only to be a preorder with minimum element `⊥` (`main.tex:193`), not a partial order. Consequently, a globally valid program `q ∈ V^{K,γ}_m` can satisfy `‖q‖ ≠ ⊥` while `q ≼_sim e` (bisimilar to `⊥`). When `γ` has such a program and `δ` has an antisymmetric simulation order, no forward translation function `γ → δ` exists (and the piecewise program map of `main.tex:429-433` maps `e` to `p^{w₂,δ}_n ≠ e`, violating condition (1)), as witnessed by `Papers.arxiv_2211_01341.exists_nonantisymm_only_reverse_translatable`. However, the disjunctive Main Theorem remains valid for arbitrary preorders once disjointness holds: if such a `q ∈ V^{K,γ}_m` exists, mapping `e ↦ e` and every other program in `P^{w₂,δ}_n` to `q` (and every `s ∈ L^{w₂,δ}_n` to `h^{w₁,γ}_m`) yields a reverse translation `δ → γ` (`translatable_of_isMature_of_exists_valid_sim_empty`).

3. **Typographical clarifications in `main.tex` (`arXiv:2211.01341`).**
   In condition (6) of the translation definition (`main.tex:385`), `p₁, p₂ ∈ P^{w₁,δ}_m` is formalized with the intended source generator `P^{w₁,γ}_m` matching the domain of `f` (`main.tex:377`). In the Main Theorem (`main.tex:413`), the quantifier "For every possible world `w ∈ K`" is formalized in full two-world generality `w₁, w₂ ∈ K` matching the theorem's own conclusion (`main.tex:413`) and the translation definition (`main.tex:377`). Since a translation function has domain `P^{w₁,γ}_m ∪ L^{w₁,γ}_m` (`main.tex:377`) while an arbitrary theory `T^{w₁,γ,K}_m` need not be contained in `L^{w₁,γ}_m` (`main.tex:312`, witnessed by `exists_theory_not_subset_lang`), condition (7) constrains elements of `T^{w₁,γ,K}_m` lying in the domain `P^{w₁,γ}_m ∪ L^{w₁,γ}_m` (which equals all of `T^{w₁,γ,K}_m` whenever `γ` is correct, by `theory_subset_lang_of_isCorrect`).

4. **Implicit domain hypotheses in `main.tex` (`arXiv:2211.01341`).**
   - `e ∈ H` (`[] ∈ H`) in `TruthAssignment`: `main.tex:205` defines a truth assignment as a function `u : H → {t, f, ?}` satisfying `u(e) = ?`, which implicitly requires `e ∈ H` (mirroring `e ∈ P` at `main.tex:186`).
   - `w ∈ K` and `K.Nonempty` in Remark 2 (`main.tex:324-326`): if `K = ∅`, then `V^{∅,δ}_n = P`, so `e ∈ V^{∅,δ}_n` (since `e ∈ P`) and `V^{∅,δ}_n` need not be contained in `P^{w,δ}_n`. Requiring `w ∈ K` in `validPrograms_subset_localPrograms` and `K.Nonempty` in `empty_notMem_validPrograms` makes both parts of Remark 2 valid.

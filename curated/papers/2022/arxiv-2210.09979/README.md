# Multivariate Super-Resolution without Separation (`arXiv:2210.09979`)

Lean 4 formalization of Bakytzhan Kurmanbek and Elina Robeva, *"Multivariate Super-Resolution without Separation"* (`arXiv:2210.09979`, submitted 2022-10-18), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or megatheorems.

## Formalization Notes

All source citations below refer to `main.tex` (`arXiv:2210.09979`).

### Repaired Discrepancies

1. **Lemma 2.3 (`main.tex:281`) — Open-cube vs. closed-cube condition on `Q`**
   - *Source statement*: Requires the dual polynomial `Q` to be nonnegative on `interior(𝕀^d)` and vanish only on `Θ`.
   - *Discrepancy*: A continuous certificate nonnegative on `(0, 1)^d` and positive on `(0, 1)^d \ Θ` may vanish on the boundary `∂([0, 1]^d)`, admitting distinct boundary-supported measures with identical measurements.
   - *Formalization*: `Papers.arxiv_2210_09979.lem_2_literal_counterexample` (`d = 1, K = 1, M = 3`, `Q(t) = t(t - 1/2)^2`, `μ̂ = δ_{1/2} + δ_0`) witnesses the literal failure; `Papers.arxiv_2210_09979.lem_2_repaired` proves uniqueness when `Q ≥ 0` on closed `[0, 1]^d` and vanishes on `[0, 1]^d` precisely on `Θ` (matching Lemma 2.4 and the proof in Appendix A, `main.tex:538`).
   - Additionally, `Papers.arxiv_2210_09979.lem_uni_literal_counterexample` notes that Lemma B.1 (`main.tex:542-544`) requires `T' ⊂ interior(𝕀)` (not closed `𝕀`), failing for `T' = {0}` at `M = 3`.

2. **Definition 3.5 (`main.tex:368`) and Lemma E.1 (`main.tex:627`) — Limit-point count and parity/regularity hypotheses**
   - *Source statement*: Definition 3.5 requires all `M - 1` interior limits to belong to an `ε`-separated set `T'` of size `≤ K` where every element has even multiplicity except one appearing once; Lemma E.1 requires `M ≥ 2K + 2` without stating `Even M`, positive orientation of `φ`, `ε`-separation of `T'`, continuity of `F'` at `T'`, or upper boundedness of `F'`.
   - *Discrepancy*: Including the singleton limit in `T'` makes `K = 1, M = 4` vacuous (`3` interior points cannot map into a singleton set with one point appearing once and the rest evenly), and omitting `Even M` makes the $T^*_{1,\varepsilon}$ condition vacuously satisfied at odd `M = 5`.
   - *Formalization*: `Papers.arxiv_2210_09979.def_admissible_sequence_literal_vacuity` establishes the literal `K = 1, M = 4` vacuity; `Papers.arxiv_2210_09979.lem_5_literal_counterexample` shows literal Lemma E.1 fails at `K = 1, M = 5` for `F'(t) = |t - 1/2|`; `Papers.arxiv_2210_09979.lem_5_non_tstar_counterexample` confirms the $T^*$ condition is sharp at `K = 1, M = 4`; and `PaperLib`'s `Real.IsAdmissibleWitness` + `Papers.arxiv_2210_09979.lem_5_repaired` state and prove the amended statement (`Even M`, positive orientation, `T'` `ε`-separated, `t₀ ∈ [0, 1] \ T'`, `F'` continuous at `T'` and bounded above on `[0, 1]`).

3. **Lemma 3.9 (`main.tex:469-487`, `main.tex:478`) — Evaluation point typo and disjoint support boxes**
   - *Source statement*: Writes `θ = θ_{k,ε}` in the third branch of `G⁰` (`main.tex:478`) and does not explicitly assume pairwise disjointness of the `ε`-boxes `θ_{k,ε}`.
   - *Discrepancy*: The proof (Appendix D, `main.tex:606`) evaluates at the atom center `θ_k` and requires `{θ_{k,ε}}_k` to be pairwise disjoint (`2ε < sep`); overlapping boxes count shared mass across multiple summands.
   - *Formalization*: `Papers.arxiv_2210_09979.lem_4_literal_counterexample` (`d = 1, K = 2, M = 6, ε = 1/3`) constructs overlapping boxes where the literal bound fails; `Papers.arxiv_2210_09979.lem_4_repaired` proves the bound with `θ_k` and `2ε < sep`.

4. **Proposition 3.10 (`main.tex:495`) — Dimensional factor in the generalized Wasserstein bound**
   - *Source statement*: Gives the transport term `(ε + 3α)||μ_{K,ε}||_{TV}`.
   - *Discrepancy*: `θ_{k,ε}` is an `ℓ_∞` box of radius `ε`, whose `ℓ_1` ground diameter from center `θ_k` is `d * ε`, not `ε`.
   - *Formalization*: `Papers.arxiv_2210_09979.prop_0_literal_counterexample` (`d = 4, K = 1, M = 10`) violates the literal bound with `ε`; `Papers.arxiv_2210_09979.prop_0_sharp` and `Papers.arxiv_2210_09979.prop_0_repaired` establish the bound with `(d * ε + 3α)` (and sharp `((d * ε + α), 4||b||/gBar + 2||b⁰||)`).

5. **Proposition 3.11 (`main.tex:501-505`, Appendix E `main.tex:624-683`) — Unsatisfiable $T^*$ assumption, `d = 1`, and box separation**
   - *Source statement*: Assumes `{F_{T_{Ω_i}}} ∪ {ψ^{(i)}_m}` are $T^*_{K,\varepsilon}$-systems for every partition `{Ω_1, ..., Ω_d}`, omits `2ε < sep`, and states `gBar = (d - 1) d^{K-2}` for all `d`.
   - *Discrepancy*: Discontinuous step functions `F_{T'}` need not form $T^*$-systems even for monomials (`prop_1_tstar_vacuous`); `(d - 1) d^{K-2}` vanishes at `d = 1`; and overlapping `ε`-boxes break the partition lower bound in Appendix E.
   - *Formalization*: `Papers.arxiv_2210_09979.prop_1_tstar_vacuous`, `Papers.arxiv_2210_09979.prop_1_literal_d1_counterexample`, and `Papers.arxiv_2210_09979.prop_1_literal_sep_counterexample` document these three points; `Papers.arxiv_2210_09979.prop_1_univariate`, `Papers.arxiv_2210_09979.prop_1_repaired` (`d ≥ 2, 2K + 1 ≤ M, 2ε < sep`), and `Papers.arxiv_2210_09979.prop_1_d1` (`d = 1, gBar = 1`) prove the away-from-support dual certificate directly from continuous $T$-systems (Lemma B.1) and compactness.

### Refuted Key Results and Dependent Omissions

6. **Proposition 3.12 (`main.tex:507-514`, Appendix F `main.tex:717-752`) and Theorem 3.7 (`main.tex:399-418`, Appendix G `main.tex:753-787`)**
   - *Vacuous $T^*$-system hypotheses*: Proposition 3.12 (`main.tex:510-511`) and Theorem 3.7 (`main.tex:414-415`) simultaneously require `{F^+_{t'}} ∪ φ` and `{F^-_{t'}} ∪ φ` (for `F^- = -F^+`) to be $T^*_{K,\varepsilon}$-systems and require `{F^+_{t'}} ∪ φ` to be a $T^*_{K,\varepsilon}$-system. Reversing the sign of column `0` negates the determinant, making joint $T^*$-positivity impossible for any `φ` (`Papers.arxiv_2210_09979.prop_2_tstar_plus_minus_contradiction`), and for `0 < ε < 1/4` and `t' ∈ (ε, 1 - ε)`, placing an admissible sequence outside `[t' - ε, t' + ε]` makes column `0` identically zero (`Papers.arxiv_2210_09979.prop_2_tstar_plus_impossible`). Together these show both conditions are unsatisfiable under `2 ≤ d`, `1 ≤ K`, `Even M ≥ 2K + 2`, and `2ε < sep` (`Papers.arxiv_2210_09979.prop_2_hypotheses_vacuous`).
   - *Irreparability beyond $T^*$ vacuity*: Even if the unsatisfiable $T^*$ assumptions are dropped while retaining every sound standing hypothesis of Proposition 3.12 (positively oriented continuous $T$-systems on `[0, 1]`, `Even M`, `2K + 2 ≤ M`, `2ε < sep`), Proposition 3.12 remains false: `Papers.arxiv_2210_09979.prop_2_of_tsystem_refuted` constructs a positive continuous $T$-system at `d = 3, K = 1, M = 4` (`(1 - |t - 1/2|/2) * t^m`) admitting no dual certificate `Q⁰` for `s = 1` and `α ∈ [0, 1]`. (The sound standing hypotheses themselves are shown jointly inhabited by shifted Gaussians in `Papers.arxiv_2210_09979.prop_2_standing_hypotheses_nonvacuous`.)
   - *Appendix F formula failure*: In `main.tex:512` and Appendix F (`main.tex:730-752`), combining `d - 1` factors for `F^\pm` with one factor for `F^+` produces `(-1)^{d-1}` rather than `-1`, giving `α = 1 + (-1)^{d-1}/q^{\pi_*}_{\max}(\varepsilon) > 1` for odd `d ≥ 3` (outside `[0, 1]`), mismatching `-1 + α` when `q_{\max} > 1`, and allowing `Q⁰ < -1` on `[0, 1]^3` (`Papers.arxiv_2210_09979.prop_2_apx_F_refuted`).
   - *Omitted dependent (Theorem 3.7)*: Because Theorem 3.7 (`main.tex:399-418`, proof in Appendix G `main.tex:753-787`, which also has local discrepancies `δ' ≥ (1 + LR)δ` vs. `δ + LR` and `t^{(d)}_k` vs. `t^{(i)}_k` in condition 4) strictly depends on refuted Proposition 3.12 and the unsatisfiable conditions 3–4, Theorem 3.7 is omitted rather than proved under vacuous hypotheses.

## Source & Attribution

- **Title**: *Multivariate Super-Resolution without Separation*
- **Author(s)**: Bakytzhan Kurmanbek, Elina Robeva
- **Copyright**: Copyright © 2022 Bakytzhan Kurmanbek, Elina Robeva (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.09979 (`arXiv:2210.09979`); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This formalization covers all mathematical setup definitions, the complete noiseless super-resolution recovery theory (Theorem 2.2 via Lemma B.1, Lemma 2.3, Lemma 2.4, and tensor-product collocation full rank), the noisy tail and near-support dual-certificate error bounds (Lemma 3.8, repaired Lemma 3.9, and repaired Proposition 3.10), the combinatorial partition inequalities (Lemma E.2, Lemma E.3), repaired admissible sequences and univariate $T^*$-system interpolation (Lemma E.1), and the repaired away-from-support dual certificate (Proposition 3.11) under $T$-system hypotheses alone—all verified under standard Lean axioms.

Because Proposition 3.12 (`main.tex:507-514`, Appendix F `main.tex:717-752`) and the $T^*$-system conditions of Theorem 3.7 (`main.tex:414-415`) do not hold as stated (see below and [Formalization Notes](#formalization-notes)), Proposition 3.12 is formally refuted under standard Lean axioms rather than assumed, and Theorem 3.7 (`main.tex:399-418`, proof in Appendix G `main.tex:753-787`) is omitted as strictly dependent on Proposition 3.12 and those unsatisfiable conditions.

## Refuted Key Results

- **Proposition 3.12 (`main.tex:507-514`, Appendix F `main.tex:717-752`, `arXiv:2210.09979`)** — Disproved under standard Lean axioms in `Papers/arxiv_2210_09979/Refutation.lean` (see [Formalization Notes](#formalization-notes)) via `Papers.arxiv_2210_09979.prop_2_tstar_plus_minus_contradiction` (`{F^+_{t'}} ∪ φ` and `{F^-_{t'}} ∪ φ` cannot both form $T^*_{K,\varepsilon}$-systems for `1 ≤ K`, `Even M ≥ 2K + 2`, `0 < ε < 1/2`), `Papers.arxiv_2210_09979.prop_2_tstar_plus_impossible` (`{F^+_{t'}} ∪ φ` alone fails $T^*_{K,\varepsilon}$ for `0 < ε < 1/4`, `t' ∈ (ε, 1 - ε)`), `Papers.arxiv_2210_09979.prop_2_hypotheses_vacuous` (both the $F^\pm$ condition `main.tex:510, 414` and the $F^+$ condition `main.tex:511, 415` are unsatisfiable for every `ψ` under `2 ≤ d`, `1 ≤ K`, `Even M ≥ 2K + 2`, `0 < ε`, `IsEpsSeparatedTuple θ sep`, `2ε < sep`), `Papers.arxiv_2210_09979.prop_2_of_tsystem_refuted` (even after dropping the vacuous $T^*$-system conditions, the cusp-weighted positive $T$-system `(1 - |t - 1/2|/2) * t^m` at `d = 3, K = 1, M = 4` admits no dual certificate `Q⁰` for `s = 1` and `α ∈ [0, 1]`), and `Papers.arxiv_2210_09979.prop_2_apx_F_refuted` (the Appendix F product construction yields `α = 1 + (-1)^(d-1)/qMax = 3/2 > 1` at `d = 3`, mismatches `-1 + α`, and violates `Q⁰ ≥ -1` on `[0, 1]^3`), paired with the shifted-Gaussian non-vacuity witness `Papers.arxiv_2210_09979.prop_2_standing_hypotheses_nonvacuous` confirming that all sound standing hypotheses of Proposition 3.12 are jointly inhabited.
- **Downstream results not formalized (depend on refuted Proposition 3.12, `Papers.arxiv_2210_09979.prop_2_hypotheses_vacuous` / `Papers.arxiv_2210_09979.prop_2_of_tsystem_refuted`)**: Theorem 3.7 (`main.tex:399-418`, proof in Appendix G `main.tex:753-787`, `arXiv:2210.09979`), which invokes Proposition 3.12 directly and imposes the unsatisfiable $F^\pm$ and $F^+$ $T^*$-system conditions (`main.tex:414-415`).

## Module Map

### Paper Formalization (`Papers/arxiv_2210_09979/`)

- `Papers/arxiv_2210_09979.lean` — Top-level export module importing all paper components.
- `Papers/arxiv_2210_09979/Setup.lean` — Unit hypercube `[0, 1]^d` with `ℓ₁` ground metric, Frobenius tensor space `TensorSpace`, tensor-product PSF apparatus `shiftedPsf`/`tensorKernel`/`measureEval`/`tensorPoly`, feasibility program `IsProgramSolution`, sparse atomic measures, separation `IsEpsSeparatedTuple`, generalized Wasserstein distance `genWassDist`, residual `residual`, and Lipschitz smoothness `IsApparatusLipschitz`.
- `Papers/arxiv_2210_09979/Noiseless.lean` — Univariate $T$-system certificate `lem_uni` (with boundary counterexample `lem_uni_literal_counterexample`), repaired uniqueness `lem_2_repaired` (with open-cube counterexample `lem_2_literal_counterexample`), dual certificate `lem_2_1`, full column rank `collocation_full_rank`, exact noiseless recovery `theo_1`, and shifted-Gaussian witness `theo_1_nonvacuous_witness`.
- `Papers/arxiv_2210_09979/NoisyErrorBounds.lean` — `ℓ_∞` box neighborhoods `atomBox`/`supportNeighborhood` and disjointness `pairwise_disjoint_atomBox_of_sep`, certificate predicates `IsDualCertQ`/`IsDualCertQ0`, tail bound `lem_3`/`lem_3_interior`, repaired near-support bound `lem_4_repaired` (with `lem_4_literal_counterexample`), and generalized Wasserstein stability `prop_0_sharp`/`prop_0_repaired` (with dimensional counterexample `prop_0_literal_counterexample`).
- `Papers/arxiv_2210_09979/DualCertificates.lean` — Partition inequalities `lem_6`, `lem_7_nat`, `lem_7`; repaired interpolation `lem_5_repaired`, literal vacuity `def_admissible_sequence_literal_vacuity`, odd-order counterexample `lem_5_literal_counterexample`, and $T^*$-sharpness `lem_5_non_tstar_counterexample`; step function `stepAway`, vacuity `prop_1_tstar_vacuous`, repaired away-from-support certificates `prop_1_univariate`/`prop_1_repaired`/`prop_1_d1`, literal counterexamples `prop_1_literal_d1_counterexample`/`prop_1_literal_sep_counterexample`, and shifted-Gaussian witness `prop_1_nonvacuous_witness`.
- `Papers/arxiv_2210_09979/Refutation.lean` — Step functions `stepPlus`/`stepMinus`, vacuity theorems `prop_2_tstar_plus_minus_contradiction`/`prop_2_tstar_plus_impossible`/`prop_2_hypotheses_vacuous`, refutation `prop_2_of_tsystem_refuted`, Appendix F counterexample `prop_2_apx_F_refuted`, and non-vacuity witness `prop_2_standing_hypotheses_nonvacuous`.

### Supporting Library Modules (`PaperLib/`)

- `PaperLib.Analysis.Approximation.TchebychevSystem.Basic` — Continuous and positively oriented $T$-systems, Haar-subspace equivalence, ECT bridges, zero-counting bounds, and monomial/exponential/shifted-Gaussian witnesses.
- `PaperLib.Analysis.Approximation.TchebychevSystem.NodalZeros` — Nodal and non-nodal zero counting for $T$-systems.
- `PaperLib.Analysis.Approximation.TchebychevSystem.KarlinStudden` — Karlin–Studden nonnegative $T$-system polynomials with prescribed interior zeros.
- `PaperLib.Analysis.Approximation.TchebychevSystem.TStarSystem` — $\varepsilon$-separated subsets, $(K, \varepsilon)$-admissible node sequences, $T^*_{K,\varepsilon}$-systems, and majorization/interpolation (`exists_ge_eq_on`).
- `PaperLib.MeasureTheory.OptimalTransport.GeneralizedWasserstein` & `PaperLib.MeasureTheory.OptimalTransport.UnbalancedTransport` — Generalized Wasserstein distance and unbalanced optimal transport foundations.

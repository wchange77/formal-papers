# Ambiguities in Direction-of-Arrival Estimation with Linear Arrays (`arXiv:2110.10756v1`)

This directory contains a complete Lean 4 formalization of the mathematical definitions, theorems, lemmas, propositions, examples, and ambiguity classifications from:

> Frederic Matter, Tobias Fischer, Marius Pesavento, Marc E. Pfetsch,
> *Ambiguities in Direction-of-Arrival Estimation with Linear Arrays*,
> `arXiv:2110.10756v1` (`TSP_identifiability.tex`), DOI: `10.1109/TSP.2022.3200548`.

Every theorem is verified in `namespace Papers.arxiv_2110_10756` strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom or conjectured axioms. Several minor local statement discrepancies discovered during formalization are documented with machine-checked counterexamples and sharp repairs in [Formalization Notes](#formalization-notes) and summarized below.

## Source & Attribution

- **Title**: *Ambiguities in Direction-of-Arrival Estimation with Linear Arrays*
- **Author(s)**: Frederic Matter, Tobias Fischer, Marius Pesavento, Marc E. Pfetsch
- **Copyright**: Copyright © 2021 Frederic Matter, Tobias Fischer, Marius Pesavento, Marc E. Pfetsch (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.10756 (`arXiv:2110.10756v1`); DOI: https://doi.org/10.1109/TSP.2022.3200548; arXiv eess.SP (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Compiled Source Coverage

- **Compiled TeX source**: `TSP_identifiability.tex` (`\end{document}` at line 1992). `symmetricNLA.tex` is an uncompiled source file outside the paper and is excluded.
- **Scope exclusions (empirical tables and concluding prose)**: Table `tab:BigArrayStats` (`TSP_identifiability.tex:1935-1963`), which reports empirical SCIP/CPLEX solver solution counts, runtimes, and branch-and-bound node counts, and Section 6 (`sec:Conclusion`, `TSP_identifiability.tex:1967-1988`), which summarizes qualitative takeaways and poses an open question for non-symmetric arrays, contain empirical measurements and concluding prose rather than formalizable mathematical theorems.

## Shared Library Modules Added

Two reusable paper-independent modules were extracted into `PaperLib/`:

- `PaperLib/RingTheory/RootsOfUnity/MinimalVanishingSum.lean` (`rootsOfUnity.IsMinimalVanishingSum`, Mann's 1965 order bound `mann_minimalVanishingSum_pow_eq_one` and block decomposition `exists_partition_minimalVanishingSum`, impossibility of length-1 and unit-coefficient length-4 minimal vanishing sums, length-6 repeated-root impossibility, and finiteness of normalized complex minimal vanishing sums).
- `PaperLib/LinearAlgebra/Determinant/SchurQuotient.lean` (`YoungDiagram.betaRev`, `YoungDiagram.diagramOfArray`, Jacobi's generalized Vandermonde–Schur quotient `Matrix.det_genVandermonde_eq_diagramSchurPoly_mul_vandermonde`, full symmetric-group Bender–Knuth action `TauCeti.BoundedSSYT.permEquiv`, and branching-rule cardinality formulas).

## Module Map (`Papers/arxiv_2110_10756/`)

| Module | Source Sections / Labels | Key Declarations |
| :--- | :--- | :--- |
| `Defs.lean` | §2 (`def:ambiguoussetarclengths`, `(A1)`–`(A3)`), §3.1–3.2, §4.1 (`eq:FeasibilityProblem`) | `electricalAngle`, `steeringMatrix`, `doaSteeringMatrix`, `IsAmbiguousDoA`, `IsAmbiguousElec`, `elecAngleDomain`, `doaAngleDomain`, `arrayShape`, `ssytWeightMatrix`, `mvsAngle`, `mipBlockSizes`, `AmbiguityMIPSolution`, `MIPFeasible` |
| `VandermondeSchur.lean` | §3.1–3.2 (`eq:GVD`, `Lem_YoungRule`, `tab:SSYTs`, `Ex_young`, `fig_young`) | `genVandermondeDet_eq_eval_diagramSchurPoly_mul`, `not_isAmbiguousDoA_ula`, `lem_youngRule`, `eval_diagramSchurPoly_shift_elec`, `table1_fin2`–`table1_fin5`, `ex_young_ambiguousDoA_witness` |
| `VanishingSums.lean` | §3.4 (`eq_nontrivialsum`, `fig_nontrivial`, `rem:NoEasyFormulation`, `assump:SchurPoly`, `thm:reducevansum1`, `rem:NoMinVanSum14`, `ex:LimitationOfApproach`) | `eval_diagramSchurPoly_cexp`, `eq_nontrivialsum`, `sum_cexp_I_mul_eq_zero_iff_cos_sin`, `IsRotatedMinimalVanishingDecomp`, `SatisfiesAssumptionA4`, `thm_reducevansum1`, `no_minimalVanishingSum_len_one`, `no_minimalVanishingSum_unit_four`, `phiLimit`, `not_satisfiesAssumptionA4_r0134` |
| `MIPTheory.lean` | §4 (`eq:FixingPhi`, `thm:OrderingFixing`, `lem:FeasSoluMIPisDoA`, `lem:DoAisFeasSoluMIP`, `thm:uniformpartamb`, `prop:FindAllUniformAGS`, `rem:DivideIntoPartitions`) | `eval_diagramSchurPoly_cexp_shift_eq_zero_iff`, `not_orderingFixing_literal`, `orderingFixing_unordered`, `orderingFixing_stabilizer_hasBoundX`, `orderingFixing_sort`, `feasSoluMIP_isAmbiguousDoA`, `doaIsFeasSoluMIP_sort`, `uniformPartAmb_isAmbiguousDoA`, `findAllUniformAGS`, `mipFeasible_iff_exists_partition` |
| `Examples.lean` | §3.2–3.4, §5.1 (`ex:InfiniteSolutions`, `fig_tableaux_ex2`, `tab:r0134UniqueAmbs`) | `ssyt134Shape_eq_arrayShape`, `eval_diagramSchurPoly_eq_zero_iff_real_imag`, `isMinimalVanishingSum_nontrivialSix`, `exInfClass1`, `exInfClass2`, `exInfClass3`, `not_exInfClass3_arccos_neg_pi_mul_literal`, `exInfClass3_arccos_repair`, `r0134UniqueTable_mipFeasible` |
| `LargeArrayBlocks.lean` | §5.2 (`ex:LargeArray`, `tab:fDef`) | `rLarge`, `ssytCard_rLarge`, `rLarge_non14_partitions`, `f2Vec`, `f3Vec`, `f5Vec`, `f6LiteralVec`, `f6Vec`, `sum_cexp_f6Vec`, `not_sum_cexp_f6Literal_five_eq_zero`, `Mod15ShiftSeparated` |
| `LargeArrayExamples.lean` | §5.2 (`ex:LargeArray`, `tab:BigArrayAmbs`) | `rLarge_mipFeasible_of_blocks`, `not_eval_schur_large_of_f6Literal_five`, `row1Vec`–`row14Vec`, `row1_ambiguity`–`row14_ambiguity`, `rows_2_3_5_6_7_9_noncolliding_witnesses`, `rows_10_to_14_noncolliding_witnesses`, `not_injective_row2_collision`–`not_injective_row14_collision`, `row8Vec_collision_at_one_fifth`, `rLargeUniformPrinted11_missing_neg_pi`, `rLargeUniformAngle_eq_row1_perm`, `not_rLargeUniformAngle_in_row1_half_box` |

Exported at the root via `Papers/arxiv_2110_10756.lean`.

## Formalization Notes

Five minor statement discrepancies in `arXiv:2110.10756v1` were identified, disproved by explicit standard-Lean-axioms counterexamples, and sharply repaired:

1. **Theorem 4.1 (`thm:OrderingFixing`, `L1190-1199`)**: Arbitrary permutations break `(9j)` (`HasUniquePhi`) when `τ ≠ 1` and the `(9k)` upper bound (`HasBoundX`) when `τ 0 ≠ 0` (`not_orderingFixing_literal`); sharp repairs: `orderingFixing_unordered`, `orderingFixing_stabilizer_hasBoundX`, `orderingFixing_sort`.
2. **Example 5.1 (`ex:InfiniteSolutions`, Class 3, `L1616-1627`)**: Printed `γ = arccos(-π v)` and parameter range `v ∈ (-π, π)` should be `γ = arccos(v)` and `v ∈ (-1, 1)` with `v ≠ ±1/3` (at `v = 1`, entry 4 repeats `-π = Φ_1`; `not_exInfClass3_arccos_neg_pi_mul_literal`, `exInfClass3_arccos_repair`, `not_exInfClass3_mem_domain_of_pi_interval`, `exInfClass3_collision_third`, `exInfClass3_collision_neg_third`).
3. **Table III (`tab:fDef`, `f_6^{(5)}`, `L1854`)**: Literal `v - 3/5` yields nonzero exponential sums (`not_sum_cexp_f6Literal_five_eq_zero`) and breaks Schur vanishing on Rows 10–13 (`k = 5`, 0-indexed `4`) and Row 14 whenever `k₁ = 5` or `k₂ = 5` (`not_eval_schur_large_rows10_to_13_of_f6Literal_five`, `not_eval_schur_large_row14_of_f6Literal_five`, `not_eval_schur_large_of_f6Literal_five`); repaired via cyclic offset `v - 1/3` (`f6Vec 4`).
4. **Example 5.2 (`ex:LargeArray`) Uniform Ambiguity (`L1867-1878, 1892`)**: The printed 11-entry vector omits `-π` (`rLargeUniformPrinted11_missing_neg_pi`); the repaired 12-entry `rLargeUniformAngle` matches a permutation of Row 1 at `(1/6, 2/6, 3/6, 4/6, 5/6)` over `(0, 1)` (`rLargeUniformAngle_eq_row1_perm`), whereas no tuple with `v_5 < 1/2` realizes it (`not_rLargeUniformAngle_in_row1_half_box`).
5. **Table IV (`tab:BigArrayAmbs`, `L1881-1933`)**: Direct concatenations are non-monotone without sorting (`not_strictMono_row1Vec`); while Rows 1, 4, and 8 are injective on their printed domains (`row8Vec_collision_at_one_fifth` gives boundary sharpness at `v₁ = 1/5` against `(0, 2/5)`), Rows 2, 3, 5, 6, 7, 9, 10, 11, 12, 13, and 14 admit interior collisions (`not_injective_row2_collision`–`not_injective_row14_collision`); Rows 6 (`0 < u < 1/3` vs. `2/5`) and 12 (`0 < v < 1/2` vs. `2/3`) mismatch Table III (`tab:fDef`); Rows 10, 12, 14 omit `$w \in (0, f_{6,\max}^{(k)})$` (`2/5, 2/5, 2/5, 1/15, 1/15, 2/3` for `k = 1, …, 6`); and Row 14 prints `f_6^{k_1}(0)` without parentheses around `k_1`.

### 1. Permutation Invariance in Theorem 4.1 (`thm:OrderingFixing`)

- **Compiled source**: `TSP_identifiability.tex:1190-1199` (`arXiv:2110.10756v1`).
- **Discrepancy**: Theorem 4.1 states that for any feasible solution $\mathbf{X}$ of `(9)` (`eq:FeasibilityProblem`) and any permutation $\tau \in S_M$, there exists a feasible solution $\tilde{\mathbf{X}}$ with $\tilde{\boldsymbol{\Phi}} = (\Phi_{\tau(1)}, \dots, \Phi_{\tau(M)}) \in [-\pi d, \pi d]^M$. Literally enforcing all constraints `(9a)`–`(9k)` and the variable-domain lines fails in two ways:
  1. Constraint `(9j)` (`HasUniquePhi`) enforces $\Phi_1 = -\pi d$ and strict ordering $\Phi_1 < \dots < \Phi_M$, which breaks for every $\tau \ne \mathrm{id}$ when $\boldsymbol{\Phi}$ is strictly increasing.
  2. Even dropping `(9j)`, constraint `(9k)` (`HasBoundX`) couples the integer wrap variables $x_\ell$ specifically to index $1$ ($\Phi_1 = -\pi d$) via $-\frac{1}{2} d \sum_{m=1}^M \alpha_{m,\ell} - 1 \le x_\ell \le \frac{1}{2} d \left(\sum_{m=2}^M \alpha_{m,\ell} - \alpha_{1,\ell}\right)$, whose upper bound fails whenever $\tau$ moves a strictly positive angle into position $1$.
- **Counterexample**: `Papers.arxiv_2110_10756.not_orderingFixing_literal` (`MIPTheory.lean`) exhibits the 3-sensor array $\mathbf{r} = (0, 1, 3)$, $d = 1$, a full feasible solution $\mathbf{X}$ with $\mathbf{X}.\boldsymbol{\Phi} = (-\pi, -\pi/3, \pi/3)$, and $\tau = (0\;2) \in S_3$, proving that no solution $\mathbf{X}'$ with $\mathbf{X}'.\boldsymbol{\Phi} = \mathbf{X}.\boldsymbol{\Phi} \circ \tau$ satisfies the `(9k)` upper bound (`HasBoundX`) or full feasibility (`IsFull`).
- **Sharp repairs**:
  - `orderingFixing_unordered`: arbitrary $\tau \in S_M$ preserves all algebraic and phase constraints `(9a)`–`(9i)` and the variable-domain constraints.
  - `orderingFixing_stabilizer_hasBoundX`: if $\tau(0) = 0$ (stabilizer of the first coordinate), then `(9k)` (`HasBoundX`) is also preserved.
  - `orderingFixing_sort`: for any injective unordered solution attaining $-\pi d$, sorting by the unique ordering permutation $\tau$ restores all constraints `(9a)`–`(9k)` and variable-domain constraints (`IsFull`).

### 2. Angle Conversion, Parameter Range, and Distinctness in Example 5.1 (`ex:InfiniteSolutions`, Class 3)

- **Compiled source**: `TSP_identifiability.tex:1616-1627` (`arXiv:2110.10756v1`).
- **Discrepancies**:
  1. Line 1617 prints $\gamma = \arccos(-\pi v)$ for the DoA corresponding to electrical angle $\Phi_4 = -\pi v$ ($d = 1$). Because $\Phi = -\pi d \cos \theta$, the exact relation is $\gamma = \arccos(v)$; $\arccos(-\pi v)$ is undefined as a real inverse cosine for $|v| > 1/\pi$ and gives the wrong electrical angle even for $v \in (-1/\pi, 1/\pi)$ when $v \ne 0$ (as well as at $v = 1/2$, where `Real.arccos (-π / 2) = π` gives electrical angle $\pi \ne -\pi/2$).
  2. Line 1617 states $v \in (-1, 1)$, whereas line 1626 writes $v \in (-\pi, \pi)$. For $v \in (-\pi, -1] \cup (1, \pi)$ (e.g., $v = 2 \in (-\pi, \pi)$), $-\pi v \notin [-\pi, \pi) = \Omega$.
  3. Ordering and distinctness note: $-\pi[1, 1/3, -1/3, v]^\top$ is strictly increasing iff $v < -1/3$, has entries in $[-\pi, \pi)$ iff $v \in (-1, 1]$, and is injective on $(-1, 1)$ iff $v \ne \pm 1/3$ (at $v = 1$, entry $4$ equals $-\pi = \Phi_1$; at $v = \pm 1/3$, it collides with entries $2, 3$).
- **Counterexamples and repairs** (`Examples.lean`):
  - `not_exInfClass3_arccos_neg_pi_mul_literal` and sharp repair `exInfClass3_arccos_repair`.
  - `not_exInfClass3_mem_domain_of_pi_interval` and exact domain equivalence `exInfClass3_mem_elecAngleDomain_iff`.
  - `exInfClass3_strictMono_iff`, `exInfClass3_injective_iff`, `exInfClass3_collision_third`, `exInfClass3_collision_neg_third`, and sorted full-MIP realization `exInfClass3_mipFeasible_sorted` for all $v \in (-1, 1) \setminus \{\pm 1/3\}$.

### 3. Block Vector $\mathbf{f}_6^{(5)}(v)$ in Table III (`tab:fDef`)

- **Compiled source**: `TSP_identifiability.tex:1854, 1920-1930` (`arXiv:2110.10756v1`).
- **Discrepancy**: Table III (`tab:fDef`) prints $\mathbf{f}_6^{(5)}(v) = \pi[v - 1,\, v - \tfrac{3}{5},\, v - \tfrac{4}{15},\, v + \tfrac{2}{15},\, v + \tfrac{8}{15},\, v + \tfrac{14}{15}]$. Because $v - \tfrac{3}{5}$ is printed instead of $v - \tfrac{1}{3}$ (missing the rotated nontrivial 6-term minimal vanishing sum pattern), the sum of unit-circle exponentials never vanishes for any $v \in \mathbb{R}$, and every Table IV (`tab:BigArrayAmbs`) row invoking literal $\mathbf{f}_6^{(5)}$—Rows 10 (`k = 5`), 11 (`k = 5`), 12 (`k = 5`), 13 (`k = 5`), and Row 14 whenever $k_1 = 5$ or $k_2 = 5$ (0-indexed `k = 4` in Lean)—fails to annihilate the Schur polynomial of $\mathbf{r} = (0,1,2,3,4,5,6,7,8,9,10,12)$ across $w \in (0, 1)$ (and for all $w \in \mathbb{R}$ in Rows 10–13 and Row 14 with $k_1 \ne k_2$).
- **Counterexamples and repair** (`LargeArrayBlocks.lean`, `LargeArrayExamples.lean`):
  - `not_sum_cexp_f6Literal_five_eq_zero`: exponential sum of `f6LiteralVec 4 v` is nonzero for every $v \in \mathbb{R}$.
  - `not_eval_schur_large_rows10_to_13_of_f6Literal_five`, `not_eval_schur_large_row14_of_f6Literal_five`, and `not_eval_schur_large_of_f6Literal_five`: Schur polynomial evaluations on Rows 10–13 (`k = 4`) and Row 14 (`k₁ = 4 ∨ k₂ = 4`) are nonzero under `f6LiteralVec`.
  - Repair `f6Vec 4` replaces $v - 3/5$ with $v - 1/3$, whose shifted exponentials agree with `nontrivialSixMVS` and vanish identically (`sum_cexp_f6Vec`).

### 4. Missing Entry and Row-1 Box Mismatch for the Uniform Ambiguity in Example 5.2 (`ex:LargeArray`)

- **Compiled source**: `TSP_identifiability.tex:1864-1878, 1892` (`arXiv:2110.10756v1`).
- **Discrepancies**:
  1. Lines 1867–1871 print the 11-entry vector $-\pi[\tfrac{5}{6}, \tfrac{4}{6}, \dots, -\tfrac{5}{6}]^\top$, omitting the leading entry $-\pi$ (`m = 0`) required for the 12-sensor array $\mathbf{r} = (0,1,2,3,4,5,6,7,8,9,10,12)$.
  2. Lines 1873–1878 state that this uniform ambiguity belongs to the Row 1 class $[\mathbf{f}_2(0), \mathbf{f}_2(v_1), \dots, \mathbf{f}_2(v_5)]$ of Table IV (`tab:BigArrayAmbs`), whose printed parameter box at line 1892 is $0 < v_1 < v_2 < v_3 < v_4 < v_5 < \tfrac{1}{2}$. For the repaired 12-entry uniform vector, membership holds in Table III's (`tab:fDef`) full domain $(0, 1)$ at $(v_1,\dots,v_5) = (\tfrac{1}{6}, \tfrac{2}{6}, \tfrac{3}{6}, \tfrac{4}{6}, \tfrac{5}{6})$, whereas no tuple with $v_5 < \tfrac{1}{2}$ can realize it even after permutation.
- **Counterexamples and repairs** (`LargeArrayExamples.lean`):
  - `rLargeUniformPrinted11_missing_neg_pi` and repaired 12-entry `rLargeUniformAngle` (`rLargeUniformAngle_mipFeasible`, `rLargeUniformAngle_isAmbiguousDoA`).
  - `rLargeUniformAngle_eq_row1_perm` and `not_rLargeUniformAngle_in_row1_half_box`.

### 5. Ordering, Non-Collision Conditions, Domain Mismatches, and Typos in Table IV (`tab:BigArrayAmbs`)

- **Compiled source**: `TSP_identifiability.tex:1820-1825, 1881-1933` (`arXiv:2110.10756v1`).
- **Discrepancies**:
  1. Direct concatenation of the block vectors $\mathbf{f}_j(v)$ is never strictly increasing (e.g., `not_strictMono_row1Vec`: `f_2(0)[1] = 0 > π(v₁ - 1) = f_2(v₁)[0]`); sorting by a permutation $\tau \in S_{12}$ is required to satisfy `(9j)`.
  2. While Rows 1, 4, and 8 are unconditionally injective on their printed domains (`row1_ambiguity`, `row4_ambiguity`, `row8_ambiguity`, where `row8Vec_collision_at_one_fifth` at $v_1 = 1/5, v_2 = 3/10$ witnesses boundary sharpness for why Row 8 narrows Table III's (`tab:fDef`) $(0, 2/5)$ to $< 1/5$), all remaining eleven rows (Rows 2, 3, 5, 6, 7, 9, 10, 11, 12, 13, 14) omit pairwise distinctness (non-collision) conditions between distinct blocks, allowing parameter tuples strictly inside the printed boxes (and Table III (`tab:fDef`) domains) to repeat electrical angles and violate `(9j)`:
     - Row 2 (`not_injective_row2_collision`): $v_1 = w_1 = 1/6$;
     - Row 3 (`not_injective_row3_collision`): $v_1 = w_1 = 1/6$;
     - Row 5 (`not_injective_row5_collision`): $v_1 = w = 1/10$;
     - Row 6 (`not_injective_row6_collision`): $u = 1/5$;
     - Row 7 (`not_injective_row7_collision`): $v_1 = w = 1/6$;
     - Row 9 (`not_injective_row9_collision`): $v = w = 1/10$;
     - Row 10 (`not_injective_row10_collision`): $v_1 = w = 1/30$ (for all $k \in \{1, \dots, 6\}$);
     - Row 11 (`not_injective_row11_collision`, `exists_not_injective_row11`): $v_1 = 1/15$ for $k = 1$ (`k = 0` in Lean), $v_1 = 2/15$ for $k = 5$ (`k = 4` in Lean), and collisions exist for every $k \in \{1, \dots, 6\}$;
     - Row 12 (`not_injective_row12_collision`): $v = w = 1/3, k = 1$ (`k = 0` in Lean);
     - Row 13 (`not_injective_row13_collision`, `exists_not_injective_row13`): $v_1 = 1/15$ for $k = 1$ (`k = 0`), $v_2 = 4/15$ for $k = 2$ (`k = 1`), and collisions exist for every $k \in \{1, \dots, 6\}$;
     - Row 14 (`not_injective_row14_collision`): $k_1 = k_2 = 1$ (`0` in Lean), $w = 1/15$.
  3. Printed upper bounds vs. Table III (`tab:fDef`): Rows 1–5, 7, 9–11, 13 print half-ranges ($< 1/2, < 1/3, < 1/5$) narrower than Table III's (`tab:fDef`) $(0, 1)$, $(0, 2/3)$, $(0, 2/5)$; Row 6 (`L1910`) prints $0 < u < 1/3$ for $\mathbf{f}_5(u)$ (neither $1/5$ nor Table III's (`tab:fDef`) $2/5$, admitting $u = 1/5$ directly inside the printed interval); and Row 12 (`L1925`) prints $0 < v < 1/2$ for $\mathbf{f}_3(v)$ (differing from both $1/3$ and Table III's (`tab:fDef`) $2/3$).
  4. Rows 10, 12, and 14 (`L1920, L1925, L1930`) omit the parameter constraint $w \in (0, f_{6,\max}^{(k)})$ (or $w \in (0, f_{6,\max}^{(k_2)})$) from Table III (`tab:fDef`), where $(f_{6,\max}^{(1)}, \dots, f_{6,\max}^{(6)}) = (\tfrac{2}{5}, \tfrac{2}{5}, \tfrac{2}{5}, \tfrac{1}{15}, \tfrac{1}{15}, \tfrac{2}{3})$.
  5. Row 14 (`L1930`) prints $\mathbf{f}_6^{k_1}(0)$ without parentheses around the superscript $k_1$ (intended $\mathbf{f}_6^{(k_1)}(0)$).
- **Repairs**: `row1_ambiguity`–`row14_ambiguity` prove electrical ambiguity and Schur vanishing across the full Table III (`tab:fDef`) boxes and produce sorted `MIPFeasible` solutions and 12 distinct strictly increasing DoAs under injectivity, with explicit non-colliding rational witnesses in `rows_2_3_5_6_7_9_noncolliding_witnesses` and `rows_10_to_14_noncolliding_witnesses`.

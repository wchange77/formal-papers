# Extremal Mechanisms for Pointwise Maximal Leakage (`arXiv:2310.07381v1`)

Lean 4 formalization of the mathematical definitions, lemmas, propositions, theorems, corollaries,
algorithms, and examples of Leonhard Grosse, Sara Saeidian, and Tobias Oechtering, *"Extremal
Mechanisms for Pointwise Maximal Leakage"* (`arXiv:2310.07381v1`), verified `sorry`-free under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical discrepancies identified during the Lean 4 formalization of
Leonhard Grosse, Sara Saeidian, and Tobias Oechtering, *"Extremal Mechanisms for Pointwise Maximal
Leakage"* (`arXiv:2310.07381v1`, submitted 2023-10-11; published in *IEEE Transactions on
Information Forensics and Security*, 2024, DOI `10.1109/TIFS.2024.3449556`).

### 1. Lemma 2 (`sections/regions.tex`): Omitted Positive-Marginal Condition $P_Y(y) > 0$

- **Source location (`arXiv:2310.07381v1`)**: Section IV-B, Lemma 2.
- **Note**: Lemma 2 states that for any privacy mechanism $\bm{P} \in
  \mathcal{M}_N(\varepsilon)$ with $\varepsilon$ in the $k$-th privacy region ($k \in [N - 1]$),
  every column of $\bm{P}$ contains at most $k - 1$ zero entries. However, the feasible polytope
  $\mathcal{M}_N(\varepsilon)$ permits unused output symbols with zero marginal probability
  $P_Y(y) = 0$ (as analyzed explicitly later in Lemmas 4–7 of Appendix C), and any such column has
  all $N$ entries equal to $0$, exceeding $k - 1$ since $k \le N - 1 < N$. The proof of Lemma 2
  divides by $P_Y(y)$ when normalizing posterior probabilities, implicitly assuming $P_Y(y) > 0$.
- **Lean counterexample**: `Papers.arxiv_2310_07381.lemma2_all_zero_column_counterexample` in
  `Papers/arxiv_2310_07381/HighPrivacyMechanism.lean` constructs the full-support ordered uniform
  prior $P_X = (1/3, 1/3, 1/3)$ on `Fin 3`, $\varepsilon = \log(5/4) \in [0, \varepsilon_1(P_X))$ in
  privacy region $k = 1$, and a mechanism $P \in \mathcal{M}_3(\varepsilon)$ concentrating all mass
  on column $y_0$, so column $y_1$ is identically zero and contains $3 > 0 = k - 1$ zero entries.
- **Formalized statement**: `Papers.arxiv_2310_07381.zero_count_le_pred_of_inPrivacyRegion` in
  `Papers/arxiv_2310_07381/HighPrivacyMechanism.lean` proves that every column $y$ with positive
  output marginal $P_Y(y) > 0$ contains at most $k - 1$ zero entries.

### 2. Remark 2 (`sections/lp.tex`, Eq. (14)): Strict Inequality Under Uniform Priors for $k \ge 2$

- **Source location (`arXiv:2310.07381v1`)**: Section IV-E, Remark 2 (`\label{remark:LPsize}`,
  Eq. (14) / `\label{eq:LPorderupperbound}`).
- **Note**: Remark 2 upper bounds the number of vertices of the lift polytope
  $\mathbf{V}(k, P_X)$ by
  $$|\mathbf{V}^*(k, P_X)| \le \sum_{l=1}^k (N - l + 1) \binom{N}{l - 1}$$
  and states that equality holds whenever $P_X$ is the uniform distribution. Under the uniform
  prior $P_X(x_i) = 1/N$ and $\varepsilon \in [\varepsilon_{k-1}(P_X), \varepsilon_k(P_X))$ with
  $k \ge 2$, we have $e^\varepsilon \ge \frac{N}{N - k + 1}$, so for every $l \le k - 1$ and every
  subset $J$ of size $N - l + 1 \ge N - k + 2$, the non-extremal coordinate check in Line 7 of
  Algorithm 1 evaluates to $e^\varepsilon \frac{N - l}{N} \ge \frac{N - l}{N - k + 1} > 1$,
  rejecting all candidate vertices from iterations $l = 1, \dots, k - 1$. Only the $l = k$
  iteration survives, giving $(N - k + 1)\binom{N}{k - 1}$ vertices (or $\binom{N}{k - 1}$ at the
  boundary $\varepsilon = \varepsilon_{k-1}(P_X)$ where the residual coordinate vanishes), which is
  strictly less than the summed bound whenever $k \ge 2$.
- **Lean counterexample**: `Papers.arxiv_2310_07381.remark2_uniform_equality_counterexample` in
  `Papers/arxiv_2310_07381/LinearProgram.lean` proves that for $N = 3$, uniform prior $P_X =
  (1/3, 1/3, 1/3)$, $k = 2$, and $\varepsilon = \log 2 \in [\varepsilon_1(P_X), \varepsilon_2(P_X))$,
  the exact vertex set $|\mathbf{V}^*(2, P_X)|$ has cardinality $6$, whereas
  $\sum_{l=1}^2 (3 - l + 1)\binom{3}{l - 1} = 9$.
- **Formalized statement**: `Papers.arxiv_2310_07381.card_enumLiftVertices_le` in
  `Papers/arxiv_2310_07381/LinearProgram.lean` proves the general upper bound
  $|\mathbf{V}^*(k, P_X)| \le \sum_{l=1}^k (N - l + 1)\binom{N}{l - 1}$ for all priors and all
  $k \le N$.

### 3. Example 3 (`sections/lp.tex`, Section IV-E, Example 3): Prior-Dependent Membership of $(e^\varepsilon, 0, r_3(1))^T$ and Nonpositivity of $r_3(3)$ in Privacy Region $2$

- **Source location (`arXiv:2310.07381v1`)**: Section IV-E, Example 3 (unnumbered displayed set of
  vectors in $\mathbf{V}^*(2, P_X)$).
- **Note**: Example 3 considers an arbitrary ternary prior $P_X$ ($N = 3$) with
  $\varepsilon$ in the second privacy region ($k = 2$, i.e., $\varepsilon_1(P_X) \le \varepsilon <
  \varepsilon_2(P_X)$) and lists $(e^\varepsilon, 0, r_3(1))^T$, $(r_1(2), e^\varepsilon, 0)^T$,
  $(e^\varepsilon, r_2(1), 0)^T$, and $(e^\varepsilon, e^\varepsilon, r_3(3))^T$ as elements of
  $\mathbf{V}^*(2, P_X)$, where $r_i(j) := \frac{1 - e^\varepsilon P_X(x_j)}{P_X(x_i)}$ and
  $r_3(3) := \frac{1 - e^\varepsilon(1 - P_X(x_3))}{P_X(x_3)}$. While $(r_1(2), e^\varepsilon, 0)^T$
  and $(e^\varepsilon, r_2(1), 0)^T$ always belong to $\mathbf{V}^*(2, P_X)$, two of the displayed
  vectors fail unconditional membership:
  1. For $(e^\varepsilon, 0, r_3(1))^T$, Algorithm 1's support-mass condition (Line 4) on
     $J = \{1, 3\}$ requires $P_X(x_1) + P_X(x_3) \ge e^{-\varepsilon}$ (equivalently
     $r_3(1) \le e^\varepsilon$). Because $P_X(x_1) + P_X(x_3)$ can be strictly smaller than
     $P_X(x_1) + P_X(x_2)$, there exist ordered priors and $\varepsilon \in [\varepsilon_1(P_X),
     \varepsilon_2(P_X))$ with $P_X(x_1) + P_X(x_3) < e^{-\varepsilon} \le P_X(x_1) + P_X(x_2)$,
     for which $r_3(1) > e^\varepsilon$ and $(e^\varepsilon, 0, r_3(1))^T \notin
     \mathbf{V}^*(2, P_X)$.
  2. For $(e^\varepsilon, e^\varepsilon, r_3(3))^T$, $\varepsilon_1(P_X) = -\log(P_X(x_1) +
     P_X(x_2)) = -\log(1 - P_X(x_3))$, so $\varepsilon \ge \varepsilon_1(P_X)$ implies
     $e^\varepsilon(1 - P_X(x_3)) \ge 1$ and hence $r_3(3) \le 0$ throughout privacy region $2$. On
     the open interior $\varepsilon_1(P_X) < \varepsilon < \varepsilon_2(P_X)$, $r_3(3) < 0$, so
     $(e^\varepsilon, e^\varepsilon, r_3(3))^T \notin [0, e^\varepsilon]^3$ and cannot belong to
     $\mathbf{V}^*(2, P_X)$ (at the boundary $\varepsilon = \varepsilon_1(P_X)$, $r_3(3) = 0$ and
     the vector coincides with $(e^\varepsilon, e^\varepsilon, 0)^T$).
- **Lean counterexamples & sharp characterizations** (`Papers/arxiv_2310_07381/LinearProgram.lean`):
  - `Papers.arxiv_2310_07381.example3_pair01_mem_extremePoints` proves that
    $(r_1(2), e^\varepsilon, 0)^T$ and $(e^\varepsilon, r_2(1), 0)^T$ belong unconditionally to
    $\mathbf{V}^*(2, P_X)$ across privacy region $2$.
  - `Papers.arxiv_2310_07381.example3_v1_mem_extremePoints_iff` proves that
    $(e^\varepsilon, 0, r_3(1))^T \in \mathbf{V}^*(2, P_X) \iff e^{-\varepsilon} \le P_X(x_1) +
    P_X(x_3)$, and `Papers.arxiv_2310_07381.example3_v1_not_mem_counterexample` exhibits the
    full-support ordered prior $P_X = (9/20, 9/20, 1/10)$ with $\varepsilon = \log(10/7) \in
    [\varepsilon_1(P_X), \varepsilon_2(P_X))$, for which $r_3(1) = 25/7 > 10/7 = e^\varepsilon$ and
    $(e^\varepsilon, 0, r_3(1))^T \notin \mathbf{V}^*(2, P_X)$.
  - `Papers.arxiv_2310_07381.example3_r33_nonpos_and_not_mem` proves for every full-support
    ordered ternary prior $P_X$ and $\varepsilon$ in privacy region $2$ that $r_3(3) \le 0$, and
    that whenever $\varepsilon_1(P_X) < \varepsilon$, both $r_3(3) < 0$ and
    $(e^\varepsilon, e^\varepsilon, r_3(3))^T \notin \operatorname{ext}(\mathbf{V}(2, P_X))$.

## Source & Attribution

- **Title**: *Extremal Mechanisms for Pointwise Maximal Leakage*
- **Author(s)**: Leonhard Grosse, Sara Saeidian, Tobias Oechtering
- **Copyright**: Copyright © 2023 Leonhard Grosse, Sara Saeidian, Tobias Oechtering (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.07381 (`arXiv:2310.07381v1`); DOI: https://doi.org/10.1109/TIFS.2024.3449556; arXiv cs.IT (2023); *IEEE Transactions on Information Forensics and Security*, vol. 19, pp. 8200–8215, 2024
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

- **Verification status**: All formalized theorems, propositions, lemmas, corollaries, and examples
  compile without `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
  with zero external megatheorem axioms and zero open-conjecture hypotheses.
- **Canonical shared carriers**:
  - Finite probability distributions (`ProbabilityTheory.IsProbDist`), discrete Markov kernels
    (`InformationTheory.IsDiscreteMarkovKernel`), pure local differential privacy
    (`InformationTheory.IsPureDP`), and pointwise maximal leakage
    (`InformationTheory.pointwiseMaximalLeakage`, `InformationTheory.IsEpsPML`) from
    `PaperLib/Probability/ProbabilityMassFunction/Basic.lean` and
    `PaperLib/InformationTheory/DifferentialPrivacy/{Defs,Basic,PointwiseMaximalLeakage}.lean`.
  - Shannon entropy (`InformationTheory.pmfShannonEntropyReal`) and measure-theoretic mutual
    information (`InformationTheory.mutualInfo`) from
    `PaperLib/InformationTheory/{Entropy/Shannon,KullbackLeibler/MutualInformation}.lean`.
  - Majorization (`TauCeti.MajorizedBy`) and Schur-convexity (`TauCeti.IsSchurConvexOn`,
    `TauCeti.IsSchurConcaveOn`) from `PaperLib/Analysis/Convex/{Majorization,SchurConcave}.lean`.
  - Polyhedral geometry and compact convex polytopes (`Matrix.halfspacePolyhedron`,
    `Convex.IsCompactPolyhedron`, `Convex.IsPolytope`, `Set.extremePoints`) from
    `PaperLib/Optimization/IntegerProgramming/Basic.lean` and
    `PaperLib/Analysis/PolyhedralBanach/Polytope.lean`.
- **Unformalized empirical section**: Section IV-F (*Numerical Results*,
  `sections/numericalResults.tex`) reports Monte Carlo synthetic-data plots comparing empirical
  mutual information and sample Pearson correlation across $10$ random trials of sample size
  $n = 1000$, and contains no mathematical theorems, propositions, or lemmas.
- **Formalization notes**: Three boundary/statement discrepancies in `arXiv:2310.07381v1` (Lemma 2
  missing $P_Y(y) > 0$, Remark 2 uniform-prior equality claim in Eq. (14) for $k \ge 2$, and
  Example 3 prior-dependent membership of $(e^\varepsilon, 0, r_3(1))^T$ and nonpositivity of
  $r_3(3)$ in privacy region $2$) are documented with compiling Lean counterexamples and sharp
  amended statements in `## Formalization Notes`.

## Section-to-Module Mapping

All declarations reside in `namespace Papers.arxiv_2310_07381` and are re-exported by
`Papers/arxiv_2310_07381.lean`:

| Paper Section (`arXiv:2310.07381v1`) | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| Sec. II & III (`preliminaries.tex`, `tradeoff_problem.tex`) | `Papers/arxiv_2310_07381/Defs.lean` | Full-support ordered priors (`IsFullSupportOrderedPrior`), privacy thresholds & regions (`privacyThreshold`, `InPrivacyRegion`, `existsUnique_inPrivacyRegion`), sub-linear/sub-convex utilities (Def. 4: `IsSublinear`, `subconvexUtility`, data-processing & convexity), column-permutation equivalence (Rem. 1: `AreColumnEquiv`), mutual information utility matching `InformationTheory.mutualInfo` (`miUtility_eq_mutualInfo_toReal`), randomized response PML & Schur-convexity (Prop. 1: `pointwiseMaximalLeakage_rrKernel`, `rrMaxPML_match`, `rrMaxPML_isSchurConvexOn`). |
| Sec. III-A/B & App. A (`tradeoff_problem.tex`, `appendix.tex`) | `Papers/arxiv_2310_07381/PolytopeAndCardinality.lean` | Feasible sets $\mathcal{M}_{N,M}(\varepsilon)$ and $\mathcal{M}_N(\varepsilon)$, alphabet cardinality bound $M \le N$ via null-space perturbation (Thm. 1: `exists_card_le_ge_subconvexUtility`, `exists_mem_feasibleMechanismsN_ge`), compact polyhedron & polytope characterization with extreme-point attainment (Lem. 1: `isCompactPolyhedron_feasibleMechanismsN`, `isPolytope_feasibleMechanismsN`, `exists_mem_extremePoints_feasibleMechanismsN_ge`). |
| Sec. IV-A & App. B (`binary.tex`, `appendix.tex`) | `Papers/arxiv_2310_07381/BinaryMechanism.lean` | Closed-form optimal binary mechanism across both privacy regions (`binaryOptimalMechanism`, `binaryOptimalMechanismAlt`, `binaryOptimalMechanism_areColumnEquiv`) and optimality over $\mathcal{M}_2(\varepsilon)$ and $\mathcal{M}_{2,M}(\varepsilon)$ (Thm. 2: `binaryOptimalMechanism_optimal`, `binaryOptimalMechanism_optimal_general`). |
| Sec. IV-B/C (`regions.tex`, `high_privacy.tex`) | `Papers/arxiv_2310_07381/HighPrivacyMechanism.lean` | Privacy-region column zero-count bound and zero-column counterexample (Lem. 2: `zero_count_le_pred_of_inPrivacyRegion`, `lemma2_all_zero_column_counterexample`), closed-form high-privacy mechanism (`highPrivacyOptimalMechanism`, feasibility), Example 1 (`highPrivacyExample1_eq`), and column-merging kernel (`mergeColumnsKernel`). |
| App. C (`appendix.tex`) | `Papers/arxiv_2310_07381/HighPrivacyVertices.lean` | Extreme-point row/column tightness and fiber-partition characterization in the high-privacy regime (`extremePoint_unique_nonextremal_per_row`, `extremePoint_closed_form`, `fiberPartition_mem_extremePoints`). |
| Sec. IV-C & App. C (`high_privacy.tex`, `appendix.tex`) | `Papers/arxiv_2310_07381/HighPrivacyOptimality.lean` | Full-support and lower-support extreme-point structure (Lems. 3 & 4: `extremePoint_fullSupport_structure`, `extremePoint_lowerSupport_structure`), column merging and unmerging of extreme points (Lems. 5 & 6: `mergeColumns_mem_extremePoints`, `exists_extremePoint_merge_eq`), full-support domination (Lem. 7: `exists_fullSupport_extremePoint_ge`), and high-privacy optimality for all sub-convex utilities (Thm. 3: `highPrivacyOptimalMechanism_optimal`, `highPrivacyOptimalMechanism_optimal_general`). |
| Sec. IV-D & App. D (`closedformunifgeneral.tex`, `appendix.tex`) | `Papers/arxiv_2310_07381/UniformOpt.lean` | Closed-form cyclic mechanism for uniform priors across all privacy regions $k \in [N - 1]$ (`uniformOptimalMechanism`), optimality via majorization and Schur-convexity (Thm. 4: `uniformOptimalMechanism_optimal`, `uniformOptimalMechanism_optimal_general`), Example 2 (`uniformExample2_areColumnEquiv`), and mutual information reduction formula (Cor. 1: `miUtility_uniformOptimalMechanism`). |
| Sec. IV-E & App. E (`lp.tex`, `appendix.tex`) | `Papers/arxiv_2310_07381/LinearProgram.lean` | Lift-vector polytope $\mathbf{V}(k, P_X)$ (`liftPolytope`, `isPolytope_liftPolytope`), vertex enumeration equivalence (Alg. 1: `enumLiftVertices`, `mem_extremePoints_liftPolytope_iff_mem_enumLiftVertices`), linear-program equivalence (Thm. 5: `exists_mem_feasibleMechanismsN_ge_lpObjective`, `exists_lpWeights_ge_subconvexUtility`), vertex-count upper bound and uniform-prior counterexample (Rem. 2: `card_enumLiftVertices_le`, `remark2_uniform_equality_counterexample`), and ternary vertex characterizations & counterexamples (Ex. 3: `example3_pair01_mem_extremePoints`, `example3_v1_mem_extremePoints_iff`, `example3_v1_not_mem_counterexample`, `example3_r33_nonpos_and_not_mem`). |

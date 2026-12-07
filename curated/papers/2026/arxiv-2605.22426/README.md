# Monotone Erasure Codes (`arXiv:2605.22426v1`)

Lean 4 formalization of **Monotone Erasure Codes** by Vivien Bammert, Annalisa Cimatti, Orestis
Alpos, Giuliano Losa, and Christian Cachin (`arXiv:2605.22426v1`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record five minor statement discrepancies observed while formalizing Vivien Bammert,
Annalisa Cimatti, Orestis Alpos, Giuliano Losa, and Christian Cachin, *"Monotone Erasure Codes"*,
`arXiv:2605.22426v1` (`mec.arxiv.tex`), together with the corresponding compiling counterexamples
and amended theorems in `namespace Papers.arxiv_2605_22426`.

---

### 1. Section 5.2, Theorem 5 (`\label{theo:size_of_matrix}`, `mec.arxiv.tex` lines 941–943 vs. line 971)

- **Compiled source (`arXiv:2605.22426v1`, Section 5.2, page 10, lines 941–943)**:
  Theorem 5 states that the matrix $M_T$ returned by Algorithm 5.1 has $k$ rows and
  $\sum_{i=1}^\delta \psi_i \cdot k$ columns where
  $\psi_i = \frac{y_{v_i}}{\prod_{v \in R_{v_i}} x_v}$ for $i \in [\delta]$ and
  $k = \mathrm{lcm}(\mathrm{den}(\psi_j)_{j \in [\delta]})$.
- **Note**:
  When $\psi_i$ is interpreted as a rational number with reduced denominator $\mathrm{den}(\psi_i)$
  (as in Section 6.1.1, line 1038), cancellation between the child count $y_{v_i}$ and the
  path-threshold product $\prod_{v \in R_{v_i}} x_v$ can make
  $\mathrm{lcm}(\mathrm{den}(\psi_j)_{j \in [\delta]})$ strictly smaller than the row count $k_T$
  produced by Algorithm 5.1. Indeed, line 971 of the proof of Theorem 5 derives the unreduced
  formula $k = \mathrm{lcm}\big((\prod_{v \in R_{v_\ell}} x_v)_{\ell \in [\delta]}\big)$.
- **Counterexample on Figure 2**:
  `Papers.arxiv_2605_22426.fig2_theorem5_reduced_den_counterexample` (`MatrixDimensions.lean`)
  evaluates Algorithm 5.1 on the Section 5 Figure 2 access tree `fig2Tree`
  ($\Theta_2^3(\Theta_3^3(p_1,p_2,p_4), \Theta_2^3(p_3,p_4,p_5), \Theta_1^3(p_6,p_7,p_8))$,
  `mec.arxiv.tex` lines 697–827). Here $(y_{v_i}, \prod_{v \in R_{v_i}} x_v)$ equals
  $[(3, 6), (3, 4), (3, 2)]$, so the reduced rationals $\psi = (1/2, 3/4, 3/2)$ have
  $\mathrm{lcm}(\mathrm{den}(\psi_1), \mathrm{den}(\psi_2), \mathrm{den}(\psi_3))
  = \mathrm{lcm}(2, 4, 2) = 4 \neq 12 = k_T$ and $(\sum_{i=1}^3 \psi_i) \cdot 4 = 11 \neq 33 = \nu_T$.
- **Amended statements**:
  `matrixRows_eq_foldr_lcm_leafGatePairs` and `matrixCols_rat_eq_sum_leafGateRatio_mul` prove the
  exact unreduced path-product formula $k_T = \mathrm{lcm}_{i \in [\delta]}(\prod_{v \in R_{v_i}} x_v)$
  and $\nu_T = \sum_{i=1}^\delta \psi_i \cdot k_T$ (and `matrixRows_eq_foldr_lcm_leafPathProds` /
  `matrixCols_rat_eq_sum_leafPathProds_mul` prove the general leaf-occurrence version for arbitrary
  valid access trees). Under pairwise coprimality $\gcd(y_{v_i}, \prod_{v \in R_{v_i}} x_v) = 1$,
  `matrixRows_eq_foldr_lcm_leafGateRatio_den_of_coprime` recovers the reduced-denominator formula.
  Proposition 6 ($\beta = \sum_{i=1}^\delta \psi_i - 1$, lines 980–988) holds unconditionally
  (`matrixConstructionCode_overhead_eq_sum_leafGateRatio_sub_one`) because $k_T > 0$ cancels in
  $(m - k_T) / k_T$.

---

### 2. Section 6.2, Corollary 8 (`\label{Corollary: Upper bound on overhead}`, `mec.arxiv.tex` lines 1128–1135)

- **Compiled source (`arXiv:2605.22426v1`, Section 6.2, page 12, lines 1128–1135)**:
  Corollary 8 states that the overhead $\beta$ of an $[m, k]$-linear monotone erasure code for a
  given access structure $\mathcal{A}$ is bounded for large $k \in \mathbb{N}$ by
  $\beta \le \frac{n - \tau}{\tau}$, passing to the limit $k \to \infty$ from
  $\beta < \frac{n}{k} + \frac{n - \tau}{\tau}$.
- **Note**:
  While the global `(LPP)`-optimal overhead across variable dimension $k$ satisfies
  $\beta_{\mathrm{opt}} \le \frac{n - \tau}{\tau}$, at a prescribed finite dimension $k \in \mathbb{N}$
  the minimal achievable overhead $\beta_{\min}(k)$ can remain strictly above $\frac{n - \tau}{\tau}$
  for arbitrarily large $k$ due to integer rounding in $\lceil k / \tau \rceil$.
- **Counterexample**:
  `Papers.arxiv_2605_22426.odd_k_overhead_gt_threshold_bound` (`OverheadBounds.lean`) shows that
  for the $2$-out-of-$3$ threshold access structure `thresholdAccessStructure (Fin 3) 2`
  ($n = 3, \tau = 2$), at every odd dimension $k \in \mathbb{N}$ (over any field $F$), every
  complete $[m, k]$-linear monotone erasure code satisfies
  $\beta \ge \frac{1}{2} + \frac{1}{2k} > \frac{1}{2} = \frac{n - \tau}{\tau}$ (attained sharply in
  `exists_odd_k_sharp_threshold_code`).
- **Amended statements**:
  `lppOptimal_overhead_le_threshold_bound` proves the exact bound
  $\beta_{\mathrm{opt}} \le \frac{n - \tau}{\tau}$ for the Section 6.1 `(LPP)`-optimal construction,
  and `exists_complete_code_overhead_lt_threshold_bound_add` (together with the $\varepsilon$-form
  `exists_complete_code_overhead_lt_threshold_bound_add_eps`) proves the finite-$k$ upper bound
  $\beta < \frac{n - \tau}{\tau} + \frac{n}{k}$ derived in line 1134.

---

### 3. Section 7.3, Lemma 9 (`\label{lemma:cost_preserving}`, `mec.arxiv.tex` lines 1569–1575)

- **Compiled source (`arXiv:2605.22426v1`, Section 7.3, page 16, lines 1569–1571)**:
  Lemma 9 states that for a partitioned access tree with root threshold $t$ and $r$ subtrees
  $T_1, \dots, T_r$, every optimal solution of problem $(P)$ induces an optimal solution of each
  subproblem $(P_\ell)$ for $\ell \in [r]$.
- **Note**:
  In problem $(P)$ (`mec.arxiv.tex` lines 1551–1556), the $\ell$-th subtree enters the objective
  through $\gamma_\ell \frac{\nu_\ell}{k_\ell}$ with $\gamma_\ell \ge 0$. As shown in Example 4
  (lines 1269–1278) and Lemma 10 (line 1595), optimal solutions of $(P)$ can assign weight
  $\gamma_\ell = 0$ to pruned subtrees $\ell > s^*$; when $\gamma_\ell = 0$, replacing the feasible
  subproblem solution on $T_\ell$ by a non-optimal feasible solution leaves the objective of $(P)$
  unchanged.
- **Counterexample**:
  `Papers.arxiv_2605_22426.lemma9_zero_weight_counterexample` (`FragmentAssignment.lean`) shows
  that on the Section 7.1 Example 4 partitioned access tree
  $\Theta_2^3(\Theta_1^1(a), \Theta_1^1(b), \Theta_1^3(c, d, e))$, taking $\gamma = (1, 1, 0)$ and
  assigning weight $2$ to each of $\{c, d, e\}$ in $T_3$ yields a joint-optimal solution of $(P)$
  with optimal objective $2$, even though the induced feasible solution on $T_3$ has sum $6 > 3$
  and is not `(LPP)`-optimal for $(P_3)$.
- **Amended statements**:
  `lemma9_subproblem_optimal_of_pos` proves that every optimal solution of $(P)$ induces an optimal
  solution of $(P_\ell)$ whenever $0 < \gamma_\ell$, and `lemma9_optimal_iff_reduced` proves
  unconditionally that substituting `(LPP)`-optimal child solutions reduces $(P)$ to $(P^*)$ without
  altering the optimal value, preserving Theorem 11 (`faCode_optimal_parameters`) in full.

---

### 4. Section 8.1, Byzantine Quorum System Availability Display (`mec.arxiv.tex` line 1764)

- **Compiled source (`arXiv:2605.22426v1`, Section 8.1, page 18, lines 1761–1765)**:
  The text defines availability of a Byzantine quorum system $\mathcal{Q}$ for fail-prone system
  $\mathcal{F}$ in prose as *"for any set of processes that may fail together, there exists a
  disjoint quorum"*, followed by the displayed formula
  $\forall F \in \mathcal{F} : \exists Q \in \mathcal{Q} : F \cap Q \neq \emptyset$.
- **Note**:
  The displayed formula writes $F \cap Q \neq \emptyset$ in place of $F \cap Q = \emptyset$; both
  the preceding prose (line 1762) and the proof of Theorem 13 (page 21, line 2008, which invokes
  availability to obtain $Q_F \cap F = \emptyset$) use disjointness $F \cap Q = \emptyset$.
- **Counterexample**:
  `Papers.arxiv_2605_22426.availability_nonempty_inter_discrepancy` (`ByzantineQuorums.lean`)
  constructs non-degenerate multi-quorum access structures and fail-prone systems with nonempty
  fault sets on `Fin 5` and `Fin 4` separating
  $\forall F \in \mathcal{F}, \exists Q \in \mathcal{Q}, F \cap Q = \emptyset$ and
  $\forall F \in \mathcal{F}, \exists Q \in \mathcal{Q}, (F \cap Q).Nonempty$ in both directions.
- **Amended definition**:
  `IsByzantineQuorumSystem` (`ByzantineQuorums.lean`) formalizes disjoint availability
  `Disjoint F Q` ($F \cap Q = \emptyset$), matching Malkhi–Reiter and the proof of Theorem 13.

---

### 5. Section 8.4, Theorem 13 (`\label{theo:GAVID}`, `mec.arxiv.tex` line 1994)

- **Compiled source (`arXiv:2605.22426v1`, Section 8.4, page 20, lines 1993–1995)**:
  Theorem 13 states *"Given an $[m, k]$-linear monotone erasure code for a quorum system
  $\mathcal{Q}$, $\mathsf{GAVID}$ is a general asynchronous verifiable information dispersal scheme
  for $\mathcal{Q}$."*
- **Note**:
  Sections 8.2 and 8.3 (lines 1809, 1814, and 1862) specify that $\mathsf{GAVID}$ instantiates its
  monotone erasure code on the **kernel system** $\mathcal{K} = \mathrm{kernelSystem}(\mathcal{Q})$
  rather than on $\mathcal{Q}$ itself, and the Availability condition of Definition 9 (lines
  1846–1848) requires reconstruction once an honest **kernel** $K \in \mathcal{K}$ completes
  dispersal. A code that is complete only for $\mathcal{Q}$ need not be able to decode from a
  strictly smaller kernel $K \in \mathcal{K}$.
- **Counterexample**:
  `Papers.arxiv_2605_22426.gavid_quorum_only_incomplete_counterexample` (`Gavid.lean`) constructs
  an explicit $[4, 3]$ Reed–Solomon threshold code over `ZMod 5` on `Fin 4` ($f = 1$, quorum size
  $q = 3$, kernel size $2$) that is complete for $\mathcal{Q}$ (`thresholdAccessStructure (Fin 4) 3`)
  yet is insufficient for every kernel $K \in \mathcal{K}$ (`thresholdAccessStructure (Fin 4) 2`),
  exhibiting a valid fair execution where all honest servers complete dispersal, an honest 2-server
  kernel stores fragments, and retrieval outputs `none`.
- **Amended statements**:
  `gavid_isGavidScheme_on_trace`, `gavid_isGavidScheme`, and `linearGavid_isGavidScheme`
  (`Gavid.lean`) prove that $\mathsf{GAVID}$ satisfies Termination, Agreement, Availability, and
  Correctness whenever the underlying monotone erasure code is complete for `kernelSystem 𝒬`.

## Source & Attribution

- **Title**: *Monotone Erasure Codes*
- **Author(s)**: Vivien Bammert, Annalisa Cimatti, Orestis Alpos, Giuliano Losa, Christian Cachin
- **Copyright**: Copyright © 2026 Vivien Bammert, Annalisa Cimatti, Orestis Alpos, Giuliano Losa, Christian Cachin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.22426 (`arXiv:2605.22426v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled mathematical definitions, algorithms, examples, figures, lemmas, propositions,
theorems, and corollaries of `arXiv:2605.22426v1` (Sections 2–8) are formalized inside
`namespace Papers.arxiv_2605_22426` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s, zero external `megatheorem` axioms, and zero unproved
conjecture hypotheses. Canonical shared carriers from `Mathlib`, `TauCeti`, and `PaperLib` are
used throughout, including `IsAntichain` and `Minimal` for access structures and kernel systems,
`Matrix.rank`, `Matrix.vandermonde`, `Matrix.kronecker`, and `Matrix.blockDiagonal'` for generator
matrices, `GaloisField` and `IsPrimePow` for prime-power finite fields, `TauCeti.LinearCode`,
`TauCeti.IsMDS`, `TauCeti.reedSolomonCode`, and `TauCeti.grsVandermonde` for MDS and Reed–Solomon
base codes, and `LinearProgramming.IsIneqPrimalOptimal` strong duality for rational and real linear
programs.

Five minor statement discrepancies in `arXiv:2605.22426v1` (reduced vs. unreduced rational
denominators in Theorem 5, fixed-`k` rounding vs. variable-`k` optimality in Corollary 8, zero
subtree weights in Lemma 9, a typographical negation in the displayed availability formula of
Section 8.1, and `𝒬` vs. `kernelSystem 𝒬` in Theorem 13) are documented with compiling
counterexamples and sharp amended theorems in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section (`arXiv:2605.22426v1`) | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| **§2 & §3**: Access Structures, Monotone Erasure Codes, Basic AND/OR Construction & Example 1 (Figure 1) | `AccessStructures.lean` | `IsAccessStructure`, `SatisfiesAccessStructure`, `AccessTree`, `AccessTree.toAccessStructure`, `exists_isValid_accessTree_eq`, `MonotoneErasureCode`, `codeOverhead`, `basicAndOrCode`, `basicAndOrCode_isComplete`, `example1Tree`, `example1Chunks_fig1` |
| **§4**: Linear Monotone Erasure Codes, Sufficiency Rank Characterization (Theorem 1), Threshold & MDS / Reed–Solomon Codes | `LinearCodes.lean` | `LinearMonotoneErasureCode`, `LinearMonotoneErasureCode.isSufficient_iff_rank_setSubmatrix_eq`, `thresholdAccessStructure`, `threshold_overhead_le_of_isComplete`, `rank_submatrix_eq_of_isMDS`, `linearCodeOfMDS`, `reedSolomonThresholdCode` |
| **§5.1 & §5.2**: Recursive Kronecker–Vandermonde Construction (Algorithm 5.1), Lemmas 2 & 3, and Completeness (Theorem 4) | `MatrixConstruction.lean` | `kroneckerIdFin`, `linearIndepOn_col_kroneckerIdFin`, `isUnit_kroneckerBlockDiagMul`, `matrixRows`, `matrixCols`, `matrixGenerator`, `matrixColAssign`, `matrixConstructionCode_isComplete`, `minPrimePowMatrixCode_isComplete` |
| **§5 & §5.2**: Matrix Dimensions (Theorem 5), Storage Overhead (Proposition 6) & Figure 2 Worked Example | `MatrixDimensions.lean` | `AccessTree.leafPathProds`, `AccessTree.leafGatePairs`, `AccessTree.leafGateRatio`, `matrixRows_eq_foldr_lcm_leafGatePairs`, `matrixCols_rat_eq_sum_leafGateRatio_mul`, `matrixRows_eq_foldr_lcm_leafGateRatio_den_of_coprime`, `matrixConstructionCode_overhead_eq_sum_leafGateRatio_sub_one`, `fig2Code`, `fig2_theorem5_reduced_den_counterexample` |
| **§6.1**: Incidence Linear Program `(LPP)`, MDS Block Construction (Algorithm 1), Global Optimality & Example 2 | `ThresholdConstruction.lean` | `lppMatrix`, `IsLppFeasible`, `IsLppOptimal`, `exists_rational_isLppOptimal`, `lppDim`, `lppFragCount`, `mdsBlockCode`, `galoisMdsBlockCode`, `lppOptimalCode`, `exists_optimal_linearMonotoneErasureCode`, `isLppOptimal_example2Sol` |
| **§6.2**: Fragment-Count & Storage-Overhead Bounds (Theorem 7 & Corollary 8) | `OverheadBounds.lean` | `minAccessSize`, `uniformCeilingCode`, `lppTotalFrags_bounds_of_isLppOptimal`, `exists_complete_code_totalFrags_bounds`, `lppOptimal_overhead_le_threshold_bound`, `exists_complete_code_overhead_lt_threshold_bound_add`, `odd_k_overhead_gt_threshold_bound` |
| **§7 & §7.1**: Partitioned Access Structures (Definition 7), Example 3, Uniform Assignment & Example 4 (Figure 3) | `PartitionedAccess.lean` | `IsFullPartitionedTree`, `AccessTree.IsBalanced`, `AccessTree.padToDepth`, `mem_toAccessStructure_gate_iff_of_isPartitioned`, `twoLevelOrgTree`, `stellarOrgTree`, `uniformRatWeight`, `isLppFeasible_uniformRatWeight`, `example4Tree`, `exists_example4_reduced_code_lt_uniform` |
| **§7.3**: Recursive `(LPP)` Decomposition (Lemma 9) & Threshold-Bin LP Closed Form (Lemma 10) | `FragmentAssignment.lean` | `IsThresholdBinFeasible`, `IsThresholdBinOptimal`, `decompose_lpp_gate`, `lemma9_subproblem_optimal_of_pos`, `lemma9_optimal_iff_reduced`, `lemma9_zero_weight_counterexample`, `binsCutoff`, `binsOptVec`, `isThresholdBinOptimal_binsOptVec` |
| **§7.2 & §7.3**: Fragment Assignment Algorithm `FA` (Algorithm 2), Example 5 (Figure 4) & Partitioned Optimality (Theorem 11) | `OptimalPartitionedCode.lean` | `FaOutput`, `faAlgorithm`, `faAlgorithm_gate_disjoint_node_formula`, `faAlgorithm_padToDepth`, `example5Tree`, `faAlgorithm_example5Tree`, `faRatSol`, `isLppOptimal_faRatSol`, `faCode`, `faCode_optimal_parameters`, `optimal_parameters_fullPartitioned_balanced` |
| **§8.1**: Byzantine Quorum Systems, Kernel Systems & Reliable Sets (Definition 8) | `ByzantineQuorums.lean` | `IsFailProneSystem`, `canonicalFailProne`, `IsByzantineQuorumSystem`, `availability_nonempty_inter_discrepancy`, `IsKernel`, `kernelSystem`, `IsReliableSet`, `minimalReliableSystem`, `exists_reliableSet_not_quorum_fin10` |
| **§8.2–§8.4**: Abstract GAVID (Definition 9), `Disperse`/`Retrieve` (Algorithms 3 & 4), Lemma 12 & Theorem 13 | `Gavid.lean` | `DispersalRun`, `IsGavidScheme`, `GavidProtocol`, `GavidExec`, `exists_gavidExec_honest`, `TraceCollisionFree`, `gavid_ready_unique_verifyVec`, `gavid_isGavidScheme_on_trace`, `gavid_isGavidScheme`, `linearGavid_isGavidScheme`, `gavid_quorum_only_incomplete_counterexample` |
| **§8.4 & §8.5**: Complexity Analysis, Merkle-Authenticated `GAVID-H` & Byzantine Reliable Broadcast | `GavidMerkleBroadcast.lean` | `gavidDisperseCommBits_eq`, `gavidStorageBits_eq`, `merkleRoot`, `merkleFingerprint`, `merkleVerify_self`, `eq_of_merkleVerify`, `GavidHProtocol`, `GavidHExec`, `exists_gavidHExec_honest`, `gavidH_ready_unique_root`, `gavidH_isGavidScheme`, `linearGavidH_isGavidScheme`, `gavidHDisperseCommBits_eq`, `gavidHDisperseCommBits_lt_gavid`, `IsByzantineReliableBroadcast`, `gavidBroadcast_isReliableBroadcast` |

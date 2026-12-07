# Maximum Likelihood-Based Gridless DoA Estimation (`arXiv:2210.03266v1`)

Lean 4 formalization of all mathematical definitions, propositions, theorems, algorithms, and
examples from Rohan R. Pote and Bhaskar D. Rao, *Maximum Likelihood-based Gridless DoA Estimation
Using Structured Covariance Matrix Recovery and SBL with Grid Refinement* (`arXiv:2210.03266v1`),
proved strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_2210_03266`.

## Formalization Notes

The notes below record minor statement and proof discrepancies observed while formalizing Rohan R. Pote
and Bhaskar D. Rao, *Maximum Likelihood-based Gridless DoA Estimation Using Structured Covariance
Matrix Recovery and SBL with Grid Refinement* (`arXiv:2210.03266v1`, DOI
`10.1109/TSP.2023.3254919`), together with the corresponding verified counterexamples and sharp
repairs under standard Lean axioms.

### 1. Sign Typo in Proof of Proposition 2 (`main.tex:981`, `arXiv:2210.03266v1`)

- **Compiled source**: Section II.B (`\label{prop:toepcon}`, `main.tex:603–605`) and Appendix A
  (`\label{sec:app_prop}`, `main.tex:978–982`).
- **Observation**: In the proof of the "only if" direction of Proposition 2 (`main.tex:978–982`),
  setting $\mathbf{B} = \mathbf{\Phi}\mathbf{\Gamma}^*\mathbf{\Phi}^H + \lambda^*\mathbf{I}$
  and $\mathbf{C} = \alpha\mathbf{I}$ for $\alpha \in (0, \lambda^*)$ produces
  $\mathbf{B} - \mathbf{C} = \mathbf{\Phi}\mathbf{\Gamma}^*\mathbf{\Phi}^H + (\lambda^* - \alpha)\mathbf{I}$,
  whereas `main.tex:981` twice prints $(\mathbf{\Gamma}^*, \lambda^* + \alpha)$ in place of
  $(\mathbf{\Gamma}^*, \lambda^* - \alpha)$.
- **Formalization resolution**: Proposition 2 itself (`main.tex:603–605`) holds verbatim as stated;
  `Papers.arxiv_2210_03266.isGlobalMinConstrainedSBL_iff`
  (`Papers/arxiv_2210_03266/CorrelationAware.lean`) proves the exact equivalence using
  `lamStar - α`.

### 2. Boundary Attainment Gap in Theorem 1 (`main.tex:760–764`, `arXiv:2210.03266v1`)

- **Compiled source**: Equation `\label{eq:mlcostKopt}` (`main.tex:760–762`), Theorem 1
  (`\label{thm:mleeqprop}`, `main.tex:763–764`), and Appendix B (`\label{prf:mleeqprop}`,
  `main.tex:983–993`).
- **Observation**: The structured covariance MLE problem (`\label{eq:mlcost3}`, `main.tex:732`)
  allows $\mathbf{v} = \mathbf{0}$ (zero sources, $K = 0$, corresponding to isotropic noise
  $\lambda\mathbf{I}$), whereas `\label{eq:mlcostKopt}` (`main.tex:761`) restricts the model order
  to $0 < K < M_{\mathrm{apt}}$ with positive definite source power matrix $\mathbf{P} \succ \mathbf{0}$.
  Theorem 1 states that (`\ref{eq:mlcost3}`) and (`\ref{eq:mlcostKopt}`)
  achieve the same globally minimum cost. While exact minimum equivalence holds for $0 \le K < M_{\mathrm{apt}}$,
  the strict constraint $0 < K < M_{\mathrm{apt}}$ produces two boundary discrepancies:
  1. **Unattained minimum on isotropic covariance (`M_apt ≥ 2`)**: When $R = \mathbf{I}_2$ on a
     2-element ULA (`A = ulaGridArray 2`, `A.aperture = 2`), `\label{eq:mlcost3}` attains its global
     minimum `2` at `(v, lam) = (0, 1)`, and the infimum over $0 < K < 2$ equals `2` (approached
     continuously as source power $p_0 \to 0^+$), yet every feasible point of (`\ref{eq:mlcostKopt}`)
     with $K = 1$ and $p_0 > 0$ has cost strictly greater than `2`, so no feasible tuple attains
     the global minimum.
  2. **Empty feasible set when `M_apt = 1`**: For a single-sensor array (`A = ulaGridArray 1`,
     `A.aperture = 1`), `{K : ℕ | 0 < K ∧ K < 1}` is empty, so (`\ref{eq:mlcostKopt}`) has an empty
     feasible set while (`\ref{eq:mlcost3}`) attains minimum `1` for $R = \mathbf{I}_1$.
- **Verified counterexamples & repairs (`Papers/arxiv_2210_03266/ModelEquivalence.lean`)**:
  - `Papers.arxiv_2210_03266.errata_thm_mleeqprop_strict_pos_counterexample`: genuine-carrier
    counterexample on `ulaGridArray 2` and `R = sampleCov Y = 1` proving `IsLeast (structCovMLECostSet A R) 2`,
    `sInf (uncondMLECostSetPos A R) = 2`, and `∀ K θ p lam, 0 < K → K < A.aperture → UncondMLEFeasible A K θ p lam → 2 < uncondMLECost A R θ p lam`.
  - `Papers.arxiv_2210_03266.errata_thm_mleeqprop_aperture_one_empty`: genuine-carrier
    counterexample on `ulaGridArray 1` showing `uncondMLECostSetPos A R = ∅`.
  - `Papers.arxiv_2210_03266.isLeast_structCov_iff_isLeast_uncondMLE`: sharp equivalence of global
    minima under $0 \le K < M_{\mathrm{apt}}$.
  - `Papers.arxiv_2210_03266.sInf_structCovMLECostSet_eq_sInf_uncondMLECostSetPos`: sharp equality
    of infima under strict $0 < K < M_{\mathrm{apt}}$ whenever $2 \le M_{\mathrm{apt}}$.
  - `Papers.arxiv_2210_03266.globalMin_uncondMLE_pos_of_nonIsotropic`: sharp attainment of the
    global minimum under strict $0 < K < M_{\mathrm{apt}}$ whenever a structured MLE minimizer
    $\mathbf{v}^*$ is non-isotropic ($\forall c \in \mathbb{R}, \tilde{\mathbf{T}}(\mathbf{v}^*) \neq c\mathbf{I}$).

## Source & Attribution

- **Title**: *Maximum Likelihood-based Gridless DoA Estimation Using Structured Covariance Matrix Recovery and SBL with Grid Refinement*
- **Author(s)**: Rohan R. Pote, Bhaskar D. Rao
- **Copyright**: Copyright © 2022 Rohan R. Pote, Bhaskar D. Rao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.03266 (`arXiv:2210.03266v1`); DOI: https://doi.org/10.1109/TSP.2023.3254919; arXiv eess.SP (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all mathematical claims of Sections I–IV, Figure 1–2 constructions,
  Appendices A–C, and analytical parameter formulas (such as the Section VI.F grid-resolution
  scaling `150 * 3^4 = 12150`). Numerical Monte Carlo benchmark curves in Section V (`Simulation
  Results`, Figures 3–6) are empirical simulations and are omitted; minor source discrepancies in
  Appendix A (`prop:toepcon`) and the `K = 0` / `M_apt = 1` boundary of Theorem 1 (`thm:mleeqprop`)
  are repaired and documented with explicit counterexamples in `## Formalization Notes`.

## Module Map

### Supporting `PaperLib` Modules
- `PaperLib/Analysis/Matrix/ComplexLogDet.lean`: Taylor concavity, strict `log det` monotonicity,
  supporting-hyperplane linearizations, trace-inverse monotonicity, and rank-one Sherman–Morrison
  update optimization for complex positive-definite matrices.
- `PaperLib/Analysis/Toeplitz/VandermondeDecomposition.lean`: Canonical complex Toeplitz
  constructor `Matrix.toeplitzFromFirstRow`, steering vectors `Matrix.toeplitzSteeringVec`, unit
  circle angle bijection, and the Carathéodory–Fejér / Vandermonde existence and uniqueness
  theorems for positive semidefinite Toeplitz matrices.

### Paper Modules (`Papers/arxiv-2210.03266`)
- [Papers/arxiv_2210_03266.lean](Papers/arxiv_2210_03266/): Root export module importing all five
  paper sections.
- [Defs.lean](Papers/arxiv_2210_03266/Defs.lean): Parametric array model (`eq:parmodl`, `eq:sblparmodl`), angle-direction
  equivalence `angleDirEquiv`, sample covariance, Gaussian negative log-likelihood, SBL objective
  (`eq:sblopt`), missing-sensor uniform-grid arrays `UniformGridArray`, structured covariance
  operator `structCovMat` (`eq:structmatdef`), and structured covariance MLE (`eq:mlcost3`).
- [CorrelationAware.lean](Papers/arxiv_2210_03266/CorrelationAware.lean): Section II & Appendix A — `Set.BijOn` angle
  bijection, Khatri–Rao invariance (Proposition 1 via `Matrix.khatriRao`), Frobenius equivalence
  (`eq:qiaocorraw`), constrained SBL equivalence (`prop:toepcon`), low-rank ULA Vandermonde DoA
  uniqueness (Remark 2), Gaussian KL-divergence mismatch under correlated sources (`eq:ObFnmain`),
  and concrete ULA non-vacuity witness.
- [StructuredCovariance.lean](Papers/arxiv_2210_03266/StructuredCovariance.lean): Section III.A–B — difference coarray,
  aperture formula (`eq:aptdefn`), hole-free injectivity iff `HasNoHoles`, Figure 1 Examples 1 & 2,
  Remark 4 sharpness separating `Toep(v) ⪰ 0` from `T(v) ⪰ 0`, `log det` majorization,
  Schur-complement SDP (`eq:sdptoep`, `eq:nulacost`, `eq:genarr`), Algorithm 1 (`alg:glssr`)
  monotonic descent, initialization Remark 3 (`rem:initial`), and non-vacuity witness.
- [ModelEquivalence.lean](Papers/arxiv_2210_03266/ModelEquivalence.lean): Section III.C & Appendices B–C — classical
  unconditional MLE (`eq:mlcost`, `eq:mlcostKopt`), Theorem 1 (`thm:mleeqprop`) equivalence with
  sharp boundary repairs and counterexamples, dictionary-optimized SBL (`eq:sbloptphiopt`),
  Theorem 2 (`thm:sbleqprop`), and concrete `M = 2` non-vacuity witness.
- [GridRefinement.lean](Papers/arxiv_2210_03266/GridRefinement.lean): Section IV & Section VI.F — arbitrary non-uniform
  array coarray bound, equal diagonal structure (`sblCov_dictionaryMatrix_diag_eq`), and 6-sensor
  example, leave-one-out SBL splitting (`eq:sbloptisplit`), closed-form rank-one optimization
  (`eq:neighopt`), ratio maximization (`eq:neighopt2`), MVDR beamformer minimum-variance optimality
  and ratio identity, sequential peak-adjustment descent, non-overlapping search neighborhoods,
  pruning, `(4g + 1)` local subgrid refinement, refined grid (`refinedDirectionGrid`) containment
  bounds, and off-grid non-vacuity witness.
- `## Formalization Notes`: Source statement and proof discrepancies with verified Lean 4
  counterexamples and adjusted formulations.

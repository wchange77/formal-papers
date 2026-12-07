# Performance Enhancement of the Recursive Least Squares Algorithms with Rank Two Updates

Formalization in Lean 4 of Alexander Stotsky's paper *Performance Enhancement of the Recursive Least Squares Algorithms with Rank Two Updates* (`arXiv:2507.11095v1`).

## Formalization Notes

- **Eq. (9) downdate denominator (`Lambda_2_Arxiv1.tex`, line 334)**: The source equation prints a trailing transpose superscript on the final vector (`\tilde{\varphi}_{k-w}^T \Gamma_{k-1} \tilde{\varphi}_{k-w}^T`). In `Defs.lean` (`rlsr2DecomposedGainStep`) and `RefinementAndDecomp.lean`, this is formalized as the dimensionally well-typed scalar quadratic form `φ̃_{k-w} ⬝ᵥ (Γ *ᵥ φ̃_{k-w})`.
- **Invertibility in Eq. (11) (`Lambda_2_Arxiv1.tex`, lines 364–365)**: Section 4.1 notes that the augmented-output form (11) holds provided `Q_k^T \Gamma_{k-1} Q_k` is invertible. The formal equivalence `rlsr2ParamStep_eq_rlsr2AugmentedParamStep` in `ErrorModelAndLyapunov.lean` shows that `λ ≠ 0` and invertibility of the capacitance matrix `S = λ D + Q_k^T Γ_{k-1} Q_k` alone already suffice, without requiring `θ_{k-1} = Γ_{k-1} b_{k-1}` or invertibility of `Q_k^T Γ_{k-1} Q_k`.

### 1. Eq. (5) Middle Algebraic Expression (`Lambda_2_Arxiv1.tex`, lines 260–261, `arXiv:2507.11095v1`)

- **Source statement**: In the derivation of Eq. (5) (Section 2, "Problem Formulation and Algorithm Description", line 261), the intermediate step writes
  $$\theta_k = \frac{1}{\lambda} \bigl[I - \Gamma_{k-1} Q_k S^{-1} Q_k^T\bigr] \bigl[\lambda \underbrace{\Gamma_{k-1} b_{k-1}}_{\theta_{k-1}} + d_k\bigr],$$
  whereas the preceding line (line 258) correctly factors $\Gamma_{k-1}$ out of $[\lambda b_{k-1} + d_k]$ and the final right-hand side of Eq. (5) (line 261) correctly states
  $$\theta_k = \bigl[I - \Gamma_{k-1} Q_k S^{-1} Q_k^T\bigr] \bigl[\theta_{k-1} + \Gamma_{k-1} d_k / \lambda\bigr].$$
- **Note**: In the middle expression on lines 260–261, the factor $\Gamma_{k-1}$ is omitted before $d_k$. Whenever $\Gamma_{k-1} \ne I$ and $d_k$ does not lie in $\ker(I - \Gamma_{k-1} Q_k S^{-1} Q_k^T)$ and $\ker((I - \Gamma_{k-1} Q_k S^{-1} Q_k^T)(\Gamma_{k-1} - I))$, the literal middle expression disagrees with both the initial product and the final right-hand side of Eq. (5), and fails to yield $A_k^{-1} b_k$.
- **Lean counterexample**: `Papers.arxiv_2507_11095.erratum_eq5_middle_expression_counterexample` in [Witnesses.lean](Papers/arxiv_2507_11095/Witnesses.lean), evaluated on the harmonic regressor $\varphi(k) = [\cos(\pi k / 2), \sin(\pi k / 2)]^T$ (`unitHarmonic`) with $w = 2$, $\lambda = 1/2$, $k = 3$, $\theta_* = (1, 1)^T$, and exact measurements $y_j = \varphi_j^T \theta_*$. All standing hypotheses hold ($A_2 \succ 0$, $A_3 \succ 0$, $\Gamma_2 = A_2^{-1} = \mathrm{diag}(1, 2) \ne I$, $S_3$ invertible, $\theta_2 = \Gamma_2 b_2 = \theta_*$), the repaired update `rlsr2ParamStep` returns $A_3^{-1} b_3 = \theta_*$, and the literal middle expression yields $(1, 5/8)^T \ne \theta_*$.
- **Formalized statement**: `Papers.arxiv_2507_11095.rlsr2ParamStep` ([Defs.lean](Papers/arxiv_2507_11095/Defs.lean)) and `Papers.arxiv_2507_11095.rlsr2ParamStep_eq_inv_infoMatrix_mulVec` ([RankTwoUpdate.lean](Papers/arxiv_2507_11095/RankTwoUpdate.lean)) implement and verify the final form of Eq. (5) with $\Gamma_{k-1} d_k / \lambda$.

### 2. Eq. (7) Rank-One Parameter Recursion (`Lambda_2_Arxiv1.tex`, lines 294–296, `arXiv:2507.11095v1`)

- **Source statement**: The second unnumbered subsection of Section 2 ("Rank One Updates as Limiting Form of Rank Two Updates", Eq. (7)) states the limiting rank-one RLS parameter update as
  $$\theta_k = \theta_{k-1} + \frac{\Gamma_{k-1} \varphi_k}{\lambda + \varphi_k^T \Gamma_{k-1} \varphi_k} \bigl[y_k - \varphi_k^T \theta_k\bigr].$$
- **Note**: The innovation bracket prints $\theta_k$ in place of $\theta_{k-1}$. Substituting $Q_k = [\varphi_k \;\; 0]$ and $d_k = y_k \varphi_k$ into the rank-two update (5) yields the a priori innovation $[y_k - \varphi_k^T \theta_{k-1}]$. Under the literal expression with $\theta_k$, neither evaluating the right-hand side at the rank-one least-squares minimizer $\theta_{\mathrm{rep}}$ nor solving the equation as a fixed-point relation $\theta_{\mathrm{cand}} = \mathrm{RHS}(\theta_{\mathrm{cand}})$ matches the rank-one normal equation solution $(\lambda A_{k-1} + \varphi_k \varphi_k^T) \theta_k = \lambda A_{k-1} \theta_{k-1} + y_k \varphi_k$.
- **Lean counterexample**: `Papers.arxiv_2507_11095.erratum_eq7_rankOne_counterexample` in [Witnesses.lean](Papers/arxiv_2507_11095/Witnesses.lean), evaluated on the harmonic regressor `unitHarmonic` with $\lambda = 1/2$, $\Gamma_2 = A_2^{-1} = \mathrm{diag}(1, 2) \succ 0$, $\varphi_3 = \varphi(3) = (0, -1)^T$, $y_3 = -1$, and $\theta_2 = (0, 0)^T$. The repaired step `rlsr1ParamStep` equals $\theta_{\mathrm{rep}} = (0, 4/5)^T$ and satisfies the rank-one normal equation, whereas evaluating the literal Eq. (7) right-hand side at $\theta_{\mathrm{rep}}$ yields $(0, 4/25)^T \ne \theta_{\mathrm{rep}}$, and any fixed point $\theta_{\mathrm{cand}}$ of the literal Eq. (7) equation satisfies $\theta_{\mathrm{cand}}(0, 1) = 4/9 \ne 4/5$.
- **Formalized statement**: `Papers.arxiv_2507_11095.rlsr1ParamStep` ([Defs.lean](Papers/arxiv_2507_11095/Defs.lean)) uses the repaired innovation $y_k - \varphi_k^T \theta_{k-1}$, and `Papers.arxiv_2507_11095.rlsr2ParamStep_trunc_eq_rlsr1ParamStep` and `Papers.arxiv_2507_11095.tendsto_rlsr2ParamStep_atTop` ([RankTwoUpdate.lean](Papers/arxiv_2507_11095/RankTwoUpdate.lean)) prove both exact truncated specialization and the $\lambda^w \to 0$ limit as $w \to \infty$.

## Source & Attribution

- **Title**: *Performance Enhancement of the Recursive Least Squares Algorithms with Rank Two Updates*
- **Author**: Alexander Stotsky (Systems & Control, Department of Electrical Engineering, Chalmers University of Technology, Gothenburg, Sweden)
- **Retained Copyright Notice**: Copyright © 2025 Alexander Stotsky (retained under the terms of the CC BY 4.0 license)
- **Source**: <https://arxiv.org/abs/2507.11095> (`arXiv:2507.11095v1`, July 2025; extended version published in *Automatika*, vol. 66, issue 4, 2025, pp. 619–624, DOI: <https://doi.org/10.1080/00051144.2025.2517431>)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), <https://creativecommons.org/licenses/by/4.0/> (full legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided without warranties of any kind (see Section 5 of CC BY 4.0 at <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: `Papers/arxiv_2507_11095.lean`, the modules under `Papers/arxiv_2507_11095/`, and `README.md` are an AI-generated Lean 4 formalization adapted from the source preprint, translating and formalizing its mathematical definitions, identities, theorems, and proofs. No endorsement by or affiliation with the original author or copyright holder is implied.

## Mathematical Scope & Verification Status

- **Source coverage**: Formalizes all mathematical definitions, recursive identities, asymptotic limits, spectral convergence theorems, harmonic shift-invariance properties, and Lyapunov stability bounds in Sections 1–4 of the compiled preprint source `Lambda_2_Arxiv1.tex` (`arXiv:2507.11095v1`).
- **Figures & numerical examples**: The arXiv LaTeX archive does not contain the EPS figure files (`errac.eps` in Section 3 and `lyap1.eps` in Section 4) or underlying simulation trace data. All general analytical inequalities associated with those figures (the `0.8` Newton–Schulz / Richardson convergence threshold, strict diagonal dominance of the capacitance matrix for sufficiently large windows, and exponential Lyapunov bounds) are proved in full generality and supplemented by explicit non-degenerate witnesses on the canonical `harmonicRegressor` carrier in `Witnesses.lean`.
- **Statement discrepancies**: Two literal algebraic expressions in `arXiv:2507.11095v1` — the middle expression of Eq. (5) (line 261) and the innovation bracket of Eq. (7) (lines 294–296) — are disproved on the harmonic regressor in `Witnesses.lean` and repaired in `RankTwoUpdate.lean`; see [Formalization Notes](#formalization-notes).

## Module Map

- [../arxiv_2507_11095.lean](Papers/arxiv_2507_11095/) — Umbrella module re-exporting all six submodules.
- [Defs.lean](Papers/arxiv_2507_11095/Defs.lean) — Core definitions and structural APIs:
  - `harmonicRegressor`, `perfIndex`, `infoMatrix`, `rhsVec` (Section 2, Eqs. (1)–(2));
  - `scaledDowndateRegressor`, `rankTwoRegMatrix`, `rankTwoSignMatrix`, `rankTwoRhsUpdate`, `augmentedOutput`, `capacitanceMatrix` (Sections 2 and 4, Eqs. (3), (11));
  - `rlsr2GainStep`, `rlsr2ParamStep`, `rlsr2AugmentedParamStep`, `rlsr1GainStep`, `rlsr1ParamStep`, `rlsr2DecomposedGainStep`, `newtonSchulzStep`, `richardsonPartialSum` (Sections 2–4, Eqs. (4)–(11));
  - `invError`, `paramError`, `lyapunovFn` (Section 4, Eqs. (12)–(14)).
- [RankTwoUpdate.lean](Papers/arxiv_2507_11095/RankTwoUpdate.lean) — Section 2 ("Least Squares Estimation in Moving Window with Exponential Forgetting", including both unnumbered subsections):
  - First-order variational optimality of `perfIndex` and uniqueness under invertible `infoMatrix` (Eqs. (1)–(2));
  - Rank-two factorization `A_k = λ A_{k-1} + Q_k D Q_k^T` and `b_k = λ b_{k-1} + d_k` (Eq. (3));
  - Woodbury recursion `inv_infoMatrix_eq_rlsr2GainStep`, parameter update `rlsr2ParamStep_eq_inv_infoMatrix_mulVec`, and multi-step trajectory theorem `rlsr2_trajectory_eq_inv_infoMatrix` (Footnote 1, Eqs. (4)–(5));
  - Algebraic and analytic `w → ∞` convergence from rank-two RLSR2 to rank-one RLS `rlsr1GainStep` / `rlsr1ParamStep` (Eqs. (6)–(7)).
- [RefinementAndDecomp.lean](Papers/arxiv_2507_11095/RefinementAndDecomp.lean) — Signature conditioning (Section 2) and Section 3 ("Parameter Calculation with Desired Accuracy & Simplification of Recursive Matrix Inversion Algorithm"):
  - Determinant `rankTwoSignMatrix_det = -1` vs. vanishing `det(diag(1, -λ^w)) → 0`;
  - Exact algebraic error identity, `ℓ_∞` and Euclidean (`L2Operator`) bounds, `0.8` threshold preservation, and convergence for `richardsonPartialSum` (Eq. (8));
  - Newton–Schulz error squaring `invError_newtonSchulzStep` and doubly-exponential `ℓ_∞` convergence (Figure 1, lines 322, 339–341);
  - Decomposed parallel RLSR2 (`rlsr2DecomposedGainStep`), exact residual relative to full RLSR2, asymptotic strict diagonal dominance of the capacitance matrix along `A_w⁻¹`, and `w → ∞` limit (Eq. (9)).
- [ErrorModelAndLyapunov.lean](Papers/arxiv_2507_11095/ErrorModelAndLyapunov.lean) — Section 1 (lines 175–180) and Section 4 ("Parameter Estimation with RLS Algorithm with Rank Two Updates"):
  - Equivalence between Eqs. (5) and (11) (`rlsr2ParamStep_eq_rlsr2AugmentedParamStep`) without requiring invertibility of `Q^T Γ Q`;
  - Exact matrix-inversion and parameter error recursions (Eqs. (12)–(13));
  - Closed-form trajectory evaluations and exponential convergence of `Γ_k → A_k⁻¹` and `θ_k → θ_*` from approximate symmetric initializations for both RLSR2 (`‖Γ_0⁻¹ - A_0‖₂ < c`) and rank-one RLS (arbitrary `Γ_0 ≻ 0`);
  - Lyapunov first difference `lyapunovFn_step_sub`, exponential decay `V_{k₀ + m} ≤ λ^m V_{k₀}`, and Euclidean parameter-error bound via `λ_min(A_k)` (Eq. (14)).
- [HarmonicInvariance.lean](Papers/arxiv_2507_11095/HarmonicInvariance.lean) — Orthogonal-shift and harmonic regressor time-invariance (Sections 2–4):
  - Block-diagonal orthogonal rotation `harmonicRotation q` satisfying `harmonicRegressor q (k + 1) = harmonicRotation q *ᵥ harmonicRegressor q k`;
  - Time-invariance of invertibility, positive definiteness, and `λ_min(A_k)` of `infoMatrix` under orthogonal regressor shifts;
  - Constancy of the `2 × 2` capacitance matrix `S_k` (Section 2, line 254) and of the decomposed updating/downdating denominators (Section 3, line 336) for `harmonicRegressor q`.
- [Witnesses.lean](Papers/arxiv_2507_11095/Witnesses.lean) — Explicit `harmonicRegressor` witnesses (`unitHarmonic` at frequency `π / 2`):
  - Compiling counterexamples `erratum_eq5_middle_expression_counterexample` and `erratum_eq7_rankOne_counterexample`;
  - Non-degenerate joint witnesses `lyapunov_trajectory_witness` (with indefinite `S⁻¹`), `lyapunov_indefinite_capacitance_sharpness`, `approx_inv_rlsr2_convergence_witness`, `sdd_capacitance_witness`, and `newtonSchulz_richardson_witness`.

# Identifiability Analysis of Linear Ordinary Differential Equation Systems with a Single Trajectory

Lean 4 formalization of the mathematical theory in Xing Qiu, Tao Xu, Babak Soltanalizadeh, and Hulin Wu, *Identifiability Analysis of Linear Ordinary Differential Equation Systems with a Single Trajectory* (`arXiv:2103.05660v1`).

## Formalization Notes

The following seven notes record statement discrepancies and formalization repairs observed in the compiled source of `arXiv:2103.05660v1` (`ode_identifiability1_arxiv.tex`, `main.tex`, and `supp.tex`). Each entry cites the exact compiled location in `arXiv:2103.05660v1`, summarizes the mathematical discrepancy, points to a compiling Lean counterexample on genuine carriers satisfying all standing assumptions of the paper (where applicable), and references the sharp amended statement proved in this formalization.

---

### 1. Dimension threshold ($d = 1$) in Proposition S1

- **Source location**: `arXiv:2103.05660v1`, `supp.tex`, Section S1, Proposition S1 (lines 5–7); also referenced in `main.tex`, Section 1 (line 86).
- **Note**: Proposition S1 states without a lower bound on $d$ that for every odd $d$ there is no open subset $\Omega \subseteq M_{d \times d}(\mathbb{R})$ on which the linear ODE system is unconditionally identifiable (and Section S1 concludes structural unattainability without excluding $d = 1$). In odd dimension $d = 1$, however, every nonzero initial state $x_0 \in \mathbb{R} \setminus \{0\}$ uniquely determines the scalar coefficient $a \in \mathbb{R}$ from $x(t) = e^{at} x_0$, so unconditional identifiability holds on $\Omega = M_{1 \times 1}(\mathbb{R})$ (which is nonempty, open, dense, and of full Lebesgue measure), and structural identifiability likewise holds in dimension $d = 1$.
- **Compiling Lean counterexamples** (`Papers/arxiv-2103.05660/UnconditionalUnattainable.lean`):
  - `Papers.arxiv_2103_05660.exists_open_dense_full_measure_isUnconditionallyIdentifiableOn_fin_one` ($d = 1$, $\Omega = M_{1 \times 1}(\mathbb{R})$) and `Papers.arxiv_2103_05660.isStructurallyIdentifiable_one`.
- **Amended statements** (`Papers/arxiv-2103.05660/UnconditionalUnattainable.lean`):
  - `Papers.arxiv_2103_05660.not_isUnconditionallyIdentifiableOn_of_odd_of_isOpen`: holds for every odd $d \ge 3$ and every nonempty open $\Omega \subseteq M_{d \times d}(\mathbb{R})$ (making routine nonemptiness $\Omega \neq \emptyset$ explicit alongside $d \ge 3$).
  - `Papers.arxiv_2103_05660.not_isUnconditionallyIdentifiableOn_of_volume_compl_eq_zero` and `not_isUnconditionallyIdentifiableOn_of_even_of_volume_compl_eq_zero`: holds for every $d \ge 2$ (and in particular every positive even $d$) whenever $\lambda(\Omega^c) = 0$.
  - `Papers.arxiv_2103_05660.isStructurallyIdentifiable_iff_le_one`: structural identifiability holds if and only if $d \le 1$.

---

### 2. Missing off-diagonal block perturbations in Theorem 2.5 and sign slip in Remark 2

- **Source location**: `arXiv:2103.05660v1`, `main.tex`, Section 2.2, Theorem 2.5 (Eq. (14), lines 289–298) and Remark 2 (Eq. (15), lines 303–309).
- **Note**:
  1. Theorem 2.5 (Eq. (14)) asserts that $[A]_{\mathbf{x}_0} = \{A + Q (I_0 D I_0) Q^{-1} : D \in M_{d \times d}(\mathbb{R})\}$, an affine subspace of dimension $d_0^2$ where $d_0 = \mathrm{rank}(I_0)$. While every matrix $A + Q (I_0 D I_0) Q^{-1}$ lies in $[A]_{\mathbf{x}_0}$, this two-sided slice is a **strict subset** of $[A]_{\mathbf{x}_0}$ whenever $0 < d_0 < d$. Because $B \in [A]_{\mathbf{x}_0}$ holds if and only if $B$ agrees with $A$ on the active invariant subspace $L_+ = \mathrm{im}(Q I_+)$, a perturbation $Q \Delta Q^{-1}$ preserves the trajectory if and only if $\Delta I_+ = 0$, i.e., $\Delta = E I_0$ for an arbitrary $E \in M_{d \times d}(\mathbb{R})$. In particular, off-diagonal entries mapping the inactive coordinates ($S_0$) into the active coordinates ($S_+$) also leave the trajectory unchanged, and the true dimension of $[A]_{\mathbf{x}_0}$ is $d \cdot d_0$ rather than $d_0^2$.
  2. In Remark 2 (Eq. (15)), the displayed vanishing condition for $D_0 = I_0 D I_0$ writes "$D_{0,ij} = 0$, if $k(i), k(j) \in S_0$" instead of "$D_{0,ij} = 0$ if $k(i) \notin S_0$ or $k(j) \notin S_0$".
- **Compiling Lean counterexamples** (`Papers/arxiv-2103.05660/UnidentifiableStructure.lean`):
  - `Papers.arxiv_2103_05660.example1_counterexample_thm_structure`: on the $3 \times 3$ matrix $A$ and initial condition $\mathbf{x}_0^{(b)}$ of Example 1 (where $d = 3$, $d_0 = 1$), constructs an explicit matrix $B \in [A]_{\mathbf{x}_0^{(b)}}$ not of the form $A + Q (I_0 D I_0) Q^{-1}$.
  - `Papers.arxiv_2103_05660.exists_mem_unidentifiableClass_not_diagSlice` and `diagSliceUnidentTangent_lt_fullUnidentTangent`: strict containment whenever $0 < d_0 < d$.
- **Amended statements** (`Papers/arxiv-2103.05660/UnidentifiableStructure.lean`):
  - `Papers.arxiv_2103_05660.mem_unidentifiableClass_iff_exists_mul_zeroProjMatrix`: $B \in [A]_{\mathbf{x}_0} \iff \exists E, B = A + Q (E I_0) Q^{-1}$, with tangent dimension `finrank_fullUnidentTangent` $= d \cdot d_0$.
  - `Papers.arxiv_2103_05660.add_diagSlice_mem_unidentifiableClass` and `finrank_diagSliceUnidentTangent`: proves the valid slice inclusion and its dimension $d_0^2$.
  - `Papers.arxiv_2103_05660.zeroProjMatrix_mul_mul_zeroProjMatrix_apply_eq_zero`: states the corrected vanishing condition $k(i) \notin S_0 \lor k(j) \notin S_0$.

---

### 3. Smallness threshold needed for the Lipschitz constant in Theorem 3.4

- **Source location**: `arXiv:2103.05660v1`, `main.tex`, Section 3.3.2, Theorem 3.4 (Eq. (31), lines 748–755) and its proof in `supp.tex`, Section S4 (lines 430–458).
- **Note**: Theorem 3.4 states that $\|\hat{A} - A\|_F \le C \delta$, where $\delta = \max(\|\hat{\mathbf{x}} - \mathbf{x}\|_{L^2}, \|D\hat{\mathbf{x}} - D\mathbf{x}\|_{L^2})$ and $C$ depends only on $\|\hat{\mathbf{x}}\|_{L^2}$, $\|D\hat{\mathbf{x}}\|_{L^2}$, and the condition number $\kappa(\Sigma_{\mathbf{x}\mathbf{x}})$. Without either a smallness threshold $\delta \le \delta_0$ (ensuring $\Sigma_{\hat{\mathbf{x}}\hat{\mathbf{x}}}$ stays uniformly bounded away from singularity) or dependence of $C$ on $\|\Sigma_{\hat{\mathbf{x}}\hat{\mathbf{x}}}^{-1}\|_F$, no such global bound holds: even among smooth curves $\hat{\mathbf{x}}_\varepsilon$ with $D\hat{\mathbf{x}}_\varepsilon = \frac{\mathrm{d}}{\mathrm{d}t}\hat{\mathbf{x}}_\varepsilon$, invertible $\Sigma_{\hat{\mathbf{x}}_\varepsilon \hat{\mathbf{x}}_\varepsilon}$, and uniformly bounded $\|\hat{\mathbf{x}}_\varepsilon\|_{L^2}$, $\|D\hat{\mathbf{x}}_\varepsilon\|_{L^2}$, and $\delta$, the estimator $\hat{A}_\varepsilon = \Sigma_{D\hat{\mathbf{x}}_\varepsilon, \hat{\mathbf{x}}_\varepsilon} \Sigma_{\hat{\mathbf{x}}_\varepsilon \hat{\mathbf{x}}_\varepsilon}^{-1}$ can blow up as $\Sigma_{\hat{\mathbf{x}}_\varepsilon \hat{\mathbf{x}}_\varepsilon}$ approaches singularity.
- **Compiling Lean counterexample** (`Papers/arxiv-2103.05660/TwoStageIdentifiability.lean`):
  - `Papers.arxiv_2103_05660.exists_twoStage_unbounded_ratio`: for the identifiable $2 \times 2$ rotation system $A = \bigl(\begin{smallmatrix} 0 & 1 \\ -1 & 0 \end{smallmatrix}\bigr)$, $\mathbf{x}_0 = (1, 0)^\top$, $T = 1$, and smooth perturbations $\hat{\mathbf{x}}_\varepsilon(t) = (\cos t, -\varepsilon \sin t)^\top$ with exact derivative $D\hat{\mathbf{x}}_\varepsilon(t) = (-\sin t, -\varepsilon \cos t)^\top$, $\Sigma_{\hat{\mathbf{x}}_\varepsilon \hat{\mathbf{x}}_\varepsilon}$ is invertible for all $\varepsilon \in (0, 1)$ with uniformly bounded $\|\hat{\mathbf{x}}_\varepsilon\|_{L^2} \le \|\mathbf{x}\|_{L^2}$, $\|D\hat{\mathbf{x}}_\varepsilon\|_{L^2} \le \|D\mathbf{x}\|_{L^2}$, and $\delta \le 1$, yet $\hat{A}_\varepsilon = \bigl(\begin{smallmatrix} 0 & 1/\varepsilon \\ -\varepsilon & 0 \end{smallmatrix}\bigr)$ satisfies $\|\hat{A}_\varepsilon - A\|_F > C \delta$ for every $C \in \mathbb{R}$ when $\varepsilon$ is sufficiently small.
- **Amended statements** (`Papers/arxiv-2103.05660/TwoStageIdentifiability.lean`):
  - `Papers.arxiv_2103_05660.exists_local_lipschitz_twoStage`: establishes an explicit threshold $\delta_0 > 0$ and constant $C > 0$ (depending only on $\|\mathbf{x}\|_{L^2}$, $\|D\mathbf{x}\|_{L^2}$, and $\|\Sigma_{\mathbf{x}\mathbf{x}}^{-1}\|_F$) such that $\delta \le \delta_0$ guarantees invertibility of $\Sigma_{\hat{\mathbf{x}}\hat{\mathbf{x}}}$ and $\|\hat{A} - A\|_F \le C \delta$.
  - `Papers.arxiv_2103_05660.frobeniusNorm_twoStage_sub_le_global`: establishes an explicit global bound valid for every estimate with invertible $\Sigma_{\hat{\mathbf{x}}\hat{\mathbf{x}}}$, incorporating $\|\Sigma_{\hat{\mathbf{x}}\hat{\mathbf{x}}}^{-1}\|_F$.

---

### 4. Non-exhaustiveness of Theorem S3 and nilpotent Jordan blocks in Remarks 4

- **Source location**: `arXiv:2103.05660v1`, `supp.tex`, Section S5, Theorem S3 (Eqs. (S.22)–(S.23), lines 682–736) and Remarks 4 (line 463; also `main.tex`, line 66).
- **Note**:
  1. Theorem S3 correctly concludes that a semisimple matrix $A$ with repeated real or complex eigenvalues is unidentifiable at every $\mathbf{x}_0 \in \mathbb{R}^d$, and that every matrix of the form $B = P \mathrm{diag}(J_1 + U D U^\top, J_2) P^{-1}$ (with $U^\top \mathbf{v} = 0$, or $U^\top [\mathbf{v}, \bar{\mathbf{v}}] = 0$ in the complex case) lies in $[A]_{\mathbf{x}_0}$. However, Eq. (S.23) states "$\forall B \in [A]_{\mathbf{x}_0}, B = P \mathrm{diag}(J_1 + U D U^\top, J_2) P^{-1}$", asserting that every element of $[A]_{\mathbf{x}_0}$ has this block-diagonal form. This omits both cross-block perturbations and perturbations $E_1$ on the $J_1$-block with $E_1 \mathbf{v} = 0$ whose range is not contained in $\mathrm{im}(U)$ (e.g., $E_1 = M U^\top$ with arbitrary $M$).
  2. In the complex case (line 728), the matrix dimension of $U$ is written $U \in M_{m \times (2m - 2)}$ instead of $U \in M_{2m \times (2m - 2)}$ (matching Lemma S2, line 583).
  3. Remarks 4 (and `main.tex`, line 66) claims that matrices with repeated eigenvalues and nontrivial nilpotent Jordan blocks remain unidentifiable; in fact, a single Jordan block with repeated eigenvalues can be cyclic and hence identifiable from a cyclic initial vector.
- **Compiling Lean counterexamples** (`Papers/arxiv-2103.05660/RepeatedEigenvalues.lean`):
  - `Papers.arxiv_2103_05660.repeatedRealCounterexampleB_mem_unidentifiableClass` and `repeatedRealCounterexampleB_not_symmetric_perturbation`: for $A = I_2$ ($m = 2$, $P = I_2$, empty $J_2$) and $\mathbf{x}_0 = (1, 0)^\top$, the matrix $B = \bigl(\begin{smallmatrix} 1 & 1 \\ 0 & 1 \end{smallmatrix}\bigr)$ belongs to $[I_2]_{\mathbf{x}_0}$ (having identical trajectory $e^t \mathbf{x}_0$), yet $B \ne I_2 + U D U^\top$ for every $U \in M_{2 \times 1}(\mathbb{R})$ with $U^\top \mathbf{x}_0 = 0$ and every $D \in M_{1 \times 1}(\mathbb{R})$.
  - `Papers.arxiv_2103_05660.isIdentifiableAt_nilpotentJordan3` and `not_separable_charpoly_nilpotentJordan3`: the $3 \times 3$ Jordan block `nilpotentJordan3 c` has repeated eigenvalue $c$ (non-separable characteristic polynomial) yet is identifiable at $\mathbf{x}_0 = (0, 0, 1)^\top$ over any $T > 0$, refuting Remarks 4.
- **Amended statements** (`Papers/arxiv-2103.05660/RepeatedEigenvalues.lean`):
  - `Papers.arxiv_2103_05660.not_isIdentifiableAt_of_repeatedReal_block`, `not_isIdentifiableAt_of_repeatedComplex_block`, `mem_unidentifiableClass_repeatedReal_block`, and `mem_unidentifiableClass_repeatedComplex_block`: prove universal unidentifiability and the valid inclusion (with the corrected $2m \times (2m - 2)$ dimension).
  - `Papers.arxiv_2103_05660.mem_unidentifiableClass_iff_eqOn_span_pow`, `mem_unidentifiableClass_smul_one_iff`, and `mem_unidentifiableClass_repeatedComplexBlock_iff`: give exact characterizations of $[A]_{\mathbf{x}_0}$.

---

### 5. Compatibility versus properness in Theorem S1 (Section S6)

- **Source location**: `arXiv:2103.05660v1`, `supp.tex`, Section S6, Theorem S1 (Eq. (S.24), lines 797–820).
- **Note**: For affine prior information $\mathcal{S} = \{B : S \mathrm{vec}(B - A_0) = 0\}$, Theorem S1 claims that $\mathcal{S}$ is *proper* (meaning $\mathcal{S} \cap [A]_{\mathbf{x}_0}$ contains a unique matrix) if and only if $\mathrm{rank}(\tilde{S} \mid \mathbf{b}) = \mathrm{rank}(\tilde{S})$, where $\tilde{S} = S((I_0 Q^{-1})^\top \otimes (Q I_0))$ and $\mathbf{b} = S \mathrm{vec}(A_0 - A)$. By the Rouché–Capelli theorem, $\mathrm{rank}(\tilde{S} \mid \mathbf{b}) = \mathrm{rank}(\tilde{S})$ characterizes **existence** of a solution (compatibility), not **uniqueness** (properness), which additionally requires full column rank on the perturbation subspace. In addition, because $[A]_{\mathbf{x}_0}$ has full tangent space $Q(E I_0)Q^{-1}$ of dimension $d \cdot d_0$ (see Item 2), characterizing $\mathcal{S} \cap [A]_{\mathbf{x}_0}$ uses $\tilde{S}_{\mathrm{full}} = S((I_0 Q^{-1})^\top \otimes Q)$ with full-rank condition $\mathrm{rank}(\tilde{S}_{\mathrm{full}}) = d \cdot d_0$ (while uniqueness on the $I_0 D I_0$ slice uses $\mathrm{rank}(\tilde{S}) = d_0^2$).
- **Compiling Lean counterexample** (`Papers/arxiv-2103.05660/PriorInformation.lean`):
  - `Papers.arxiv_2103_05660.counterexample_thm_proper_prior_info`: on Example 1 (`example1A`, `example1X0b`) with the nontrivial nonzero affine constraint $B_{11} - B_{13} = 1$ ($S \ne 0$, $A_0 = A$), both $\mathrm{rank}(\tilde{S} \mid \mathbf{b}) = \mathrm{rank}(\tilde{S})$ and $\mathrm{rank}(\tilde{S}_{\mathrm{full}} \mid \mathbf{b}) = \mathrm{rank}(\tilde{S}_{\mathrm{full}})$ hold, yet both $A$ and $\tilde{A}$ belong to $\mathcal{S} \cap [A]_{\mathbf{x}_0^{(b)}}$ and to $\mathcal{S}$ intersected with the $I_0 D I_0$ slice, so $\mathcal{S}$ is not proper.
- **Amended statements** (`Papers/arxiv-2103.05660/PriorInformation.lean`):
  - `Papers.arxiv_2103_05660.isCompatiblePriorInfo_affinePriorSet_iff` and `isProperPriorInfo_affinePriorSet_iff`: exact compatibility and properness rank criteria on $[A]_{\mathbf{x}_0}$ using $\tilde{S}_{\mathrm{full}}$ and $\mathrm{rank}(\tilde{S}_{\mathrm{full}}) = d \cdot d_0$.
  - `Papers.arxiv_2103_05660.exists_mem_affinePriorSet_inter_diagSlice_iff` and `existsUnique_mem_affinePriorSet_inter_diagSlice_iff`: exact compatibility and uniqueness rank criteria on the $I_0 D I_0$ slice using $\tilde{S}$ and $\mathrm{rank}(\tilde{S}) = d_0^2$.

---

### 6. Intermediate trajectory display in Example S8

- **Source location**: `arXiv:2103.05660v1`, `supp.tex`, Section S8, Example S8 (lines 1067–1074 and 1111–1115).
- **Note**: For $A = T_A \mathrm{diag}(3, 0, 0) T_A^{-1}$ and $\mathbf{x}_0 = T_A (c_1, c_2, c_3)^\top$, the intermediate displays write $e^{tA}\mathbf{x}_0 = (c_1 e^{3t}, 0, 0)^\top$ and $e^{tB}\mathbf{x}_0 = T_A (c_1 e^{3t}, 0, 0)^\top$, effectively substituting $0$ for $e^{0 \cdot t} = 1$ on the two zero-eigenvalue modes. Because $e^{0 \cdot t} = 1$, the exact trajectory for both $A$ and $B$ is $T_A (c_1 e^{3t}, c_2, c_3)^\top$. The example's mathematical conclusion that $e^{tB}\mathbf{x}_0 = e^{tA}\mathbf{x}_0$ (hence $B \in [A]_{\mathbf{x}_0}$) remains completely valid.
- **Compiling Lean counterexample and exact trajectory** (`Papers/arxiv-2103.05660/RepeatedEigenvalues.lean`):
  - `Papers.arxiv_2103_05660.odeTrajectory_exampleS84A_ne_truncated`: proves that whenever $(c_2, c_3) \ne (0, 0)$, $e^{tA}\mathbf{x}_0$ differs from both $(c_1 e^{3t}, 0, 0)^\top$ and $T_A (c_1 e^{3t}, 0, 0)^\top$ for every $t \in \mathbb{R}$.
  - `Papers.arxiv_2103_05660.odeTrajectory_exampleS84A` and `odeTrajectory_exampleS84B`: prove the exact trajectory $e^{tA}\mathbf{x}_0 = T_A (c_1 e^{3t}, c_2, c_3)^\top$ and the equality $e^{tB}\mathbf{x}_0 = e^{tA}\mathbf{x}_0$.

---

### 7. Symmetry hypothesis $S^\top = S$ and scalar-MSE repair in Section 3.3.4 (Eqs. (34)–(36))

- **Source location**: `arXiv:2103.05660v1`, `main.tex`, Section 3.3.4, Eqs. (34)–(36) (with the symmetry assumption on $S$ commented out at `main.tex`, line 718 and absent from the compiled PDF).
- **Note**:
  1. The derivation of Eqs. (35)–(36) requires $N^\top = N$ where $N = (X S X^\top)^{-1}$, as well as nonnegativity of the PIS weight $W(X \mid A, S, L)$. This holds under the explicit symmetry hypothesis $S^\top = S$ (which was commented out in `main.tex` line 718).
  2. In Eq. (34) and its preceding display, the source writes matrix-level inequalities $\mathbb{E}(\bm{\epsilon}_S^\top A^\top \bm{\epsilon}_L) \le \sigma^2(\dots)$ and $\mathbb{E}(\bm{\epsilon}_S^\top A^\top A \bm{\epsilon}_S) \le \sigma^2(\dots)$ under heteroscedastic variance bounds $\mathrm{var}(\epsilon_{ij}) \le \sigma^2$. Matrix-wise entry inequalities do not yield valid Loewner bounds or preserve the $-2 \mathbb{E}(\bm{\epsilon}_S^\top A^\top \bm{\epsilon}_L)$ cross term. Instead, expanding the scalar Frobenius norm $\mathbb{E}\|(\bm{\epsilon}_L - A \bm{\epsilon}_S) N\|_F^2$ into a nonnegative sum of squares over entrywise variances $\mathbb{E}[\epsilon_{ij}^2]$ yields the exact scalar heteroscedastic upper bound $\mathbb{E}\|(\bm{\epsilon}_L - A \bm{\epsilon}_S) N\|_F^2 \le \sigma^2 W(X \mid A, S, L)$.
- **Formalized statements** (`Papers/arxiv-2103.05660/PracticalScores.lean`):
  - `Papers.arxiv_2103_05660.integral_frobeniusNorm_sq_linearizedEstDeriv_eq`: exact homoscedastic linearized MSE identity under `hS : Sᵀ = S`.
  - `Papers.arxiv_2103_05660.pisWeight_nonneg`: nonnegativity of $W(X \mid A, S, L)$ under `hS : Sᵀ = S`.
  - `Papers.arxiv_2103_05660.integral_frobeniusNorm_sq_linearizedEstDeriv_le`: scalar Frobenius-norm heteroscedastic MSE upper bound under `hS : Sᵀ = S` and $\mathbb{E}[\epsilon_{ij}^2] \le \sigma^2$.

## Source & Attribution

- **Title**: *Identifiability Analysis of Linear Ordinary Differential Equation Systems with a Single Trajectory*
- **Author(s)**: Xing Qiu, Tao Xu, Babak Soltanalizadeh, Hulin Wu
- **Copyright**: Copyright © 2021 Xing Qiu, Tao Xu, Babak Soltanalizadeh, Hulin Wu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.05660v1 (`arXiv:2103.05660v1`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: All declarations live inside `namespace Papers.arxiv_2103_05660` and are exported via `Papers/arxiv-2103.05660.lean`.
- **Mathematical scope**: Every compiled mathematical definition, lemma, proposition, theorem, corollary, remark, and worked example in Sections 1–5 (`main.tex`) and Supplementary Sections S1–S8 (`supp.tex`) of `arXiv:2103.05660v1` is formalized:
  - Open Conjecture S2.1 is defined as the named proposition `GinOEIcisConjecture : Prop` (neither assumed nor proved).
  - The empirical Monte Carlo experiments in Section 4 (Spearman correlations, boxplots, ROC curves, and AUC estimates across random draws) are numerical studies outside formal proof; the underlying deterministic ODE systems SIM1 and SIM2, their real Jordan decompositions, and their algebraic identifiability cases (A), (B), and (C) are formally verified in `PracticalScores.lean`.
  - Seven statement discrepancies in `arXiv:2103.05660v1` are documented in `## Formalization Notes`, each accompanied by a compiling Lean counterexample on genuine carriers and a sharp amended theorem.

## Module Structure & Source Mapping

| Module | Compiled source coverage (`arXiv:2103.05660v1`) | Key declarations |
|:--- |:--- |:--- |
| [`Basic.lean`](Papers/arxiv_2103_05660/Basic.lean) | Section 1 (Defs. 1.1–1.6, Remark 1), Section 2 (Def. 2.1, Def. 2.2, Prop. 2.1, generic simple spectrum), Section 5 (Eqs. (42)–(44)), Ex. S5 | `odeTrajectory`, `IsGloballyIdentifiableOn`, `isGloballyIdentifiableOn_univ`, `IsInitIdentifiable`, `IsStructurallyIdentifiable`, `IsSingleTrajectoryIdentifiableOn`, `IsUnconditionallyIdentifiableOn`, `IsIdentifiableAt`, `unidentifiableClass`, `IsInvariantSubspace`, `isIdentifiableAt_iff_forall_isProperInvariantSubspace`, `isIdentifiableAt_iff_isControllable`, `isOpen_setOf_charpoly_separable`, `volume_compl_setOf_charpoly_separable`, `inhomogeneousUnidentifiableClass` |
| [`RealJordanCore.lean`](Papers/arxiv_2103_05660/RealJordanCore.lean) | Section 2.1 (Eqs. (6)–(9), Theorem 2.2), Ex. S6 | `RealJordanDecomp`, `HasDistinctEigenvalues`, `hasDistinctEigenvalues_iff_separable`, `IsComplexUnitNormalized`, `exists_realJordanDecomp_of_separable`, `exists_orthogonal_realJordanDecomp_of_isSymm`, `blockSubspace`, `mem_invtSubmodule_iff`, `span_two_cols_mem_invtSubmodule_of_block_conj` |
| [`RealJordan.lean`](Papers/arxiv_2103_05660/RealJordan.lean) | Section 2.1–2.2 (Theorem 2.2 count/measure, Def. 2.3, Lemma 2.3), Section S4 (Eq. (S.15), Lemma S3) | `invtSubmoduleOrderIso`, `card_proper_invtSubmodule`, `volume_iUnion_proper_invtSubmodule`, `tildeInit`, `blockWeightNorm`, `icis`, `icis_eq_of_isComplexUnitNormalized`, `icis_eq_of_orthogonal_real`, `exists_proper_invtSubmodule_mem_iff_exists_blockWeightNorm_eq_zero`, `exists_blockWeightNorm_eq_zero_iff_icis_eq_zero`, `fundamentalSolutions`, `linearIndependent_fundamentalSolutions_iff` |
| [`UnconditionalUnattainable.lean`](Papers/arxiv_2103_05660/UnconditionalUnattainable.lean) | Section S1 (Prop. S1, structural threshold), Ex. S9 | `exists_open_dense_full_measure_isUnconditionallyIdentifiableOn_fin_one`, `not_isUnconditionallyIdentifiableOn_of_odd_of_isOpen`, `not_isUnconditionallyIdentifiableOn_of_volume_compl_eq_zero`, `not_isUnconditionallyIdentifiableOn_of_even_of_volume_compl_eq_zero`, `isStructurallyIdentifiable_iff_le_one`, `exists_isOpen_dense_volume_and_stdGaussianMatrix_lt` |
| [`UnidentifiableStructure.lean`](Papers/arxiv_2103_05660/UnidentifiableStructure.lean) | Section 2.2 (Eqs. (12)–(15), Theorem 2.5, Remark 2), Section 2.3 (Ex. 1), Section 3.1 (Ex. 2) | `zeroBlockSet`, `zeroProjMatrix`, `activeSubspace`, `fullUnidentTangent`, `finrank_fullUnidentTangent`, `mem_unidentifiableClass_iff_exists_mul_zeroProjMatrix`, `diagSliceUnidentTangent`, `finrank_diagSliceUnidentTangent`, `exists_mem_unidentifiableClass_not_diagSlice`, `example1A`, `example1_counterexample_thm_structure`, `example2A`, `example2Decomp_icis_X0A_bounds`, `example2Decomp_icis_X0B_bounds` |
| [`PriorInformation.lean`](Papers/arxiv_2103_05660/PriorInformation.lean) | Section S6 (Defs. S1–S2, Ex. S4, Theorem S1) | `affinePriorSet`, `IsCompatiblePriorInfo`, `IsProperPriorInfo`, `example1_prior_a13_existsUnique_slice`, `example1_prior_a11_a13_inter_slice_empty`, `priorCoeffSlice`, `priorCoeffFull`, `isCompatiblePriorInfo_affinePriorSet_iff`, `isProperPriorInfo_affinePriorSet_iff`, `counterexample_thm_proper_prior_info` |
| [`SphereWeibull.lean`](Papers/arxiv_2103_05660/SphereWeibull.lean) | Section S2 (Lemma S1, Cor. S2), Section S3 (Prop. S1) | `vecMinCoordSq`, `sphereMinCoordSq`, `weibullHalfProbMeasure`, `tendsto_scaledSphereMinProbMeasure`, `tendsto_cdf_scaledSphereMinProbMeasure`, `uniformScaledSphereMeasure`, `tendsto_scaledRotSphereMinProbMeasure`, `exists_integral_sphereMinCoordSq_le`, `integral_mul_matrix_mul_of_uncorrelated`, `integral_mul_scaledGaussianMatrix`, `integral_mul_transpose_scaledGaussianMatrix` |
| [`HighDimAsymptoticsCore.lean`](Papers/arxiv_2103_05660/HighDimAsymptoticsCore.lean) | Section 2.2 (Theorem 2.4), Section 3.2 (a.e. identifiability, measurability & Haar pushforward) | `matrixIcis`, `matrixIcis_conj_orthogonal`, `isIdentifiableAt_iff_matrixIcis_ne_zero`, `ae_isIdentifiableAt_of_separable`, `ae_prod_isIdentifiableAt`, `measurable_matrixIcis_on_symm`, `map_orthogonalHaarMeasure_apply_sphere`, `integral_matrixIcis_sq_orthogonalHaarMeasure` |
| [`HighDimAsymptotics.lean`](Papers/arxiv_2103_05660/HighDimAsymptotics.lean) | Section 3.2 (Theorem 3.1, Remarks 3, Ex. 3), Section S2 (Conjecture S2.1) | `integral_matrixIcis_sq_le_of_orthogonal_invariant`, `integral_matrixIcis_sq_eq_of_orthogonal_invariant`, `tendsto_integral_matrixIcis_sq_zero`, `tendsto_probReal_matrixIcis_ge_zero`, `exists_integral_matrixIcis_sq_le_div_sq`, `goeMeasure`, `map_conj_orthogonal_goeMeasure`, `ae_charpoly_separable_goeMeasure`, `conj_orthogonal_invariant_of_trace_factor`, `GinOEIcisConjecture`, `integral_matrixIcis_diagonal_fin100_lt` |
| [`RepeatedEigenvalues.lean`](Papers/arxiv_2103_05660/RepeatedEigenvalues.lean) | Section S5 (Lemmas S1–S2, Theorem S3, Remarks 4), Section S8 (Ex. S7, Ex. S8) | `mem_unidentifiableClass_iff_eqOn_span_pow`, `odeTrajectory_repeatedReal_add`, `odeTrajectory_repeatedComplex_add`, `not_isIdentifiableAt_of_repeatedReal_block`, `not_isIdentifiableAt_of_repeatedComplex_block`, `repeatedRealCounterexampleB_not_symmetric_perturbation`, `isIdentifiableAt_nilpotentJordan3`, `exampleS83B_mem_unidentifiableClass`, `not_isIdentifiableAt_of_two_zero_rows`, `not_isIdentifiableAt_of_two_zero_cols`, `odeTrajectory_exampleS84A`, `odeTrajectory_exampleS84B` |
| [`TwoStageIdentifiability.lean`](Papers/arxiv_2103_05660/TwoStageIdentifiability.lean) | Section 3.3.1–3.3.2 (Eqs. (25)–(31), Theorems 3.2–3.4), Section S4 (Lemma S1, Cor. S2) | `frobeniusNorm`, `frobeniusCondNum`, `exp_smul_eq_sampleMatrix_mul_inv`, `l2InnerMatrix`, `gramTrajectoryMatrix`, `linearIndependent_domRestrict_iff_isUnit_gramTrajectoryMatrix`, `linearIndependent_domRestrict_mulVec_iff`, `isIdentifiableAt_iff_isUnit_gramTrajectoryMatrix`, `eq_iff_eq_l2InnerMatrix_mul_inv`, `exists_local_lipschitz_twoStage`, `frobeniusNorm_twoStage_sub_le_global`, `exists_twoStage_unbounded_ratio` |
| [`PracticalScores.lean`](Papers/arxiv_2103_05660/PracticalScores.lean) | Section 3.3.3–3.3.4 (SCN, Eqs. (32)–(37), PIS), Section 4.1–4.2 (REE, SIM1, SIM2), Section 5 (Eq. (45)), Section S7 (Eqs. (S.25)–(S.26)) | `smoothedCondNum`, `twoStageMatrixEst`, `relativeEstimationError`, `hasFDerivAt_twoStageMatrixEst`, `pisWeight`, `pisWeight_eq_vec_dotProduct`, `pisScore`, `integral_frobeniusNorm_sq_linearizedEstDeriv_eq`, `integral_frobeniusNorm_sq_linearizedEstDeriv_le`, `simpleTwoStageL`, `smoothTwoStageS`, `smoothTwoStageL`, `isIdentifiableAt_sim1A_iff`, `isIdentifiableAt_sim2A_of_icis_pos`, `not_isIdentifiableAt_sim2A_sim2InitB`, `not_isIdentifiableAt_sim2B`, `linearInParameters_unique_iff_span_eq_top` |

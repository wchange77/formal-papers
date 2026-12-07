# Role of Iso-connectivity Topologies in Multi-agent Interactions (`arxiv-1606.03641`)

Formalization in Lean 4 of Rajdeep Dutta and Daniel Pack, *"Role of Iso-connectivity Topologies in Multi-agent Interactions"* (`arXiv:1606.03641v1`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing compiled text in `sijdm_rd.tex` (`arXiv:1606.03641v1`, dated `2016-06-11`). Each item below cites the compiled source location, describes the discrepancy, identifies a compiling Lean counterexample satisfying all standing assumptions of the paper, and states the sharp amended theorem.

### 1. Strict First Eigenvalue Inequality $\lambda_1 < \lambda_2$ (Section 2.1, line 79)

- **Compiled source (`arXiv:1606.03641v1`)**: `sijdm_rd.tex`, Section 2.1, line 79 writes the ascending Laplacian eigenvalues as $\lambda_1 < \lambda_2 \le \lambda_3 \le \dots \le \lambda_n$.
- **Note**: For any disconnected undirected graph on $n \ge 2$ vertices, the zero eigenvalue has multiplicity at least $2$, so $\lambda_1 = \lambda_2 = 0$ and the strict inequality $\lambda_1 < \lambda_2$ fails.
- **Lean counterexample**: `Papers.arxiv_1606_03641.witnessDiscPos` in [`Defs.lean`](Papers/arxiv_1606_03641/Defs.lean) places two agents in `EuclideanSpace ℝ (Fin 2)` at $(0, 0)$ and $(3, 0)$ with exponential communication parameters $\sigma = 1, R = 2$. Since distance $3 > R$, the adjacency matrix vanishes, the graph is disconnected (`Papers.arxiv_1606_03641.not_supportGraph_witnessDiscPos_connected`), and `Papers.arxiv_1606_03641.witnessDiscPos_ascLapSpectrum_zero_eq_one` proves $\lambda_1 = \lambda_2 = 0$.
- **Sharp amended statements**:
  - Unconditionally, the ascending spectrum is monotonically nondecreasing: $\lambda_1 \le \lambda_2 \le \dots \le \lambda_n$ (`Papers.arxiv_1606_03641.ascLapSpectrum_mono`, with $\lambda_1 = 0$ in `Papers.arxiv_1606_03641.ascLapSpectrum_zero`).
  - On $n \ge 2$ vertices with valid graph weights, $\lambda_1 < \lambda_2$ holds if and only if the support graph is connected (`Papers.arxiv_1606_03641.algebraicConnectivity_pos_iff_connected`).

### 2. Orthogonal Similarity Conditions for Preserving Laplacian Structure (Theorem 3.1, Section 3.1, lines 145–147 and line 167)

- **Compiled source (`arXiv:1606.03641v1`)**:
  - Theorem 3.1 (Section 3.1, lines 145–147; Eqs. (5)–(9)) asserts that applying $L_2 = Q^\top L_1 Q$ with an orthonormal matrix $Q \in \mathbb{R}^{n \times n}$ satisfying $Q\mathbf{1} = \mathbf{1}$ generates an isospectral graph Laplacian $L_2$ from a base Laplacian $L_1$.
  - Line 167 concludes from Eq. (8) ($L_1 Q\mathbf{1} = \mathbf{0}$) and Eq. (9) ($Q\mathbf{1} = \mathbf{1}$) that obtaining a distinct isospectral graph Laplacian $L_2$ from $L_1$ via $Q \ne I$ requires every row sum or column sum of $Q$ to equal $1$.
- **Note**:
  - *Sufficiency (Theorem 3.1, lines 145–147)*: Symmetry, positive semidefiniteness, spectrum, and $L_2 \mathbf{1} = \mathbf{0}$ are preserved whenever $Q^\top Q = I$ and $Q\mathbf{1} = \mathbf{1}$ (`Papers.arxiv_1606_03641.isSymm_orthConj`, `Papers.arxiv_1606_03641.posSemidef_orthConj`, `Papers.arxiv_1606_03641.charpoly_orthConj`, `Papers.arxiv_1606_03641.orthConj_mulVec_one`). However, $Q^\top L_1 Q$ can have strictly positive off-diagonal entries, violating the weighted graph Laplacian sign constraint $L_{ij} \le 0$ ($i \ne j$).
  - *Necessity (line 167)*: Since $(Q^\top L_1 Q)\mathbf{1} = \mathbf{0}$ follows whenever $Q\mathbf{1} = -\mathbf{1}$ as well (or more generally whenever $Q\mathbf{1} \in \ker L_1$), an orthogonal matrix $Q \ne I$ conjugating $L_1$ to a distinct graph Laplacian $L_2$ can have all row and column sums equal to $-1$.
- **Lean counterexamples** (in [`Isospectral.lean`](Papers/arxiv_1606_03641/Isospectral.lean)):
  - *Refuting Theorem 3.1 (lines 145–147)*: Take the connected $4$-vertex star graph $K_{1,3}$ (`Papers.arxiv_1606_03641.starK13Weight`) and the Householder reflection `Papers.arxiv_1606_03641.householderStarQ` $= I - \frac{1}{3} u u^\top$ with $u = [1, 1, -2, 0]^\top$. Then $Q^\top Q = Q Q^\top = I$, $Q \ne I$, $Q\mathbf{1} = \mathbf{1}$, and $Q^\top L_1 Q$ is symmetric positive semidefinite with zero row sums and the same characteristic polynomial, yet `(Qᵀ * lapMatrix starK13Weight * Q) 1 3 = 1 / 3` (`Papers.arxiv_1606_03641.householderStar_entry_one_three`), so `Papers.arxiv_1606_03641.householderStar_not_exists_lapMatrix` proves it is not `lapMatrix w` for any graph weight `w`.
  - *Refuting line 167*: Take `Papers.arxiv_1606_03641.negSection32J₁` $= -J_1$ from Section 3.2. It satisfies $Q^\top Q = Q Q^\top = I$ (`Papers.arxiv_1606_03641.negSection32J₁_transpose_mul_self`), $Q \ne I$ (`Papers.arxiv_1606_03641.negSection32J₁_ne_one`), and $Q^\top L_1 Q = L_2 \ne L_1$ (`Papers.arxiv_1606_03641.negSection32J₁_conj_lapMatrix`), while every row sum and column sum equals $-1$ (`Papers.arxiv_1606_03641.negSection32J₁_row_sum`, `Papers.arxiv_1606_03641.negSection32J₁_col_sum`).
- **Sharp amended statements**:
  - A real symmetric matrix $L$ is the Laplacian of a nonnegative symmetric graph weight if and only if $L\mathbf{1} = \mathbf{0}$ and $L_{ij} \le 0$ for all $i \ne j$ (`Papers.arxiv_1606_03641.eq_lapMatrix_iff_of_isSymm_of_mulVec_one` in [`Defs.lean`](Papers/arxiv_1606_03641/Defs.lean)).
  - Conjugating any weighted graph Laplacian by a permutation matrix `σ.permMatrix ℝ` always produces a genuine isospectral weighted graph Laplacian with the same algebraic connectivity (`Papers.arxiv_1606_03641.permConj_lapMatrix`, `Papers.arxiv_1606_03641.areIsospectralLap_permConjWeight`, `Papers.arxiv_1606_03641.algebraicConnectivity_permConjWeight`).

### 3. Two-Neighbor Distance Equations During Agent Movement (Section 4.1.1, Eqs. (25)–(26), lines 360–361)

- **Compiled source (`arXiv:1606.03641v1`)**: `sijdm_rd.tex`, Section 4.1.1, Eqs. (25)–(26) (lines 360–361) write
  $$\|\mathbf{r}_{1n}\| = \|\mathbf{r}_{2n}\|, \qquad (x_1 - x_n')^2 + (y_1 - y_n')^2 = (x_2 - x_n')^2 + (y_2 - y_n')^2$$
  right after requiring $a_{1n}' = a_{1n}$ and $a_{2n}' = a_{2n}$ and before line 363 describes the two circle intersections of radii $\|\mathbf{r}_{1n}\|$ around agent $1$ and $\|\mathbf{r}_{2n}\|$ around agent $2$.
- **Note**: Equating the distance to agent $1$ with the distance to agent $2$ (rather than equating each post-move distance with its own pre-move radius, $\|\mathbf{r}_{1n}'\| = \|\mathbf{r}_{1n}\|$ and $\|\mathbf{r}_{2n}'\| = \|\mathbf{r}_{2n}\|$) is neither necessary nor sufficient for preserving `stateLapMatrix` or `algebraicConnectivity`.
- **Lean counterexamples** (in [`MobileAgent.lean`](Papers/arxiv_1606_03641/MobileAgent.lean)):
  - *Not necessary (`Papers.arxiv_1606_03641.planarEquidistance_not_necessary`)*: On `Papers.arxiv_1606_03641.planarEquidistNotNecWitness` placing agents at $(0, 0), (3, 0), (1, 1)$ with $\sigma = 1, R = 5/2$, reflecting agent $2$ across the horizontal line through $0, 1$ to $(1, -1)$ (`Papers.arxiv_1606_03641.planarEquidistNotNecWitness'`) preserves both `stateLapMatrix` and `algebraicConnectivity`, even though the distances to agents $0$ and $1$ differ ($\sqrt{2} \ne \sqrt{5}$).
  - *Not sufficient (`Papers.arxiv_1606_03641.planarEquidistance_not_sufficient`)*: On `Papers.arxiv_1606_03641.planarEquidistNotSuffBase` placing agents at $(-1, 0), (1, 0), (0, 0)$ with $\sigma = 1, R = 2$, moving agent $2$ along the perpendicular bisector to $(0, 1)$ (`Papers.arxiv_1606_03641.planarEquidistNotSuffMoved`) maintains exact equidistance $1 = 1$ and $\sqrt{2} = \sqrt{2}$ before and after moving, yet strictly changes `stateLapMatrix` and strictly decreases `algebraicConnectivity`.
- **Sharp amended statements**: Under active exponential links to two distinct fixed planar neighbors $p_1 \ne p_2$ (with non-neighbors staying beyond range $R$), updating the mobile agent position to $p'$ preserves `stateLapMatrix` if and only if $p' = p$ or $p'$ is the reflection `Papers.arxiv_1606_03641.reflectAcrossLine` of $p$ across the line through $p_1$ and $p_2$ (`Papers.arxiv_1606_03641.eq_or_eq_reflectAcrossLine_iff`, `Papers.arxiv_1606_03641.stateLapMatrix_update_last_eq_iff_of_two_neighbors`).

### 4. Parameter Inequality for $\lambda_2(L_4(\alpha, \beta)) = 4$ (Section 4.2.1, Eq. (33), lines 416–420)

- **Compiled source (`arXiv:1606.03641v1`)**: `sijdm_rd.tex`, Section 4.2.1, Eq. (33) (lines 416–420) states that to ensure $\lambda_2 = 4$ is the second smallest eigenvalue of $L_4(\alpha, \beta)$ ($\alpha, \beta > 0$), the parameters must satisfy
  $$2 + \alpha + \beta + \sqrt{1 - \alpha + \alpha^2 - \beta - \alpha\beta + \beta^2} > 4.$$
- **Note**: Because the compiled display uses a $+$ sign before the square root, it constrains the larger quadratic eigenvalue $\lambda_+(\alpha, \beta)$ (`Papers.arxiv_1606_03641.denseFourEigenPlus`) rather than the smaller quadratic eigenvalue $\lambda_-(\alpha, \beta)$ (`Papers.arxiv_1606_03641.denseFourEigenMinus`).
- **Lean counterexample**: `Papers.arxiv_1606_03641.denseFour_paramCond_counterexample` in [`DenseGraph.lean`](Papers/arxiv_1606_03641/DenseGraph.lean) evaluates $(\alpha, \beta) = (5/8, 13/8)$ with $\alpha, \beta > 0$ and connected support graph: the inequality in Eq. (33) holds ($41/8 > 4$), whereas $\lambda_-(5/8, 13/8) = 27/8 < 4$, so `algebraicConnectivity = 27/8 ≠ 4`.
- **Sharp amended statements**: For all $\alpha, \beta \in \mathbb{R}$, $4 \le \lambda_-(\alpha, \beta) \iff 1 \le \alpha \wedge 1 \le \beta$ (`Papers.arxiv_1606_03641.four_le_denseFourEigenMinus_iff`), and for $\alpha, \beta \ge 0$, $\lambda_2(L_4(\alpha, \beta)) = 4 \iff 1 \le \alpha \wedge 1 \le \beta$ (`Papers.arxiv_1606_03641.denseFour_algebraicConnectivity_eq_four_iff`), with exact formula $\lambda_2(L_4(\alpha, \beta)) = \min(4, \lambda_-(\alpha, \beta))$ (`Papers.arxiv_1606_03641.denseFour_algebraicConnectivity`).

## Source & Attribution

- **Title**: *Role of Iso-connectivity Topologies in Multi-agent Interactions*
- **Authors**: Rajdeep Dutta, Daniel Pack
- **Copyright / Dedication**: Dedicated to the public domain under CC0 1.0 Universal (no copyright notice was supplied in the compiled LaTeX source `sijdm_rd.tex`).
- **Source**: `arXiv:1606.03641v1` (submitted `2016-06-11`, `math.OC`), <https://arxiv.org/abs/1606.03641>
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (<https://creativecommons.org/publicdomain/zero/1.0/>, legalcode: <https://creativecommons.org/publicdomain/zero/1.0/legalcode>), provided without warranties (see Section 4(b) of CC0 1.0).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_1606_03641/*.lean`) and accompanying documentation (`README.md`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors is implied.

## Scope & Axiom Profile

- **Formalized version**: `arXiv:1606.03641v1` (`sijdm_rd.tex`, submitted `2016-06-11`).
- **Axiom profile**: Formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no unproven conjecture assumptions. All paper-local declarations reside in `namespace Papers.arxiv_1606_03641`.
- **Coverage**: Formalizes all mathematical definitions, theorems, matrix computations, planar geometric realizations, and concrete examples across Sections 1–4 (and the conclusions summarized in Section 5) of `sijdm_rd.tex`, including the geometric configurations illustrated in Figures 1–3 (`Figs/isographs_permutation.eps`, `Figs/isographs_specialSoln.eps`, and `Figs/isographs_dense.eps` in the arXiv source archive) directly in weighted-graph and `EuclideanSpace ℝ (Fin 2)` form.
- **Statement discrepancies**: Four compiled-source statements have mathematical discrepancies documented in `## Formalization Notes`, each paired with a compiling Lean counterexample on genuine multi-agent graphs and a sharp amended theorem.

## Module Structure

| Module | Source sections | Mathematical content |
|:--- |:--- |:--- |
| [`Papers/arxiv_1606_03641/Defs.lean`](Papers/arxiv_1606_03641/Defs.lean) | Sections 1, 2.1, 2.2 | Weighted Laplacians $L(w) = D(w) - A(w)$ (Eqs. (1)–(4)), ascending spectrum $\lambda_1 \le \dots \le \lambda_n$, Fiedler eigenvectors, Rayleigh characterization, spanning-tree equivalence, exponential communication model $f(d) = e^{-(\sigma/R)d}$, trajectory derivative `hasDerivAt_stateLapMatrix`, and disconnected line-79 counterexample |
| [`Papers/arxiv_1606_03641/Isospectral.lean`](Papers/arxiv_1606_03641/Isospectral.lean) | Sections 1, 3.1, 3.2 | Laplacian isospectrality `AreIsospectralLap`, forward implication to equal algebraic connectivity, orthogonal similarity invariance (Theorem 3.1, Eqs. (5)–(9)), permutation similarity repair (`permConjWeight`, `permConj_lapMatrix`), concrete four-agent family $(L_1, L_2, L_3)$ (Eqs. (10)–(14), Figure 1) with spectrum $(0, 2, 4, 4)$, and Section 3.1 counterexamples (`householderStarQ`, `negSection32J₁`) |
| [`Papers/arxiv_1606_03641/MobileAgent.lean`](Papers/arxiv_1606_03641/MobileAgent.lean) | Section 4.1 (4.1.1) | Unconditional constancy of `lapMatrix`, `ascLapSpectrum`, and `algebraicConnectivity` when $\mathrm{d}L_n = 0$ (Theorem 4.1, Eq. (21), including repeated eigenvalues), smooth Fiedler eigenpair variational identity $\lambda_2' = \mathbf{v}_F^\top L' \mathbf{v}_F$ and integral propagation (Eqs. (15)–(20)), block Laplacian `blockLapMatrix` (Eqs. (22)–(24)), planar two-neighbor reflection classification `reflectAcrossLine` (Figure 2), three- and four-agent witnesses, and two-neighbor equidistance counterexamples (Eqs. (25)–(26)) |
| [`Papers/arxiv_1606_03641/DenseGraph.lean`](Papers/arxiv_1606_03641/DenseGraph.lean) | Sections 1, 4.2 (4.2.1) | Shared Fiedler null-space theorem $(L_2 - L_1)\mathbf{v}_F = 0$ (Theorem 4.2, Eqs. (27)–(30)), Rayleigh converse criterion, parametric four-agent family $L_4(\alpha, \beta)$ (Eqs. (31)–(32)) with exact eigenvalues and eigenvectors, sharp threshold $\lambda_2 = 4 \iff 1 \le \alpha \wedge 1 \le \beta$, Eq. (33) parameter-inequality counterexample at $(5/8, 13/8)$, concrete non-isospectral examples $(L'_4, L''_4)$, and planar equilateral-arc realization `planarDenseArcConfig` (Figure 3) |

## Highlighted Results

- **Spanning-tree & connectivity characterization** (`Papers.arxiv_1606_03641.algebraicConnectivity_pos_iff_connected`, `Papers.arxiv_1606_03641.algebraicConnectivity_pos_iff_exists_spanningTree`): for any finite graph weight on $n \ge 2$ vertices, $0 < \lambda_2(w)$ if and only if the support graph is connected, equivalently contains a spanning tree.
- **Isospectrality vs. algebraic connectivity** (`Papers.arxiv_1606_03641.algebraicConnectivity_eq_of_areIsospectralLap`, `Papers.arxiv_1606_03641.exists_equal_algebraicConnectivity_not_isospectral`, `Papers.arxiv_1606_03641.planarDenseArcConfig_witness_not_isospectral`): isospectral Laplacians share $\lambda_2$, whereas equal $\lambda_2$ does not imply isospectrality—demonstrated both on $(L'_4, L''_4)$ and on planar exponential-weight configurations in `EuclideanSpace ℝ (Fin 2)`.
- **Permutation similarity for isospectral graphs** (`Papers.arxiv_1606_03641.permConj_lapMatrix`, `Papers.arxiv_1606_03641.areIsospectralLap_permConjWeight`): permutation matrices conjugate any weighted graph Laplacian to another genuine weighted graph Laplacian with the same spectrum and connectivity.
- **Mobile-agent connectivity invariance** (`Papers.arxiv_1606_03641.algebraicConnectivity_eq_of_hasDerivAt_zero`, `Papers.arxiv_1606_03641.algebraicConnectivity_stateLapMatrix_eq_of_stateAdjMatrixDeriv_eq_zero`, `Papers.arxiv_1606_03641.stateLapMatrix_update_last_eq_iff_of_two_neighbors`): vanishing Laplacian derivative forces global constancy of the entire spectrum and $\lambda_2$, and for a planar mobile agent with two distinct active neighbors, Laplacian preservation is characterized exactly by staying fixed or reflecting across the line through those two neighbors.
- **Dense-graph free-motion arc** (`Papers.arxiv_1606_03641.denseFour_algebraicConnectivity_eq_four_iff`, `Papers.arxiv_1606_03641.algebraicConnectivity_planarDenseArcConfig`): along the circular arc $\theta \in (0, \pi/3)$ centered at vertex $2$ opposite an equilateral base, agent $3$ moves continuously while $\alpha(\theta), \beta(\theta) > 1$, keeping the Fiedler vector $[1, 1, -3, 1]^\top$ fixed and algebraic connectivity constant at $4 e^{-(\sigma/R) d_0}$.

## Build & Verification

```bash
lake build
```

# Computing Left Eigenvalues of Quaternion Matrices (`arXiv:2603.00018`)

Formalization in Lean 4 of Michael Sebek's paper *"Computing Left Eigenvalues of Quaternion Matrices"* (`arXiv:2603.00018`), verified strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

## Formalization Notes

All findings below refer strictly to the compiled source in `main.tex` (`arXiv:2603.00018`), and each item is verified with an explicit formal counterexample and amended statement under standard Lean axioms.

### 1. Arithmetic sign discrepancy in Example 2 (`\label{ex_regauge_concrete}`, `main.tex:667, 673`)

- **Compiled statement**: Starting from $x = (1 + \mathbf{j}, 2\mathbf{i})^{\mathsf{T}}$ with pivot index $j = 1$ (0-indexed `0`) and phase factor $q_1 = \frac{\sqrt{2}}{2}(1 - \mathbf{j})$, the paper writes
  $\tilde{x}_2 = (2\mathbf{i}) q_1 = \sqrt{2}(\mathbf{i} + \mathbf{k})$
  and consequently
  $x^{\mathrm{g}} = (1/\sqrt{3},\ (\mathbf{i} + \mathbf{k})/\sqrt{3})^{\mathsf{T}}$.
- **Note**: In the standard quaternion multiplication $\mathbf{i}\mathbf{j} = \mathbf{k}$, one has
  $(2\mathbf{i}) \cdot \frac{\sqrt{2}}{2}(1 - \mathbf{j}) = \sqrt{2}(\mathbf{i} - \mathbf{i}\mathbf{j}) = \sqrt{2}(\mathbf{i} - \mathbf{k})$,
  so $x^{\mathrm{g}} = (1/\sqrt{3},\ (\mathbf{i} - \mathbf{k})/\sqrt{3})^{\mathsf{T}}$.
- **Lean verification & repair** ([`NewtonSystem.lean`](Papers/arxiv_2603_00018/NewtonSystem.lean)): `exRegauge_tilde` and `exRegauge_result` establish the exact $-\mathbf{k}$ sign, while `exRegauge_tilde_snd_ne_paper_claim` and `exRegauge_ne_paper_claim` disprove the printed $+\mathbf{k}$ formulas.

### 2. Noncommutativity gap in Definition 7(2) and Theorem 5 (`\label{def_simple_gauged_left_eig}`, `main.tex:921`; `\label{th_newton_left_eigs}`, `main.tex:958–963`)

- **Compiled statement**: Definition 7 (`def_simple_gauged_left_eig`) defines $(\lambda_\star, x_\star)$ to be simple (gauged) when $\ker(A - \lambda_\star I) = \{x_\star q : q \in \mathbb{H}\}$ and $x_\star \notin \mathrm{range}(A - \lambda_\star I)$. In the proof of Theorem 5 (`th_newton_left_eigs`), from $(\Delta\lambda) x_\star = (A - \lambda_\star I) \Delta x \in \mathrm{range}(A - \lambda_\star I)$ with $\Delta\lambda \neq 0$, the proof right-multiplies by $(\Delta\lambda)^{-1}$ to deduce $x_\star \in \mathrm{range}(A - \lambda_\star I)$.
- **Note**: Because matrix-vector multiplication $(A - \lambda_\star I)\Delta x$ is right $\mathbb{H}$-linear rather than left $\mathbb{H}$-linear, $\mathrm{range}(A - \lambda_\star I)$ is a right $\mathbb{H}$-submodule and need not be closed under left scalar multiplication; moreover, right-multiplying $(\Delta\lambda) x_\star$ by $(\Delta\lambda)^{-1}$ produces $(\Delta\lambda) x_\star (\Delta\lambda)^{-1}$ rather than $x_\star$ when $\Delta\lambda$ and $x_\star$ do not commute. On the paper's own Example 6 matrix
  $A = \bigl[\begin{smallmatrix} 0 & 1 \\ -1 & 0 \end{smallmatrix}\bigr]$
  at $(\lambda_\star, x_\star) = (\mathbf{i}, \tfrac{1}{\sqrt{2}}(1, \mathbf{i})^{\mathsf{T}})$ with pivot $j = 1$ (0-indexed `0`), Definition 7 holds literally (together with $(x_\star)_1 > 0$), yet $\mathbf{j} x_\star \in \mathrm{range}(A - \mathbf{i} I)$, the gauged Jacobian `newtonRealMatrix` is singular, and every neighborhood of $(\lambda_\star, x_\star)$ contains distinct fixed gauged eigenpairs that fail to converge to $(\lambda_\star, x_\star)$.
- **Lean verification & repair** ([`NewtonConvergence.lean`](Papers/arxiv_2603_00018/NewtonConvergence.lean)): `errata_literal_simple_not_invertible_and_not_convergent` establishes the counterexample to `IsLiteralSimpleGaugedLeftEigenpair`. Replacing condition (2) with the sharp left-line exclusion $\forall \mu \in \mathbb{H} \setminus \{0\},\ \mu x_\star \notin \mathrm{range}(A - \lambda_\star I)$ (`IsSimpleGaugedLeftEigenpair`) is both necessary and sufficient for Jacobian invertibility (`gaugedJacobian_bijective_iff`, `isUnit_newtonRealMatrix_iff`) and yields local quadratic convergence (`IsSimpleGaugedLeftEigenpair.exists_nhds_quadratic_convergence`, `IsSimpleGaugedLeftEigenpair.exists_nhds_regauged_quadratic_convergence`).

### 3. Pivot sign branch in Definition 7 (`\label{def_simple_gauged_left_eig}`, `main.tex:916–917`; `\label{th_newton_left_eigs}`, `main.tex:937, 983`)

- **Compiled statement**: Definition 7 assumes $g(x_\star) = 0$ and $(x_\star)_j \neq 0$. Because $g(x) = 0$ imposes only $\mathrm{Im}((x_\star)_j) = 0$ and $\|x_\star\|_2 = 1$, this permits negative real pivots $(x_\star)_j < 0$ (whereas the proof at `main.tex:983` writes $(x_\star)_j \in \mathbb{R}_{>0}$ and Theorem 5 regauges iterates onto the $(x_k)_j > 0$ branch via `lem_regauge`).
- **Note**: For $A = \mathrm{diag}(1, 2)$ with pivot $j = 1$ (0-indexed `0`), $(\lambda_\star, x_\star) = (1, (-1, 0)^{\mathsf{T}})$ satisfies $A x_\star = \lambda_\star x_\star$, $g(x_\star) = 0$, $(x_\star)_1 \neq 0$, both simplicity conditions, and an invertible real Newton Jacobian, yet regauged Newton starting at $(1, (-1, 0)^{\mathsf{T}})$ immediately jumps to $(1, (1, 0)^{\mathsf{T}})$ for every $k \ge 1$ and never converges to $(1, x_\star)$.
- **Lean verification & repair** ([`NewtonConvergence.lean`](Papers/arxiv_2603_00018/NewtonConvergence.lean)): `errata_negative_pivot_not_convergent` formalizes this counterexample, and `IsSimpleGaugedLeftEigenpair` explicitly includes $\mathrm{Re}((x_\star)_j) > 0$ alongside $g_j(x_\star) = 0$.

## Source & Attribution

- **Title**: *Computing Left Eigenvalues of Quaternion Matrices*
- **Author(s)**: Michael Sebek
- **Copyright**: Copyright © 2026 Michael Sebek (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.00018 (`arXiv:2603.00018`); arXiv math.RA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Coverage

This formalization covers **every mathematical definition, theorem, lemma, proposition, corollary, algorithm soundness property, and worked example** in Sections 2–7 and Appendix A of `main.tex`, including Wood's topological existence theorem (`Matrix.nonempty_quatLeftSpectrum`), local quadratic convergence of regauged Newton iteration, the nine literature benchmarks in Section 5, and exact algebraic/contraction proofs for all three non-generic phenomena in Section 7.

Non-theorem heuristic and software-implementation sections, together with rounded floating-point outputs, are scoped as follows:
- Sections 6.2–6.3 describe heuristic numerical two-stage polishing (Nelder–Mead derivative-free search and numerical stopping thresholds).
- Sections 8–9 and Appendix B describe software availability, acknowledgements, and empirical numerical benchmark statistics.
- In Example 17 (Section 5.3, `matPanNgCirc4`), `CirculantExample.lean` proves the exact complete left spectrum $\{\lambda_0, \lambda_2\} \cup \mathcal{S}$ (`matPanNgCirc4_quatLeftSpectrum`, where $\mathcal{S}$ is the exact $2$-sphere $(-3 - 2\mathbf{i} - \mathbf{j} + 2\mathbf{k}) + (3 + 2\mathbf{i} - \mathbf{j} - 2\mathbf{k})w$ for pure-imaginary unit $w$) and certifies exact unit positive-pivot gauged left eigenpairs for $\lambda_0$, $\lambda_2$, every point on $\mathcal{S}$, and explicit rational sphere points lying within `< 3/50` of the paper's printed two-significant-digit approximations $\lambda_1, \lambda_3, \lambda_4$ (pairwise distinct from each other and from $\lambda_0, \lambda_2$).
- In Example 18 (Section 7, `matByprodFive`), rather than asserting equality to the printed six-decimal floating-point approximations, `NonGenericExamples.lean` proves via exact Banach contraction of rational chord-Newton maps that there exist five genuine simple isolated left eigenvalues in `matByprodFive.quatLeftSpectrum`, each lying within `1/100` of the corresponding reported candidate and separated pairwise by more than `3`.

See `## Formalization Notes` for three formalization notes and statement discrepancies discovered during verification, each accompanied by an explicit Lean counterexample and a verified sharp statement.

## Module Map

### Paper Modules (`Papers.arxiv_2603_00018`)

| Module | Paper Sections | Key Contents |
|:--- |:--- |:--- |
| [`Papers/arxiv_2603_00018.lean`](Papers/arxiv_2603_00018/) | Root export | Re-exports all paper modules under `Papers.arxiv_2603_00018` |
| [`Basic.lean`](Papers/arxiv_2603_00018/Basic.lean) | Sec. 2, App. A | Right $\mathbb{H}$-module rank–nullity, real $4 \times 4$-block embeddings $\mathrm{vec}, L(q), \rho(A)$, complex adjoint $\chi(A)$ |
| [`SpectrumAndResiduals.lean`](Papers/arxiv_2603_00018/SpectrumAndResiduals.lean) | Sec. 3, Sec. 6.1 | Left/right spectra, Wood's theorem, compactness, real similarity invariance, triangular spectra, singularity & multiplicity at $0$, determinantal elimination polynomial ($\deg \le 4n$), residual certificates & relative normalization, $1 \times 1$ contrast |
| [`NewtonSystem.lean`](Papers/arxiv_2603_00018/NewtonSystem.lean) | Sec. 4.1–4.3, 4.7 | Gauge constraint $g_j(x)$, canonical regauging, linearized gauge $Dg_j$, $(4n+4) \times (4n+4)$ real Newton matrix, $B(x)$/$C_j(x)$ examples, generalized pencil extension $M - \lambda E$ |
| [`NewtonConvergence.lean`](Papers/arxiv_2603_00018/NewtonConvergence.lean) | Sec. 4.4–4.6 | Simple gauged left eigenpairs, Jacobian invertibility iff, local quadratic convergence, non-isolated/spherical singularity, damped algorithm bounds, formalization notes counterexamples |
| [`LiteratureExamples.lean`](Papers/arxiv_2603_00018/LiteratureExamples.lean) | Sec. 5.1–5.2 | Huang–So Ex. 2.5–2.7 and Macías-Virgós–Pereira-Sáez Ex. 19/38/52/55/56 |
| [`CirculantExample.lean`](Papers/arxiv_2603_00018/CirculantExample.lean) | Sec. 5.3 | Pan–Ng $4 \times 4$ dense circulant benchmark (`matPanNgCirc4`): exact Fourier decomposition, $2$-sphere spectrum & rational certification of all reported eigenvalues |
| [`NonGenericExamples.lean`](Papers/arxiv_2603_00018/NonGenericExamples.lean) | Sec. 7 | Exact unimodular similarity and chord-Newton contraction proofs for the 5-eigenvalue $3 \times 3$, 2-eigenvalue $4 \times 4$, and spherical-plus-isolated $4 \times 4$ examples |

### Supporting Library Modules (`PaperLib.LinearAlgebra.Quaternion`)

| Module | Key Declarations |
|:--- |:--- |
| [`LeftEigenvalue.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/Quaternion/LeftEigenvalue.lean) | `Matrix.IsQuatLeftEigenpair`, `Matrix.quatLeftSpectrum`, `Matrix.quatRightSpectrum`, compactness, real-similarity & triangular characterizations |
| [`SymplecticFibration.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/Quaternion/SymplecticFibration.lean) | `Matrix.quatGramSchmidtRetract`, `Matrix.quatUnitaryBlockSuccHom`, $\pi_3$-injectivity via symplectic sphere bundles |
| [`LeftSpectrumExistence.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/Quaternion/LeftSpectrumExistence.lean) | `Matrix.nonempty_quatLeftSpectrum`, `Matrix.exists_isQuatLeftEigenpair` (Wood's theorem, 1985) |

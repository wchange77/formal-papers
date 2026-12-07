# Log-Likelihood Loss for Semantic Compression (`arXiv:2601.16461v1`)

## Formalization Notes

**Source formalized**: Anuj Kumar Yadav, Dan Song, Yanina Shkel, and Ayfer Özgür,
*"Log-Likelihood Loss for Semantic Compression"*, `arXiv:2601.16461v1` (`cs.IT` / `math.IT`,
submitted January 23, 2026; updated January 26, 2026; CC BY 4.0).

All mathematical statements, amended theorems, and counterexamples documented below are verified
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_2601_16461`.

---

### 1. Theorem 1(i) (`thm:prop1`, `eq:Dmin`, `arXiv:2601.16461v1`, Section 3, `L483–487` & Appendix A, `app:prop`, `L5345–5362`): Missing Finiteness Hypothesis $D_{\min} < \infty$

#### Source statement (`arXiv:2601.16461v1`, Section 3, Theorem 1(i) & Appendix A)
For a finite-alphabet source $X \sim P_X$ and conditional model $P_{X\mid U}$, Theorem 1(i) states
(`eq:Dmin`, `L483–487`) that at $D_{\min} = \mathbb{E}_X[\min_u -\log P_{X\mid U}(X\mid u)]$,
$$R_{\ell\ell}(D_{\min}) = \min_{Q \in \Delta(\mathcal{U})} \mathbb{E}_X\left[-\log \sum_{u \in T(X)} Q_U(u)\right],$$
where $T(x) = \arg\max_{u \in \mathcal{U}} P_{X\mid U}(x\mid u)$, without assuming $D_{\min} < \infty$
(i.e. $\forall x \in \mathrm{supp}(P_X),\; \exists u \in \mathcal{U},\; P_{X\mid U}(x\mid u) > 0$).

#### Mathematical diagnosis
In Appendix A (`app:prop`, `eq:sss`, `L5345–5362`), the characterization
$\mathbb{E}[d_{\ell\ell}(X, Y)] = D_{\min} \iff \forall x \in \mathrm{supp}(P_X),\; \mathrm{supp}(W(\cdot\mid x)) \subseteq T(x)$
cancels finite expectations row by row. When some symbol $x_0 \in \mathrm{supp}(P_X)$ satisfies
$P_{X\mid U}(x_0\mid u) = 0$ for every $u \in \mathcal{U}$, we have $d_{\ell\ell}(x_0, u) = \infty$
for all $u$, so $D_{\min} = \infty$. Because every channel satisfies $\mathbb{E}[d_{\ell\ell}(X, Y)] \le \infty$,
any zero-rate constant channel $W(u\mid x) = \delta_{u_0}(u)$ is feasible at $D_{\min} = \infty$,
yielding $R_{\ell\ell}(D_{\min}) = 0$. Meanwhile, on the remaining symbols $x \neq x_0$, the tie sets
$T(x)$ can be disjoint singletons, forcing the variational infimum on the right-hand side of `eq:Dmin`
to be strictly positive:
- **Counterexample on `Fin 3 × Bool`**: Let $P_X = (1/3, 1/3, 1/3)$ on $\{0, 1, 2\}$, $\mathcal{U} = \{\mathrm{false}, \mathrm{true}\}$,
  $P_{X\mid U}(\cdot\mid\mathrm{false}) = \delta_0$, and $P_{X\mid U}(\cdot\mid\mathrm{true}) = \delta_1$.
  Since $P_{X\mid U}(2\mid u) = 0$ for both $u$, $D_{\min} = \infty$ and $R_{\ell\ell}(D_{\min}) = 0$.
  However, $T(0) = \{\mathrm{false}\}$ and $T(1) = \{\mathrm{true}\}$, and for every $Q \in \Delta(\mathrm{Bool})$
  either $Q(\mathrm{false}) \le 1/2$ or $Q(\mathrm{true}) \le 1/2$, so
  $$\inf_{Q \in \Delta(\mathrm{Bool})} \mathbb{E}_X\left[-\log \sum_{u \in T(X)} Q(u)\right] \ge \frac{\log 2}{3} > 0 = R_{\ell\ell}(D_{\min}).$$

#### Resolution in Lean (`Properties.lean`)
- [`rlldf_dMin_attained`](Papers/arxiv_2601_16461/Properties.lean) and [`rlldf_dMin_eq`](Papers/arxiv_2601_16461/Properties.lean): prove the exact
  variational identity and randomized ML tie-breaking decoder characterization under the necessary
  and sufficient finiteness guard `hd : dMin p pXU ≠ ⊤`.
- [`errata_thm_prop1_dMin_top_counterexample`](Papers/arxiv_2601_16461/Properties.lean): formalizes the `Fin 3 × Bool`
  counterexample at `dMin p pXU = ⊤`.

---

### 2. Theorem 3 (`thm:dual`, `arXiv:2601.16461v1`, Section 4, `L5127–5146` & Appendix C, `app:dual`, `L5511–5617`): Missing Active-Support / Distortion-Matching Hypothesis in the Dual Equality

#### Source statement (`arXiv:2601.16461v1`, Section 4, Theorem 3)
For a finite-alphabet rate-distortion problem with source $P_X$ on $\mathcal{X}$ and distortion
$d : \mathcal{X} \times \mathcal{Y} \to [0, \infty)$, Section 4 defines $\mathcal{I}$ as the set
of parameters $\lambda > 0$ admitting a nonnegative function $\mu(\cdot, \lambda): \mathcal{X} \to
\mathbb{R}_{\ge 0}$ and a probability distribution $Q_Y$ on $\mathcal{Y}$ such that
$$\sum_{x \in \mathcal{X}} \mu(x, \lambda) e^{-\lambda d(x, y)} = 1 \quad (\forall y \in \mathcal{Y}), \qquad P_X(x) = \mu(x, \lambda) \sum_{y \in \mathcal{Y}} Q_Y(y) e^{-\lambda d(x, y)} \quad (\forall x \in \mathcal{X}).$$
Theorem 3 states that if $\mathcal{I}$ is non-empty, then for every $D > 0$ (with a feasible channel)
$$R(D) = \sup_{\lambda \in \mathcal{I}} \left( H(X) + \mathbb{E}_X[\log \mu(X, \lambda)] - \lambda D \right).$$

#### Mathematical diagnosis
Every $\lambda \in \mathcal{I}$ (and, more generally, every sub-normalized tilt satisfying
$\sum_x \mu(x, \lambda) e^{-\lambda d(x, y)} \le 1$ for all $y \in \mathcal{Y}$) gives a valid
lower bound on $R(D)$ (Csiszár 1974; Kostina 2016). However, requiring *both* exact equality
$\sum_x \mu(x, \lambda) e^{-\lambda d(x, y)} = 1$ for all $y \in \mathcal{Y}$ *and* a proper
probability distribution $Q_Y \ge 0$ solving $P_X(x) = \mu(x, \lambda) \sum_y Q_Y(y) e^{-\lambda d(x, y)}$
restricts $\lambda$ to slopes at which the optimal reconstruction distribution has full support (or
no inactive reconstruction symbol violates equality). In Appendix C (`app:dual`, `eq:dual`, `L5594–5597`),
the proof restricts Kostina's dual supremum over sub-normalized tilts ($\le 1$) to $\lambda \in \mathcal{I}$
under the sole assumption $\mathcal{I} \neq \emptyset$. Whenever the optimal slope $\lambda^*$ for
distortion $D$ lies outside $\mathcal{I}$—either because $D \ge D_{\max}$ ($\lambda^* = 0 \notin \mathcal{I}$)
or because at an interior point $0 < D < D_{\max}$ with $R(D) > 0$ an optimal reconstruction letter
drops out of $\mathrm{supp}(Q_Y^*)$—the supremum over $\mathcal{I}$ can be strictly smaller than $R(D)$:

1. **Boundary counterexample on `Bool` (`D = 1/2`)**: Let $X \sim \mathrm{Ber}(1/4)$, $d = d_H$
   (binary Hamming distortion), and $D = 1/2$. Then $\mathcal{I} = [\log 3, \infty) \neq \emptyset$
   (at $\lambda = \log 3$, $\mu \equiv 3/4$ and $Q_Y = \delta_{\mathrm{false}}$ satisfy both
   equations) and $R(1/2) = 0$. Yet every $\lambda \in \mathcal{I}$ forces $\mu(x, \lambda) =
   (1 + e^{-\lambda})^{-1}$ and $\lambda \ge \log 3$, so
   $$H(X) + \mathbb{E}[\log \mu(X, \lambda)] - \frac{\lambda}{2} = \log 4 - \frac{3}{4}\log 3 - \log(1 + e^{-\lambda}) - \frac{\lambda}{2} \le -\frac{1}{4}\log 3 < 0 = R(1/2).$$
2. **Interior counterexample on `Fin 3` (`0 < D < D_max` and `R(D) > 0`)**: Let
   $\mathcal{X} = \mathcal{Y} = \{0, 1, 2\}$ with $P_X = (1/10, 2/5, 1/2)$, 3-ary Hamming distortion
   $d_H$, and $D = 13/40 \in (0, 1/2)$. Exact normalization forces $\mu(x, \lambda) =
   (1 + 2 e^{-\lambda})^{-1}$, and nonnegativity of $Q_Y(0) = \frac{\frac{1}{10}(1 + 2e^{-\lambda}) -
   e^{-\lambda}}{1 - e^{-\lambda}}$ characterizes $\mathcal{I} = [\log 8, \infty) \neq \emptyset$.
   Over $\lambda \in [\log 8, \infty)$, the Theorem 3 objective is maximized at $\lambda = \log 8$,
   giving $H(X) - \log(5/4) - \frac{13}{40}\log 8$. Meanwhile, at slope $\lambda^* = \log 3 \notin
   \mathcal{I}$ (where reconstruction symbol $0$ is inactive), the sub-normalized tilt
   $u = (3/10, 27/40, 27/40)$ satisfies $\sum_x u(x) 3^{-d_H(x, y)} \le 1$ for every $y \in \{0, 1, 2\}$
   and certifies
   $$R(13/40) \ge H(X) + \mathbb{E}[\log u(X)] - \frac{13}{40}\log 3 > H(X) - \log(5/4) - \frac{13}{40}\log 8$$
   with strict gap $\frac{9}{40}\log(3^{11}/2^{17}) > 0$ (and $40 R(13/40) \ge
   \log(3^{99}/(2^{104} \cdot 5^{20})) > 0$).

#### Resolution in Lean (`ClassicalRD.lean`)
- [`generalized_shannon_lower_bound`](Papers/arxiv_2601_16461/ClassicalRD.lean): proves the unconditional lower bound
  $H(P_X) + \sum_x P_X(x)\log \mu(x) - \lambda D \le I(P_X, W)$ for all feasible channels $W$ and
  sub-normalized tilts ($\sum_x \mu(x) e^{-\lambda d(x, y)} \le 1$).
- [`thm_dual_repaired`](Papers/arxiv_2601_16461/ClassicalRD.lean): proves exact attainment
  $R(D) = H(P_X) + \sum_x P_X(x)\log \mu(x) - \lambda D$ and equality with the supremum over
  $\mathcal{I}$ whenever $(\lambda, \mu, Q_Y)$ witnesses `IsDualAdmissible` and the induced Bayes
  forward channel `dualForwardChannel` attains expected distortion $D$.
- [`errata_thm_dual_bool_counterexample`](Papers/arxiv_2601_16461/ClassicalRD.lean) and
  [`errata_thm_dual_fin3_interior_counterexample`](Papers/arxiv_2601_16461/ClassicalRD.lean): formalize both
  counterexamples above.

---

### 3. Example 1 (`ex:a1`, `arXiv:2601.16461v1`, Section 4, `L5151–5211`): Boundary Case $p = 0$ in $\mathcal{I}$

#### Source statement (`arXiv:2601.16461v1`, Section 4, Example 1)
For $X \sim \mathrm{Ber}(p)$ with $p \in [0, 1/2]$ and binary Hamming distortion, Example 1 writes
(`L5184`): *"Thus, given $p \in [0,1/2]$ we observe that a valid coupling $P^{\lambda}_{XY}$ exists for any $\lambda \in \mathcal{I}:=[\log(\frac{1-p}{p}),\infty)$."*

#### Mathematical diagnosis
At $p = 0$, the ratio $(1 - p)/p$ is undefined ($+\infty$), and for every $\lambda > 0$ and
probability distribution $Q_Y$ on $\{0, 1\}$, $(1 + e^{-\lambda})^{-1}(Q_Y(1) + Q_Y(0)e^{-\lambda})
\ge (1 + e^{-\lambda})^{-1} e^{-\lambda} > 0 = P_X(1)$, so $\mathcal{I} = \emptyset$. For
$0 < p \le 1/2$, $\mathcal{I} = \{\lambda > 0 : \lambda \ge \log\frac{1-p}{p}\}$ holds as stated,
while both $R(D) = h_{\mathrm{bin}}(p) - h_{\mathrm{bin}}(D)$ (`0 ≤ D ≤ p ≤ 1/2`) and the RLLDF
translation formula on $[\log(1 + e^{-\lambda_0}), \lambda_0 p + \log(1 + e^{-\lambda_0})]$ hold
across the full closed domain $p \in [0, 1/2]$ (including $D = 0$ and $p = 0$).

#### Resolution in Lean (`ClassicalRD.lean`)
- [`binaryHamming_not_isDualAdmissible_zero`](Papers/arxiv_2601_16461/ClassicalRD.lean): proves
  $\neg \mathrm{IsDualAdmissible}(\mathrm{Ber}(0), d_H, \lambda)$ for every $\lambda \in \mathbb{R}$.
- [`binaryHamming_isDualAdmissible_iff`](Papers/arxiv_2601_16461/ClassicalRD.lean): proves
  $\mathrm{IsDualAdmissible}(\mathrm{Ber}(p), d_H, \lambda) \iff 0 < \lambda \wedge
  \log\frac{1-p}{p} \le \lambda$ for $0 < p \le 1/2$.
- [`binaryHamming_rateDistortion`](Papers/arxiv_2601_16461/ClassicalRD.lean) and
  [`binaryHamming_rlldf_translation`](Papers/arxiv_2601_16461/ClassicalRD.lean): prove the binary Hamming RDF on
  $0 \le D \le p \le 1/2$ and its RLLDF translation on the closed interval
  $[\log(1 + e^{-\lambda_0}), \lambda_0 p + \log(1 + e^{-\lambda_0})]$ for all $\lambda_0 > 0$.

---

### 4. Appendix E-1 (`app:sufficient`, `arXiv:2601.16461v1`, Eq. (122), `L5648–5663`): All-Ones Shift vs. Diagonal Congruence for Squared-Distance Matrices

#### Source statement (`arXiv:2601.16461v1`, Appendix E-1, Eq. (122), `L5652–5654`)
For a finite alphabet $\mathcal{X} = \{x_1, \dots, x_k\} \subset \mathbb{R}$ and squared-error
distortion $d(x, \hat{x}) = (x - \hat{x})^2$, Appendix E-1 claims that the matrix $B_{i,j} =
e^{-\lambda(x_i - x_j)^2}$ ($\lambda > 0$) is completely positive because
$$-\lambda D_{\mathrm{mat}} = A + c \mathbf{1}^T \mathbf{1}$$
for some positive definite/semidefinite matrix $A \succeq 0$ and scalar $c \in \mathbb{R}$ (with row
vector $\mathbf{1} = [1, \dots, 1]$), whence $B = e^{-c} \exp_H(A)$ is completely positive.

#### Mathematical diagnosis
While $-D_{\mathrm{mat}}$ is conditionally positive semidefinite on $\mathbf{1}^\perp = \{v \in
\mathbb{R}^k: \sum_i v_i = 0\}$, adding $c \mathbf{1}\mathbf{1}^T$ cannot make $-D_{\mathrm{mat}}$
positive semidefinite on all of $\mathbb{R}^k$ whenever $\ker((-D_{\mathrm{mat}})|_{\mathbf{1}^\perp})$
contains a vector $\xi$ whose image $(-D_{\mathrm{mat}})\xi$ is nonzero (equivalently, not orthogonal
to $\mathbf{1}$, since for squared distance on $\mathbb{R}$ and $\xi \in \mathbf{1}^\perp$ with
$\xi^T(-D_{\mathrm{mat}})\xi = 0$, $(-D_{\mathrm{mat}})\xi = -(\sum_j x_j^2 \xi_j)\mathbf{1}$ is
always parallel to $\mathbf{1}$). On the 3-point alphabet $\{0, 1, 10\} \subset \mathbb{R}$ with
$\xi = (9, -10, 1)^T$, we have $\sum_i \xi_i = 0$, $\xi^T (-D_{\mathrm{mat}}) \xi = 0$, and
$(-D_{\mathrm{mat}})\xi = -90\mathbf{1} \neq 0$, while for $v_t = \xi + t \mathbf{1}$:
$$v_t^T (-D_{\mathrm{mat}} - c \mathbf{1}\mathbf{1}^T) v_t = -540\,t - (364 + 9c)\,t^2 < 0$$
for $t = (|364 + 9c| + 1)^{-1} > 0$, giving a counterexample to $-\lambda D_{\mathrm{mat}} = A + c \mathbf{1}\mathbf{1}^T$
for every $A \succeq 0$ and $c \in \mathbb{R}$.

Crucially, the *conclusion* of Appendix E-1 holds in full generality: expanding
$-\lambda \|f(x_i) - f(x_j)\|^2 = -\lambda \|f(x_i)\|^2 + 2\lambda \langle f(x_i), f(x_j)\rangle -
\lambda \|f(x_j)\|^2$ factors $B = \Delta \exp_H(G) \Delta$, where $G_{i,j} =
2\lambda \langle f(x_i), f(x_j)\rangle \succeq 0$ is a positive semidefinite Gram matrix and
$\Delta = \mathrm{diag}(e^{-\lambda \|f(x_i)\|^2})$ has strictly positive diagonal entries. By
Berman & Shaked-Monderer (2003, Theorem 2.30), $\exp_H(G)$ is completely positive, and complete
positivity is preserved under nonnegative diagonal congruence $M \mapsto \Delta M \Delta$.

#### Resolution in Lean (`CompletelyPositive.lean`)
- [`posSemidef_exp_hadamard_isCompletelyPositive`](Papers/arxiv_2601_16461/CompletelyPositive.lean): proves Berman &
  Shaked-Monderer Theorem 2.30 ($A \succeq 0 \implies \exp_H(A)$ is completely positive).
- [`expEntryMatrix_sqDist_isCompletelyPositive`](Papers/arxiv_2601_16461/CompletelyPositive.lean),
  [`expEntryMatrix_real_sqDist_isCompletelyPositive`](Papers/arxiv_2601_16461/CompletelyPositive.lean), and
  [`expEntryMatrix_real_sqDist_ennreal_isCompletelyPositive`](Papers/arxiv_2601_16461/CompletelyPositive.lean): prove
  complete positivity of $e^{-\lambda \|f(x_i) - f(x_j)\|^2}$ and $e^{-\lambda(f(x_i) - f(x_j))^2}$
  for all $\lambda \ge 0$ via Gram matrix Hadamard exponentiation and diagonal congruence.
- [`errata_app_sufficient_sqDist_shift_counterexample`](Papers/arxiv_2601_16461/CompletelyPositive.lean): proves on
  `![0, 1, 10]` that no PSD matrix `A` and scalar `c` satisfy
  `-D_mat = A + c • Matrix.of fun _ _ ↦ 1`.

---

### 5. Appendix D (`app:perception`, `arXiv:2601.16461v1`, Eq. (118) / `eq:rdp-structure`, `L5619–5646`): Boundary & Disconnected-Support Regularity in the Zero-Perception KKT Argument

#### Source argument (`arXiv:2601.16461v1`, Appendix D)
In proving Theorem 4 (`thm:perc`), Appendix D takes logarithms globally in the Lagrangian stationarity
condition (`eq:rdp-structure`, `L5623–5624`) to write $\log W^*(x, y) = -\lambda d(x, y) + a(x) + b(y)$
for all $(x, y) \in \mathcal{X}^2$ and normalizes multipliers at a single reference point $x_0 \in \mathcal{X}$.

#### Mathematical diagnosis & resolution in Lean (`Perception.lean`)
For general extended distortions $d : \mathcal{X} \times \mathcal{X} \to [0, \infty]$ and general
source marginals $P_X$, optimal couplings $W^*$ can have zeros (both where $P_X(x) = 0$ or
$d(x, y) = \infty$ and at the boundary $D = D_{\min,0}$ where Slater's interiority condition fails),
and finite-distortion pairs partition $\mathrm{supp}(P_X)$ into connected components rather than
normalizing against a single global $x_0$. Nevertheless, Theorem 4 holds in full generality for all
$D \in [0, \infty]$:
- On strictly interior distortions $D > D_{\min,0}$, geometric Hahn–Banach separation on the
  finite-dimensional coupling polytope together with support-restricted KL minimization
  (`Matrix.exists_isDiagonalScaling_of_relEntropy_minOn_support`) and symmetrization
  $\sqrt{u_x v_x}$ produces a symmetric diagonal scaling of $\exp(-\lambda d(x, y))$, which is
  completely positive when $\exp(-\lambda d)$ is completely positive for all $\lambda > 0$.
- At $D = D_{\min,0}$, sequential compactness of the feasible coupling set together with closedness of
  the completely positive cone (`isClosed_isCompletelyPositive`) passes complete positivity to the
  limit as $D_n \downarrow D_{\min,0}$, yielding [`exists_cp_optimal_perfectPerceptionRDF`](Papers/arxiv_2601_16461/Perception.lean),
  [`thm_perc_rdp_perfect`](Papers/arxiv_2601_16461/Perception.lean), and [`thm_perc_exists_latent_rlldf`](Papers/arxiv_2601_16461/Perception.lean)
  unconditionally.

## Source & Attribution

- **Title**: *Log-Likelihood Loss for Semantic Compression*
- **Authors**: Anuj Kumar Yadav, Dan Song, Yanina Shkel, and Ayfer Özgür
- **arXiv Identifier & Version**: `arXiv:2601.16461v1` (`cs.IT`, `math.IT`; submitted January 23, 2026, updated January 26, 2026; latest available version)
- **Source URL**: https://arxiv.org/abs/2601.16461
- **Copyright**: Copyright (c) 2026 Anuj Kumar Yadav, Dan Song, Yanina Shkel, and Ayfer Özgür
- **License**: Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), [legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided "as-is" without warranties or representations of any kind pursuant to Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications & Non-Endorsement**: Adapted (AI-generated Lean 4 formalization) from the original paper: mathematical definitions, theorems, examples, and proofs have been translated and machine-verified in Lean 4, with mathematical clarifications, repairs, and counterexamples documented in `## Formalization Notes`; no endorsement by the original authors is implied.

## Overview

This directory provides a complete, `sorry`-free Lean 4 formalization of `arXiv:2601.16461v1` inside `namespace Papers.arxiv_2601_16461`, built directly on canonical shared carriers from `Mathlib`, `TauCeti`, and `PaperLib` (`PMF`, `DiscreteChannel`, `rateDistortion`, `pmfShannonEntropyReal`, `condEntropyReal`, `discreteKLDiv`, `Measure`, `Kernel`, `mutualInfo`, `gaussianReal`, `Matrix.PosSemidef`, `Matrix.relEntropy`, and `Matrix.IsDiagonalScaling`).

- **Root export**: [`Papers/arxiv_2601_16461.lean`](Papers/arxiv_2601_16461/)

## Module Architecture

| File | Description |
|:--- |:--- |
| [`Papers/arxiv_2601_16461.lean`](Papers/arxiv_2601_16461/) | Root umbrella module re-exporting all five submodules. |
| [`Defs.lean`](Papers/arxiv_2601_16461/Defs.lean) | Extended discrete RDF (`extRateDistortion`), log-likelihood distortion (`logLikelihoodDistortion`, `rlldf`), extreme thresholds (`dMin`, `dMax`, `mlTieSet`), Remark 1 KL decomposition, consistent latent models (`IsConsistentModel`), log-loss RDF (`logLossRDF`), continuous kernel RDF (`kernelRateDistortionReal`), rate-distortion-perception (`rdpFunction`, `perfectPerceptionRDF`), and completely positive matrices (`IsCompletelyPositive`, `expEntryMatrix`). |
| [`Properties.lean`](Papers/arxiv_2601_16461/Properties.lean) | Compactness and attainment on the channel polytope, Theorem 1 (`thm:prop1` & Appendix A, including the `dMin ≠ ⊤` finiteness repair and `Fin 3 × Bool` counterexample), Theorem 2 (`thm:logloss` & Appendix B), the linear-segment Corollary for non-identifiable models, and the Figure 4 `Bool × Fin 3` witness (`fig:example2`). |
| [`ClassicalRD.lean`](Papers/arxiv_2601_16461/ClassicalRD.lean) | Section 4 affine tilt equivalence between classical RDF and RLLDF (discrete and measure-theoretic), Theorem 3 (`thm:dual` & Appendix C: unconditional sub-normalized Shannon lower bound, repaired dual attainment theorem, and `Bool` / `Fin 3` counterexamples), Example 1 (`ex:a1`: binary Hamming on `[0, p]` / `Set.Icc`), and Example 2 (`ex:a2`: Gaussian squared error via Donsker–Varadhan). |
| [`CompletelyPositive.lean`](Papers/arxiv_2601_16461/CompletelyPositive.lean) | Completely positive cone closure properties (diagonal congruence, Hadamard product, block direct sum, topological closedness via Carathéodory), Berman & Shaked-Monderer Theorem 2.30 (`posSemidef_exp_hadamard_isCompletelyPositive`), Appendix E-1 squared-distance CP (`expEntryMatrix_sqDist_isCompletelyPositive` + `{0, 1, 10}` counterexample to Eq. (122)), and Appendix E-2 `q`-ary Hamming CP (`expEntryMatrix_hamming_isCompletelyPositive`). |
| [`Perception.lean`](Papers/arxiv_2601_16461/Perception.lean) | Symmetrized Markov channels (`symmetrizedChannel`), equivalence between CP joint matrices and finite latent representations, Appendix D zero-perception optimal coupling structure via Sinkhorn/KL diagonal scaling and Hahn–Banach separation (`exists_cp_optimal_perfectPerceptionRDF`), and Theorem 4 (`thm_perc_rdp_perfect`, `thm_perc_exists_latent_rlldf`). |

## Source-to-Lean Fidelity Table

| Paper Item | Source Location (`arXiv:2601.16461v1`) | Informal Statement | Lean Declaration(s) (`Papers.arxiv_2601_16461`) | Module | Status | Notes |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Definition 1 | §2 (`L448–454`) | Single-letter rate-distortion function $R(D) = \inf_{P_{\hat{X}\mid X} : \mathbb{E}[d(X,\hat{X})] \le D} I(X;\hat{X})$ | `extRateDistortion`, `extRateDistortion_eq_ofReal_rateDistortion`, `kernelRateDistortionReal` | `Defs.lean` | Complete | Both `[0, ∞]`-valued discrete RDF (bridged to `PaperLib`'s `rateDistortion`) and general kernel RDF. |
| Definition 2 (`def:srd`) | §2 (`L305–307`, `L455–460`) | Log-likelihood distortion $d_{\ell\ell}(x, u) = -\log P_{X\mid U}(x\mid u)$ and $R_{\ell\ell}(D)$ | `logLikelihoodDistortion`, `rlldf` | `Defs.lean` | Complete | Exact `[0, ∞]` convention $-\log 0 = \infty$. |
| Remark 1 (`eq:comp:srd`) | §2 (`L462–469`) & App. B (`L5485–5496`) | $\mathbb{E}[-\log P_{X\mid U}(X\mid Y)] = H(X\mid Y) + \mathbb{E}_Y[D_{\mathrm{KL}}(P_{X\mid Y}(\cdot\mid Y) \Vert P_{X\mid U}(\cdot\mid Y))]$ | `expectedExtDistortion_logLikelihoodDistortion_eq_crossEntropy`, `expectedExtDistortion_logLikelihoodDistortion_eq_kl` | `Defs.lean` | Complete | Exact identity including infinite-KL boundary characterization. |
| Theorem 1 (feasibility, (ii) & convexity) | §3 (`thm:prop1`, `L474–480`, `L488`) & App. A (`L5414–5443`) | $R_{\ell\ell}(D)$ finite iff $D \ge D_{\min}$, $0$ iff $D \ge D_{\max}$ ($R_{\ell\ell}(D_{\max}) = 0$), non-increasing, convex, and attained | `dMin`, `dMax`, `dMin_le_dMax`, `rlldf_antitone`, `extRateDistortion_mix_le`, `rlldf_attained`, `rlldf_ne_top_iff`, `rlldf_eq_zero_iff`, `rlldf_dMax_eq_zero` | `Defs.lean`, `Properties.lean` | Complete | Proved via compactness of `channelPolytope` and LSC of extended distortion. |
| Theorem 1 (i) (`eq:Dmin`) | §3 (`L483–487`) & App. A (`app:prop`, `L5337–5412`) | Characterization of $R_{\ell\ell}(D_{\min})$ via randomized ML tie-breaking decoders on $T(x) = \arg\max_u P_{X\mid U}(x\mid u)$ | `mlTieSet`, `mlTieFinset`, `rlldf_dMin_attained`, `rlldf_dMin_eq`, `errata_thm_prop1_dMin_top_counterexample` | `Defs.lean`, `Properties.lean` | Repaired + Counterexample | Requires $D_{\min} < \infty$ (`dMin p pXU ≠ ⊤`); refuted at $D_{\min} = \infty$ on `Fin 3 × Bool`; see `## Formalization Notes` (§1). |
| Theorem 1 (iii) | §3 (`L489–495`) & App. A (`L5445–5478`) | Under consistent $P_U$ ($\sum_u P_U(u) P_{X\mid U}(x\mid u) = P_X(x)$), at $D^* = H(X\mid U)$, $R_{\ell\ell}(D^*) = I(U;X)$ attained by reverse Bayes channel $P_{U\mid X}$ | `IsConsistentModel`, `condEntropyReal_consistent_model`, `rlldf_specialOperatingPoint` | `Defs.lean`, `Properties.lean` | Complete | Includes $D_{\min} \le D^* \le D_{\max}$ and output marginal `channelOutputPMF p W_star = pU`. |
| Log-loss RDF & Theorem 2 (`eq:comp:llrd`, `thm:logloss`) | §3.1 (`L501–506`, `L5074–5080`) & App. B (`app:logloss`, `L5480–5510`) | Log-loss RDF $R_\ell(D) = (H(X) - D)^+$, lower bound $R_{\ell\ell}(D) \ge R_\ell(D)$, and equality at $D^* = H(X\mid U)$ for consistent $P_U$ | `logLossRDF`, `logLossRDF_eq_ofReal_sub`, `logLossRDF_le_rlldf`, `rlldf_eq_logLossRDF_of_isConsistentModel` | `Defs.lean`, `Properties.lean` | Complete | Closed form proved via intermediate value theorem on identity-constant mixtures; lower bound proved for all $D \in [0, \infty]$. |
| Corollary & Figure 4 (`fig:example2`) | §3.1 (`L3576–5073`, `L5084–5091`) | Two consistent priors $P_{U_1}, P_{U_2}$ with $D_1 = H(X\mid U_1) \le D_2 = H(X\mid U_2)$ force $R_{\ell\ell}(D) = H(X) - D$ on $[D_1, D_2]$; non-identifiable binary/ternary witness | `rlldf_eq_sub_of_two_consistentModels`, `exists_bool_finThree_two_consistentModels` | `Properties.lean` | Complete | Concrete Figure 4 witness $P_X = \mathrm{Ber}(0.35)$ with rank-deficient $2 \times 3$ likelihood matrix. |
| Section 4 Equivalence (`eq:condition`, `eq:equivalence`, `eq:choice`) | §4 (`L5094–5124`) | Affine tilt $P_{X\mid U}(x\mid y) = \mu(x) e^{-\lambda d(x,y)}$ gives $R_{\ell\ell}(\widetilde{D}) = R(D)$ for $\widetilde{D} = \lambda D - \mathbb{E}[\log \mu(X)]$ | `rlldf_eq_extRateDistortion_of_tilt`, `rlldf_eq_ofReal_rateDistortion_of_tilt`, `kernelRateDistortionReal_tilt_eq` | `ClassicalRD.lean` | Complete | Proved for both finite alphabets and general measure-theoretic Markov kernels. |
| Theorem 3 (`thm:dual`, `eq:single`) | §4 (`L5127–5149`) & App. C (`app:dual`, `L5511–5617`) | Dual characterization of $R(D)$ over normalized/marginal-consistent tilts $\mathcal{I}$ | `IsDualAdmissible`, `dualForwardChannel`, `generalized_shannon_lower_bound`, `thm_dual_repaired`, `errata_thm_dual_bool_counterexample`, `errata_thm_dual_fin3_interior_counterexample` | `ClassicalRD.lean` | Repaired + Counterexamples | Unconditional sub-normalized lower bound + exact equality under distortion matching; see `## Formalization Notes` (§2). |
| Example 1 (`ex:a1`) | §4 (`L5151–5211`) | Binary source $X \sim \mathrm{Ber}(p)$ with Hamming distortion and RLLDF translation on $[\log(1 + e^{-\lambda_0}), \lambda_0 p + \log(1 + e^{-\lambda_0})]$ | `binaryHamming_not_isDualAdmissible_zero`, `binaryHamming_isDualAdmissible_iff`, `binaryHamming_rateDistortion`, `binaryHamming_rlldf_translation` | `ClassicalRD.lean` | Complete | Covers $0 \le D \le p \le 1/2$ and `Set.Icc` (including $D = 0$ and $p = 0$), with $\mathcal{I} = \emptyset$ at $p = 0$; see `## Formalization Notes` (§3). |
| Example 2 (`ex:a2`, `eq:laplacec`, `eq:char2`) | §4 (`L5213–5264`) | Gaussian source $\mathcal{N}(0, \sigma^2)$ with squared error, characteristic function deconvolution, and RLLDF translation | `gaussian_charFun_quotient_coupling`, `gaussian_sqErr_rateDistortion`, `gaussian_sqErr_rlldf_translation` | `ClassicalRD.lean` | Complete | Converse proved via Donsker–Varadhan (`TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv`). |
| Definitions 3 & 4 (`eq:rdp-perfect1`, `def:cp`) | §5 (`L5269–5291`) | Rate-distortion-perception function $R(D, \Gamma)$ and completely positive matrices $A = B B^T$ ($B \ge 0$) | `rdpFeasibleChannels`, `rdpFunction`, `perfectPerceptionRDF`, `IsCompletelyPositive`, `isCompletelyPositive_iff_exists_mul_transpose` | `Defs.lean`, `CompletelyPositive.lean` | Complete | Includes cone operations and topological closedness (`isClosed_isCompletelyPositive`). |
| Berman–Shaked-Monderer Thm 2.30 | App. E-1 (`L5655–5662`) | If $A$ is symmetric positive semidefinite, its Hadamard exponential $(\exp(A_{i,j}))$ is completely positive | `exp_rankOne_isCompletelyPositive`, `posSemidef_exp_hadamard_isCompletelyPositive` | `CompletelyPositive.lean` | Complete | Proved from scratch via 1D Gaussian moment generating identity + spectral decomposition + closedness of CP cone. |
| Remark 3 & Appendix E (`app:sufficient`) | §5 (`L5316–5319`) & App. E (`L5648–5702`) | Squared-error and $q$-ary Hamming distortions satisfy complete positivity of $e^{-\lambda d(x, \hat{x})}$ for all $\lambda \ge 0$ | `expEntryMatrix_sqDist_isCompletelyPositive`, `expEntryMatrix_real_sqDist_ennreal_isCompletelyPositive`, `errata_app_sufficient_sqDist_shift_counterexample`, `expEntryMatrix_hamming_isCompletelyPositive` | `CompletelyPositive.lean` | Complete (Proof Repaired) | Proves full squared-distance CP via Gram matrix + diagonal congruence and refutes intermediate Eq. (122) on `{0, 1, 10}`; see `## Formalization Notes` (§4). |
| Theorem 4 (`thm:perc`, `eq:rdp-perfect`) | §5 (`L5293–5315`) & App. D (`app:perception`, `L5619–5646`) | Under CP of $e^{-\lambda d}$, $R(D, 0)$ reduces to symmetrized latent channels $X - Z - \hat{X}$ achieving $R(D, 0) = I(X; \hat{X})$, with an explicit finite latent variable $Z^*$ whose backward channel achieves $R_{\ell\ell}(H(Z^*\mid X)) = I(X; Z^*)$ | `symmetrizedChannel`, `jointMatrix_isCompletelyPositive_iff_exists_latent`, `exists_cp_optimal_perfectPerceptionRDF`, `thm_perc_rdp_perfect`, `thm_perc_exists_latent_rlldf` | `Perception.lean` | Complete | Proved for all $D \in [0, \infty]$ via support-restricted Sinkhorn/KL scaling, Hahn–Banach separation, and CP cone closedness; `thm_perc_exists_latent_rlldf` shows $R(D, 0) = I(X; \hat{X})$ for the symmetrized channel and $R_{\ell\ell}(H(Z^*\mid X)) = I(X; Z^*)$ for the latent backward channel (where $I(X; \hat{X}) \le I(X; Z^*)$ by DPI); see `## Formalization Notes` (§5). |

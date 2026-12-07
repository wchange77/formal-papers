# Deep Network Trainability via Persistent Subspace Orthogonality

Lean 4 formalization of the mathematical theory, architectural constructions, and limit-layer
analysis from:

- **Authors**: Alex Massucco, Davide Murari, Carola-Bibiane Schönlieb
- **Title**: *Deep Network Trainability via Persistent Subspace Orthogonality*
- **Source**: `arXiv:2508.02882v1` (https://arxiv.org/abs/2508.02882)

## Formalization Notes

This document records mathematical statement discrepancies identified while formalizing
Alex Massucco, Davide Murari, and Carola-Bibiane Schönlieb, *Deep Network Trainability via
Persistent Subspace Orthogonality*, `arXiv:2508.02882v1`
(`mainArxiv_new.tex`). For each item below, the exact location in
`mainArxiv_new.tex` is cited, the mathematical discrepancy under the paper's standing assumptions
is explained, a compiling counterexample on genuine Euclidean and matrix carriers is proved in
`Papers/arxiv-2508.02882/ErrataCounterexamples.lean` or
`Papers/arxiv-2508.02882/SkipRefinementErrata.lean`, and the repaired characterization, estimate, or
conditional theorem is proved in the corresponding paper module.

---

### 1. Lemma 3.4 (`mainArxiv_new.tex`, lines 270–273): Piecewise Affine vs. Piecewise Rigid

- **Source statement**: Let $\{\Omega_i \subseteq \mathbb{R}^n \mid i = 1, \dots, N\} \in \mathcal{P}(\Omega)$ with $\Omega \subseteq \mathbb{R}^n$ connected, and let $F : \mathbb{R}^n \to \mathbb{R}^n$ have piecewise $C^1$ restrictions $F_i = F|_{\Omega_i}$. Lemma 3.4 states that $F'(x) \in \mathcal{O}(n)$ for a.e. $x \in \Omega$ *if and only if* $F_1, \dots, F_N$ are piecewise affine (referring to Lemma 4.1 of Dacorogna, Marcellini, and Paolini, *J. Math. Pures Appl.* 90(1), 66–81, 2008).
- **Note**: By Definition (Piecewise affine, lines 267–269), a piecewise affine map on $\Omega_i$ need only equal an arbitrary affine map $x \mapsto M_C x + v_C$ on each connected component $C$ of $\Omega_i \setminus \Sigma$, without requiring $M_C \in \mathcal{O}(n)$. Consequently, the "if" direction of the biconditional does not hold as written (whereas Lemma 4.1 of Dacorogna–Marcellini–Paolini requires $F$ to be *piecewise rigid*, i.e., affine with an orthogonal linear part on each connected component of $\Omega_i \setminus \Sigma$).
- **Counterexample**: `Papers.arxiv_2508_02882.not_isPiecewiseRigidMap_of_isPiecewiseAffineMap_scale` (`ErrataCounterexamples.lean`) exhibits $F(x) = 2x$ on the single-cell admissible partition $\{\mathbb{R}^2\} \in \mathcal{P}(\mathbb{R}^2)$, which is piecewise affine (`IsPiecewiseAffineMap`) yet satisfies $F'(x) = 2I_2 \notin \mathcal{O}(2)$ everywhere.
- **Amended statements**: `Papers.arxiv_2508_02882.isPiecewiseRigidMap_of_ae_jacobianMatrix_orthogonal`, `Papers.arxiv_2508_02882.IsPiecewiseRigidMap.isPiecewiseAffineMap`, `Papers.arxiv_2508_02882.forall_isPiecewiseAffineMap_of_ae_jacobianMatrix_orthogonal`, and the exact biconditional `Papers.arxiv_2508_02882.ae_jacobianMatrix_orthogonal_iff_forall_isPiecewiseRigidMap` (`ExactOrthogonality.lean`).

---

### 2. Theorem 3.6 (`mainArxiv_new.tex`, lines 279, 295–301; Appendix A, lines 796, 819–902): Orthogonality of $A, B$, Sign-Flipped Branch, Affine Branch, and Partition Quantifier

- **Source statement**: Line 279 introduces $F(x) = \sum_{i=1}^N 1_{\Omega_i}(x)(\ell_i x + c_i + d_i A^\top \sigma_i(Bx + b))$ with $A, B \in \mathbb{R}^{n \times n}$, $d_i \in \mathbb{R} \setminus \{0\}$, and piecewise $C^1$ Lipschitz $\sigma_i : \mathbb{R} \to \mathbb{R}$. Theorem 3.6 (lines 295–301) states that $F'(x) \in \mathcal{O}(n)$ for a.e. $x \in \mathbb{R}^n$ across arbitrary $\{\Omega_1, \dots, \Omega_N\} \in \mathcal{P}(\mathbb{R}^n)$ if and only if either (1) $A, B \in \mathcal{O}(n)$, $\ell_i = 0$, and $\sigma_i \in \mathcal{L}(-1/d_i, 1/d_i)$ for all $i$, or (2) $A = B \in \mathcal{O}(n)$ and $\sigma_i \in \mathcal{L}((1-\ell_i)/d_i, -(1+\ell_i)/d_i)$ for all $i$.
- **Mathematical discrepancies**:
  1. *Omitted $A, B \in \mathcal{O}(n)$ hypothesis*: Lines 279 and 295–301 take general $A, B \in \mathbb{R}^{n \times n}$ and place $A, B \in \mathcal{O}(n)$ only on the right-hand side of the biconditional (contrast Corollary 3.8 at line 315, which assumes $A, B, O \in \mathcal{O}(n)$ upfront), whereas Appendix A (line 796) assumes $A, B \in \mathcal{O}(n)$. Without $A, B \in \mathcal{O}(n)$ in the hypotheses, reciprocal scalings such as $A = 2 I_2 \notin \mathcal{O}(2)$ and $B = \frac{1}{2} I_2 \notin \mathcal{O}(2)$ with $b = 0$, $\ell_1 = 1$, $d_1 = -2$, and positively homogeneous $\sigma_1 = \mathrm{ReLU}$ leave $F$ identical to the $A = B = I_2$ layer, yielding $F'(x) \in \mathcal{O}(2)$ a.e. across all admissible partitions despite $A, B \notin \mathcal{O}(2)$.
  2. *Fixed-$A$ sign-flipped branch ($A = -B$)*: In Appendix A (lines 819–823), the case $P = -I_n$ ($A = -B$) with $\ell_i \neq 0$ yields $\sigma_i \in \mathcal{L}((\ell_i - 1)/d_i, (\ell_i + 1)/d_i)$. The proof absorbs the sign by redefining $d_i' = -d_i$, which changes the parameter tuple $(A, B, d_i)$; for fixed matrices $A, B \in \mathcal{O}(n)$ with $A = -B \neq B$, this gives valid solutions outside cases (1) and (2).
  3. *Affine activation branch*: In Appendix A (lines 844–889), the proof treats $A, B$ as varying continuously over $\mathcal{O}(n)$ to force $N_i(x; A, B) = 0$ and $A = \pm B$. When $A, B \in \mathcal{O}(n)$ are fixed matrices for the layer $F$ and $\sigma_i(t) = \gamma_i t + \mu_i$ is globally affine, $F_{\Omega_i}'(x) = \ell_i I_n + (d_i \gamma_i) A^\top B$ is constant and belongs to $\mathcal{O}(n)$ whenever $\ell_i I_n + (d_i \gamma_i) A^\top B \in \mathcal{O}(n)$ (for example, when $A^\top B$ is a $90^\circ$ rotation and $\ell_i^2 + d_i^2 \gamma_i^2 = 1$), without $A = \pm B$ or $\ell_i = 0$. Conversely, when $1 \le n$ and at least one piece $i_0$ has $\ell_{i_0} \neq 0$ and non-affine $\sigma_{i_0}$, the decoupled $\ell_i = 0$ and affine branches are ruled out globally, leaving only the $A = B$ and $A = -B$ two-slope branches.
  4. *Quantifier scope over $\mathcal{P}(\mathbb{R}^n)$*: As noted in the prose preceding the theorem (line 279) and used throughout Appendix A (lines 781, 796), necessity requires universal quantification over all admissible partitions $\{\Omega_i\} \in \mathcal{P}(\mathbb{R}^n)$; for a single fixed partition, a piece $\Omega_i$ may avoid part of the range of $Bx + b$, leaving $\sigma_i$ unconstrained outside $(Bx + b)(\Omega_i)$.
- **Counterexamples**:
  - `Papers.arxiv_2508_02882.exists_focusMap_ae_orthogonal_not_mem_orthogonalGroup` (`ErrataCounterexamples.lean`): $n = 2$, $A = 2 I_2 \notin \mathcal{O}(2)$, $B = \frac{1}{2} I_2 \notin \mathcal{O}(2)$, $b = 0$, $\ell_1 = 1$, $d_1 = -2$, $\sigma_1 = \mathrm{ReLU}$ (non-affine) has a.e. orthogonal Jacobian for every admissible partition while $A, B \notin \mathcal{O}(2)$.
  - `Papers.arxiv_2508_02882.exists_focusMap_ae_orthogonal_sign_flipped` (`ErrataCounterexamples.lean`): $n = 2$, $A = -I_2$, $B = I_2$, $\ell_1 = 1$, $d_1 = 2$, $\sigma_1 = \mathrm{ReLU}$ has a.e. orthogonal Jacobian for every admissible partition, with $\ell_1 \neq 0$ and $A \neq B$.
  - `Papers.arxiv_2508_02882.exists_focusMap_ae_orthogonal_affine_unequal` (`ErrataCounterexamples.lean`): $n = 2$, $A = \begin{psmallmatrix} 0 & -1 \\ 1 & 0 \end{psmallmatrix}$, $B = I_2$, $\ell_1 = 1/2$, $d_1 = 1$, $\sigma_1(t) = (\sqrt{3}/2)t$ has a.e. orthogonal Jacobian for every admissible partition, with $\ell_1 \neq 0$ and $A \neq \pm B$.
  - `Papers.arxiv_2508_02882.exists_fixed_partition_focusMap_ae_orthogonal_not_twoSlope` (`ErrataCounterexamples.lean`): $n = 1$ with $\Omega_1 = (-\infty, 0)$, $\Omega_2 = (0, \infty)$, $A = B = I_1$, $\ell = 0$, $d = 1$, $\sigma_1(t) = t$ for $t \le 0$ and $5t$ for $t > 0$, $\sigma_2(t) = t$ has $F'(x) = I_1 \in \mathcal{O}(1)$ a.e. on that partition, while $\sigma_1 \notin \mathcal{L}(-1, 1)$ and $\sigma_1$ is non-affine.
- **Amended statements**: `Papers.arxiv_2508_02882.forall_partition_ae_jacobianMatrix_focusMap_orthogonal_iff` (full per-index four-branch characterization for $1 \le n$ and $A, B \in \mathcal{O}(n)$) and `Papers.arxiv_2508_02882.forall_partition_ae_jacobianMatrix_focusMap_orthogonal_iff_of_nonAffine` (specialization for $1 \le n$ and $A, B \in \mathcal{O}(n)$ under $\exists i_0,\, \ell_{i_0} \neq 0 \land \neg\,\text{affine}(\sigma_{i_0})$, leaving only the global $A = B$ and $A = -B$ branches) in `ExactOrthogonality.lean`.

---

### 3. Corollary 3.8 & Appendix B (`mainArxiv_new.tex`, lines 310–316 and 952–956): Inherited Branches and Shift Factorization

- **Source statement**: For $G(x) = \sum_{i=1}^N 1_{\Omega_i}(x)(\ell_i O x + c_i + d_i A^\top \sigma_i(Bx + b))$ with $A, B, O \in \mathcal{O}(n)$ and $\ell_i \neq 0$, Corollary 3.8 states that $G'(x) \in \mathcal{O}(n)$ a.e. across arbitrary $\{\Omega_i\} \in \mathcal{P}(\mathbb{R}^n)$ if and only if $\sigma_i \in \mathcal{L}((1-\ell_i)/d_i, -(1+\ell_i)/d_i)$ and $A = B O^\top$, "i.e., if and only if $G(x) = O F(x)$ with $F$ as in case 2" (and lines 953–955 factor $\ell_i O x + c_i 1_n + d_i O B^\top \sigma_i(Bx + b) = O(\ell_i x + c_i 1_n + d_i B^\top \sigma_i(Bx + b))$).
- **Mathematical discrepancies**:
  1. As in Theorem 3.6, for fixed $A, B, O \in \mathcal{O}(n)$ ($1 \le n$) with $\ell_i \neq 0$, both the sign-flipped branch $A = -B O^\top$ with $\sigma_i \in \mathcal{L}((\ell_i - 1)/d_i, (\ell_i + 1)/d_i)$ and the affine branch $\sigma_i(t) = \gamma_i t + \mu_i$ with $\ell_i O + (d_i \gamma_i) A^\top B \in \mathcal{O}(n)$ also yield $G'(x) \in \mathcal{O}(n)$ a.e. for all partitions.
  2. In the identity $G(x) = O F(x)$, $G$ adds the unrotated scalar-broadcast vector $c_i 1_n$, whereas $O F(x)$ contains $c_i (O 1_n)$; these coincide in general only when $c_i = 0$ or $O 1_n = 1_n$ (otherwise $G(x)$ equals $O$ applied to the layer whose constant vector shift on $\Omega_i$ is $O^\top(c_i 1_n)$).
- **Counterexamples**:
  - `Papers.arxiv_2508_02882.exists_rotatedFocusMap_ae_orthogonal_sign_flipped` (`ErrataCounterexamples.lean`).
  - `Papers.arxiv_2508_02882.exists_rotatedFocusMap_ae_orthogonal_affine_unequal` (`ErrataCounterexamples.lean`).
  - `Papers.arxiv_2508_02882.exists_rotatedFocusMap_ne_ortho_comp_focusMap_of_nonzero_shift` (`ErrataCounterexamples.lean`): $O = \mathrm{diag}(1, -1) \in \mathcal{O}(2)$, $B = I_2$, $A = B O^\top$, $c_1 = 1$ gives $G(0) \neq O F(0)$.
- **Amended statements**: `Papers.arxiv_2508_02882.rotatedFocusMap_eq_ortho_comp_focusMap`, `Papers.arxiv_2508_02882.forall_partition_ae_jacobianMatrix_rotatedFocusMap_orthogonal_iff`, and `Papers.arxiv_2508_02882.forall_partition_ae_jacobianMatrix_rotatedFocusMap_orthogonal_iff_of_nonAffine` (`ExactArchitectures.lean`).

---

### 4. Theorem 3.9 (`mainArxiv_new.tex`, lines 387–393 and 976–1048): Partition-Boundary Null Set and Fine-Partition Admissibility

- **Source statement**: For a compact connected set $\Omega \subset \mathbb{R}^n$, $B \in \mathcal{O}(n)$, $b \in \mathbb{R}^n$, $\varepsilon > 0$, and continuous $m, q : \Omega \to \mathbb{R}$, Theorem 3.9 asserts the existence of $\{\Omega_i\}_{i=1}^N \in \mathcal{P}(\Omega)$ and scalars $m_i, q_i$ such that $\max_{x \in \Omega} \|\mathcal{F}_\Omega(x; m, q) - \mathcal{F}_\Omega(x; \widetilde{m}, \widetilde{q})\|_\infty < \varepsilon$, where $\widetilde{m} = \sum_{i=1}^N 1_{\Omega_i} m_i$ and $\widetilde{q} = \sum_{i=1}^N 1_{\Omega_i} q_i$.
- **Mathematical discrepancies**:
  1. *Partition-boundary points*: By Definition 3.1, the cells $\Omega_1, \dots, \Omega_N \subseteq \Omega$ are open in $\mathbb{R}^n$ and pairwise disjoint, while $\Omega$ is compact. Whenever $\Omega$ is nonempty ($n \ge 1$), $\bigcup_{i=1}^N \Omega_i$ cannot equal $\Omega$ (otherwise $\Omega$ would be nonempty, open, and compact in connected $\mathbb{R}^n$). On the nonempty boundary complement $\Omega \setminus \bigcup_{i=1}^N \Omega_i$ (which has Lebesgue measure zero), the indicator sums satisfy $\widetilde{m}(x) = \widetilde{q}(x) = 0$ regardless of $(m_i, q_i)$, so the uniform bound holds on $\bigcup_{i=1}^N \Omega_i$ (hence almost everywhere on $\Omega$), rather than pointwise at every $x \in \Omega$.
  2. *Lower-dimensional compact connected sets*: A compact connected subset $\Omega \subset \mathbb{R}^n$ with empty interior (such as a line segment in $\mathbb{R}^2$) contains no nonempty open subsets of $\mathbb{R}^n$, so $\mathcal{P}(\Omega)$ is empty; Theorem 3.9 requires $\Omega$ to admit arbitrarily fine admissible partitions (`AdmitsFineAdmissiblePartitions Ω`, satisfied e.g. by every full-dimensional closed box $\prod_{r=1}^n [\mathrm{lo}_r, \mathrm{hi}_r]$ with $\mathrm{lo}_r < \mathrm{hi}_r$).
- **Counterexamples**:
  - `Papers.arxiv_2508_02882.not_forall_mem_approx_paramFocusLayer_on_closedBox` (`ErrataCounterexamples.lean`): on $\Omega = [0, 1] \subset \mathbb{R}^1$ with $B = I_1$, $b = 0$, $m \equiv 0$, $q \equiv 1$, and $\varepsilon = 1/2$, no $\{\Omega_i\} \in \mathcal{P}(\Omega)$ and scalars $m_i, q_i$ satisfy $\|\mathcal{F}_\Omega(x; m, q) - \mathcal{F}_\Omega(x; \widetilde{m}, \widetilde{q})\|_\infty < 1/2$ for all $x \in [0, 1]$.
  - `Papers.arxiv_2508_02882.exists_compact_connected_no_admissiblePartition` (`ErrataCounterexamples.lean`): $[0, 1] \times \{0\} \subset \mathbb{R}^2$ is compact, connected, and nonempty, yet admits no admissible partition in $\mathcal{P}(\Omega)$.
- **Amended statements**: `Papers.arxiv_2508_02882.exists_partition_approx_paramFocusLayer` (giving the uniform `< ε` bound on $\bigcup_{i=1}^N \Omega_i$ together with `volume (Ω \ ⋃ i, Ωs i) = 0` and thus almost everywhere on $\Omega$) and `Papers.arxiv_2508_02882.exists_partition_approx_paramFocusLayer_closedBox` (`LimitLayers.lean`).

---

### 5. Lemma C.1 (`mainArxiv_new.tex`, lines 963–974): Locally Finite vs. Globally Finite Pieces

- **Source statement**: Lemma C.1 (citing Theorem 4.1 of Ovchinnikov, *Beitr. Algebra Geom.* 43(1), 2002) states that every continuous piecewise affine function $\sigma : \mathbb{R} \to \mathbb{R}$ admits a finite representation $\sigma(x) = \max_{1 \le i \le k} \min_{1 \le j \le \ell_i} (a_{i,j} x + b_{i,j})$ on all of $\mathbb{R}$.
- **Note**: Ovchinnikov's Theorem 4.1 assumes *finitely many* affine pieces (`TauCeti.IsPiecewiseAffineOn`), whereas the paper's Definition (Piecewise $C^1$ / Piecewise affine, lines 264–269) only requires *local finiteness* (finitely many connected components of $\mathbb{R} \setminus \Sigma$ intersecting each compact $K \subset \mathbb{R}$). A periodic sawtooth wave belongs to $\mathcal{L}(-1, 1)$ under the paper's definition yet cannot equal any finite max-min of affine functions on all of $\mathbb{R}$ (since any finite max-min is eventually affine as $x \to +\infty$). In the proof of Theorem 3.9, the argument of $\sigma$ lies in the bounded image $(Bx + b)(\Omega)$ of compact $\Omega$, where local finiteness implies finitely many pieces on a compact interval $[-R, R]$.
- **Counterexample**: `Papers.arxiv_2508_02882.exists_twoSlopePiecewiseAffine_not_finite_maxMin` (`ErrataCounterexamples.lean`) proves that `triWave(x) = min(x - ⌊x⌋, ⌊x⌋ + 1 - x)` belongs to `TwoSlopePiecewiseAffine (-1) 1` yet admits no finite max-min representation over $\mathbb{R}$.
- **Amended statements**: `Papers.arxiv_2508_02882.exists_max_min_of_isPiecewiseAffineOn_univ` (for finitely many pieces via `PaperLib.Topology.PL.MaxMin`), `Papers.arxiv_2508_02882.exists_twoSlopeMaxMinForm_of_finite_components` (when $\mathbb{R} \setminus \Sigma$ has finitely many connected components), and `Papers.arxiv_2508_02882.exists_twoSlopeMaxMinForm_on_Icc` (for every $\sigma \in \mathcal{L}(\alpha, \beta)$ restricted to any compact interval $[p, q]$) in `LimitLayers.lean`.

---

### 6. Equation (C.3) & Theorem C.2 (`mainArxiv_new.tex`, lines 1058–1078 and 1101): Sign in `ReLU'`, Orthogonality of $B$, and Interior Differentiability

- **Source statement**: For $f(x) = q(x) 1_n + (1 - m(x)) B^\top b + x + 2 B^\top \mathrm{ReLU}(-Bx - b)$ ((C.2)), Theorem C.2 considers a convex connected $\Omega \subseteq \mathbb{R}^n$, $b \in \mathbb{R}^n$, Lipschitz $m, q : \Omega \to \mathbb{R}$ with $\mathrm{Lip}(m)\|b\|_2 \le \varepsilon/2$ and $\mathrm{Lip}(q) \le \varepsilon/(2\sqrt{n})$, and states that all singular values of $f'(x)$ (when well defined) belong to $[1 - \varepsilon, 1 + \varepsilon]$, writing in (C.3) $f'(x) = 1_n \nabla q(x)^\top - B^\top b \nabla m(x)^\top + (I_n - 2 B^\top D(x) B)$ with $D(x) = \mathrm{diag}(\mathrm{ReLU}'(Bx + b))$ (and in line 1101 writing $\mathrm{ReLU}(-Bx + b)$).
- **Mathematical discrepancies**:
  1. *Argument sign in $D(x)$*: Differentiating $x \mapsto 2 B^\top \mathrm{ReLU}(-Bx - b)$ by the chain rule multiplies by $-B$, producing $I_n - 2 B^\top D(x) B$ with $D(x) = \mathrm{diag}(\mathrm{ReLU}'(-Bx - b))$ (indicator of $(-Bx - b)_i > 0$, rather than $(Bx + b)_i > 0$). Because $I_n - 2 B^\top D B \in \mathcal{O}(n)$ for *every* $\{0, 1\}$-diagonal $D$ when $B \in \mathcal{O}(n)$, this sign typo does not affect the singular-value conclusions once $D(x)$ is corrected.
  2. *Missing $B \in \mathcal{O}(n)$ in the theorem header*: Theorem C.2's statement (lines 1058–1064) omits $B \in \mathcal{O}(n)$ from its hypotheses, although the surrounding derivation (line 1052) and proof (line 1070: "$I_n - 2 B^\top D(x) B$ is orthogonal" and $\|B^\top b\|_2 = \|b\|_2$) rely on $B \in \mathcal{O}(n)$.
  3. *Interior vs. lower-dimensional $\Omega$*: When $m, q : \mathbb{R}^n \to \mathbb{R}$ are only assumed Lipschitz on a lower-dimensional convex subset $\Omega \subset \mathbb{R}^n$ (e.g., a hyperplane), their ambient gradients $\nabla m(x), \nabla q(x)$ in directions normal to $\Omega$ are unconstrained by $\mathrm{Lip}_\Omega(m)$ and $\mathrm{Lip}_\Omega(q)$; the bound $\|\nabla m(x)\|_2 \le \mathrm{Lip}_\Omega(m)$ requires $x \in \mathrm{int}(\Omega)$ (and holds a.e. on open $\Omega$).
- **Counterexamples**:
  - `Papers.arxiv_2508_02882.jacobianMatrix_reluLimitLayer_ne_posSign_formula` (`ErrataCounterexamples.lean`): for $B = I_2$, $b = 0$, $m = q = 0$, and $x = (1, 1)$, $f'(x) = I_2$, whereas using $\mathrm{ReLU}'(Bx + b)$ gives $-I_2$.
  - `Papers.arxiv_2508_02882.exists_not_mem_orthogonalGroup_reluLimitLayer_singularValue_gt` (`ErrataCounterexamples.lean`): for $B = 2 I_2 \notin \mathcal{O}(2)$, $b = 0$, $m = q = 0$, $\varepsilon = 1/2$, and $x = (-1, -1)$, $f'(x) = -7 I_2$ has singular value $7 \notin [1/2, 3/2]$.
  - `Papers.arxiv_2508_02882.exists_boundary_reluLimitLayer_singularValue_gt` (`ErrataCounterexamples.lean`): on the hyperplane $\Omega = \{x \in \mathbb{R}^2 \mid x_2 = 0\}$ (zero-indexed `x 1 = 0` in Lean), $B = I_2 \in \mathcal{O}(2)$, $b = (1, 1)$, $m(x) = 10 x_2$, $q = 0$, $\varepsilon = 1/2$ satisfy $\mathrm{Lip}_\Omega(m) = \mathrm{Lip}_\Omega(q) = 0$, yet at $x = 0 \in \Omega$ the ambient Jacobian has largest singular value $\ge 10 > 3/2$.
- **Amended statements**: `Papers.arxiv_2508_02882.jacobianMatrix_reluLimitLayer` (with $D(x) = \mathrm{diag}(1_{(-Bx - b)_i > 0})$), `Papers.arxiv_2508_02882.singularValue_jacobianMatrix_reluLimitLayer_mem_Icc` (for $B \in \mathcal{O}(n)$ and $x \in \mathrm{interior}\,\Omega$), `Papers.arxiv_2508_02882.ae_singularValue_jacobianMatrix_reluLimitLayer_mem_Icc` (a.e. on $\mathrm{interior}\,\Omega$), and `Papers.arxiv_2508_02882.ae_singularValue_jacobianMatrix_reluLimitLayer_mem_Icc_of_isOpen` (`LimitLayers.lean`).

---

### 7. Approach 1 (`mainArxiv_new.tex`, lines 495–503): Weight-Shared ReLU ($\alpha = 0$) Collapse onto Non-Differentiability Hyperplanes for $L \ge 2$

- **Source statement**: For $L$ weight-shared layers $F_{\bar{\theta}_\ell}(x) = Q^\top \mathrm{LeakyReLU}_\alpha(Qx)$ with $Q \in \mathcal{O}(n)$ and $\alpha \in [0, 1)$, Approach 1 derives $F_{\bar{\theta}_L} \circ \dots \circ F_{\bar{\theta}_1}(x) = Q^\top \mathrm{LeakyReLU}_{\alpha^L}(Qx)$ ((4.3)) and concludes that $F_{\bar{\theta}}$ satisfies persistent subspace orthogonality (Definition 4.5), testing $\alpha \in \{0, 0.01, 0.1, 0.2\}$.
- **Note**: While the composition identity (4.3) and end-to-end subspace orthogonality of the composite map hold for every $\alpha \in [0, 1)$ (including $\alpha = 0$), Definition 4.5(1) requires each intermediate layer $F_{\bar{\theta}_\ell}$ to be differentiable with a nontrivial isometric subspace at the forward iterate $x_\ell$ for a.e. $x \in \Omega$. When $\alpha = 0$ ($\mathrm{ReLU}$) and $L \ge 2$, any input $x$ in the open set $\{x \in \mathbb{R}^n \mid (Qx)_1 > 0,\ (Qx)_2 < 0\} \subseteq \Omega = \{x \mid \exists i,\, (Qx)_i > 0\}$ (which has positive Lebesgue measure for $n \ge 2$) is mapped by layer 1 to $x_2 = Q^\top \mathrm{ReLU}(Qx)$ satisfying $(Q x_2)_2 = 0$, landing directly on a kink hyperplane where layer 2 is not differentiable in $\mathbb{R}^n$. Thus PSO holds on $\Omega = \{x \mid \exists i,\, (Qx)_i > 0\}$ for $\alpha \in (0, 1)$ (where $F_{\bar{\theta}_\ell}$ is a bi-Lipschitz homeomorphism preserving null sets), whereas for $\alpha = 0$ PSO holds on the positive cone $\{x \mid \forall i,\, (Qx)_i > 0\}$.
- **Counterexample**: `Papers.arxiv_2508_02882.not_pso_sharedReLUNet_fin_two_on_activeDomain` (`ErrataCounterexamples.lean`) proves that for $n = 2$, $L = 2$, $\alpha = 0$, and $Q = I_2 \in \mathcal{O}(2)$, `sharedLeakyNet 2 0 1` does not satisfy `HasPersistentSubspaceOrthogonalityOn` on `leakyReluActiveDomain 1 0`.
- **Amended statements**: `Papers.arxiv_2508_02882.networkComp_sharedLeakyNet` and `Papers.arxiv_2508_02882.hasSubspaceOrthogonalityOn_networkComp_sharedLeakyNet` (valid for all $\alpha \in [0, 1)$, including $\alpha = 0$), `Papers.arxiv_2508_02882.hasPersistentSubspaceOrthogonalityOn_sharedLeakyNet_of_pos` (PSO on `leakyReluActiveDomain Q 0` for $0 < \alpha < 1$), and `Papers.arxiv_2508_02882.hasPersistentSubspaceOrthogonalityOn_sharedReLUNet_posCone` (PSO for $\alpha = 0$ on the positive cone `{x | ∀ i, 0 < (Q x)_i}`) in `PersistentSubspace.lean`.

---

### 8. Approach 2 (`mainArxiv_new.tex`, lines 521–526): Bias Dimension Label and Swapped Block-Matrix Formula

- **Source statement**: For $U = \begin{bmatrix} I_{n-k} \\ 0_{k \times (n-k)} \end{bmatrix}$ and $G_{\theta_\ell}(y) = A_\ell^\top |B_\ell y + b_\ell| \in \mathbb{R}^{n-k}$ (lines 521–522) with $A_\ell, B_\ell \in \mathcal{O}(n-k)$ and $b_\ell \in \mathbb{R}^m$ (line 524), line 526 writes the resulting layer $U G_{\theta_\ell}(U^\top x)$ on $\mathbb{R}^n$ in block form as $x \mapsto \begin{bmatrix} B_\ell & 0_{n-k, k} \\ 0_{k, n-k} & 0_{k, k} \end{bmatrix} \left| \begin{bmatrix} A_\ell & 0_{n-k, k} \\ 0_{k, n-k} & 0_{k, k} \end{bmatrix} x + \begin{bmatrix} b_\ell \\ 0_k \end{bmatrix} \right|$.
- **Note**: In line 524, $b_\ell \in \mathbb{R}^m$ refers to the subspace dimension $m = n - k$ (`b_\ell \in \mathbb{R}^{n-k}`); in line 526, expanding $U (A_\ell^\top |B_\ell U^\top x + b_\ell|)$ places $A_\ell^\top$ in the outer block matrix and $B_\ell$ in the inner block matrix, whereas the display at line 526 swaps $A_\ell$ and $B_\ell$ and omits the transpose on $A_\ell$.
- **Counterexample**: `Papers.arxiv_2508_02882.exists_splitOrthogonalLayer_coordBlockEmbed_abs_ne_swapped_blockPad` (`ErrataCounterexamples.lean`) shows that for $n = 3$, $m = n - k = 2$, $A = I_2 \in \mathcal{O}(2)$, $B = \begin{psmallmatrix} 0 & -1 \\ 1 & 0 \end{psmallmatrix} \in \mathcal{O}(2)$, $b = 0$, and $x = e_2 = (0, 1, 0) \in \mathbb{R}^3$, $U G_{\theta_\ell}(U^\top x) = (1, 0, 0)$ whereas the literal formula at line 526 evaluates to $(-1, 0, 0)$.
- **Formalized statement**: `Papers.arxiv_2508_02882.splitOrthogonalLayer_coordBlockEmbed_abs` (`PersistentSubspace.lean`) proves `splitOrthogonalLayer (coordBlockEmbed n m) (absFeedforwardLayer A B b) x = (blockPad Aᵀ) (|(blockPad B) x + vecPad b|)` for all $m \le n$.

---

### 9. Remark 3.7 Following Theorem 3.6 (`mainArxiv_new.tex`, lines 303–305): Skip-Term Partition Refinement

- **Source statement**: Remark 3.7 following Theorem 3.6 states that assuming $g_1, \dots, g_N : \mathbb{R} \to \mathbb{R}$ are affine is not restrictive: if $g_i$ is piecewise $C^1$ and Lipschitz as $\sigma_i$ and $F$ has orthogonal Jacobian a.e., then Lemma 3.4 implies that $F_i(x) = g_i(x) + d_i A^\top \sigma_i(Bx + b)$ is piecewise affine, and since $N \in \mathbb{N}$ and $\{\Omega_1, \dots, \Omega_N\} \in \mathcal{P}(\mathbb{R}^n)$ are arbitrary, one can refine the partition so that $g_i$ is affine on every cell $\Omega_i$.
- **Mathematical discrepancies**:
  1. *Nonlinear cancellation between $g_i$ and $\sigma_i$*: Lemma 3.4 makes the combined sum $F_i$ piecewise rigid, not $g_i$ and $\sigma_i$ individually. Taking $A = B = I_n$, $b = 0$, $d_i = -1$, and $g_i(t) = t + \sin t$, $\sigma_i(t) = \sin t$ (both smooth, Lipschitz, and hence piecewise $C^1$) yields $F_i(x) = x$ with $F_i'(x) = I_n \in \mathcal{O}(n)$ everywhere, while neither $g_i$ nor its coordinatewise lift is affine on any nonempty open subset of $\mathbb{R}^n$.
  2. *Locally finite vs. finitely many kinks*: Even when $\sigma_i = 0$ and $g_i \in \mathscr{A}$ is locally finite piecewise affine (e.g., the periodic triangle wave $g(t) = \min(t - \lfloor t \rfloor, \lfloor t \rfloor + 1 - t)$ with $d_i = 1$ and $A = B = I_n$), $g$ has infinitely many slope changes along $\mathbb{R}$, so no *finite* admissible partition $\{\Omega_1, \dots, \Omega_M\} \in \mathcal{P}(\mathbb{R}^n)$ makes the coordinatewise skip $x \mapsto (g(x_1), \dots, g(x_n))$ affine on every cell $\Omega_j$.
  3. *Coordinatewise-diagonal vs. scalar skips in dimension $n \ge 2$*: Even when $\sigma_i = 0$ and $g_i(t) = |t|$ has a single breakpoint at $0$, in dimension $n = 2$ any finite admissible partition must intersect a mixed-sign quadrant $\{x \in \mathbb{R}^2 \mid x_1 > 0,\ x_2 < 0\}$ on a nonempty open subset, where $x \mapsto (|x_1|, |x_2|) = \mathrm{diag}(1, -1) x$ cannot equal a scalar-multiple affine skip $\ell_j x + v_j$. A finite refinement to scalar-affine skips holds in $n = 1$ when every $g_i$ is piecewise affine with finitely many breakpoints, and in general $n$ yields open cells on which $x \mapsto (g_i(x_1), \dots, g_i(x_n))$ is diagonal-affine.
- **Counterexamples** (`SkipRefinementErrata.lean`):
  - `Papers.arxiv_2508_02882.exists_scalarPiecewiseC1_skip_orth_not_affine_on_any_open`
  - `Papers.arxiv_2508_02882.exists_locallyFinite_piecewiseAffine_skip_orth_not_finite_partition`
  - `Papers.arxiv_2508_02882.exists_finiteBreakpoint_entrywise_skip_not_scalar_affine_fin_two`
- **Amended statements** (`ExactArchitectures.lean`):
  - `Papers.arxiv_2508_02882.exists_admissibleRefinement_convex_inter` (common refinement of two finite convex-cell admissible partitions of $\mathbb{R}^n$).
  - `Papers.arxiv_2508_02882.exists_admissiblePartition_entrywise_affine_of_finiteBreakpoints` (for finite-breakpoint piecewise affine $g$, finite convex-cell partition with diagonal-affine entrywise action for all $n$).
  - `Papers.arxiv_2508_02882.exists_admissibleRefinement_focusMap_of_finiteBreakpoints_fin_one` (in $n = 1$, exact finite refinement of any admissible partition with finite-breakpoint piecewise-affine skips $g_i$ into a `focusMap`).

## Source & Attribution

- **Title**: *Deep Network Trainability via Persistent Subspace Orthogonality*
- **Author(s)**: Alex Massucco, Davide Murari, Carola-Bibiane Schönlieb
- **Copyright**: Copyright © 2026 Alex Massucco, Davide Murari, Carola-Bibiane Schönlieb (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.02882 (`arXiv:2508.02882v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, theorems, corollaries, concrete layer designs, non-degenerate joint-hypothesis
witnesses, and formalization notes counterexamples are formalized inside `namespace Papers.arxiv_2508_02882`
and proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`),
with zero megatheorems and zero open-conjecture or preprint hypotheses.

Empirical classification experiments and training ablations on MNIST, Fashion-MNIST, and CIFAR-10
(Sections 5, 6, and Appendix D of `arXiv:2508.02882v1`) are numerical benchmark evaluations rather
than mathematical theorems and lie outside the scope of theorem formalization. Every mathematical
definition, lemma, proposition, theorem, corollary, and architectural construction in Sections 1,
3, 4, and Appendices A, B, C is formalized. Where literal statements in `arXiv:2508.02882v1` omit
a required hypothesis or edge branch, `## Formalization Notes` documents the discrepancy
alongside both the sharp amended theorem and a compiling genuine-carrier counterexample in
`Papers/arxiv-2508.02882/ErrataCounterexamples.lean` or
`Papers/arxiv-2508.02882/SkipRefinementErrata.lean`.

## Module Map

### Paper Modules (`Papers/arxiv-2508.02882/`)

- `Papers/arxiv-2508.02882.lean`: public umbrella exporting all paper modules.
- `Papers/arxiv-2508.02882/Defs.lean`: shared carriers and definitions on `EuclideanSpace ℝ (Fin n)`
  and `Matrix (Fin n) (Fin n) ℝ`, including `onesVec`, `entrywiseMap`, `supNorm`, `leakyRelu`,
  `feedforwardBlock` (Section 1 ($\mathcal{A}$)), `residualBlock` (Section 1 ($\mathcal{B}$)),
  `HasLipschitzZeroMeasureBoundary`, `IsAdmissiblePartition` (Definition 3.1),
  `IsPiecewiseC1Map`, `IsPiecewiseAffineMap`, `IsPiecewiseRigidMap`, `TwoSlopePiecewiseAffine`
  ($\mathcal{L}(\alpha, \beta)$), `pieceLayer`, `focusMap` ((3.1)),
  `rotatedFocusMap`, `reluStair` ((3.3)), `modifiedResNetLayer` ((3.2)),
  `genAbsActivation` ((3.4)), `modifiedFeedforwardLayer`,
  `discontinuousSkipLayer`, `TwoSlopeMaxMinForm`, `piecewiseConstSum`, `paramFocusLayer` ((3.5)),
  `reluLimitLayer` ((C.2)), `HasSubspaceOrthogonalityOn`, `pulledBackSubspace`
  ((4.2)), and `HasPersistentSubspaceOrthogonalityOn` (Definition 4.5).
- `Papers/arxiv-2508.02882/ExactOrthogonality.lean`: Section 3 and Appendix A — piecewise rigidity
  of almost-everywhere orthogonal-Jacobian maps
  (`ae_jacobianMatrix_orthogonal_iff_forall_isPiecewiseRigidMap` and forward implication
  `forall_isPiecewiseAffineMap_of_ae_jacobianMatrix_orthogonal`, Lemma 3.4),
  single-cell localization across admissible partitions
  (`forall_partition_ae_jacobianMatrix_focusMap_orthogonal_iff_forall_pieceLayer`), and necessary
  and sufficient characterizations of `focusMap` layers with almost-everywhere orthogonal Jacobians
  (`forall_partition_ae_jacobianMatrix_focusMap_orthogonal_iff` and
  `forall_partition_ae_jacobianMatrix_focusMap_orthogonal_iff_of_nonAffine`,
  Theorem 3.6).
- `Papers/arxiv-2508.02882/ShiftInvariance.lean`: Section 3 — invariance of the Jacobian matrix
  and almost-everywhere Jacobian orthogonality under global and per-cell vector shifts
  (`jacobianMatrix_add_const`, `ae_jacobianMatrix_add_const_orthogonal_iff`,
  `ae_jacobianMatrix_piecewise_add_shift_orthogonal_iff`,
  `ae_jacobianMatrix_focusMap_add_shift_orthogonal_iff`) and under post- and pre-composition with
  global affine orthogonal isometries (`jacobianMatrix_ortho_affine_comp_orthogonal_iff`,
  `ae_jacobianMatrix_ortho_affine_comp_orthogonal_iff`,
  `jacobianMatrix_comp_ortho_affine_orthogonal_iff`,
  `ae_jacobianMatrix_comp_ortho_affine_orthogonal_iff`).
- `Papers/arxiv-2508.02882/ExactArchitectures.lean`: Section 3 and Appendix B — orthogonal skip
  factorization and necessary and sufficient characterizations of `rotatedFocusMap`
  (`rotatedFocusMap_eq_ortho_comp_focusMap`,
  `forall_partition_ae_jacobianMatrix_rotatedFocusMap_orthogonal_iff`,
  `forall_partition_ae_jacobianMatrix_rotatedFocusMap_orthogonal_iff_of_nonAffine`,
  Corollary 3.8), exact almost-everywhere Jacobian orthogonality for
  `modifiedResNetLayer` (`reluStair_fin_one_zero`, `reluStair_fin_two_eq_hardTanh_add_one`,
  `ae_jacobianMatrix_modifiedResNetLayer_orthogonal`,
  `residualBlock_zero_neg_two_eq_modifiedResNetLayer`,
  `ae_jacobianMatrix_residualBlock_zero_neg_two_orthogonal`,
  `exists_threeKnot_architectures_ae_orthogonal`),
  `modifiedFeedforwardLayer` (`ae_jacobianMatrix_modifiedFeedforwardLayer_orthogonal`), and
  `discontinuousSkipLayer` (`isAdmissiblePartition_halfspaces`,
  `discontinuousSkipLayer_eq_sign_smul`, `ae_jacobianMatrix_discontinuousSkipLayer_orthogonal`),
  plus conditional finite-breakpoint partition refinement theorems
  (`exists_admissibleRefinement_convex_inter`,
  `exists_admissiblePartition_entrywise_affine_of_finiteBreakpoints`,
  `exists_admissibleRefinement_focusMap_of_finiteBreakpoints_fin_one`).
- `Papers/arxiv-2508.02882/LimitLayers.lean`: Subsection 3.1 and Appendix C — max-min
  representations of piecewise-affine activations (`exists_max_min_of_isPiecewiseAffineOn_univ`,
  `exists_twoSlopeMaxMinForm_on_Icc`, `exists_twoSlopeMaxMinForm_of_finite_components`,
  Lemma C.1), admissible partition approximation density for `paramFocusLayer`
  (`exists_partition_approx_paramFocusLayer`, `exists_partition_approx_paramFocusLayer_closedBox`,
  Theorem 3.9), specialization to `reluLimitLayer` and explicit Jacobian formula
  (`paramFocusLayer_maxTwoSlopes_eq_reluLimitLayer`, `jacobianMatrix_reluLimitLayer`,
  (C.2)–(C.3)), Weyl singular-value bounds in
  `[1 - ε, 1 + ε]` (`singularValue_jacobianMatrix_reluLimitLayer_mem_Icc`,
  `ae_singularValue_jacobianMatrix_reluLimitLayer_mem_Icc`, Theorem C.2),
  rank-limited singular-value preservation (`le_card_singularValue_eq_one_of_rank_eq`,
  `card_singularValue_reluLimitLayer_ne_one_le_four`,
  `ae_card_singularValue_reluLimitLayer_ne_one_le_four`, Lemma C.3 and
  Corollary C.4), and non-degenerate joint-hypothesis witness
  (`exists_nonconst_reluLimitLayer_dynIsometry_witness`).
- `Papers/arxiv-2508.02882/PersistentSubspace.lean`: Section 4 — subspace orthogonality under
  matrix composition (`hasSubspaceOrthogonalityOn_univ_comp_matrix`,
  Lemma 4.2 and (4.1)), subspace orthogonality of
  LeakyReLU feedforward blocks (`hasSubspaceOrthogonalityOn_feedforwardBlock`,
  Lemma 4.3), end-to-end norm preservation under PSO
  (`ae_norm_fderiv_networkComp_eq_of_pso`, `hasSubspaceOrthogonalityOn_networkComp_of_pso`),
  failure of layerwise subspace orthogonality to compose into PSO
  (`exists_layers_subspaceOrthogonal_not_pso_fin_two`), Approach 1 weight-shared LeakyReLU and ReLU
  networks (`networkComp_sharedLeakyNet`, `hasPersistentSubspaceOrthogonalityOn_sharedLeakyNet_of_pos`,
  `hasPersistentSubspaceOrthogonalityOn_sharedReLUNet_posCone`), and Approach 2 split-subspace and
  block-structured orthogonal networks
  (`quasiMeasurePreserving_of_lipschitzWith_ae_jacobianMatrix_orthogonal`,
  `hasPersistentSubspaceOrthogonalityOn_splitOrthogonalNetwork`,
  `hasPersistentSubspaceOrthogonalityOn_splitAbsNetwork`,
  `splitOrthogonalLayer_coordBlockEmbed_abs`,
  `hasPersistentSubspaceOrthogonalityOn_splitAbsNetwork_oneDim`,
  `spectralNorm_jacobianMatrix_le_one_of_lipschitzWith_one`).
- `Papers/arxiv-2508.02882/ErrataCounterexamples.lean`: compiling counterexamples on genuine
  Euclidean and matrix carriers witnessing formalization notes 1–8 in
  `## Formalization Notes`.
- `Papers/arxiv-2508.02882/SkipRefinementErrata.lean`: compiling counterexamples on genuine
  Euclidean and matrix carriers witnessing formalization notes 9 (Remark 3.7 following Theorem
  3.6, lines 303–305) in `## Formalization Notes`.

### Supporting `PaperLib` Prerequisites Added

- `PaperLib/Analysis/InnerProductSpace/LocalIsometryRigidity.lean`: local polarization on open
  balls and Liouville / Dacorogna–Marcellini–Paolini $C^1$ local isometric rigidity in complete
  real inner product spaces.
- `PaperLib/Analysis/Matrix/OrthogonalPerturbation.lean`: singular values and spectral norms of
  orthonormal-column and orthogonal matrices, Weyl singular-value bounds around $R \in \mathcal{O}(n)$,
  and the Gram-defect `2 * M.rank` bound on non-unit singular values of $R + M$.
- `PaperLib/Topology/PL/MaxMin.lean`: Ovchinnikov's finite max-min and min-max representation of
  piecewise-affine real-valued functions on nonempty convex domains, preserving constituent slopes.

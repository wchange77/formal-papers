# Quantization-aware Matrix Factorization for Low Bit Rate Image Compression

Lean 4 formalization of the optimization model, block coordinate descent (BCD) algorithm, proximal
surrogate analysis, and convergence theorems from *Quantization-aware Matrix Factorization for Low
Bit Rate Image Compression* (`arXiv:2408.12691v2`).

## Formalization Notes

The notes below record factual mathematical discrepancies and formalization conventions identified
in the compiled LaTeX source of *Quantization-aware Matrix Factorization for Low Bit Rate Image
Compression* (`arXiv:2408.12691v2`), together with their resolution in Lean 4.

### 1. Missing Factor of `2` and Zero-Factor Nonnegativity in Partial-Gradient Lipschitz Moduli (Proposition 1, Items 2–3)

- **Source location**: `sections/appendix.tex`, lines 68 and 75–81 (PALM update step-size
  conditions and Proposition 1, Items 2–3).
- **Note**: For $f_0(\bm{U}, \bm{V}) = \|\bm{X} - \bm{U}\bm{V}^{\mathsf{T}}\|_{\mathrm{F}}^2$,
  differentiating the squared Frobenius norm yields a factor of $2$:
  $$\nabla_{\bm{U}} f_0(\bm{U}, \bm{V}) = 2(\bm{U}\bm{V}^{\mathsf{T}} - \bm{X})\bm{V}, \qquad
    \nabla_{\bm{V}} f_0(\bm{U}, \bm{V}) = 2(\bm{U}\bm{V}^{\mathsf{T}} - \bm{X})^{\mathsf{T}}\bm{U}.$$
  Consequently, the global partial-gradient Lipschitz moduli are
  $L_1(\bm{V}) = 2\|\bm{V}^{\mathsf{T}}\bm{V}\|_{\mathrm{F}}$ and
  $L_2(\bm{U}) = 2\|\bm{U}^{\mathsf{T}}\bm{U}\|_{\mathrm{F}} = 2\|\bm{U}\bm{U}^{\mathsf{T}}\|_{\mathrm{F}}$,
  rather than $\|\bm{V}^{\mathsf{T}}\bm{V}\|_{\mathrm{F}}$ and
  $\|\bm{U}\bm{U}^{\mathsf{T}}\|_{\mathrm{F}}$ as printed in Proposition 1, Item 2, and the PALM
  step-size bounds require $c_k > L_1(\bm{V}^k)$ and $d_k > L_2(\bm{U}^{k+1})$. In addition, at
  zero factors ($\bm{V} = \bm{0}$ or $\bm{U} = \bm{0}$), the moduli satisfy $L_1(\bm{V}) \ge 0$
  and $L_2(\bm{U}) \ge 0$ rather than strict positivity; relaxing the lower bound to nonnegativity
  preserves the strict step-size requirements $c_k > L_1(\bm{V}^k)$ and $d_k > L_2(\bm{U}^{k+1})$
  (`lipschitzMod_bounds_of_feasible`, `prop_assumptions_iterates_bounded`, and `IsPALMSequence` in
  `Papers/arxiv_2408_12691/SurrogatePALM.lean`).
- **Counterexample**: Take $M = N = R = 1$, $\bm{X} = [0]$, $\bm{V} = [1]$, $\bm{U}_1 = [1]$, and
  $\bm{U}_2 = [0]$. Then $\|\bm{V}^{\mathsf{T}}\bm{V}\|_{\mathrm{F}} \|\bm{U}_1 - \bm{U}_2\|_{\mathrm{F}} = 1 \cdot 1 = 1$, whereas
  $$\|\nabla_{\bm{U}} f_0(\bm{U}_1, \bm{V}) - \nabla_{\bm{U}} f_0(\bm{U}_2, \bm{V})\|_{\mathrm{F}}
    = \|2\bm{U}_1 - 0\|_{\mathrm{F}} = 2 > 1.$$
  Verified in Lean 4 by `Papers.arxiv_2408_12691.errata_partialGrad_lipschitz_factor_two_counterexample`
  (`Papers/arxiv_2408_12691/Convergence.lean`).

### 2. Upper Summation Indices in Gram-Matrix BCD Updates (Algorithm 1, Steps 7 and 13)

- **Source location**: `sections/method.tex`, lines 107 and 114 (Algorithm 1, steps 7 and 13).
- **Note**: The Gram-matrix column updates print the trailing sums over previously un-updated
  columns as $\sum_{s=r+1}^{M} B_{sr} U_{:s}^k$ and $\sum_{s=r+1}^{N} B_{sr} V_{:s}^k$. Since
  $\bm{U} \in \mathbb{Z}_{[\alpha,\beta]}^{M \times R}$,
  $\bm{V} \in \mathbb{Z}_{[\alpha,\beta]}^{N \times R}$, and $\bm{B} \in \mathbb{R}^{R \times R}$,
  both column indices range up to the factorization rank $R$ rather than the row dimensions $M$ and
  $N$ (which are out of range whenever $M \neq R$ or $N \neq R$).
- **Resolution**: Formalized with sums over $s \neq r$ in $\{1, \ldots, R\}$ (`gramUpdateUCol` and
  `gramUpdateVCol` in `Papers/arxiv_2408_12691/Defs.lean`), proved algebraically identical to the
  residual-based updates (`gramUpdateUCol_eq_updateUCol`, `gramUpdateVCol_eq_updateVCol`).

### 3. Matrix Product Order in SVD Right-Factor Initialization (Section 3.4)

- **Source location**: `sections/method.tex`, line 179 (SVD right-factor initialization equation
  for $\bm{V}^{\mathrm{init}}$).
- **Note**: With $\tilde{\bm{V}} \in \mathbb{R}^{N \times R}$ and diagonal singular-value
  matrix $\bm{\Sigma} \in \mathbb{R}^{R \times R}$, the initial right factor
  $\bm{V}^{\mathrm{init}} \in \mathbb{Z}_{[\alpha,\beta]}^{N \times R}$ is printed as
  $\mathrm{clamp}_{[\alpha,\beta]}(\mathrm{round}(\bm{\Sigma}^{1/2}\tilde{\bm{V}}))$, which is
  dimensionally undefined when $N \neq R$.
- **Resolution**: Formalized as
  $\mathrm{clamp}_{[\alpha,\beta]}(\mathrm{round}(\tilde{\bm{V}}\bm{\Sigma}^{1/2}))$ (`svdInitV` in
  `Papers/arxiv_2408_12691/Defs.lean`), matching the left-factor initialization
  $\mathrm{clamp}_{[\alpha,\beta]}(\mathrm{round}(\tilde{\bm{U}}\bm{\Sigma}^{1/2}))$.

### 4. Modeling Conventions (Zero-Norm Columns, Set-Valued Proximal Ties, and Interval Notation)

- **Zero-norm columns in closed-form updates (Section 3.4, Theorem 1, and Appendix A)**: In the
  closed-form column updates
  $\mathrm{clamp}_{[\alpha,\beta]}(\mathrm{round}(\bm{E}_r \bm{v}_r / \|\bm{v}_r\|^2))$ and
  $\mathrm{clamp}_{[\alpha,\beta]}(\mathrm{round}(\bm{E}_r^{\mathsf{T}} \bm{u}_r / \|\bm{u}_r\|^2))$,
  the manuscript does not separate the degenerate case $\|\bm{v}_r\|^2 = 0$ or $\|\bm{u}_r\|^2 = 0$.
  When a column vanishes, all feasible choices in $\mathbb{Z}_{[\alpha,\beta]}$ attain the same
  objective value, and Lean's real division convention `0 / 0 = 0` yields a valid global minimizer
  (`updateUCol_isGlobalMin` and `updateVCol_isGlobalMin` in
  `Papers/arxiv_2408_12691/Monotonicity.lean`).
- **Set-valued proximal operator at half-integer ties (Appendix B, proximal implementation Lemma)**:
  Because the box-and-integer indicator is nonconvex, its proximal operator is set-valued at
  half-integer ties for $\gamma > 0$ and $\alpha \le \beta$. The formalization represents the
  proximal operator as the minimizer set `proxSet`, partitions the piecewise Frobenius norm
  according to the fixed input matrix $\bm{W}$ (`frobeniusNormSq_sub_map_clampReal`), and proves
  that elementwise `quantizeMat` selects a minimizer in `proxSet` via Lean's `round` tie-breaker
  (`quantizeMat_mem_proxSet` in `Papers/arxiv_2408_12691/Monotonicity.lean`).
- **Quantization interval notation (Appendix B)**: Appendix B writes $[a, b]$ for the integer
  quantization bounds $[\alpha, \beta]$ introduced in Section 3.3; the formalization uses unified
  integer bounds `α β : ℤ` with `α ≤ β` throughout (`Papers/arxiv_2408_12691/SurrogatePALM.lean`).

## Source & Attribution

- **Title**: *Quantization-aware Matrix Factorization for Low Bit Rate Image Compression*
- **Author(s)**: Pooya Ashtari, Pourya Behmandpoor, Fateme Nateghi Haredasht, Jonathan H. Chen, Panagiotis Patrinos, Sabine Van Huffel
- **Copyright**: Copyright © 2025 Pooya Ashtari, Pourya Behmandpoor, Fateme Nateghi Haredasht, Jonathan H. Chen, Panagiotis Patrinos, Sabine Van Huffel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.12691 (`arXiv:2408.12691v2`); DOI: https://doi.org/10.1016/j.ins.2025.122646; Information Sciences (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, lemmas, and theorems are formalized and proved **under standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`), without custom axioms:

- **QMF Optimization & BCD Algorithm (Section 3)**: Integer-interval feasible factor sets
  $\mathbb{Z}_{[\alpha,\beta]}^{M \times R}$ and $\mathbb{Z}_{[\alpha,\beta]}^{N \times R}$,
  Frobenius reconstruction loss $\|X - U V^{\mathsf{T}}\|_{\mathrm{F}}^2$, column residual
  updates, Gram-matrix update equivalence, Gauss–Seidel cyclic column sweeps (Algorithm 1),
  truncated SVD initialization projected onto $\mathbb{Z}_{[\alpha,\beta]}$, and bijective
  reshaping equivalences between factor matrices, 2D spatial factor maps, and image patch matrices.
- **Closed-Form Subproblems & Monotonicity (Theorem 1)**: Exact global optimality of
  $\mathrm{clamp}_{[\alpha,\beta]}(\mathrm{round}(\cdot))$ for the decoupled rank-1 integer
  subproblems and monotonic nonincrease of the QMF objective over BCD iterations.
- **Surrogate Problem, PALM Regularity & Proximal Implementation (Appendix B, Proposition 1,
  Proposition 2, and `prox` Lemma)**: Equivalence between constrained QMF and the extended-real
  surrogate $\Psi(U, V)$, properness and lower semicontinuity, partial and box-joint Lipschitz
  continuity of $\nabla f_0$, the Kurdyka–Łojasiewicz property of $\Psi$, global convergence of
  PALM sequences to critical points (`0 ∈ limitingSubdiff`), commutativity of `round` and
  `clamp` for integer endpoints, and proximal operator implementation.
- **Convergence of Algorithm 1 (Theorem 2)**: Boundedness and finite-step convergence of all
  sequences generated by Algorithm 1 to a feasible pair $(U^\star, V^\star)$ that is locally
  optimal for the QMF problem and a critical point of $\Psi$.

Empirical compression experiments, runtime measurements, and benchmark plots in Section 4 (Kodak,
CLIC 2024, ImageNet ResNet-50 classification, and ablation curves) are outside the mathematical
theorem scope. Minor typographical discrepancies and modeling conventions in the preprint are
documented with counterexamples in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2408_12691.lean` | Root umbrella re-exporting all formalization modules. |
| `Papers/arxiv_2408_12691/Defs.lean` | Clamping/rounding quantization operators, Frobenius inner product and norm, QMF objective, residual and Gram-matrix column updates, BCD sweeps, SVD initialization, and reshaping equivalences. |
| `Papers/arxiv_2408_12691/Monotonicity.lean` | Scalar/row quadratic integer optimality, `round`–`clamp` commutativity, extended-real indicators and proximal implementation lemma, and Theorem 1 (`qmfObj_bcdIter_antitone`). |
| `Papers/arxiv_2408_12691/SurrogatePALM.lean` | Surrogate objective $\Psi$, Proposition 1 (`prop_assumptions_*`, Kurdyka–Łojasiewicz theorems), and Proposition 2 (`prop_convergence`). |
| `Papers/arxiv_2408_12691/Convergence.lean` | Surrogate–PALM bridge, Theorem 2 (`thm_convergence`), intended-domain and PALM/surrogate witnesses (`qmf_intended_domain_witness`, `qmf_surrogate_palm_witness`), and formalization notes counterexample. |

# The Geometry of LLM Quantization: GPTQ as Babai's Nearest Plane Algorithm

Lean 4 formalization of the mathematical definitions, algorithms, geometric and algebraic
equivalences, and worst-case / expected quantization error bounds in `arXiv:2507.18553v4`.

## Formalization Notes

- **Title**: *The Geometry of LLM Quantization: GPTQ as Babai's Nearest Plane Algorithm*
- **Authors**: Jiale Chen, Yalda Shabanzadeh, Elvir Crnčević, Torsten Hoefler, Dan Alistarh
- **Source**: `arXiv:2507.18553v4` (https://arxiv.org/abs/2507.18553)

### 1. Orthogonal Complement Residual in Rectangular CVP (`sec:prelims_cvp`)

- **Compiled location**: `main.tex`, Section 3.2, lines 272–273 and
  360–361 (`arXiv:2507.18553v4`).
- **Note**: Section 3.2 formulates the Closest Vector Problem (CVP) for a
  potentially rectangular basis matrix $\bm{B} \in \mathbb{R}^{n \times c}$ with
  $n \ge c = \mathrm{rank}(\bm{B})$ and an arbitrary external target vector
  $\bm{y} \in \mathbb{R}^n$, and then states Babai's residual bound (citing Babai, 1986, where the
  ambient space equals $\mathrm{span}(\bm{B})$) as
  $\|\bm{y}'\|^2 \le \frac{1}{4}\sum_{j=1}^c \|\tilde{\bm{a}}_j\|^2$. When $n > c$ and
  $\bm{y} \notin \mathrm{span}(\bm{B})$, the orthogonal projection
  $\mathrm{Proj}_{\mathrm{span}(\bm{A})^\perp}(\bm{y})$ is orthogonal to every lattice basis vector
  and remains unchanged in the residual $\bm{y}'$, so the squared residual includes the additive
  orthogonal distance $\|\mathrm{Proj}_{\mathrm{span}(\bm{A})^\perp}(\bm{y})\|^2$ (note that in all
  linear-layer quantization applications of Section 4, $\bm{y}_{(i)} = \bm{X}\bm{w}_i$ lies in
  $\mathrm{span}(\bm{X}) = \mathrm{span}(\bm{B}_{(i)})$ whenever scales are nonzero, so the
  orthogonal term vanishes identically in Theorem 5).
- **Counterexample & formal repair**:
  - `Papers.arxiv_2507_18553.babaiNearestPlane_abs_error_counterexample_rect`
    (`Papers/arxiv_2507_18553/QuantizationCVP.lean`): exhibits $n = 2$, $c = 1$,
    $\bm{B} = [1, 0]^\top$, $\bm{T} = [1]$, and $\bm{y} = [0, 1]^\top$ satisfying $c \le n$,
    unimodularity of $\bm{T}$, and column linear independence of $\bm{B}$ and $\bm{B}\bm{T}$, for
    which $\|\bm{B}\bm{z} - \bm{y}\|^2 = 1 > \frac{1}{4} = \frac{1}{4}\sum_{j=1}^1 \|\tilde{\bm{a}}_j\|^2$.
  - `Papers.arxiv_2507_18553.babaiNearestPlane_abs_error_bound_general`,
    `Papers.arxiv_2507_18553.babaiNearestPlane_abs_error_bound`, and
    `Papers.arxiv_2507_18553.babaiNearestPlane_abs_error_bound_sq`
    (`Papers/arxiv_2507_18553/QuantizationCVP.lean`): prove the unconditional Pythagorean bound
    $\|\bm{B}\bm{z} - \bm{y}\|^2 \le \frac{1}{4}\sum_{j=1}^c \|\tilde{\bm{a}}_j\|^2 + \|\mathrm{Proj}_{\mathrm{span}(\bm{A})^\perp}(\bm{y})\|^2$
    for all $\bm{y} \in \mathbb{R}^n$, together with the exact $\frac{1}{4}\sum_{j=1}^c \|\tilde{\bm{a}}_j\|^2$
    bound whenever $\bm{y} \in \mathrm{span}(\bm{A})$ or $n = c$.

## Source & Attribution

- **Title**: *The Geometry of LLM Quantization: GPTQ as Babai's Nearest Plane Algorithm*
- **Author(s)**: Jiale Chen, Yalda Shabanzadeh, Elvir Crnčević, Torsten Hoefler, Dan Alistarh
- **Copyright**: Copyright © 2026 Jiale Chen, Yalda Shabanzadeh, Elvir Crnčević, Torsten Hoefler, Dan Alistarh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.18553 (`arXiv:2507.18553v4`); International Conference on Learning Representations, 2026, pp. 122653-122695
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Module Map

All declarations reside in `namespace Papers.arxiv_2507_18553` and are exported via
`Papers/arxiv_2507_18553.lean`:

- `Papers/arxiv_2507_18553/Defs.lean`: shared definitions for linear-layer L2 quantization and
  Closest Vector Problem (CVP) objectives (`l2QuantErrorSq`, `cvpErrorSq`, `l2QuantOptimalSq`,
  `cvpOptimalSq`), Gram-Schmidt orthogonalization columns and Babai's nearest plane iteration
  (`alg:babai`), damped Hessians and UDU factorizations, front-to-back and back-to-front GPTQ and
  batched Babai-Quantize loops (`alg:gptq`, `alg:babai_quantize`, `alg:gptq_1_l2r`,
  `alg:gptq_2_l2r`, `alg:gptq_2_r2l`, `alg:babai_quantize_1`), OBQ coordinate updates and
  selection scores (`eq:obq_argmin`, `eq:obq_update`), Min-Pivot rank-1 Schur steps
  (`alg:ldl_pivot`), and the SSQR inner procedure (`alg:ssqr_inner`).
- `Papers/arxiv_2507_18553/QuantizationCVP.lean`: column-wise Frobenius decomposition, exact
  equivalence between L2 weight quantization and CVP (`sec:quant_cvp`), orthogonal invariance
  across Hessian factorizations (`thm:hessian_decompose`), and Babai's tight absolute (in-span,
  square, and general Pythagorean) and relative CVP error bounds (`sec:prelims_cvp`, including the
  rectangular out-of-span note recorded in `## Formalization Notes`).
- `Papers/arxiv_2507_18553/BatchedBabai.lean`: diagonal-permutation commutation, concrete
  Gram-Schmidt QR factorization reuse across output channels under channel-independent
  permutations (`thm:babai_permute`), and column-wise agreement between batched `babaiQuantize`
  and `babaiNearestPlane` (`alg:babai_quantize`, `sec:app_babai_quant_algo`).
- `Papers/arxiv_2507_18553/OBQGeometry.lean`: dual basis vectors in `span(b)`, biorthogonality,
  and inverse Gram matrix identities (`Nᵀ N = (Bᵀ B)⁻¹`), nearest-hyperplane (`NHP`), hyperline
  (`HL` contained in `NHP`), and 2D orthogonal-projection-plane (`OPP ⟂ HL`) geometry (`fig:obq_3d`,
  `fig:obq_2d`), equivalence between OBQ error propagation and Babai's nearest-plane projection on
  the unreduced scaled basis (`thm:obq_babai`), and equivalence between OBQ dimension selection
  and minimum Euclidean distance to candidate nearest hyperplanes (`thm:obq_babai_argmin`).
- `Papers/arxiv_2507_18553/GPTQEquivalence.lean`: complete three-step algebraic proof of the
  equivalence between GPTQ and Babai's nearest plane algorithm under reversed coordinate orders
  (`thm:gptq_babai`, `sec:app_proof_gptq_babai` Steps 1–3, `eq:p1_claim_o`–`eq:p1_claim_q`,
  `eq:p2_claim_o`–`eq:p2_claim_q`) for arbitrary rounding functions, together with the vanishing
  of extra GPTQ-style refinements inside Babai-Quantize and post-composition idempotence
  (`sec:app_gptq_babai_no_combine`).
- `Papers/arxiv_2507_18553/ErrorBounds.lean`: Cholesky-LDL and scaled permuted Hessian LDL
  identities (`sec:app_error_bound_proof`), tight no-clipping absolute and relative layer-wise
  quantization error bounds for Babai and GPTQ in undamped and damped forms (`thm:error_bound`),
  second moment `E[u^2] = a^2 / 3` of `Uniform(-a, a)` (`thm:uniform_square`), canonical product
  uniform hyper-cuboid probability measures with independent coordinates, and the `1 / 3`
  (`1 / 12`) expected quantization error identity (`sec:app_expected_error`, Eqs. `B1`–`B3`).
- `Papers/arxiv_2507_18553/MinPivotOrder.lean`: uniform-scale trace reduction of the quadratic
  error bound, ascending Babai and descending GPTQ `act-order` permutations, rank-1 Schur
  orthogonal-residual Gram invariants and output permutation proof for `Min-Pivot`
  (`alg:ldl_pivot`), greedy shortest-residual Gram-Schmidt optimality and `LDL.diag` agreement
  (`sec:quant_order`), and a concrete `3 × 3` rational positive-definite matrix on which
  `Min-Pivot` strictly improves `tr(D)` over `act-order`.
- `Papers/arxiv_2507_18553/OverflowQuantization.lean`: sparse-plus-quantized decomposition
  `Q = S ⊙ Z + Ξ`, grid membership, and global Hessian `LDL` quadratic error bounds for both the
  inner procedure `ssqrInnerAlg` (`alg:ssqr_inner`) and the outer per-channel `[0, 2]` bisection
  algorithm `ssqrAlg` (`alg:ssqr`), canonical Kraft/Huffman prefix-free average bitwidth
  `avgHuffmanBitwidth` and outer `[0, ‖W‖_∞]` bisection loops `hptqAlg` (`alg:hptq`) and
  `hrtnAlg` (`alg:hrtn`) with trace and entrywise error bounds, and an explicit INT2 outlier
  witness separating clipped GPTQ from SSQR.

## Verification & Scope

- Every formalizable mathematical definition, algorithm, claim, lemma, corollary, and theorem in
  the compiled source (`arXiv:2507.18553v4`) is proved in Lean 4 under standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproved
  conjecture hypotheses.
- Empirical LLM perplexity and zero-shot benchmark tables on Qwen3 and Llama models, empirical
  calibration trace tables, and GPU CUDA SIMT/tensor-core latency measurements (`sec:experiments`,
  `sec:app_quant_order_comparison`, `sec:app_experiments_setup`–`sec:app_experiments_kernal`) are
  experimental evaluations rather than mathematical theorems.

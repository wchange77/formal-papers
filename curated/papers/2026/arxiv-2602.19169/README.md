# Virtual Parameter Sharpening: Dynamic Low-Rank Perturbations for Inference-Time Reasoning Enhancement

Lean 4 formalization of the mathematical and algorithmic framework of `arXiv:2602.19169v1` under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

* **Title**: *Virtual Parameter Sharpening: Dynamic Low-Rank Perturbations for Inference-Time Reasoning Enhancement*
* **Author**: Saba Kublashvili
* **Source Version**: `arXiv:2602.19169v1`

The notes below record statement discrepancies identified while formalizing the compiled LaTeX
source (`vps_arxiv_paper.tex`) of `arXiv:2602.19169v1`. For each
item below, [`Papers/arxiv_2602_19169/Theory.lean`](Papers/arxiv_2602_19169/Theory.lean) provides both a compiling
counterexample on concrete matrices satisfying the paper's standing assumptions and the repaired
formal statement.

---

### 1. Proposition 4.1 (`\label{prop:bound}`, Lines 434–462): Column-Orthogonality Hypothesis in the $\sqrt{r} \cdot \tau$ Spectral Bound

* **Source location**: Section 4.1, Proposition 4.1 (`\label{prop:bound}`,
  `vps_arxiv_paper.tex:434-462`), Equation (18) and Equation (22).
* **Statement in `arXiv:2602.19169v1`**:
  Proposition 4.1 states that for any $A \in \mathbb{R}^{d_{\mathrm{in}} \times r}$,
  $B \in \mathbb{R}^{d_{\mathrm{out}} \times r}$, and
  $\mathrm{Clip}_\tau(A, B) = (\tilde{A}, \tilde{B})$ with $\tau > 0$,
  $$\|\tilde{A}\tilde{B}^\top\|_2 \leq \sqrt{r} \cdot \tau.$$
* **Discrepancy explanation**:
  In the proof of Proposition 4.1, the triangle inequality (Equation 20, line 450) establishes
  the unconditional bound
  $$\|\tilde{A}\tilde{B}^\top\|_2 \leq \sum_{c=1}^r \|\tilde{A}_{:,c}\|_2 \|\tilde{B}_{:,c}\|_2 \leq r \cdot \tau.$$
  To obtain the tighter $\sqrt{r} \cdot \tau$ bound via the Frobenius norm expansion (Equation 21,
  line 455),
  $$\|\tilde{A}\tilde{B}^\top\|_F = \sqrt{\sum_{c,c'} (\tilde{A}_{:,c}^\top \tilde{A}_{:,c'})(\tilde{B}_{:,c}^\top \tilde{B}_{:,c'})},$$
  line 458 of the proof explicitly assumes that the columns are orthogonal (or have nonpositive
  off-diagonal cross-terms) so that the cross-terms vanish (Equation 22, line 460). Because
  $A = W^\top V$ and $B = W U$ are obtained by multiplying the one-hot selectors $U, V$ by $W$ and
  $W^\top$, even when $U$ and $V$ have orthogonal one-hot columns (from the SK builder with
  distinct top-$k$ indices), the columns of $A$ and $B$ need not be orthogonal for general weight
  matrices $W$. When the columns of $A$ and $B$ are parallel, $\|\tilde{A}\tilde{B}^\top\|_2$
  attains $r \cdot \tau > \sqrt{r} \cdot \tau$ for $r \geq 2$.
* **Lean counterexample**:
  `Papers.arxiv_2602_19169.counterexample_prop_bound_without_orthogonality`
  ([`Theory.lean`](Papers/arxiv_2602_19169/Theory.lean)) takes $d_{\mathrm{in}} = d_{\mathrm{out}} = 2$, $r = 2$,
  $\tau = 1$, SK one-hot selectors $U = V = I_2 = \mathrm{oneHotSelector}(\mathrm{id})$ with
  distinct selected indices, and weight matrix $W = \mathbf{1}_{2 \times 2}$, proving
  $$\|\tilde{A}\tilde{B}^\top\|_2 \geq 2 > \sqrt{2} \cdot 1 = \sqrt{r} \cdot \tau.$$
* **Amended Lean theorems**:
  - `Papers.arxiv_2602_19169.spectralNorm_spectralClip_le_rank_mul_tau`: proves the unconditional
    bound $\|\tilde{A}\tilde{B}^\top\|_2 \leq r \cdot \tau$ (Equation 20).
  - `Papers.arxiv_2602_19169.spectralNorm_spectralClip_le_sqrt_rank_mul_tau` and
    `Papers.arxiv_2602_19169.spectralNorm_spectralClip_le_sqrt_rank_of_orthogonalCols`: prove
    $\|\tilde{A}\tilde{B}^\top\|_2 \leq \sqrt{r} \cdot \tau$ under the nonpositive cross-term /
    pairwise column-orthogonality condition stated on line 458 of the paper's proof.

---

### 2. Corollary 4.2 (Lines 464–469, Equation 23): Intermediate Factor-Norm Product Step

* **Source location**: Section 4.1, Corollary 4.2 (`vps_arxiv_paper.tex:464-469`), Equation (23).
* **Statement in `arXiv:2602.19169v1`**:
  Equation (23) writes the chain of inequalities (with $A, B$ denoting the clipped factors
  $\tilde{A}, \tilde{B}$):
  $$\|\tilde{y} - y\|_2 = \gamma \|(x A) B^\top\|_2 \leq \gamma \|x\|_2 \|A\|_2 \|B\|_2 \leq \gamma \sqrt{r} \tau \|x\|_2.$$
* **Discrepancy explanation**:
  Per-component clipping (Definition 3.2) bounds the column-wise product
  $\|\tilde{A}_{:,c}\|_2 \cdot \|\tilde{B}_{:,c}\|_2 \leq \tau$ for each column $c$, which bounds
  the combined operator norm $\|\tilde{A}\tilde{B}^\top\|_2$ (by $\sqrt{r}\tau$ under
  Proposition 4.1, and by $r\tau$ unconditionally) and directly yields
  $\|\tilde{y} - y\|_2 = \gamma \|x (\tilde{A}\tilde{B}^\top)\|_2 \leq \gamma \|x\|_2 \|\tilde{A}\tilde{B}^\top\|_2 \leq \gamma \sqrt{r}\tau \|x\|_2$.
  However, separating $\|\tilde{A}\tilde{B}^\top\|_2 \leq \|\tilde{A}\|_2 \|\tilde{B}\|_2$ loses the
  column-wise pairing between $\tilde{A}_{:,c}$ and $\tilde{B}_{:,c}$: if column $1$ of $\tilde{A}$
  has norm $M$ while column $1$ of $\tilde{B}$ has norm $\tau / M$, and column $2$ of $\tilde{A}$
  has norm $\tau / M$ while column $2$ of $\tilde{B}$ has norm $M$, then every column satisfies
  $\sigma_c = \tau$ and both $\tilde{A}$ and $\tilde{B}$ have orthogonal columns, yet
  $\|\tilde{A}\|_2 \|\tilde{B}\|_2 = M^2$ can be arbitrarily larger than $\sqrt{r}\tau$.
* **Lean counterexample**:
  `Papers.arxiv_2602_19169.counterexample_corollary_factor_norm_product`
  ([`Theory.lean`](Papers/arxiv_2602_19169/Theory.lean)) takes $d_{\mathrm{in}} = d_{\mathrm{out}} = 2$, $r = 2$,
  $\tau = 1$, $A = \mathrm{diag}(4, 1/4)$, and $B = \mathrm{diag}(1/4, 4)$, proving that $A$ and
  $B$ have pairwise orthogonal columns and are fixed by $\mathrm{Clip}_1$, while
  $\|\tilde{A}\|_2 \|\tilde{B}\|_2 \geq 16 > \sqrt{2} \cdot 1$.
* **Amended Lean theorems**:
  - `Papers.arxiv_2602_19169.vecL2Norm_vpsForwardVec_sub_base_le_spectralNorm_mul_transpose` and
    `Papers.arxiv_2602_19169.vecL2Norm_vpsForwardVec_sub_base_le_mul_spectralNorm`: prove both
    $\|\tilde{y} - y\|_2 \leq \gamma \|x\|_2 \|\tilde{A}\tilde{B}^\top\|_2$ and
    $\|\tilde{y} - y\|_2 \leq \gamma \|x\|_2 \|\tilde{A}\|_2 \|\tilde{B}\|_2$.
  - `Papers.arxiv_2602_19169.vecL2Norm_vpsForwardVec_sub_base_le_sqrt_rank` and
    `Papers.arxiv_2602_19169.vecL2Norm_vpsForwardVec_sub_base_le_rank`: prove the target
    conclusion $\|\tilde{y} - y\|_2 \leq \gamma \sqrt{r} \tau \|x\|_2$ (under Proposition 4.1) and
    $\|\tilde{y} - y\|_2 \leq \gamma r \tau \|x\|_2$ (unconditionally) via
    $\|\tilde{A}\tilde{B}^\top\|_2$.

---

### 3. Section 4.3 (Lines 485–496, Equation 25): Projection Product Form for Distinct Input/Output Selections

* **Source location**: Section 4.3 (`vps_arxiv_paper.tex:485-496`), Equations (24)–(25).
* **Statement in `arXiv:2602.19169v1`**:
  For sparse one-hot selectors $U \in \mathbb{R}^{d_{\mathrm{in}} \times r}$ and
  $V \in \mathbb{R}^{d_{\mathrm{out}} \times r}$ with projection matrices $\Pi_U = U U^\top$ and
  $\Pi_V = V V^\top$, Equation (25) writes:
  $$\Delta W = \gamma W^\top \Pi_V \Pi_U W = \gamma (P_V W)(P_U W)^\top.$$
* **Discrepancy explanation**:
  Because $\Pi_V \in \mathbb{R}^{d_{\mathrm{out}} \times d_{\mathrm{out}}}$ and
  $\Pi_U \in \mathbb{R}^{d_{\mathrm{in}} \times d_{\mathrm{in}}}$, the direct product
  $\Pi_V \Pi_U$ requires $d_{\mathrm{in}} = d_{\mathrm{out}} = d$, and equals $V U^\top$ when
  $U = V$ (coincident input and output selected indices). When $U$ and $V$ select disjoint
  coordinates (e.g. $U = e_0$ and $V = e_1$ in $\mathbb{R}^{2 \times 1}$), the diagonal projections
  $\Pi_V = \mathrm{diag}(0, 1)$ and $\Pi_U = \mathrm{diag}(1, 0)$ satisfy $\Pi_V \Pi_U = 0$, whereas
  $V U^\top = e_1 e_0^\top \neq 0$. For general dimensions $d_{\mathrm{in}}, d_{\mathrm{out}}$ and
  arbitrary distinct selections $\mathcal{I}_{\mathrm{in}}, \mathcal{I}_{\mathrm{out}}$, the
  projections satisfy $\Pi_U U = U$ and $V^\top \Pi_V = V^\top$, yielding the sandwich factorization
  $\Delta W = \gamma (W \Pi_U)(U V^\top)(\Pi_V W)$.
* **Lean counterexample**:
  `Papers.arxiv_2602_19169.counterexample_proj_product_distinct_selectors`
  ([`Theory.lean`](Papers/arxiv_2602_19169/Theory.lean)) proves that for $d = 2, r = 1$, $U = e_0$, $V = e_1$, and
  $W = I_2$, $\Pi_V \Pi_U = 0$ while $\gamma W^\top V U^\top W \neq \gamma W^\top \Pi_V \Pi_U W$.
* **Amended Lean theorems**:
  - `Papers.arxiv_2602_19169.effectivePerturbationWeight_eq_projected_sandwich`: proves the
    general sandwich identity
    $\Delta W = \gamma (W \Pi_U)(U V^\top)(\Pi_V W)$ for arbitrary dimensions and distinct input/output
    selections.
  - `Papers.arxiv_2602_19169.effectivePerturbationSquare_eq_proj_of_same_selector`: proves
    Equation (25) when $d_{\mathrm{in}} = d_{\mathrm{out}} = d$ and $U = V$.

## Source & Attribution

- **Title**: *Virtual Parameter Sharpening: Dynamic Low-Rank Perturbations for Inference-Time Reasoning Enhancement*
- **Author(s)**: Saba Kublashvili
- **Copyright**: Copyright © 2025 Saba Kublashvili (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.19169 (`arXiv:2602.19169v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Mathematical Overview and Scope

**Virtual Parameter Sharpening (VPS)** (`arXiv:2602.19169v1`) augments frozen transformer linear
layers $y = W x$ ($W \in \mathbb{R}^{d_{\mathrm{out}} \times d_{\mathrm{in}}}$) at inference time
with dynamic, activation-conditioned low-rank perturbations:
$$\tilde{y} = W x + \gamma \cdot (x A) B^\top, \qquad A = W^\top V \in \mathbb{R}^{d_{\mathrm{in}} \times r}, \quad B = W U \in \mathbb{R}^{d_{\mathrm{out}} \times r},$$
where the selector matrices $U \in \mathbb{R}^{d_{\mathrm{in}} \times r}$ and
$V \in \mathbb{R}^{d_{\mathrm{out}} \times r}$ are constructed on-the-fly from batch activation
statistics via Sparse-$k$ (SK) selection or Sylvester-Coupled (SC) ridge regression, stabilized by
per-component spectral clipping $\mathrm{Clip}_\tau(A, B)$, and modulated by an adaptive policy
system based on batch activation energy and token-level Shannon entropy.

All formal mathematical definitions, algorithmic constructions, propositions, corollaries, and
proofs in Sections 3–4 and Appendix A of `arXiv:2602.19169v1` are formalized in Lean with standard
axioms (`propext`, `Classical.choice`, `Quot.sound`), without external megatheorems or unproven
conjecture hypotheses. Sections 1–2 and 5–8 consist of literature review, Python implementation
listings, and empirical evaluation summaries on Qwen2.5 benchmarks (ARC-Challenge and GSM8K).
Statement discrepancies in Section 4 are documented with compiling counterexamples and repaired
theorems in `## Formalization Notes`.

---

## Module Architecture and Section Mapping

| Paper Section | Lean Module | Mathematical Content |
|:--- |:--- |:--- |
| Umbrella export | [`Papers/arxiv_2602_19169.lean`](Papers/arxiv_2602_19169/) | Re-exports all paper modules under `namespace Papers.arxiv_2602_19169` |
| Section 3.1–3.4, Section 3.8, Appendix A.1 | [`Papers/arxiv_2602_19169/Method.lean`](Papers/arxiv_2602_19169/Method.lean) | Euclidean/Frobenius/spectral norms; VPS forward pass (Eqs. 1–3, Remark 3.1); SK Builder (Algorithm 1); SC Builder and unique global optimality of the ridge regression solution $T^* = (G + \alpha I_r)^{-1} C$ (Algorithm 2, Eq. 4); Hybrid Builder (Eq. 5); Per-Component Spectral Clipping (Definition 3.2, Eqs. 6–8); entrywise clamping (Algorithm 4) and attention Q/K coupling (Eq. 23) |
| Section 3.5–3.7, Appendix A.2 | [`Papers/arxiv_2602_19169/PolicyVerification.lean`](Papers/arxiv_2602_19169/PolicyVerification.lean) | Batch activation energy and saturating scale $\sigma = 1 - e^{-E}$ (Eqs. 9–10); softmax and Shannon token entropy $\mathcal{H}(z) \in [0, \log V]$ (Eqs. 11–12); adaptive hyperparameter interpolation and improvement rate (Eqs. 13–16, Algorithm 5); composite multi-objective verification loss (Definition 3.3, Eqs. 17–21); iterative refinement loop (Algorithm 3) |
| Section 4.1–4.3 | [`Papers/arxiv_2602_19169/Theory.lean`](Papers/arxiv_2602_19169/Theory.lean) | Spectral vs. Frobenius norm inequality $\|M\|_2 \leq \|M\|_F$; rank-1 decomposition (Eq. 19); unconditional spectral bound $\|\tilde{A}\tilde{B}^\top\|_2 \leq r \tau$ (Eq. 20); Frobenius Gram expansion (Eq. 21); Proposition 4.1 ($\|\tilde{A}\tilde{B}^\top\|_2 \leq \sqrt{r} \tau$, Eqs. 18 & 22); Corollary 4.2 (Eq. 23); Proposition 4.3 ($\mathrm{rank}(U) = \mathrm{rank}(V) = r$) and $\mathrm{rank}(\Delta W) \leq r$; projection operator identities for $\Pi_U = U U^\top$ and $\Pi_V = V V^\top$ (Eqs. 24–25); counterexamples and joint non-vacuity verification |

---

## Key Formalized Results

- **Effective Weight-Dependent Perturbation Structure (Section 3.2, Equation 3, Remark 3.1)**:
  - `vpsForwardVec_eq_effective` & `vpsForwardBatch_eq_effective`:
    $\tilde{y} = (W + \gamma W U V^\top W) x$ and $\tilde{Y} = X (W + \gamma W U V^\top W)^\top$.
  - `range_effectivePerturbationWeight_le` & `range_effectivePerturbationBatch_le`: the column
    and row spaces of the effective perturbation are contained in the column and row spaces of the
    frozen weight matrix $W$.
- **SC Builder Ridge Regression Optimality (Section 3.3.2, Algorithm 2, Equation 4)**:
  - `posDef_ridgeSystemMatrix` & `isUnit_ridgeSystemMatrix`: for $\alpha > 0$,
    $G + \alpha I_r = X_A^\top X_A + \alpha I_r$ is symmetric positive definite and invertible.
  - `ridgeObjective_sub_min_eq_trace` & `ridgeSolution_isUniqueMin`: exact quadratic trace
    decomposition proving that $T^* = (X_A^\top X_A + \alpha I_r)^{-1} X_A^\top Y$ is the unique
    global minimizer of $\|X_A T - Y\|_F^2 + \alpha \|T\|_F^2$.
- **Per-Component Spectral Clipping (Section 3.4, Definition 3.2, Equations 6–8)**:
  - `colSigma_spectralClip_le`: for $\tau > 0$, $\|\tilde{A}_{:,c}\|_2 \cdot \|\tilde{B}_{:,c}\|_2 \leq \tau$
    for every column $c \in [r]$.
- **Adaptive Policy and Token Entropy (Section 3.5, Equations 9–16, Algorithm 5)**:
  - `energyScale_mem_Ico`: $\sigma(E) = 1 - e^{-E} \in [0, 1)$ for $E \geq 0$.
  - `tokenEntropy_nonneg` & `tokenEntropy_le_log`: $0 \leq \mathcal{H}(z) \leq \log V$ for any
    logit vector $z \in \mathbb{R}^V$ ($V > 0$).
  - `vpsPolicyDecide_within_bounds`: all scheduled hyperparameters $(r, \gamma, k)$ lie within
    their configured intervals.
- **Spectral Norm Bounds (Section 4.1, Proposition 4.1 & Corollary 4.2, Equations 18–23)**:
  - `spectralNorm_spectralClip_le_sqrt_rank_mul_tau` &
    `spectralNorm_spectralClip_le_sqrt_rank_of_orthogonalCols`:
    $\|\tilde{A}\tilde{B}^\top\|_2 \leq \sqrt{r} \cdot \tau$ under nonpositive cross-terms /
    pairwise orthogonal columns.
  - `spectralNorm_spectralClip_le_rank_mul_tau`: unconditional bound
    $\|\tilde{A}\tilde{B}^\top\|_2 \leq r \cdot \tau$.
  - `vecL2Norm_vpsForwardVec_sub_base_le_sqrt_rank` &
    `vecL2Norm_vpsForwardVec_sub_base_le_rank`: output perturbation bounds
    $\|\tilde{y} - y\|_2 \leq \gamma \sqrt{r} \tau \|x\|_2$ and
    $\|\tilde{y} - y\|_2 \leq \gamma r \tau \|x\|_2$.
- **Selector Rank and Projection Operators (Section 4.2–4.3, Proposition 4.3, Equations 24–25)**:
  - `rank_skBuilder_selectors` & `rank_skBuilderTopK_selectors`:
    $\mathrm{rank}(U) = \mathrm{rank}(V) = r$ for distinct selected indices.
  - `rank_effectivePerturbationWeight_le`: $\mathrm{rank}(\Delta W) \leq r$.
  - `selectorProj_oneHotSelector_eq_diagonal` & `selectorProj_oneHotSelector_idempotent`:
    $\Pi_U = U U^\top$ is a symmetric idempotent diagonal projection matrix with $1$s at the
    selected indices.
  - `effectivePerturbationWeight_eq_projected_sandwich` &
    `effectivePerturbationSquare_eq_proj_of_same_selector`: projection factorizations of $\Delta W$.

# Mitigating Forgetting in Continual Learning with Selective Gradient Projection

Lean 4 formalization of `arXiv:2603.26671v1` inside `namespace Papers.arxiv_2603_26671`.

## Formalization Notes

- **Title**: *Mitigating Forgetting in Continual Learning with Selective Gradient Projection*
- **Authors**: Anika Singh, Aayush Dhaulakhandi, Varun Chopade, Likhith Malipati, David Martinez, Kevin Zhu
- **Source**: `arXiv:2603.26671v1` (https://arxiv.org/abs/2603.26671)

Three statements in the compiled manuscript (`acl_latex.tex`, lines 1–1173) omit boundary or structural hypotheses required for validity as written. Each discrepancy is documented below together with a compiling Lean counterexample and a amended theorem inside `namespace Papers.arxiv_2603_26671`.

### 1. Non-Orthogonal Stored Gradients in the OGD Sum Formula (Section 2.3)

- **Source location**: Section 2.3 (`acl_latex.tex:350-354`).
- **Note**: For $\mathcal{S} = \mathrm{span}\{g_1, \dots, g_N\}$, the paper writes
  $$g_t^\perp = \mathrm{Proj}_{\mathcal{S}^\perp}(g_t) = g_t - \sum_{i=1}^N \frac{g_t^\top g_i}{\|g_i\|^2} g_i$$
  without assuming that the stored directions $\{g_1, \dots, g_N\}$ are pairwise orthogonal (and nonzero). When the stored gradients are linearly independent but not mutually orthogonal, summing individual rank-one projections over-subtracts components along overlapping directions and fails to equal $(I - P_{\mathcal{S}}) g_t$.
- **Counterexample and formalization**: In `Papers/arxiv_2603_26671/Interference.lean`, `exists_ogdProjFormula_ne_orthComplProj` exhibits $g_1 = e_0$, $g_2 = e_0 + e_1$, and $g_t = e_0$ in $\mathbb{R}^2$, where $\mathcal{S} = \mathbb{R}^2$ so $(I - P_{\mathcal{S}}) g_t = 0$, whereas `ogdProjFormula g g_t` evaluates to $-\frac{1}{2}(e_0 + e_1) \neq 0$. Under nonzero pairwise-orthogonal stored gradients, `orthComplProj_span_eq_ogdProjFormula_of_orthogonal` proves exact equality with $(I - P_{\mathcal{S}}) g_t$.

### 2. Anti-Aligned Boundary $s_t = -1$ in SGD Recovery (Section 3.1)

- **Source location**: Section 3.1, "Recovering special cases (corrected)" (`acl_latex.tex:478`).
- **Note**: The SFAO gating rule (`acl_latex.tex:461-467`) uses strict lower inequalities $s_t > \lambda_{\text{accept}}$ (accept) and $\lambda_{\text{proj}} < s_t \le \lambda_{\text{accept}}$ (project), falling into the discard branch $u_t = 0$ whenever $s_t \le \lambda_{\text{proj}}$. With the empty-buffer SGD fallback (`acl_latex.tex:478`), $\mathcal{B} = \emptyset$ unconditionally returns $u_t = g_t$ (`sfaoDirection_empty_buffer`; hard-reject $\lambda_{\text{proj}} = 1$ in `acl_latex.tex:480` applies when $\mathcal{B} \neq \emptyset$). However, on a nonempty buffer ($\mathcal{B} \neq \emptyset, \mathcal{C} \neq \emptyset$), setting $\lambda_{\text{accept}} = -1$ (with $\lambda_{\text{proj}} \le \lambda_{\text{accept}}$) does not recover $u_t = g_t$ when $s_t = -1$ (i.e., when $g_t \neq 0$ and every sampled gradient in $\mathcal{C}$ is a negative scalar multiple of $g_t$); instead the discard branch yields $u_t = 0$. By contrast, always-project recovery ($\lambda_{\text{proj}} = -1, \lambda_{\text{accept}} = 1$, `acl_latex.tex:479`) holds unconditionally for every $\mathcal{C} \subseteq \mathcal{B}$ with $\mathcal{B} \neq \emptyset \implies \mathcal{C} \neq \emptyset$ (`sfaoDirection_alwaysProject`): on $\mathcal{B} = \emptyset$ both sides equal $g_t$, while on $\mathcal{B} \neq \emptyset$ the boundary $s_t = -1$ forces $g_t \in \mathrm{span}(\mathcal{C}) \subseteq \mathrm{span}(\mathcal{B})$ so $(I - P_{\mathcal{S}}) g_t = 0 = u_t$.
- **Counterexample and formalization**: In `Papers/arxiv_2603_26671/SelectiveProjection.lean`, `exists_sfaoDirection_sgd_ne_of_all_antiAligned` takes $\mathcal{B} = \mathcal{C} = \{-e_0\}$ and $g_t = e_0 \neq 0$ in $\mathbb{R}^2$, giving $s_t = -1$ and `sfaoDirection B C (-1) (-1) g_t = 0 ≠ g_t`. Requiring either $\mathcal{B} = \emptyset$ or $-1 < s_t$ restores SGD recovery (`sfaoDirection_sgd`, `sfaoDirection_sgd_of_gt_neg_one`), while `sfaoDirection_alwaysProject` establishes always-project recovery without $-1 < s_t$.

### 3. Sampled Interference Risk in the Accept Region (Section 3.3)

- **Source location**: Section 3.3, "Accept region" (`acl_latex.tex:578-584`).
- **Note**: The manuscript states that if $\hat{s}_t > \lambda_{\text{accept}} \ge 0$, "then even the worst sampled cosine similarity is nonnegative. For the sampled $g^\star$ attaining $\hat{s}_t$ we have $(g^\star)^\top g_t \ge 0$, so $\widehat{\mathcal{R}}(g_t; \mathcal{C}) = 0$." However, $\hat{s}_t = \max_{g \in \mathcal{C}} \cos(g_t, g)$ is the *maximum* sampled cosine similarity over $\mathcal{C}$, not the minimum. While the maximizing element $g^\star \in \mathcal{C}$ satisfies $(g^\star)^\top g_t \ge 0$, another sampled direction $g \in \mathcal{C}$ can still satisfy $g^\top g_t < 0$, yielding $\widehat{\mathcal{R}}(g_t; \mathcal{C}) = \max_{g \in \mathcal{C}} (-g^\top g_t)_+ > 0$.
- **Counterexample and formalization**: In `Papers/arxiv_2603_26671/SelectiveProjection.lean`, `exists_sfaoDirection_accept_positive_interferenceRisk` constructs $\mathcal{B} = \mathcal{C} = \{e_0, -e_1\}$, $g_t = e_0 + \frac{1}{2} e_1$, $\lambda_{\text{proj}} = 0$, and $\lambda_{\text{accept}} = \frac{1}{2}$ in $\mathbb{R}^2$, where $\hat{s}_t = \frac{2}{\sqrt{5}} > \frac{1}{2} \ge 0$ so `sfaoDirection` accepts $g_t$, yet $\langle -e_1, g_t \rangle = -\frac{1}{2} < 0$ and `interferenceRisk g_t C = 1 / 2 > 0`. The valid sub-claim for the maximizing element $g^\star$ is formalized in `exists_maximizer_inner_nonneg_of_sampledMaxCosine_nonneg`, and zero sampled interference risk in the accept region is restored when every $g \in \mathcal{C}$ satisfies $\cos(g_t, g) \ge 0$ (`interferenceRisk_sfaoDirection_accept_eq_zero_of_forall_pos`) or when the *minimum* sampled cosine similarity exceeds $\lambda_{\text{accept}} \ge 0$ (`interferenceRisk_sfaoDirection_accept_eq_zero_of_inf_gt`).

## Source & Attribution

- **Title**: *Mitigating Forgetting in Continual Learning with Selective Gradient Projection*
- **Author(s)**: Anika Singh, Aayush Dhaulakhandi, Varun Chopade, Likhith Malipati, David Martinez, Kevin Zhu
- **Copyright**: Copyright © 2026 Anika Singh, Aayush Dhaulakhandi, Varun Chopade, Likhith Malipati, David Martinez, Kevin Zhu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.26671 (`arXiv:2603.26671v1`); arXiv cs.LG, math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, continual-learning evaluation metrics, optimization formulations, propositions, algorithmic update rules, conservativeness guarantees, and appendix derivations from Sections 2–3 and Appendices A.5, B.1–B.3, and C.1 of `arXiv:2603.26671v1` are formalized and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero unproved conjecture hypotheses.

Empirical training runs and benchmark accuracy/memory tables in Section 4 and Appendices A.1–A.4 (Split MNIST, Permuted MNIST, Split CIFAR-10/100, and Split TinyImageNet experiments) are outside theorem scope; the mathematical evaluation metrics defined in Section 2.1 and Appendix A.5 (`taskForgetting`, `avgForgetting`, and `plasticityStabilityMeasure`) are formalized.

## Module Map

| Module | Paper Sections | Highlights |
|:--- |:--- |:--- |
| `Interference.lean` | Sec. 2.1–2.3, App. A.5 | Continual-learning forgetting and plasticity-stability metrics (`taskForgetting`, `avgForgetting`, `plasticityStabilityMeasure`), hinge interference risk (`interferenceRisk`), polyhedral feasibility cone & inequality projection QP (`feasibilityCone`, `ineqProj`, `exists_ineqProj_not_mem_orthogonal`), equality projection QP (`orthComplProj`, `orthComplProj_isUniqueMinOn_eq_zero`), pairwise-orthogonal OGD sum formula & non-orthogonal counterexample (`ogdProjFormula`, `exists_ogdProjFormula_ne_orthComplProj`), first-order Taylor expansion (`first_order_taylor_loss_expansion`), and Proposition 1 (`first_order_safety_orthComplProj`) |
| `ProjectionSVD.lean` | App. C.1 | Equality-constrained projection Lagrangian (`eqProjLagrangian`), Fréchet gradient & KKT conditions (`hasGradientAt_eqProjLagrangian`, `IsEqProjKKT`), Moore–Penrose multiplier `mpMultiplier` and normal-equation characterization (`isEqProjKKT_iff_eq_orthComplProj`), bridge to `Optimization.IsQPPrimalOpt` (`orthComplProj_isQPPrimalOpt`), thin SVD factorization `G (Gᵀ G)^† Gᵀ = U_r U_rᵀ` (`proj_eq_leftSingular_mul_transpose_of_isCompactSVD`), and left-singular update formula `u* = (I - U_r U_rᵀ) g_t` (`orthComplProj_eq_leftSingular_of_isCompactSVD`, `exists_rank_leftSingular_orthComplProj`) |
| `SelectiveProjection.lean` | Sec. 3.1–3.3, App. B.1–B.3 | Cosine similarity & sampled maximum alignment (`cosineSim`, `sampledMaxCosine`), single-layer & per-layer SFAO gating (`sfaoDirection`, `sfaoLayerDirection`), orthonormal-basis projector `I - Q Qᵀ`, SGD & momentum/weight-decay updates (`sfaoSgdStep`, `sfaoMomentumUpdate`, `sfaoMomentumParamStep`), special-case recoveries & `s_t = -1` counterexample, project/discard/accept interference-risk analysis & repaired accept-region theorems (`interferenceRisk_sfaoDirection_project_eq_zero`, `exists_sfaoDirection_accept_positive_interferenceRisk`, `interferenceRisk_sfaoDirection_accept_eq_zero_of_forall_pos`), and deterministic plus without-replacement Monte Carlo conservativeness, downward expectation bias, and probability monotonicity (`sampledMaxCosine_le_of_subset`, `mcExpectedMaxCosine_le_full`, `mcExpectedMaxCosine_mono_card`, `mcProjectOrDiscardCount_anti`) |

# OPLoRA: Orthogonal Projection LoRA Prevents Catastrophic Forgetting during Parameter-Efficient Fine-Tuning

Lean 4 formalization of the theoretical results in Yifeng Xiong and Xiaohui Xie, *OPLoRA: Orthogonal Projection LoRA Prevents Catastrophic Forgetting during Parameter-Efficient Fine-Tuning* (`arXiv:2510.13003v2`).

## Formalization Notes

1. **Left vs. right singular vector index slip in the non-preservation remark after Proposition 1 (Section 3.3, Eq. (8), `arXiv:2510.13003v2`)**:
   - **Source text**: In Section 3.3 (*Preserving Pre-trained Knowledge via Orthogonal Projection*), the paragraph following Proposition 1 argues why one-sided left projection $\Delta W = P B A$ does not preserve the top-$k$ singular vectors or singular values of $W' = W_0 + \Delta W$:
     > *"To see this, assume for contradiction that $W' u_i = \sigma_i v_i$ for some $i \le k$. Then we would imply $\Delta W u_i = W' u_i - W_0 u_i = \sigma_i v_i - \sigma_i v_i = 0$."*
   - **Note**: For a singular value decomposition $W_0 = U \Sigma V^\top \in \mathbb{R}^{d_{\mathrm{out}} \times d_{\mathrm{in}}}$ with left singular vectors $u_i \in \mathbb{R}^{d_{\mathrm{out}}}$ and right singular vectors $v_i \in \mathbb{R}^{d_{\mathrm{in}}}$ (as defined in Section 3.2, Eq. (2), Section 3.3, Proposition 1, and Proposition 2, Eq. (11)), the singular value equations for $W_0$ are $W_0 v_i = \sigma_i u_i$ and $W_0^\top u_i = \sigma_i v_i$. When $d_{\mathrm{out}} \neq d_{\mathrm{in}}$, the product $W_0 u_i$ is not dimensionally conformable, and even when $d_{\mathrm{out}} = d_{\mathrm{in}}$, $W_0 u_i = \sigma_i v_i$ fails whenever $u_i \neq v_i$ (even for $W' = W_0$ with $\Delta W = 0$).
   - **Lean counterexample & amended statement**:
     - `Papers.arxiv_2510_13003.one_sided_left_singular_vector_counterexample` (`Papers/arxiv-2510.13003/OPLoRA.lean`) exhibits $W_0 = \begin{pmatrix} 0 & 2 \\ 1 & 0 \end{pmatrix}$ with genuine top singular triple $(u_1, \sigma_1, v_1) = (e_1, 2, e_2)$ satisfying $W_0 v_1 = 2 u_1$ and $W_0^\top u_1 = 2 v_1$, while $W_0 u_1 = e_2 \neq 2 e_2 = \sigma_1 v_1$.
     - `Papers.arxiv_2510_13003.one_sided_projection_not_preserving_singular_triple` (`Papers/arxiv-2510.13003/OPLoRA.lean`) formalizes the intended conclusion using the right singular vector $v_1$: for $W_0 = \mathrm{diag}(2, 1)$ with top singular triple $(e_1, 2, e_1)$ and one-sided left-projected update $\Delta W = (I - e_1 e_1^\top) B A$ ($B = (0, 3)^\top$, $A = (1, 0)$), the updated matrix $W' = W_0 + \Delta W = \begin{pmatrix} 2 & 0 \\ 3 & 1 \end{pmatrix}$ satisfies $W' v_1 = (2, 3)^\top \neq 2 u_1$.

## Source & Attribution

- **Title**: *OPLoRA: Orthogonal Projection LoRA Prevents Catastrophic Forgetting during Parameter-Efficient Fine-Tuning*
- **Author(s)**: Yifeng Xiong, Xiaohui Xie
- **Copyright**: Copyright © 2025 Yifeng Xiong, Xiaohui Xie (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.13003 (`arXiv:2510.13003v2`); arXiv cs.CL (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in this formalization are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) and reside inside `namespace Papers.arxiv_2510_13003`.

### Formalized Content
- **Orthogonal column projectors and subspace alignment (`Papers.arxiv_2510_13003.Projectors`)**:
  - Orthogonal column projector $Q_k = U_k U_k^\top$ (`colProjector`) and complementary projector $P = I - U_k U_k^\top$ (`orthComplementProjector`), symmetry, idempotence, and mutual orthogonality ($Q_k P = 0$, $P Q_k = 0$, $P U_k = 0$, $U_k^\top P = 0$).
  - Orthogonal update decomposition $\Delta W = Q_k \Delta W + (I - Q_k) \Delta W$ (`update_orth_decomp`) and Frobenius Pythagorean norm identity $\|\Delta W\|_F^2 = \|Q_k \Delta W\|_F^2 + \|(I - Q_k) \Delta W\|_F^2$ (`frobenius_norm_sq_decomp`).
  - Subspace alignment metric $\rho_k(U_k, \Delta W) = \|Q_k \Delta W\|_F^2 / \|\Delta W\|_F^2 \in [0, 1]$ (`subspaceAlignment`, `subspaceAlignment_nonneg`, `subspaceAlignment_le_one`) and extremal characterizations $\rho_k = 0 \iff Q_k \Delta W = 0$ and $\rho_k = 1 \iff (I - Q_k) \Delta W = 0$ for $\Delta W \neq 0$.
- **LoRA, Proposition 1, Proposition 2, and sequential evaluation (`Papers.arxiv_2510_13003.OPLoRA`)**:
  - Standard LoRA update $\Delta W = \frac{\alpha}{r} B A$ (`loraUpdate`), forward pass $h = W_0 x + \frac{\alpha}{r} B A x$ (`loraForward_eq`), and zero initialization $B = 0 \implies \Delta W = 0$ (`loraUpdate_zero_left`).
  - One-sided left-projected LoRA $\Delta W = P B A$ (`leftProjectedUpdate`) and **Proposition 1**: $U_k^\top (P B A x) = 0$ (`leftProjectedUpdate_mulVec_orth`), orthogonality to $\mathrm{span}\{U_k\}$ (`leftProjectedUpdate_dotProduct_col`, `leftProjectedUpdate_dotProduct_range`), and vanishing alignment $\rho_k(U_k, P B A) = 0$ (`subspaceAlignment_leftProjectedUpdate`).
  - Explicit $\mathrm{Fin}\ 2$ witnesses showing that one-sided projection does not in general preserve top-$k$ singular triples (`one_sided_projection_not_preserving_singular_triple`) and resolving a left/right vector index slip in the prose following Proposition 1 (`one_sided_left_singular_vector_counterexample`; see `## Formalization Notes`).
  - Top-$k$ and orthogonal remainder SVD partition $W_0 = U_k \Sigma_k V_k^\top + U_\perp \Sigma_\perp V_\perp^\top$ (`eq_top_add_rem_of_isOrderedThinSVD`).
  - Double-sided OPLoRA update $\Delta W = P_L B A P_R$ (`oploraUpdate`) and **Proposition 2**: annihilation identities $\Delta W V_k = 0$ and $\Delta W^\top U_k = 0$ (`oploraUpdate_mul_right`, `oploraUpdate_transpose_mul_left`), preservation of every top-$k$ singular triple $W' v_i = \sigma_i u_i$ and $(W')^\top u_i = \sigma_i v_i$ (`oplora_preserves_right_singular_vector`, `oplora_preserves_left_singular_vector`, `oplora_preserves_top_singular_triples_of_isOrderedThinSVD`), projected core invariance $U_k^\top W' V_k = \Sigma_k$ (`oplora_preserves_projected_core`, `oplora_preserves_singular_triples_iff`), vanishing subspace interference $\rho_k(U_k, P_L B A P_R) = 0$ (`subspaceAlignment_oploraUpdate`), and sequential low-rank evaluation (`oploraUpdate_mulVec_factored`).

### Out of Scope
- Empirical fine-tuning experiments, benchmark tables, training hyperparameters, and truncated SVD runtime measurements (Section *Experiments*, Tables 1–6, Figure 2, and Supplementary Sections *Experiment Details* and *Low-Rank SVD*).

## Module Map

| Source Section (`arXiv:2510.13003v2`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 3.2 (*Understanding and Quantifying Forgetting in LoRA*) | `Papers.arxiv_2510_13003.Projectors` | `colProjector`, `orthComplementProjector`, `update_orth_decomp`, `frobenius_norm_sq_decomp`, `subspaceAlignment`, `subspaceAlignment_nonneg`, `subspaceAlignment_le_one` |
| Section *Preliminaries: Low-Rank Adaptation (LoRA)* | `Papers.arxiv_2510_13003.OPLoRA` | `loraUpdate`, `loraForward_eq`, `loraUpdate_zero_left` |
| Section *Preserving Pre-trained Knowledge via Orthogonal Projection* (Proposition 1 & remark) | `Papers.arxiv_2510_13003.OPLoRA` | `leftProjectedUpdate`, `leftProjectedUpdate_mulVec_orth`, `leftProjectedUpdate_dotProduct_col`, `subspaceAlignment_leftProjectedUpdate`, `one_sided_left_singular_vector_counterexample`, `one_sided_projection_not_preserving_singular_triple` |
| Section *Preserving Pre-trained Knowledge via Orthogonal Projection* (Proposition 2 & Our Method) | `Papers.arxiv_2510_13003.OPLoRA` | `topLeftSingularMatrix`, `topRightSingularMatrix`, `eq_top_add_rem_of_isOrderedThinSVD`, `oploraUpdate`, `oplora_preserves_right_singular_vector`, `oplora_preserves_left_singular_vector`, `oplora_preserves_projected_core`, `oplora_preserves_singular_triples_iff`, `oplora_preserves_top_singular_triples_of_isOrderedThinSVD`, `subspaceAlignment_oploraUpdate` |
| Supplementary Section *Computational Efficiency* | `Papers.arxiv_2510_13003.OPLoRA` | `oploraUpdate_mulVec_factored` |
| Umbrella export | `Papers.arxiv_2510_13003` | Re-exports `Projectors` and `OPLoRA` |

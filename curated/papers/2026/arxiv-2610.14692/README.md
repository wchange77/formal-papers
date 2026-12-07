# Diagonalization of Skew-Hermitian Dual Quaternion Matrices and $\phi$-Hermitian Dual Quaternion Matrices (`arXiv:2610.14692`)

## Source & Attribution

- **Title**: *Diagonalization of skew-Hermitian dual quaternion matrices and $\phi$-Hermitian dual quaternion matrices*
- **Author(s)**: Cailing Yao, Bingzhe Hou
- **Copyright**: Copyright © 2026 Cailing Yao, Bingzhe Hou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.14692 (`arXiv:2610.14692`); arXiv math.RA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
- **Top-level Lean module**: [`Papers.arxiv_2610_14692`](Papers/arxiv_2610_14692/)
- **Namespace**: `Papers.arxiv_2610_14692`

## Overview and Scope

This formalization covers all definitions, lemmas, propositions, remarks, and main theorems from Sections 2–4 of `arXiv:2610.14692`, proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Unitary diagonalization of skew-Hermitian dual quaternion matrices (Section 3, Theorem 3.8 )**: Every skew-Hermitian dual quaternion matrix $A = A_{st} + A_{\mathcal{I}}\varepsilon \in \mathbb{DQ}^{n \times n}$ ($A^* = -A$) is unitarily equivalent ($W A W^* = \Sigma$) to a dual-purely-imaginary diagonal matrix
   $$\Sigma = \mathrm{diag}\bigl(r_1 \boldsymbol{i} + R_{11}\boldsymbol{i}\varepsilon, \dots, r_r \boldsymbol{i} + R_{rk_r}\boldsymbol{i}\varepsilon\bigr)$$
   with $0 \le r_1 < \dots < r_r$, $R_{i1} \le \dots \le R_{ik_i}$, and $\sum_{i=1}^r k_i = n$, and every diagonal entry of $\Sigma$ is a right eigenvalue of $A$.
2. **Generalized Autonne–Takagi factorization of $\phi$-Hermitian dual quaternion matrices (Section 4, Theorem 4.15 & Remark 4.16)**: For every unit quaternion $\phi \in \mathbb{S}^3$ and every $\phi$-Hermitian dual quaternion matrix $A \in \mathbb{DQ}^{n \times n}$ ($\overline{A}^\phi = A^*$), there exist a unitary dual quaternion matrix $W \in \mathbb{DQ}^{n \times n}$ and a real-dual diagonal matrix $\Lambda$ with strictly increasing primal parts $r_1 < \dots < r_r$ and nondecreasing infinitesimal parts $R_{i1} \le \dots \le R_{im_i}$ such that $W A W^{*\phi} = \Lambda$. When $\phi \in \mathbb{S}$ (pure imaginary unit quaternion), the primal diagonal entries satisfy $0 \le r_1 < \dots < r_r$.

## Module Mapping

| Source Section / Statement | Lean Module | Key Declarations |
|---|---|---|
| Sections 2–3, Lemmas 3.1–3.7 | [`Preliminaries.lean`](Papers/arxiv_2610_14692/Preliminaries.lean) | `unitQuatSphere`, `unitPureImagQuatSphere`, `nonrealNonpureUnitQuatSphere`, `unitQuatSphere_trichotomy`, `isSymm_iff_quatJ_smul_skewHermitian` (Lemma 3.1), `exists_quatUnitary_skewHermitian_blockDiag` (Lemma 3.2), `exists_complexUnitary_autonneTakagi` (Lemma 3.3), `complexMatToQuat_mul_quatJ_eq_quatJ_mul_map_star` (Lemma 3.4), `exists_quatUnitary_conj_eq_iff_re_eq_and_norm_eq` (Lemma 3.5), `exists_dualQuatUnitary_conj_mem_dualComplex` (Lemma 3.6), `mem_unitary_dualQuat_iff` (Lemma 3.7) |
| Section 3, Theorem 3.8 | [`SkewHermitian.lean`](Papers/arxiv_2610_14692/SkewHermitian.lean) | `exists_dualQuatUnitary_skewHermitian_diag`, `skewHermitian_diag_isRightEigenpair` |
| Section 4, Definitions 4.1, 4.3, 4.5, 4.10; Remark 4.4; Lemmas 4.2, 4.8, 4.11, 4.12, 4.13 | [`PhiConjugation.lean`](Papers/arxiv_2610_14692/PhiConjugation.lean) | `phiConj`, `phiConjTranspose`, `IsPhiHermitian`, `isPhiHermitian_iff_eq_phiConjTranspose`, `IsUnitaryPhiCongruent`, `isUnitaryPhiCongruent_equivalence`, `isPhiHermitian_iff_mul_skewHermitian`, `complexSubfieldMatrices`, `mem_complexSubfieldMatrices_of_isQuatPhiHermitian`, `isHermitian_of_isQuatPhiHermitian`, `exists_unitary_complexSubfieldMatrices_phiCongruence` |
| Section 4, Lemma 4.6, Propositions 4.7, 4.9, 4.14, Theorem 4.15, Remark 4.16 | [`PhiHermitian.lean`](Papers/arxiv_2610_14692/PhiHermitian.lean) | `exists_dualQuatUnitary_hermitian_blockDiag`, `exists_dualQuatUnitary_phiCongruence_one_or_neg_one`, `exists_dualQuatUnitary_phiCongruence_unitPureImag`, `exists_dualQuatUnitary_phiCongruence_nonrealNonpure`, `exists_dualQuatUnitary_phiCongruence_diag`, `exists_dualQuatUnitary_phiCongruence_nonneg_of_mem_unitPureImag` |

## Shared Mathematical Foundations

Supporting general results are established in `PaperLib`:

- [`PaperLib.Analysis.Matrix.AutonneTakagi`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Matrix/AutonneTakagi.lean): complex Autonne–Takagi unitary congruence factorization (`Matrix.IsSymm.exists_unitaryGroup_transpose_mul_mul_eq_diagonal`) and ordered unitary diagonalization of complex skew-Hermitian matrices (`Matrix.exists_unitaryGroup_mul_mul_conjTranspose_eq_diagonal_I_monotone`).
- [`PaperLib.LinearAlgebra.Quaternion.DualSpectral`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/Quaternion/DualSpectral.lean): dual-number lexicographic order, dual-quaternion right-eigenpair characterization (`Matrix.IsDualQuatRightEigenpair`), monotone block partitions (`Fin.exists_monotone_blockPartition`), dual-complex and dual-quaternion Hermitian spectral theorems (`Matrix.IsHermitian.exists_unitary_conjTranspose_mul_mul_eq_diagonal_dualQuat`), and complex subfields $\mathbb{C}_{I_\phi} \subseteq \mathbb{H}$ (`Quaternion.complexSubfieldHom`).

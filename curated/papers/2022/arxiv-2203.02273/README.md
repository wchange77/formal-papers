# Eigenvector-Eigenvalue Identity for Quaternion Matrices (`arXiv:2203.02273`)

This directory contains a Lean 4 formalization of Yuchao He, Mengda Wu, and Yonghui Xia, *The eigenvector-eigenvalue identity for the quaternion matrix with its algorithm and computer program* (`arXiv:2203.02273`), proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) strictly inside `namespace Papers.arxiv_2203_02273`.

## Source & Attribution

- **Title**: *The eigenvector-eigenvalue identity for the quaternion matrix with its algorithm and computer program*
- **Author(s)**: Yuchao He, Mengda Wu, Yonghui Xia
- **Copyright**: Copyright © 2022 Yuchao He, Mengda Wu, Yonghui Xia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.02273 (`arXiv:2203.02273`); arXiv math.RA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: All mathematical definitions, lemmas, propositions, theorems, corollaries, and worked examples from Sections 2, 3.1, 3.2, and 4 of `main.tex` are formalized. Five statement discrepancies present in the preprint are verified by counterexample theorems and resolved via sharp repaired formulations documented in [Formalization Notes](#formalization-notes).
- **Software and open problem**: The MATLAB code listing in Section 4 (`main.tex`, lines 445–514) is an executable numerical script rather than a formal mathematical theorem; all mathematical theorems underlying the algorithm (properties of the $4n \times 4n$ real block embedding $\Phi$, Theorem 4.1 on characteristic polynomials and multiplicity $4$, Theorem 3.2, and Equation (3.10)) are proved. Section 5 (`main.tex`, lines 516–519) states the eigenvector-eigenvalue identity for left eigenvalues as an open problem.

## Modules

| Module | Summary |
| :--- | :--- |
| [../arxiv_2203_02273.lean](Papers/arxiv_2203_02273/) | Root export module for `Papers.arxiv_2203_02273` |
| [QuaternionEmbedding.lean](Papers/arxiv_2203_02273/QuaternionEmbedding.lean) | Real $4n \times 4n$ block embedding $\Phi$ (`phiMatrix`) and vector embedding `psiVec` (Section 4) |
| [Spectral.lean](Papers/arxiv_2203_02273/Spectral.lean) | Quaternion Hermitian spectral theorem (Lemmas 2.3–2.4) and $\Phi(A)$ eigenvalue multiplicity-$4$ correspondence (Theorem 4.1) |
| [QuaternionDet.lean](Papers/arxiv_2203_02273/QuaternionDet.lean) | Chen's quaternion determinant `qdet` (Definition 2.1) and Hermitian closed-walk identities |
| [QuaternionDetProps.lean](Papers/arxiv_2203_02273/QuaternionDetProps.lean) | Reality (`qdet_isReal_of_isHermitian`) and permutation similarity invariance (`qdet_permMatrix_conj`) |
| [QuaternionDetTransvection.lean](Papers/arxiv_2203_02273/QuaternionDetTransvection.lean) | Elementary column-transvection congruence invariance (Lemma 2.6, `qdet_conj_transvection`) |
| [QuaternionDetEigen.lean](Papers/arxiv_2203_02273/QuaternionDetEigen.lean) | Unitary congruence invariance (`qdet_conj_unitary`) and determinant-eigenvalue product (Lemma 2.5) |
| [InvariantFactors.lean](Papers/arxiv_2203_02273/InvariantFactors.lean) | Invariant factors of $\lambda E - A$ and determinant evaluation at $0$ (Lemma 2.2) |
| [CauchyBinet.lean](Papers/arxiv_2203_02273/CauchyBinet.lean) | Unitary last-column completion (`exists_unitary_lastCol_eq`) and quaternionic Cauchy–Binet formula (Theorem 3.1) |
| [EigenvectorEigenvalue.lean](Papers/arxiv_2203_02273/EigenvectorEigenvalue.lean) | Eigenvector-eigenvalue identity (Theorem 3.2), Corollaries 3.3–3.4, Example 3.1 |
| [RowAdjugate.lean](Papers/arxiv_2203_02273/RowAdjugate.lean) | Row expansion `rowExpansion` (Definition 3.6), Example 3.2, literal `paperQadj` (Definition 3.7), and $3 \times 3$ counterexample |
| [AdjugateAndExamples.lean](Papers/arxiv_2203_02273/AdjugateAndExamples.lean) | Repaired spectral adjugate `qadj`, Lemma 3.8, Theorem 3.9, Corollary 3.10, Equations (3.9)–(3.10), Example 3.3 |
| [Formalization Notes](#formalization-notes) | Statement discrepancies, counterexample theorems, and repaired formulations |

## Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2203_02273` |
| :--- | :--- |
| Definition 2.1 (L177–199) | `qdet`, `permTerm`, `cycleProd` (`QuaternionDet.lean`) |
| Lemma 2.2 (L201–204) | `exists_invariantFactors_charMatrix`, `exists_invariantFactors_charMatrix_split` (`InvariantFactors.lean`) |
| Lemma 2.3 (L205–206) | `exists_real_of_isRightEigenpair`, `exists_orthonormal_rightEigenpairs` (`Spectral.lean`) |
| Lemma 2.4 (L207–211) | `exists_unitary_conjTranspose_mul_mul_eq_diagonal` (`Spectral.lean`) |
| Lemma 2.5 (L212–213) | `qdet_eq_prod_of_unitary_diag`, `qdet_eq_prod_quatHermitianEigenvalues`, `qdet_eq_prod_of_orthonormal_rightEigenpairs` (`QuaternionDetEigen.lean`) |
| Lemma 2.6 (L214–217) | `qdet_conj_transvection` (`QuaternionDetTransvection.lean`) |
| Theorem 3.1 (L224–239) | `qdet_cauchy_binet`, `qdet_cauchy_binet_quatHermitianEigenvalues` (`CauchyBinet.lean`) |
| Theorem 3.2 (L241–256) | `eigenvectorEigenvalueIdentity`, `eigenvectorEigenvalueIdentity_quatHermitianEigenvalues`, `eei_literal_upper_bound_counterexample` (`EigenvectorEigenvalue.lean`) |
| Corollary 3.3 (L257–258) | `submatrix_has_eigenvalue_of_eigenvector_zero` (`EigenvectorEigenvalue.lean`) |
| Corollary 3.4 (L259–264) | `exists_rightEigenvalue_and_eei_of_real_leftEigenpair`, `exists_real_leftEigenpair_of_rightEigenpair` (`EigenvectorEigenvalue.lean`) |
| Example 3.1 (L270–291) | `example35Matrix`, `example35_eei_verify`, `example35_inverted_fraction_counterexample` (`EigenvectorEigenvalue.lean`) |
| Definition 3.6 (L308–319) | `rowExpansion`, `rowPermTerm`, `rowCycleProd` (`RowAdjugate.lean`) |
| Example 3.2 (L321–330) | `example37_rowPermTerms` (`RowAdjugate.lean`) |
| Definition 3.7 (L331–343) | `naturalSubmatrix`, `paperQadjWith`, `paperQadj`, `paperQadj_three_counterexample` (`RowAdjugate.lean`); `paperQadj_eq_qadj_two`, `qadj` (`AdjugateAndExamples.lean`) |
| Lemma 3.8 (L344–349) | `qadj_mul_self`, `mul_qadj_self` (`AdjugateAndExamples.lean`) |
| Theorem 3.9 (L351–368) | `qadj_shift_eq_sum`, `qadj_eigenvalue_mul_one_sub`, `qadj_quatHermitianEigenvalues_mul_one_sub` (`AdjugateAndExamples.lean`) |
| Corollary 3.10 (L370–373) | `qadj_map_ofComplex`, `complex_adjugate_eigenvalue_identity` (`AdjugateAndExamples.lean`) |
| Equations (3.9)–(3.10) (L375–393) | `qadj_diag_entry`, `qadj_offDiag_entry`, `eq310_missing_conjugate_counterexample`, `exists_positive_real_entry_eigenvector`, `eigenvector_reconstruct_of_qadj` (`AdjugateAndExamples.lean`) |
| Example 3.3 (L395–402) | `example312_verify` (`AdjugateAndExamples.lean`) |
| Section 4 embedding & (i)–(iii) (L415–425) | `quatBlockPhi`, `phiMatrix`, `phiMatrix_smul`, `phiMatrix_add`, `phiMatrix_mul` (`QuaternionEmbedding.lean`); `phiMatrix_quat_smul_not_real_smul` (`AdjugateAndExamples.lean`) |
| Theorem 4.1 (L426–442) | `charpoly_phiMatrix`, `rootMultiplicity_charpoly_phiMatrix`, `exists_rightEigenvector_iff_exists_phiMatrix_eigenvector` (`Spectral.lean`) |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2203_02273
lake exe axioms --module Papers.arxiv_2203_02273
```

## Formalization Notes

This section records localized statement discrepancies encountered when formalizing Yuchao He, Mengda Wu, and Yonghui Xia, *The eigenvector-eigenvalue identity for the quaternion matrix with its algorithm and computer program* (`arXiv:2203.02273`, `main.tex`). All counterexamples and repaired formulations below are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2203_02273`.

### 1. Product upper bound `n - 1` in the eigenvector-eigenvalue identity

- **Source location**: `main.tex:101` (Abstract), `main.tex:120` (Eq. `(1.1)`), `main.tex:245` (Theorem 3.2), and `main.tex:260` (Corollary 3.4).
- **Discrepancy**: The displayed left-hand product is printed as
  $$\lvert v_{i,j} \rvert^2 \prod_{k=1;\, k \ne i}^{n-1} (\lambda_i(A) - \lambda_k(A)),$$
  with upper limit $n - 1$ rather than $n$ (whereas Eq. `(3.3)` in `main.tex:248` and the Section 4 algorithm `main.tex:487–490` use all $n - 1$ factors $k \in \{1, \dots, n\} \setminus \{i\}$). When $i < n$, omitting $k = n$ leaves an extra factor $\lambda_i(A) - \lambda_n(A)$ missing from the left-hand side.
- **Counterexample theorem**: `Papers.arxiv_2203_02273.eei_literal_upper_bound_counterexample` (`EigenvectorEigenvalue.lean`) exhibits $A = \mathrm{diag}(1, 2)$ with $i = 1, j = 1$ (zero-indexed `0`), where the literal upper limit $n - 1 = 1$ produces an empty left-hand product equal to $1$, whereas the right-hand side is $\lambda_0(A) - \lambda_0(M_0) = 1 - 2 = -1$.
- **Repaired formalization**: `eigenvectorEigenvalueIdentity`, `eigenvectorEigenvalueIdentity_quatHermitianEigenvalues`, `submatrix_has_eigenvalue_of_eigenvector_zero`, and `exists_rightEigenvalue_and_eei_of_real_leftEigenpair` quantify over `Finset.univ.erase i`, i.e., all $k \in \{1, \dots, n\} \setminus \{i\}$.

### 2. Inverted intermediate fractions in Example 3.1

- **Source location**: `main.tex:286, 288` (Example 3.1).
- **Discrepancy**: The displayed computation writes
  $$\lvert v_1 \rvert^2 = \frac{\lambda_1 - \lambda_2}{\lambda_1 - \lambda(M_1)} = \frac{\sqrt{13}+13}{26}, \qquad \lvert v_2 \rvert^2 = \frac{\lambda_1 - \lambda_2}{\lambda_1 - \lambda(M_2)} = \frac{13-\sqrt{13}}{26},$$
  inverting the numerator and denominator of the eigenvector-eigenvalue identity ratios (note that in Example 3.1, $M_1 = (2)$ and $M_2 = (3)$, so $\lambda_1 - \lambda(M_1) = \frac{1 + \sqrt{13}}{2}$ and $\lambda_1 - \lambda(M_2) = \frac{-1 + \sqrt{13}}{2}$).
- **Counterexample theorem**: `Papers.arxiv_2203_02273.example35_inverted_fraction_counterexample` (`EigenvectorEigenvalue.lean`) proves $(\lambda_1 - \lambda_2) / (\lambda_1 - 2) \ne (\sqrt{13} + 13) / 26$ and $(\lambda_1 - \lambda_2) / (\lambda_1 - 3) \ne (13 - \sqrt{13}) / 26$.
- **Repaired formalization**: `example35_eei_verify` (`EigenvectorEigenvalue.lean`) verifies the true ratios $(\lambda_1 - 2)/(\lambda_1 - \lambda_2) = (\sqrt{13}+13)/26$ and $(\lambda_1 - 3)/(\lambda_1 - \lambda_2) = (13 - \sqrt{13})/26$ together with $|v_1|^2$ and $|v_2|^2$.

### 3. Row-expansion quaternionic adjugate (Definition 3.7) for order $n \ge 3$

- **Source location**: `main.tex:331–343` (Definition 3.7), `main.tex:344–349` (Lemma 3.8), and `main.tex:351–356` (Theorem 3.9).
- **Discrepancy**: Definition 3.7 defines $\mathrm{qadj}(A)$ entrywise via signed row expansions $\pm |A_{ji}|^{row}$ of $(n - 1) \times (n - 1)$ natural submatrices with rows $j - 2, 1, \dots, j - 1$ rearranged. While this agrees with the adjugate for $n = 2$ (`paperQadj_eq_qadj_two` in `AdjugateAndExamples.lean`), for $n \ge 3$ the off-diagonal sign pattern and non-commutativity cause Definition 3.7 to violate Lemma 3.8 ($\mathrm{qadj}(A) A = A\,\mathrm{qadj}(A) = (\det A) E_n$) and Theorem 3.9 ($\mathrm{qadj}(\lambda_i E_n - A) = \prod_{k \ne i}(\lambda_i - \lambda_k) v_i v_i^*$) regardless of which row permutation is used in the $(n - 1) \times (n - 1)$ submatrices.
- **Counterexample theorem**: On the $3 \times 3$ quaternion Hermitian matrix
  $$A = \begin{pmatrix} 0 & \mathbf{i} & \mathbf{j} \\ -\mathbf{i} & 0 & \mathbf{k} \\ -\mathbf{j} & -\mathbf{k} & 0 \end{pmatrix}$$
  (`counterexample3Matrix`, having $\det A = -2$ proved in `qdet_counterexample3Matrix`), `Papers.arxiv_2203_02273.paperQadj_three_counterexample` (`RowAdjugate.lean`) proves that for **every** choice of $2 \times 2$ minor row permutation `rowPerm`, `(counterexample3Matrix * paperQadjWith rowPerm counterexample3Matrix) 2 2 = 2` (whereas $(\det A) E_{3,3} = -2$), and `paperQadjWith rowPerm ((-2) E_3 - A)` cannot equal $c \, v v^*$ for any $c \in \mathbb{R}$ and $(-2)$-eigenvector $v$.
- **Repaired formalization**: `qadj` (`AdjugateAndExamples.lean`) defines the basis-independent quaternionic adjugate for any quaternion Hermitian matrix via the divided characteristic polynomial $q_A(X) = (p_A(X) - p_A(0))/X$ evaluated at $A$, scaled by $(-1)^{n-1}$ (equivalently $U\,\mathrm{diag}(\prod_{k \ne j} \lambda_k)\,U^*$ in any unitary eigenbasis). This coincides with `paperQadj` for $n = 2$ (`paperQadj_eq_qadj_two`) and establishes Lemma 3.8 (`qadj_mul_self`, `mul_qadj_self`), Theorem 3.9 (`qadj_eigenvalue_mul_one_sub`), Corollary 3.10 (`qadj_map_ofComplex`, `complex_adjugate_eigenvalue_identity`), Equations (3.9)–(3.10), and Example 3.3 (`example312_verify`) for all $n$.

### 4. Missing conjugate bar in Equation (3.9)

- **Source location**: `main.tex:378` (Equation (3.9)).
- **Discrepancy**: The off-diagonal component equation is printed as
  $$-|(\lambda_i(A) E_n - A)_{qp}|^{row} = \prod_{k=1;\, k \ne i}^n (\lambda_i(A) - \lambda_k(A)) v_{ip} v_{iq} \quad (p \ne q),$$
  omitting the quaternion conjugate bar on $v_{iq}$ (whereas Eq. (3.10) on `main.tex:391` restores the conjugate $\overline{|(\lambda_i E_n - A)_{jm}|^{row}}$). Since $\mathrm{qadj}(\lambda_i E_n - A)$ equals $\prod_{k \ne i}(\lambda_i - \lambda_k) v_i v_i^*$, its $(p, q)$-entry is $\prod_{k \ne i}(\lambda_i - \lambda_k) v_{ip} \overline{v_{iq}}$.
- **Counterexample theorem**: `Papers.arxiv_2203_02273.eq310_missing_conjugate_counterexample` (`AdjugateAndExamples.lean`) proves on $A = \begin{pmatrix} 1 & -\mathbf{i} \\ \mathbf{i} & 1 \end{pmatrix}$ with $v_0 = \frac{1}{\sqrt{2}}(1, \mathbf{i})^T$ that $\mathrm{qadj}(2 E_2 - A)_{0,1} = -\mathbf{i} \ne \mathbf{i} = (2 - 0) v_{0,0} v_{0,1}$.
- **Repaired formalization**: `qadj_offDiag_entry` and `eigenvector_reconstruct_of_qadj` (`AdjugateAndExamples.lean`) include `star (v i q)` (i.e., $\overline{v_{iq}}$).

### 5. Scalar domain in Section 4, item (i)

- **Source location**: `main.tex:420–421` (Section 4, item (i)).
- **Discrepancy**: Item (i) states $\Phi(m A) = m \Phi(A)$ for any $m \in \mathbb{Q}$ (quaternion division ring). However, $\Phi(A) \in \mathbb{R}^{4n \times 4n}$ is a real matrix, so scalar homogeneity $\Phi(m A) = m \Phi(A)$ holds for real scalars $m \in \mathbb{R}$ (while for general quaternion scalars $m \in \mathbb{Q}$, left multiplication obeys $\Phi(m A) = \Phi(m E_n) \Phi(A)$ by item (iii)).
- **Counterexample theorem**: `Papers.arxiv_2203_02273.phiMatrix_quat_smul_not_real_smul` (`AdjugateAndExamples.lean`) proves for $m = \mathbf{i}$ and $A = E_1$ that $\Phi(m A) \ne r \Phi(A)$ for every real $r \in \mathbb{R}$.
- **Repaired formalization**: `phiMatrix_smul` (`QuaternionEmbedding.lean`) proves $\Phi(r A) = r \Phi(A)$ for $r \in \mathbb{R}$, and `phiMatrix_mul` proves $\Phi(A B) = \Phi(A) \Phi(B)$.

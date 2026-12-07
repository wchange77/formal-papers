# Eigenvalues and Singular Values of Dual Quaternion Matrices (`arXiv:2111.12211`)

Lean 4 formalization of Liqun Qi and Ziyan Luo, *Eigenvalues and Singular Values of Dual Quaternion Matrices* (`arXiv:2111.12211`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Eigenvalues and Singular Values of Dual Quaternion Matrices*
- **Author(s)**: Liqun Qi, Ziyan Luo
- **Copyright**: Copyright © 2021 Liqun Qi, Ziyan Luo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.12211 (`arXiv:2111.12211`); arXiv math.RA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Faithfulness

Every compiled theorem, proposition, and corollary in Sections 2–6 of `main.tex` is formalized in `namespace Papers.arxiv_2111_12211` on canonical carriers (`ℝ[ε]`, `ℍ[ℝ]`, `ℍ[ℝ[ε]]`, `Matrix`, `Matrix.IsHermitian`, `unitary`, `DualNumber.leLex`, `Matrix.rectDiagonal`, `Matrix.divRingRank`) under standard Lean axioms. In Section 3, Lean declaration names follow the LaTeX `\label` suffixes (`t3.1`–`t3.3`, `p3.4`), whereas compiled LaTeX numbering is shifted by `+1` because `` compiles as Proposition 3.1 (so ``–`` compile as Theorems 3.2–3.4 and `` compiles as Proposition 3.5); similarly, in Section 4, `thm_4_4` (``) compiles as Theorem 4.2.

Two local source-paper discrepancies (Theorem 2.1(2) and the Section 5 non-Hermitian square-root remark for $I_n \epsilon$) are formalized with explicit counterexamples and sharp repairs; see [Formalization Notes](#formalization-notes). Note also that Section 2.1 (`main.tex:124`) contains a minor wording slip swapping $q_{st} = 0$ and $q_{st} \neq 0$ in the prose definition of appreciable vs. infinitesimal dual numbers; Section 2.4 (`main.tex:285`) and all subsequent sections use $q_{st} \neq 0$ for appreciable and $q_{st} = 0$ for infinitesimal, which this formalization follows.

## Module Map

| Module | Paper Section | Key Declarations |
| --- | --- | --- |
| `Papers/arxiv_2111_12211/Defs.lean` | Sections 2–3 | `IsAppreciableDual`, `IsInfinitesimalDual`, `dualInv`, `dualSqrt`, `IsQuatPosSemidef`, `IsQuatPosDef`, `IsDualQuatPosSemidef`, `IsDualQuatPosDef`, `IsPartiallyUnitary`, `IsDualQuatEigenpair`, `IsPerfectHermitian` |
| `Papers/arxiv_2111_12211/QuaternionMatrices.lean` | Section 2 | `thm_2_1_part1`, `thm_2_1_part2_counterexample`, `thm_2_1_part2_repaired`, `thm_2_1_part3`, `thm_2_1_part4`, `thm_2_1_part5`, `thm_2_1_part6`, `prop_2_2` |
| `Papers/arxiv_2111_12211/Eigenvalues.lean` | Section 3 (Prop 3.1, Thms 3.2–3.4, Prop 3.5) | `prop_3_1` (Prop 3.1, ``), `thm_3_1` (Thm 3.2, ``), `thm_3_2_isDualNumber_and_formula`, `thm_3_2_at_most_n_eigenvalues`, `thm_3_2_posSemidef`, `thm_3_2_posDef` (Thm 3.3, ``), `thm_3_3_simple`, `thm_3_3_all_simple` (Thm 3.4, ``), `prop_3_4`, `prop_3_4_same_standard_part_not_orthogonal` (Prop 3.5, ``) |
| `Papers/arxiv_2111_12211/UnitaryDecomposition.lean` | Section 4 (Thms 4.1–4.2) | `sylvester_block_elimination`, `dualQuat_hermitian_diagonal_unique`, `thm_4_1`, `hermitianEigenvalues`, `thm_4_1_block_form`, `thm_4_4` (Thm 4.2, ``) |
| `Papers/arxiv_2111_12211/PerfectHermitian.lean` | Section 5 | `isDualQuatPosSemidef_epsIdentity`, `hermitian_mul_self_ne_epsIdentity`, `not_isPerfectHermitian_epsIdentity`, `epsIdentity_two_eq_sq_nonhermitian`, `thm_5_1`, `thm_5_1_block_form`, `cor_5_2` |
| `Papers/arxiv_2111_12211/SingularValues.lean` | Section 6 | `le_of_isPartiallyUnitary`, `exists_unitary_ext_partiallyUnitary`, `dualQuat_svd_unique`, `thm_6_1`, `dualQuatSingularValues`, `dualQuatAppreciableRank`, `dualQuatRank`, `prop_6_2`, `prop_6_3` |
| `Papers/arxiv_2111_12211.lean` | Umbrella | Re-exports all six modules |

## Formalization Notes

Source: Liqun Qi and Ziyan Luo, *Eigenvalues and Singular Values of Dual Quaternion Matrices*, `arXiv:2111.12211` (`main.tex`).

Two local claims in the compiled source are false as literally stated and are formalized with both counterexamples and sharp repairs under standard Lean axioms.

### 1. Theorem 2.1(2) — Conjugate Right Eigenvector (`main.tex:235`, `arXiv:2111.12211`)

- **Compiled statement**: "If $\lambda \in \mathbb{C}$ is a right eigenvalue of $A$, then $\bar{\lambda}$ is also a right eigenvalue of $A$ with the same right eigenvectors."
- **Counterexample**: False for every non-real $\lambda \in \mathbb{C}$. For $n = 1$, $A = [\mathbf{i}] \in \mathbb{H}^{1 \times 1}$, $\lambda = \mathbf{i}$, and $\mathbf{x} = [1]$, we have $A\mathbf{x} = \mathbf{x}\mathbf{i}$ whereas $A\mathbf{x} = [\mathbf{i}] \neq [-\mathbf{i}] = \mathbf{x}\bar{\mathbf{i}}$. Formalized in `Papers.arxiv_2111_12211.thm_2_1_part2_counterexample` (`Papers/arxiv_2111_12211/QuaternionMatrices.lean`).
- **Sharp repair**: If $A\mathbf{x} = \mathbf{x}\lambda$ with $\lambda \in \mathbb{C}$ and $\mathbf{x} \neq 0$, then $\bar{\lambda} = \mathbf{j}^{-1}\lambda\mathbf{j}$ is a right eigenvalue of $A$ with right eigenvector $\mathbf{x}\mathbf{j}$. Formalized in `Papers.arxiv_2111_12211.thm_2_1_part2_repaired`. No downstream proof relies on the erroneous "same eigenvector" clause.

### 2. Section 5 Square-Root Remark for $I_n \epsilon$ (`main.tex:563–564`, `arXiv:2111.12211`)

- **Compiled statement**: "Let $M = I_n \epsilon$, where $I_n$ is the $n \times n$ identity matrix. One cannot find $L \in \mathbb{DQ}^{n \times n}$ such that $M = L^2$."
- **Counterexample**: Without the requirement that $L$ be Hermitian, this fails for $n \ge 2$. Taking the non-Hermitian $2 \times 2$ dual quaternion matrix $L = E_{01} + E_{10}\epsilon$, we have $L^2 = E_{01}^2 + (E_{01}E_{10} + E_{10}E_{01})\epsilon = I_2 \epsilon$. Formalized in `Papers.arxiv_2111_12211.epsIdentity_two_eq_sq_nonhermitian` (`Papers/arxiv_2111_12211/PerfectHermitian.lean`).
- **Sharp repair**: For every $n \ge 1$ and every *Hermitian* dual quaternion matrix $L \in \mathbb{DQ}^{n \times n}$, $L^2 \neq I_n \epsilon$ (`Papers.arxiv_2111_12211.hermitian_mul_self_ne_epsIdentity`). Since the definition of a perfect Hermitian matrix requires a positive semidefinite Hermitian square root $L$, this suffices to establish that $I_n \epsilon$ is positive semidefinite Hermitian (`isDualQuatPosSemidef_epsIdentity`) yet not perfect Hermitian (`not_isPerfectHermitian_epsIdentity`).

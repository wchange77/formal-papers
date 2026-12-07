# Specific Solutions and Relative Forward-Error Bounds for the Reduced Biquaternion LSE Problem

Lean 4 formalization of the algebraic theory, algorithms, and perturbation analysis in **Sk. Safique Ahmad and Neha Bhadala**, *On the specific solutions of reduced biquaternion equality constrained least squares problem and their relative forward error bound* (`arXiv:2412.11059`).

## Formalization Notes

The following minor statement discrepancies were noted in the compiled LaTeX source (`RBLSE_Revision_cleaned.tex`) of Sk. Safique Ahmad and Neha Bhadala, *On the specific solutions of reduced biquaternion equality constrained least squares problem and their relative forward error bound* (`arXiv:2412.11059v2`, 2025-05-02). Making these hypotheses explicit preserves the main perturbation results of the paper.

### 1. Stacked Full Column Rank Hypothesis in the Relative Forward-Error Perturbation Bounds (Theorems 3.2 and 4.2)

- **Source location**: `arXiv:2412.11059v2`, Section 3, Theorem 3.2 (Eq. (27)) and Section 4, Theorem 4.2 (Eq. (44)).
- **Note**: Sections 3 and 4 state the dimension assumption $m \ge n + d$ and full row rank $\mathrm{rank}(C^R_c) = 4p$ (resp. $\mathrm{rank}(C^C_c) = 2p$), and then derive the first-order relative forward-error bounds (27) and (44) by applying Equation (4.11) of Cox and Higham (1999), *Accuracy and stability of the null space method for solving the equality constrained least squares problem*, *BIT Numerical Mathematics* 39(1):34–50. In Cox and Higham (1999, Section 2), Equation (4.11) requires the additional standing assumption that the stacked matrix $[C^T, A^T]^T$ (resp. $[C^H, A^H]^H$) has full column rank $n$, which ensures uniqueness of the LSE solution and local rank stability of $(A P)^{\dagger}$ under perturbations. Without $\mathrm{rank}([C^R_c; A^R_c]) = n$ (resp. $\mathrm{rank}([C^C_c; A^C_c]) = n$), the hypotheses $m \ge n + d$ and full row rank of $C^R_c$ / $C^C_c$ can leave a nontrivial joint kernel $\ker(C^R_c) \cap \ker(A^R_c) \neq \{0\}$, allowing an $O(\varepsilon)$ perturbation of $A$ to shift the minimum-norm solution by $\Theta(\varepsilon^{-1})$ as $\varepsilon \to 0^+$.
- **Lean witnesses**:
  - `Papers.arxiv_2412_11059.real_rblse_perturbation_counterexample` (`Papers/arxiv_2412_11059/RealSolution.lean`) constructs concrete reduced-biquaternion matrices $A \in \mathbb{Q}_{\mathbb{R}}^{7 \times 6}$, $B \in \mathbb{Q}_{\mathbb{R}}^{7 \times 1}$, $C \in \mathbb{Q}_{\mathbb{R}}^{1 \times 6}$, $D \in \mathbb{Q}_{\mathbb{R}}^{1 \times 1}$ satisfying $7 \ge 6 + 1$, $\mathrm{rank}(C^R_c) = 4$, $A \neq 0$, $C \neq 0$, $X_{RL} \neq 0$, $R_r \neq 0$, and $A^R_c P_r \neq 0$, together with perturbations $\Delta A(\varepsilon)$ satisfying $\|\Delta A(\varepsilon)\|_F \le \varepsilon \|A\|_F$ and $\Delta B = \Delta C = \Delta D = 0$, for which
    $$\frac{\|\widehat{X}_{RL}(\varepsilon) - X_{RL}\|_F}{\|X_{RL}\|_F} = \frac{1}{\sqrt{2}\,\varepsilon} \quad (\varepsilon > 0),$$
    violating any bound of the form $\varepsilon\, U_{RL}^{(1)} + O(\varepsilon^2)$ as $\varepsilon \to 0^+$.
  - `Papers.arxiv_2412_11059.complex_rblse_perturbation_counterexample` (`Papers/arxiv_2412_11059/ComplexSolution.lean`) constructs concrete reduced-biquaternion matrices $A \in \mathbb{Q}_{\mathbb{R}}^{5 \times 4}$, $B \in \mathbb{Q}_{\mathbb{R}}^{5 \times 1}$, $C \in \mathbb{Q}_{\mathbb{R}}^{1 \times 4}$, $D \in \mathbb{Q}_{\mathbb{R}}^{1 \times 1}$ satisfying $5 \ge 4 + 1$, $\mathrm{rank}(C^C_c) = 2$, $A, B, C, D, X_{CL}, R_c \neq 0$, together with perturbations $\Delta A(\varepsilon)$ satisfying $\|\Delta A(\varepsilon)\|_F \le \varepsilon \|A\|_F$ and $\Delta B = \Delta C = \Delta D = 0$, for which
    $$\frac{\|\widehat{X}_{CL}(\varepsilon) - X_{CL}\|_F}{\|X_{CL}\|_F} = \frac{1}{\sqrt{2}\,\varepsilon} \quad (\varepsilon > 0),$$
    violating any bound of the form $\varepsilon\, U_{CL}^{(1)} + O(\varepsilon^2)$ as $\varepsilon \to 0^+$.
- **Amended statements**: Adding $\mathrm{rank}([C^R_c; A^R_c]) = n$ (resp. $\mathrm{rank}([C^C_c; A^C_c]) = n$) restores the normwise and asymptotic $O(\varepsilon^2)$ relative forward-error bounds in `Papers.arxiv_2412_11059.exists_real_rblse_perturbation_rel_bound`, `Papers.arxiv_2412_11059.exists_isBigO_real_rblse_perturbation_rel_bound`, `Papers.arxiv_2412_11059.exists_complex_rblse_perturbation_rel_bound`, and `Papers.arxiv_2412_11059.exists_isBigO_complex_rblse_perturbation_rel_bound`.

### 2. Nonzero Denominator Guards in the Relative Forward-Error Ratios and Condition Factors

- **Source location**: `arXiv:2412.11059v2`, Section 3, Theorem 3.2 (Eq. (27)) and Section 4, Theorem 4.2 (Eq. (44)).
- **Note**: Equations (27) and (44) divide by $\|A^R_c\|_F$, $\|C^R_c\|_F$, and $\|X_{RL}\|_F$ (resp. $\|A^C_c\|_F$, $\|C^C_c\|_F$, and $\|X_{CL}\|_F$). In Lean's totalized division on `ℝ`, division by zero evaluates to `0`, so the relative forward-error inequality requires the standing non-degeneracy conditions $A \neq 0$, $C \neq 0$, and $X_{RL} \neq 0$ (resp. $X_{CL} \neq 0$).
- **Amended statements**: `Papers.arxiv_2412_11059.exists_real_rblse_perturbation_abs_bound` and `Papers.arxiv_2412_11059.exists_complex_rblse_perturbation_abs_bound` provide the denominator-free absolute forward-error bounds without nonzero guards, while `Papers.arxiv_2412_11059.exists_real_rblse_perturbation_rel_bound`, `Papers.arxiv_2412_11059.exists_isBigO_real_rblse_perturbation_rel_bound`, `Papers.arxiv_2412_11059.exists_complex_rblse_perturbation_rel_bound`, and `Papers.arxiv_2412_11059.exists_isBigO_complex_rblse_perturbation_rel_bound` state $A \neq 0$, $C \neq 0$, and $X_{RL} \neq 0$ (resp. $X_{CL} \neq 0$) explicitly.

## Source & Attribution

- **Title**: *On the specific solutions of reduced biquaternion equality constrained least squares problem and their relative forward error bound*
- **Authors / Creators**: Sk. Safique Ahmad, Neha Bhadala (Department of Mathematics, Indian Institute of Technology Indore)
- **Source**: [https://arxiv.org/abs/2412.11059v2](https://arxiv.org/abs/2412.11059v2) (`arXiv:2412.11059v2`; arXiv `math.NA`, version date 2025-05-02)
- **Copyright**: Copyright © 2025 Sk. Safique Ahmad, Neha Bhadala (retained under CC BY 4.0)
- **Source Paper License**: Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); full legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work is provided on an "as-is" basis without warranties or conditions of any kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of CC BY 4.0 ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modification / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2412_11059.lean` and `Papers/arxiv_2412_11059/*.lean`, together with this `README.md`, are an AI-generated mathematical formalization adapted from `arXiv:2412.11059v2`.
- **Non-Endorsement Notice**: No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formalized definitions and theorems are proved in Lean under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or unproven conjectures.

- **Formalized mathematical content**:
  - The reduced biquaternion algebra $\mathbb{Q}_{\mathbb{R}}$ modeled on `SplitComplex ℂ = QuadraticAlgebra ℂ 1 0`, multiplication table for $\{1, \mathbf{i}, \mathbf{j}, \mathbf{k}\}$, orthogonal idempotents $e_1 = \frac{1 + \mathbf{j}}{2}$ and $e_2 = \frac{1 - \mathbf{j}}{2}$, zero divisors, non-units, Euclidean and Frobenius norms, real and complex block matrix representations $M^R, M^R_c, M^C, M^C_c$, orthogonal/unitary generators $Q_m, R_m, S_m, P_m$, equal-norm concatenation identities, and homomorphism properties (Sections 1–2, Lemmas 2.1–2.3).
  - General equality-constrained matrix least-squares (LSE) theory over `RCLike` fields (`ℝ` and `ℂ`), including QR factorization of $C^H$ under full row rank, uniqueness of the minimum-Frobenius-norm QR closed form, equivalence with the Cox–Higham null-space Moore–Penrose formula, and full normwise and asymptotic $O(\varepsilon^2)$ forward-error perturbation bounds (Section 2 Lemma 2.4 and Cox–Higham 1999 Equation 4.11).
  - Equivalence between the real RBLSE problem over $\mathbb{R}^{n \times d}$ and its associated real LSE problem on $(A^R_c, B^R_c, C^R_c, D^R_c)$, unique minimum-norm QR closed form, Algorithm 1, exact recovery on noiseless real data, normwise and $O(\varepsilon^2)$ relative forward-error bounds (with explicit stacked full-column-rank and nonzero-denominator hypotheses), a sharpness counterexample when stacked full column rank fails, and a joint non-degenerate reduced-biquaternion witness (Sections 3 and 5).
  - Equivalence between the complex RBLSE problem over $\mathbb{C}^{n \times d}$ and its associated complex LSE problem on $(A^C_c, B^C_c, C^C_c, D^C_c)$, unique minimum-norm QR closed form, Algorithm 2, exact recovery on noiseless complex data, normwise and $O(\varepsilon^2)$ relative forward-error bounds, a sharpness counterexample when stacked full column rank fails, and a joint non-degenerate reduced-biquaternion witness (Sections 4 and 5).
- **Empirical / numerical material outside formal theorem scope**:
  - Symbolic operation-count estimates in Tables 1–2, pseudo-random MATLAB `rand(m, n)` Monte Carlo trials, MATLAB R2024b CPU runtime comparisons in Figure 1, and floating-point residual/error tables in Tables 3–5 (whose exact-arithmetic counterparts are proved in `IsRealRBLSEResidualPair`, `IsComplexRBLSEResidualPair`, `realRBLSEAlgorithm_exact_recovery`, `complexRBLSEAlgorithm_exact_recovery`, `exists_real_rblse_perturbation_rel_bound`, and `exists_complex_rblse_perturbation_rel_bound`).

## Section-to-Module Mapping

| Paper Section (`arXiv:2412.11059`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Root export | `Papers/arxiv-2412.11059.lean` | Re-exports all five modules below |
| §1 Introduction & §2 Notation and preliminaries (Eqs. (1)–(8), Lemmas 2.1–2.3) | `Papers/arxiv_2412_11059/Preliminaries.lean` | `ReducedBiquat`, `unitI`, `unitJ`, `unitK`, `idemE1`, `idemE2`, `realRep`, `realColRep`, `complexRep`, `complexColRep`, `frobenius_eq_half_hCat4`, `frobenius_eq_inv_sqrt_two_hCat`, `realRep_mul`, `complexRep_mul`, `frobenius_mul_ofRealMat_sub`, `frobenius_mul_ofComplexMat_sub` |
| §2 Lemma 2.4 (Eqs. (9)–(12)) & Cox–Higham (1999) LSE closed forms | `Papers/arxiv_2412_11059/ConstrainedLeastSquares.lean` | `IsLSESol`, `IsMinNormLSESol`, `qrLSESol`, `exists_qr_conjTranspose_of_fullRowRank`, `complex_lse_unique_minNorm_qr`, `lseSol`, `lseRelBoundCoeff`, `qrLSESol_eq_lseSol`, `isLSESol_iff_eq_lseSol` |
| Cox–Higham (1999) Eq. 4.11 LSE perturbation sensitivity | `Papers/arxiv_2412_11059/ConstrainedLeastSquaresPerturbation.lean` | `exists_lse_perturbation_abs_bound`, `exists_lse_perturbation_rel_bound`, `exists_isBigO_lse_perturbation_rel_bound`, `exists_nondegenerate_lse_witness` |
| §3 Real solution of RBLSE (Theorems 3.1–3.2, Eq. (27)) & §5 Algorithm 1, Examples 5.1–5.3 | `Papers/arxiv_2412_11059/RealSolution.lean` | `IsRealRBLSESol`, `IsMinNormRealRBLSESol`, `isRealRBLSESol_iff_isLSESol`, `real_rblse_unique_minNorm_qr`, `realRBLSESol`, `realRelBoundCoeff`, `exists_real_rblse_perturbation_rel_bound`, `exists_isBigO_real_rblse_perturbation_rel_bound`, `real_rblse_perturbation_counterexample`, `realRBLSEAlgorithm`, `realRBLSEAlgorithm_exact_recovery`, `exists_nondegenerate_real_rblse_witness` |
| §4 Complex solution of RBLSE (Theorems 4.1–4.2, Eq. (44)) & §5 Algorithm 2, Examples 5.1–5.3 | `Papers/arxiv_2412_11059/ComplexSolution.lean` | `IsComplexRBLSESol`, `IsMinNormComplexRBLSESol`, `isComplexRBLSESol_iff_isLSESol`, `complex_rblse_unique_minNorm_qr`, `complexRBLSESol`, `complexRelBoundCoeff`, `exists_complex_rblse_perturbation_rel_bound`, `exists_isBigO_complex_rblse_perturbation_rel_bound`, `complex_rblse_perturbation_counterexample`, `complexRBLSEAlgorithm`, `complexRBLSEAlgorithm_exact_recovery`, `exists_nondegenerate_complex_rblse_witness` |

See `## Formalization Notes` for two minor statement discrepancies noted during formalization of `arXiv:2412.11059`.

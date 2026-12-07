# Online Pseudo-average Shifting Attention(PASA) for Robust Low-precision LLM Inference: Algorithms and Numerical Analysis (`arXiv:2503.01873v1`)

## Formalization Notes

All notes below refer to the compiled LaTeX source of `arXiv:2503.01873v1` (`templateArxiv.tex`, strictly prior to `\end{document}`). Each discrepancy is accompanied by a compiling formal counterexample and amended statement in `Papers.arxiv_2503_01873` (`ErrataWitnesses.lean`, `ShiftingMatrix.lean`, and `PrecisionAnalysis.lean`).

### 1. Invertibility Condition in Theorem 2.1 (`thm: Inverse`, line 379)

- **Source statement**: For $\mathbf{M} = \mathbf{I} - \lambda \mathbf{J} \in \mathbb{R}^{s \times s}$ ($\lambda \ge 0$), Theorem 2.1 states $\mathbf{M}^{-1} = \mathbf{I} + \frac{\lambda}{1 - \lambda s} \mathbf{J}$ and adds: *"where the necessary and sufficient condition of the existence of the inverse is that $\lambda \neq 1$"*.
- **Note**: Because $\mathbf{J}$ has rank $1$ for $s \ge 1$ with eigenvalues $s$ and $0$, the eigenvalues of $\mathbf{M} = \mathbf{I} - \lambda \mathbf{J}$ are $1 - \lambda s$ and $1$. Thus $\mathbf{M}$ is invertible if and only if $\lambda s \neq 1$ (equivalently $\lambda \neq 1/s$), matching the denominator $1 - \lambda s$ in the inverse formula and $\lambda = \beta / s_2$ ($\beta \neq 1$) in Equation (`eq: inverse of matrix S`).
- **Formal witness & repair**:
  - At $s = 2$ and $\lambda = 1 \ge 0$, $\mathbf{I}_2 - \mathbf{J}_2$ is invertible (`shiftingMatrix_isUnit_at_lambda_one` in `Papers/arxiv_2503_01873/ErrataWitnesses.lean`).
  - At $s = 2$ and $\lambda = 1/2 \ge 0$ ($\lambda \neq 1$), $\mathbf{I}_2 - \frac{1}{2}\mathbf{J}_2$ is singular (`shiftingMatrix_not_isUnit_at_lambda_half` in `Papers/arxiv_2503_01873/ErrataWitnesses.lean`).
  - Sharp characterization: `shiftingMatrix_isUnit_iff` (`Papers/arxiv_2503_01873/ErrataWitnesses.lean`) and `isUnit_unscaledShiftingMatrix_iff` (`Papers/arxiv_2503_01873/ShiftingMatrix.lean`) prove $\mathrm{IsUnit}(\mathbf{I}_s - \lambda \mathbf{J}_s) \iff \lambda s \neq 1$.

### 2. Sign in the General Inverse of the Rounded Shifting Matrix (`eq: general inverse of rounded matrix S`, line 617)

- **Source statement**: For $\mathbf{M}_{fp} = a\mathbf{I} - b\mathbf{J} \in \mathbb{R}^{s \times s}$, Appendix B writes $\mathbf{M}'_{fp} = \frac{1}{a}\mathbf{I} - \frac{b}{a(a - bs)}\mathbf{J}$.
- **Note**: Expanding $(a\mathbf{I} - b\mathbf{J})(\frac{1}{a}\mathbf{I} \pm \frac{b}{a(a - bs)}\mathbf{J})$ using $\mathbf{J}^2 = s\mathbf{J}$ requires a $+$ sign before $\frac{b}{a(a - bs)}\mathbf{J}$ (which the authors subsequently use in Equations (`eq: nonlinear function`) and (`eq: minimum invariance optimization problem`), where $+\frac{bs}{a(a-bs)}$ appears). With a $-$ sign, the product equals $\mathbf{I} - \frac{2b}{a}\mathbf{J} \neq \mathbf{I}$ whenever $b \neq 0$.
- **Formal witness & repair**:
  - `roundedShifting_printed_inv_ne_one` (`Papers/arxiv_2503_01873/ErrataWitnesses.lean`) proves that at $a = 1, b = 1/4, s = 2$, $(a\mathbf{I} - b\mathbf{J})(\frac{1}{a}\mathbf{I} - \frac{b}{a(a-bs)}\mathbf{J}) \neq \mathbf{I}$.
  - `roundedShifting_corrected_inv_eq_one` (`Papers/arxiv_2503_01873/ErrataWitnesses.lean`, at $a = 1, b = 1/4, s = 2$) and `roundedShiftingMatrix_mul_inv` (`Papers/arxiv_2503_01873/PrecisionAnalysis.lean`) prove the inverse with the $+$ sign (two-sidedly for all $a \neq 0$ and $a - bs \neq 0$ in `PrecisionAnalysis.lean`).

### 3. Scaling Denominator in Key Matrix Preprocessing (`eq: K^T=K^TM`, line 364)

- **Source statement**: With $\mathbf{M} = \frac{1}{\alpha}\mathbf{I} - \frac{\beta}{\alpha s_2}\mathbf{J}$ defined in Equation (`eq: revised shifting matrix`), Equation (`eq: K^T=K^TM`) prints $\mathbf{K}_j'^T = \mathbf{K}_j^T \mathbf{M} = (\mathbf{K}_j^T - \beta \bar{\mathbf{K}}_j^T)/\beta$.
- **Note**: By linearity of matrix multiplication with $\mathbf{M} = \frac{1}{\alpha}(\mathbf{I} - \frac{\beta}{s_2}\mathbf{J})$, the overall scalar divisor is $\alpha$, not $\beta$: $\mathbf{K}_j^T \mathbf{M} = \frac{1}{\alpha}(\mathbf{K}_j^T - \beta \bar{\mathbf{K}}_j^T)$.
- **Formal witness & repair**:
  - `keyTranspose_mul_shiftingMatrix_ne_div_beta` (`Papers/arxiv_2503_01873/ErrataWitnesses.lean`) refutes division by $\beta$ at $\alpha = 2, \beta = 1/2, s_2 = 2, d = 1$.
  - `transpose_mul_pasaShiftingMatrix` (`Papers/arxiv_2503_01873/ShiftingMatrix.lean`) proves $\mathbf{K}_j^T \mathbf{M} = \frac{1}{\alpha}(\mathbf{K}_j^T - \beta \bar{\mathbf{K}}_j^T)$ in general.

### 4. Exponent Sign in Background FlashAttention Updates (`eq: l=exp()l+rowsum()`, `eq: O=exp()O+PV`, lines 221 & 225)

- **Source statement**: In the background summary of FlashAttention (Section 1.1), Equations (`eq: l=exp()l+rowsum()`) and (`eq: O=exp()O+PV`) write $\exp(m_j - m_{j-1}) l_{j-1} + \mathrm{rowsum}(\mathbf{P}_i^j)$ and $\exp(m_j - m_{j-1}) \mathbf{O}_i + \mathbf{P}_i^j \mathbf{V}_j$.
- **Note**: Since $m_j = \max(m_{j-1}, \mathrm{rowmax}(\mathbf{S}_i^j)) \ge m_{j-1}$, rescaling previous accumulators to the new maximum $m_j$ requires $\exp(m_{j-1} - m_j) \le 1$, not $\exp(m_j - m_{j-1}) \ge 1$. In Algorithm 1 (`alg:PASA1`, lines 328–331), the authors use the intended sign $\Delta m_{j-1} = m_{j-1} - m_j + \Delta m'_{j-1}$.
- **Formal witness & repair**:
  - `online_softmax_denom_sign_mismatch` and `online_softmax_output_sign_mismatch` (`Papers/arxiv_2503_01873/ErrataWitnesses.lean`) verify that for two scalar blocks $S_1 = 0, S_2 = 1$, $\exp(m_2 - m_1) \cdot 1 + \exp(0) = e + 1 \neq 1 + e^{-1} = \exp(m_1 - m_2) \cdot 1 + \exp(0)$.
  - `flashStep` and `pasaAttention_zero_eq_flashAttention` (`Papers/arxiv_2503_01873/OnlinePasa.lean`) formalize the online FlashAttention recurrence with $\exp(m_{j-1} - m_j)$.

## Source & Attribution

- **Title**: *Online Pseudo-average Shifting Attention(PASA) for Robust Low-precision LLM Inference: Algorithms and Numerical Analysis*
- **Author(s)**: Long Cheng, Qichen Liao, Fan Wu, Junlin Mu, Tengfei Han, Zhe Qiu, Lianqiang Li, Tianyi Liu, Fangzheng Miao, Keming Gao, Liang Wang, Zhen Zhang, Qiande Yin
- **Copyright**: Copyright © 2025 Long Cheng, Qichen Liao, Fan Wu, Junlin Mu, Tengfei Han, Zhe Qiu, Lianqiang Li, Tianyi Liu, Fangzheng Miao, Keming Gao, Liang Wang, Zhen Zhang, Qiande Yin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.01873 (`arXiv:2503.01873v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers the mathematical framework, matrix algebra, online block-wise attention algorithm, exact equivalence theorems, finite-precision rounding invariance equations, and accuracy metrics of `arXiv:2503.01873v1` (`templateArxiv.tex`), proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Formalized mathematical content (Sections 1–4 and Appendices A–C)**:
  - Scaled dot-product attention, block-partitioned FlashAttention-2 recurrence, and softmax translation invariance under constant-row key shifts (`eq: S=QK`–`eq: O=O/l`, `eq: softmax(Q(K-K_Mean))`).
  - Unscaled and scaled PASA shifting matrices (`eq: revised shifting matrix`), Theorem 2.1 (`thm: Inverse`) exact inverse and sharp invertibility criterion $\lambda s \neq 1$, scaled inverse (`eq: inverse of matrix S`), key matrix preprocessing (`eq: K^T=K^TM`), score matrix shifting (`eq: S=QK^T M`), and row-mean recovery (`eq: average relationship of matrix S`).
  - Online global pseudo-average recurrence $\bar{\mathbf{F}}^j$ (`eq: global maean vector`), full PASA Algorithm 1 (`alg:PASA1`), loop-invariant proof of exact mathematical equivalence to standard scaled dot-product attention for all $\beta \neq 1$, and exact degeneration to FlashAttention-2 at $\beta = 0$.
  - Sequence-bias contraction by $(1 - \beta)/\alpha$ (`fig:PASA_Average_Amplitude`) and sinusoidal head-dimension resonance identities (`fig:definition of resonance`, Section 3.3.2).
  - IEEE-754 significand precision constants (`Tab: Range and Precision`), quantized shifting matrix $\mathbf{M}_{fp} = a\mathbf{I} - b\mathbf{J}$ (`eq: rounded matrix S`) and its exact inverse (`eq: general inverse of rounded matrix S`), ideal vs. practical invariance functions (`eq: nonlinear function`), Jacobi fixed-point iteration (`eq: Jacobi Iteration`, `eq: minimum invariance optimization problem`), exact FP16 fixed-point verification at $\beta = 1 - 2^{-4} = 0.9375$ (`Tab: Invariance Difference for initial beta`), and relative Frobenius RMSE (`eq: RMSE definition`).
- **Empirical sections outside mathematical scope**: Section 4 and Appendices D–F also report empirical runtime measurements, overflow/NaN percentages on random datasets, and end-to-end inference outputs on Qwen2-7B and Stable-Video-Diffusion.

## Module Structure

| Module | Paper Section | Key Formalized Results |
|:--- |:--- |:--- |
| [`Papers/arxiv_2503_01873.lean`](Papers/arxiv_2503_01873/) | Umbrella | Re-exports all four paper modules inside `Papers.arxiv_2503_01873`. |
| [`Papers/arxiv_2503_01873/ShiftingMatrix.lean`](Papers/arxiv_2503_01873/ShiftingMatrix.lean) | §2.2(1)–(2), §3.3.2 | `unscaledShiftingMatrix`, `isUnit_unscaledShiftingMatrix_iff` (Theorem 2.1), `pasaShiftingMatrix`, `pasaShiftingMatrix_mul_inv`, `transpose_mul_pasaShiftingMatrix`, `rowMean_score_mul_pasaShiftingMatrix`, `pasa_sinusoidal_resonance_attenuation`. |
| [`Papers/arxiv_2503_01873/OnlinePasa.lean`](Papers/arxiv_2503_01873/OnlinePasa.lean) | §1.1, §2.2, Alg. 1 | `softmax_score_sub_constRows`, `scaledDotProductAttention_fullMask_sub_constRows`, `flashAttention`, `globalPseudoAvg_eq_avg`, `pasaAttention`, `pasaRun_invariant`, `pasaAttention_eq_exactScaledAttention`, `pasaAttention_eq_scaledDotProductAttention`, `pasaAttention_zero_eq_flashAttention`. |
| [`Papers/arxiv_2503_01873/PrecisionAnalysis.lean`](Papers/arxiv_2503_01873/PrecisionAnalysis.lean) | §1.2, §2.3, §4.1, App. A–C | `fp16Precision`, `roundedShiftingMatrix`, `roundedShiftingMatrix_mul_inv`, `idealInvariance`, `practicalInvariance`, `jacobiStep_eq_self_iff`, `jacobiStep_fp16_128_one_sub_two_pow_neg_four`, `relativeRMSE`. |
| [`Papers/arxiv_2503_01873/ErrataWitnesses.lean`](Papers/arxiv_2503_01873/ErrataWitnesses.lean) | Theorem 2.1, Eqs. (`eq: K^T=K^TM`), (`eq: general inverse of rounded matrix S`), (`eq: l=exp()l+rowsum()`)–(`eq: O=exp()O+PV`) | Compiling counterexamples and amended statements documented in `## Formalization Notes`. |

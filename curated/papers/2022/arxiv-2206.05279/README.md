# PILC: Practical Image Lossless Compression with an End-to-end GPU Oriented Neural Framework (`arXiv:2206.05279v1`)

Lean 4 formalization of the mathematical theory, model architecture, and ANS-AI semi-dynamic entropy coder from *PILC: Practical Image Lossless Compression with an End-to-end GPU Oriented Neural Framework* (`arXiv:2206.05279v1`).

## Source & Attribution

- **Title:** PILC: Practical Image Lossless Compression with an End-to-end GPU Oriented Neural Framework
- **Authors:** Ning Kang, Shanzhao Qiu, Shifeng Zhang, Zhenguo Li, Shutao Xia (Huawei Noah's Ark Lab and Tsinghua University)
- **Copyright:** Copyright © 2022 Ning Kang, Shanzhao Qiu, Shifeng Zhang, Zhenguo Li, Shutao Xia (retained under the Creative Commons Attribution 4.0 International license)
- **Source:** https://arxiv.org/abs/2206.05279 (`arXiv:2206.05279v1`, submitted 2022-06-09)
- **Source Paper License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`), canonical URL: https://creativecommons.org/licenses/by/4.0/, full legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties:** The original work is provided "as-is" without warranties of any kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of the CC BY 4.0 license (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice:** The Lean 4 modules (`Papers/arxiv_2206_05279.lean` and `Papers/arxiv_2206_05279/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from the `arXiv:2206.05279v1` preprint, translating its mathematical definitions, algorithms, lemmas, and corollaries into machine-checked Lean 4 declarations and proofs. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, equations, algorithmic invariants, lemmas, and corollaries in the compiled `arXiv:2206.05279v1` source are formalized in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero open-conjecture assumptions:

1. **Generative Lossless Compression & Cross-Entropy Decomposition (Section 2, Equation (1)):**
   - Base-2 discrete Shannon entropy, expected codeword length (cross-entropy), and Kullback–Leibler divergence on finite alphabets, proving Equation (1) ($L(X) = H(X) + \mathrm{KL}(P \parallel Q)$), Gibbs' non-negativity inequality $L(X) \ge H(X)$ with equality when $P = Q$, and equivalence with `InformationTheory.pmfEntropyBase`.
2. **Three-Way Auto-regressive (TWAR) Predictor, Parallel Decoding & Lossless Recovery (Section 3.1, Equations (2)–(4), Figures 1b & 2, Appendix D Figure 6):**
   - The 12-parameter channel-wise linear autoregressive predictor on top-and-left padded RGB images (`TwarParams`), residual map $r = x - \hat{x}$, anti-diagonal independence and parallel decoding of the red channel ($u' + v' < u + v$), column-wise independence and parallel decoding of the green and blue channels, exact two-sided invertibility between original images and residuals (`twarResidualEquiv`), and the single-channel receptive-field stencils of sizes 3 through 7 showing why receptive fields 4–7 obstruct anti-diagonal parallel decoding.
3. **VQ-VAE Vector Quantization, Training Objectives & Modular `uint8` Logistic Approximation (Sections 3.1 & 3.3, Equations (5)–(10), Figure 4):**
   - Nearest-neighbor Euclidean codebook quantization (`vqNearestIndex`, `vqQuantize`) on $\mathbb{R}^D$, the stop-gradient VQ objective $\mathcal{L}_{\mathrm{VQ}} = \|\mathrm{sg}[\hat{z}] - z_q\|^2 + \beta \|\hat{z} - \mathrm{sg}[z_q]\|^2$, the negative log-likelihood objective $\mathcal{L}_{\mathrm{NLL}}$, the total loss $\mathcal{L}_{\mathrm{total}} = \mathcal{L}_{\mathrm{NLL}} + \alpha \mathcal{L}_{\mathrm{VQ}}$, the discrete truncated logistic distribution $L(\mu, s, 0, 255)$ on `Fin 256`, the scaled sigmoid location parameterization $256 \cdot \sigma(y)$ centered at $\mu = 128$, and the modular shift bijection $(r - \mu + 128) \bmod 256$ with zero KL divergence / BPD approximation loss at $\mu = 128$.
4. **Original rANS, Modified rANS & ANS-AI Semi-Dynamic Entropy Coder (Section 3.2 & Appendix A, Equations (11)–(17), Algorithms 1–4, Lemmas 1–2, Corollaries 2.1–2.2):**
   - Quantized probability mass functions $\sum_x P_x = 2^M$ and cumulative distribution intervals $[C_x, C_x + P_x)$ partitioning $[0, 2^M)$ with unique binary-search symbol recovery.
   - Original rANS encoding and decoding (Equations (12)–(13)) with exact round-trip invertibility and state-growth bounds.
   - ANS-AI lookup tables $\delta[d, x] = k \cdot 2^M - P_x \cdot 2^k$ and $\phi[d, x] = 2^M - P_x + C_x$, Equation (11) ($S / 2^{\lfloor (\delta[d, x] + S) / 2^M \rfloor} \in [P_x, 2 P_x)$), iterative `while`-loop normalization equivalence, numerical equivalence between Modified rANS (Algorithms 1–2) and ANS-AI (Algorithms 3–4), and exact single-step and multi-symbol LIFO stream round-trip invertibility.
   - **Appendix A.1 Lemma 1 (Equations (14)–(16)):** Riemann-sum-to-integral bound $\frac{1}{2^M} \sum_{j = 2^M}^{2^{M+1}-1} \log_2 j \le \frac{1}{2^M} \int_{2^M}^{2^{M+1}} \log_2 x \, dx = M + 2 - \log_2 e$ and the sharp worst-case rate overhead bound $\mathrm{BPD}(\mathrm{ANS\_AI}) - \mathrm{BPD}(\mathrm{rANS}) \le 2 - \log_2 e$ against both `ransEntropyBound` and uniquely decodable binary block codes.
   - **Appendix A.2 Lemma 2, Corollary 2.1 & Corollary 2.2 (Equation (17)):** Exact two-regime floor division formula for $\lfloor (\delta[d, x] + S) / 2^M \rfloor$, 16-bit unsigned integer range $0 < \delta[d, x] < 2^{16}$ for $M \le 12$ and $P_x \in [1, 2^{M-1})$ (Lemma 2), 16-bit signed integer range $-2^{15} \le \delta[d, x] < 2^{15}$ for $M \le 11$ and $P_x \in [1, 2^M)$ (Corollary 2.1), and exact table memory footprints of $4 \times D \times X$ bytes for encoding and $D \times 2^{M+2}$ bytes for decoding when $M \le 12$ (Corollary 2.2).
5. **End-to-End PILC Pipeline & Intended-Domain Witnesses (Section 3.1, Figure 1a):**
   - Full composition `pilcCompress` and `pilcDecompress` with exact round-trip recovery (`pilcDecompress_pilcCompress`) and concrete non-degenerate witnesses at $M = 12$ and $M = 11$ (`pilcBenchmarkPmf12_joint_verification`).

Empirical GPU/CPU runtime benchmarks and dataset evaluation tables (Section 4, Tables 1–5, Appendix A.3 Table 6, Appendix B–F Tables 7–10) report experimental measurements rather than mathematical theorems and are outside the formalization scope.

## Section-to-Module Mapping

| Paper Section / Result | Lean 4 Module |
| :--- | :--- |
| Section 3.1 `RgbChannel` & `TwarParams` (–), Section 3.2 `QuantizedPmf` & `cdf` | `Papers/arxiv_2206_05279/Defs.lean` |
| Section 2 Eq. (1) Base-2 Entropy, Cross-Entropy & KL Divergence | `Papers/arxiv_2206_05279/CrossEntropy.lean` |
| Section 3.1 TWAR Eqs. (2)–(4) (–, Figs. 1b & 2), Appendix D Fig. 6 | `Papers/arxiv_2206_05279/Autoregressive.lean` |
| Section 3.1 VQ-VAE & Losses Eqs. (5)–(10) (–), Section 3.3 & Fig. 4 | `Papers/arxiv_2206_05279/VqVaeAndLogistic.lean` |
| Section 3.2 Cumulative Partitions & ANS-AI Tables (Eqs. (11) & (17)), Appendix A Eqs. (12)–(13) | `Papers/arxiv_2206_05279/CoderDesign.lean` |
| Section 3.2 Modified rANS & ANS-AI Coders (–) & Stream Coding | `Papers/arxiv_2206_05279/CoderStream.lean` |
| Appendix A.1 Lemma 1 (Eqs. (14)–(16)), Appendix A.2 Lemma 2, Corollaries 2.1 & 2.2 | `Papers/arxiv_2206_05279/CoderBounds.lean` |
| Section 3.1 Fig. 1a End-to-End Pipeline & Non-Degenerate Witnesses | `Papers/arxiv_2206_05279/Pipeline.lean` |
| Top-level paper re-export and correspondence index | `Papers/arxiv_2206_05279.lean` |

## Formalization Notes

None.

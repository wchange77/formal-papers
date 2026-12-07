# Improved Syndrome-based Neural Decoder for Linear Block Codes

Lean 4 formalization of Gastón De Boni Rovella and Meryem Benammar, *Improved Syndrome-based Neural Decoder for Linear Block Codes* (`arXiv:2402.13948v3`).

## Source & Attribution

- **Title**: *Improved Syndrome-based Neural Decoder for Linear Block Codes*
- **Author(s)**: Gastón De Boni Rovella, Meryem Benammar
- **Copyright**: Copyright © 2024 Gastón De Boni Rovella, Meryem Benammar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.13948 (`arXiv:2402.13948v3`); DOI: https://doi.org/10.1109/GLOBECOM54140.2023.10436980; arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled source**: `Globecom_v2.tex` (`arXiv:2402.13948v3`), strictly up to `\end{document}` (Sections I–V and Appendix).
- **Scope notes**: All mathematical definitions, lemmas, propositions, and theorems in `Globecom_v2.tex` — including Section II.B (AWGN bit-error probabilities and multiplicative noise equivalence, Richardson & Urbanke 2001 Lemma 1), Section II.C (Lemma 1 on polar parity-check matrices and pseudo-inverses), Section III.B–D (SBND architecture, Theorem 1, single-codeword training invariance, parity-check standardization via Hill 1990 Theorem 5.5), Section IV.A (scaled binary cross-entropy loss and message-wise BER/FER metrics), and the Appendix (Bennatan et al. 2018 Lemma 1, Lemma 2, and the full proof of Theorem 1) — are formalized and verified. Empirical TensorFlow/Keras Monte Carlo training runs, parameter counts, and BER/FER simulation curves in Section IV and Figures 4–5 are outside formal proof scope.

## Module Map

| Module | Contents | Source Sections |
|:--- |:--- |:--- |
| `Papers.arxiv_2402_13948` (`Papers/arxiv_2402_13948.lean`) | Public umbrella re-exporting all paper modules | All |
| [`Papers.arxiv_2402_13948.Defs`](Papers/arxiv_2402_13948/Defs.lean) | Binary/BPSK/Hadamard operations, linear encoding & pseudo-inverses, Arıkan polar transform & code matrices, SBND/GRU architecture, standard-form predicates, BCE loss, message BER/FER | Sec. I–IV.A |
| [`Papers.arxiv_2402_13948.CodingStructure`](Papers/arxiv_2402_13948/CodingStructure.lean) | BPSK group homomorphism & sign-magnitude injectivity, Lemma 1 (polar PC matrix & pseudo-inverse), Bennatan et al. Lemma 1, Hill Thm 5.5 PC standardization, SBND exact decoding & codeword validity, RNN bounds & BCE non-positivity | Sec. I, II.C, III.B–D, IV.A, Appendix |
| [`Papers.arxiv_2402_13948.NoiseModel`](Papers/arxiv_2402_13948/NoiseModel.lean) | Measurability, additive AWGN scalar error-probability equations, and multiplicative AWGN formulation $Y = X \odot Z$, $Z_i \sim \mathcal{N}(1, \sigma^2)$ | Sec. II.B |
| [`Papers.arxiv_2402_13948.MainTheorem`](Papers/arxiv_2402_13948/MainTheorem.lean) | Lemma 2 (event equivalence), shift independence for uniform messages over $\mathbb{F}_2^k$, Theorem 1 (`condDistrib` and `condExp` posterior equalities), single-codeword training invariance, and non-degenerate polar AWGN instantiation | Sec. III.B, Appendix |

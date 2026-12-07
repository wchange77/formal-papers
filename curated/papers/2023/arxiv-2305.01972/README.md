# Phase-Equivariant Polar Coded Modulation (`arXiv:2305.01972v1`)

Lean 4 formalization of the mathematical theory, constructions, lemmas, theorems, and receiver algorithms in Marvin Geiselhart, Marc Gauger, Felix Krieg, Jannis Clausius, and Stephan ten Brink, *Phase-Equivariant Polar Coded Modulation* (`arXiv:2305.01972v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Kronecker factor order in the full message scrambling matrix $\tilde{\mathbf{S}}$ (`main.tex`, Section III-A, Eq. (8), line 273)**:
   - **Compiled source statement**: Under the convention $G_N = G_2^{\otimes n}$ with $G_2 = \begin{bmatrix} 1 & 0 \\ 1 & 1 \end{bmatrix}$ and adjacent-pair swap $\tau = (1, 0, 3, 2, \dots, N-1, N-2)$ (whose permutation matrix is $T = I_{N/2} \otimes \begin{bmatrix} 0 & 1 \\ 1 & 0 \end{bmatrix}$), Eq. (8) writes
     $$\tilde{\mathbf{S}} = \mathbf{G}_N \mathbf{T} \mathbf{G}_N = \begin{bmatrix} 1 & 1 \\ 0 & 1 \end{bmatrix} \otimes \mathbf{I}_{N/2}.$$
   - **Discrepancy and counterexample**: By the mixed-product property of Kronecker products and $G_2^2 = I_2$,
     $$\mathbf{G}_N \mathbf{T} \mathbf{G}_N = (\mathbf{G}_{N/2} \otimes \mathbf{G}_2)(\mathbf{I}_{N/2} \otimes \mathbf{X})(\mathbf{G}_{N/2} \otimes \mathbf{G}_2) = \mathbf{I}_{N/2} \otimes \begin{bmatrix} 1 & 1 \\ 0 & 1 \end{bmatrix},$$
     where $\mathbf{X} = \begin{bmatrix} 0 & 1 \\ 1 & 0 \end{bmatrix}$, so the two Kronecker factors appear in the opposite order for $N \ge 4$. At $N = 4$ ($n = 1$), $\mathbf{G}_4 \mathbf{T} \mathbf{G}_4$ has $(0, 1)$-entry $1$ and $(0, 2)$-entry $0$, whereas $\begin{bmatrix} 1 & 1 \\ 0 & 1 \end{bmatrix} \otimes \mathbf{I}_2$ has $(0, 1)$-entry $0$ and $(0, 2)$-entry $1$ (coupling indices $(u_i, u_{i+N/2})$ instead of adjacent pairs $(u_{2q}, u_{2q+1})$, which would also corrupt information bits outside $\mathcal{R}$ during ambiguity resolution).
   - **Formalization repair**: Formalized $\tilde{\mathbf{S}} = \mathbf{G}_N \mathbf{T} \mathbf{G}_N$ directly from its matrix product definition (`polarScrambleFull`), proved the exact identity $\tilde{\mathbf{S}} = \mathbf{I}_{N/2} \otimes \begin{bmatrix} 1 & 1 \\ 0 & 1 \end{bmatrix}$ in `Papers.arxiv_2305_01972.polarScrambleFull_eq_kronecker`, and proved the $N = 4$ disproof of the reversed Kronecker order in `Papers.arxiv_2305_01972.errata_eq8_kronecker_order_ne` (`Papers/arxiv-2305.01972/PolarCodes.lean`).
2. **Implicit $\mathcal{R} \subseteq \mathcal{I}$ hypothesis in Theorem 1 (`main.tex`, Section III-A, Theorem 1)**:
   - **Compiled source statement**: The statement sentence of Theorem 1 introduces $\mathcal{R} = \{N-2, N-1\}$ for QPSK and $\mathcal{R} = \{N-4, N-3\}$ for 16-QAM without explicitly writing $\mathcal{R} \subseteq \mathcal{I}$, though the proof uses addition of row $N-2$ (resp. $N-4$) of $\mathbf{G}_N$ and notes that $N-1 \in \mathcal{I}$ (resp. $N-3 \in \mathcal{I}$) by Lemma 1.
   - **Formalization clarification**: In `Papers/arxiv_2305_01972/RotationalSymmetry.lean`, `theorem1_qpsk_codeword`, `theorem1_qpsk_rotational_symmetry`, `theorem1_qam16_codeword`, and `theorem1_qam16_rotational_symmetry` (and their iterated forms) explicitly include `hR : qpskPhaseIndices n ⊆ I` (resp. `hR : qam16PhaseIndices n ⊆ I`).

## Source & Attribution

- **Title**: *Phase-Equivariant Polar Coded Modulation*
- **Author(s)**: Marvin Geiselhart, Marc Gauger, Felix Krieg, Jannis Clausius, Stephan ten Brink
- **Copyright**: Copyright © 2023 Marvin Geiselhart, Marc Gauger, Felix Krieg, Jannis Clausius, Stephan ten Brink (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.01972 (`arXiv:2305.01972v1`); arXiv cs.IT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalized Results

All mathematical definitions, equations, lemmas, theorems, remarks, and receiver algorithms in Sections II and III of `arXiv:2305.01972v1` (including the constellation labelings in Fig. 1 and the receiver pipelines in Figs. 2 and 3) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Monte Carlo block-error-rate simulation plots in Section IV are empirical curves and are outside the theorem scope.

- **`Papers/arxiv-2305.01972/Constellations.lean`** (Section II-A, Eqs. 1–2, Fig. 1):
  - Complex baseband phase-offset AWGN channel step (`channelStep`, `channelStepVec`).
  - Gray-labeled QPSK (`qpskSymbol`, `qpskConstellation`) and 16-QAM (`qam16Symbol`, `qam16Constellation`) constellations matching Fig. 1, bijectivity proofs, and exact clockwise $\pi/2$-rotation bit maps (`qpskSymbol_mul_exp_neg_pi_div_two`, `qam16Symbol_mul_exp_neg_pi_div_two`).
  - Bitwise MAP log-likelihood ratio demapper (`mapLLR`) and rotational equivariance under $y \mapsto y e^{-j\pi/2}$ (`qpsk_mapLLR_rotate`, `qam16_mapLLR_rotate`).
- **`Papers/arxiv-2305.01972/PolarCodes.lean`** (Section II-B, Section III-A Lemma 1, Eqs. 7–8):
  - Arıkan $2 \times 2$ kernel (`arikanKernel`), Kronecker polar matrices $G_N = G_2^{\otimes n}$ (`polarMatrix`), involutivity $G_N^2 = I_N$, and explicit characterizations of rows $N-1$, $N-2$, and $N-4$.
  - Polar codes (`polarCode`) defined on `TauCeti.LinearCode (ZMod 2) (Fin (2 ^ n))`, full-rank generator matrices (`polarGeneratorMatrix`), and dimension $|\mathcal{I}|$ (`finrank_polarCode`).
  - 2-cyclic permutation $\tau = (1, 0, 3, 2, \dots, N-1, N-2)$ (`twoCyclicPerm`), **Lemma 1** (`lemma1_twoCyclic_automorphism` and membership in `TauCeti.permutationAut` under $i \mid 1 \in \mathcal{I}$), message scrambling matrix $\tilde{S} = G_N T G_N = I_{N/2} \otimes \begin{bmatrix} 1 & 1 \\ 0 & 1 \end{bmatrix}$ (`polarScrambleFull_eq_kronecker`), restricted scrambling matrix $S$ (`polarScrambleInfo`), involutivity $S^2 = I$, and a concrete $N = 4$ disproof (`errata_eq8_kronecker_order_ne`) of the reversed Kronecker factor order in Eq. (8) (see `## Formalization Notes`).
- **`Papers/arxiv-2305.01972/BlindPhaseEstimation.lean`** (Section II-C, Eqs. 3–5):
  - Quadrant/fractional phase decomposition $\phi = \phi_{\mathrm{i}} + \phi_{\mathrm{f}}$ (`phaseQuadrant`, `phaseFractionalPart`, `exists_phase_decomposition`).
  - Maximum likelihood blind phase log-likelihood (`mlPhaseLogLikelihood`), $\pi/2$-periodicity on fourfold-symmetric constellations (`mlPhaseLogLikelihood_add_pi_div_two`), and existence of global maximizers on $[0, 2\pi)$ (`exists_mlPhaseEstimate`).
  - Viterbi--Viterbi phase estimator (`vvpeEstimate`) and fourfold rotational invariance for $M = 4$ (`vvpeEstimate_four_invariant_pi_div_two`).
  - Rice--Rice--Cowley three-ring decomposition of 16-QAM (`rrcInnerRing`, `rrcMiddleSubA`, `rrcMiddleSubB`, `rrcMiddleRing`, `rrcOuterRing`) with squared-norm characterizations and $\pi/2$-rotation closure.
- **`Papers/arxiv-2305.01972/RotationalSymmetry.lean`** (Section III-A Theorem 1 & BPSK Remark):
  - Rotation-discriminating index sets $\mathcal{R}_{\mathrm{QPSK}} = \{N-2, N-1\}$, $\mathcal{R}_{\mathrm{16-QAM}} = \{N-4, N-3\}$, and $\mathcal{R}_{\mathrm{BPSK}} = \{N-1\}$.
  - **Theorem 1** (`theorem1_qpsk_rotational_symmetry`, `theorem1_qam16_rotational_symmetry`): invariance of the modulated polar codeword set $\mathcal{X}$ under multiplication by $e^{-j\pi/2}$ (and any quarter-turn $e^{-j m\pi/2}$), together with the BPSK $\pi$-rotation remark (`remark_bpsk_rotational_symmetry`).
- **`Papers/arxiv-2305.01972/PhaseResolution.lean`** (Sections III-B and III-C, Figs. 2–3):
  - Pilotless joint decoding and phase ambiguity resolution (`qpsk_phaseIndex_readout`, `qpsk_resolveMessageAmbiguity_eq`, `qam16_phaseIndex_readout`, `qam16_resolveMessageAmbiguity_eq`): binary readout $m = 2\hat{u}'_{\mathrm{R},1} + \hat{u}'_{\mathrm{R},0}$ of the quadrant offset, exact recovery $\hat{\mathbf{u}}|_{\mathcal{I}} = \mathbf{u}|_{\mathcal{I}}$ via $\hat{\mathbf{u}} = \hat{\mathbf{u}}' \tilde{S}^{\hat{u}'_{\mathrm{R},0}}$, support preservation in $\mathcal{I}' = \mathcal{I} \cup \mathcal{R}$, and the BPSK simplification remark (`bpsk_phase_readout_and_invariant`).
  - List and ensemble decoding over fine phase hypotheses $\theta_l = -l\pi/(2L)$ (`listPhaseHypothesis`, `exists_listPhaseHypothesis_near`, `resolveListCandidate`, `selectBestListCandidate`) and a concrete $N = 4$ proof (`crc_check_after_ambiguity_resolution_necessary`) that outer CRC membership must be checked after phase-ambiguity resolution rather than before.
- **`Papers/arxiv-2305.01972.lean`**: Umbrella module re-exporting all five formalization files.

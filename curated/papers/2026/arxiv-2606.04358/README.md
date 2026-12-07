# Gauss Circle Lattices with Geometric Convolutions for Synthesizing High Dimensional Image-Source Room Impulse Responses

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of all mathematical definitions, recurrences, closed-form identities, convolution theorems, RIR synthesis constructions, and acoustic decay metrics from Yuancheng Luo's preprint (`arXiv:2606.04358v2`).

## Formalization Notes

1. **Zero-padding length in frequency-domain Gauss circle convolution (`EQ:GCP_COUNT_MEMO_CONV_FFT`, `arXiv:2606.04358v2`)**:
   - **Source location**: `luo_lattice_sub_camera_2.tex`, Section 2 (`SEC:GCP`), Eq. (8) (`EQ:GCP_COUNT_MEMO_CONV_FFT`), and Section 2.1 (`SEC:ISM_GCP`), Eq. (15) (`EQ:IS_GCP_COUNT_MEMO_CONV_FFT`).
   - **Note**: For a radius bound $k \in \mathbb{N}$, the sparse squares kernel $f(\tau)$ and the 1D area table $\hat{C}_1(q)$ are supported on $0 \le \tau, q \le k^2$ (vectors of length $k^2 + 1$). After $N - 1$ discrete convolutions, the $N$-dimensional area table $\hat{C}_N(q)$ is supported on $0 \le q \le N k^2$ (length $N k^2 + 1$). Zero-padding $f$ and $\hat{C}_1$ to length $L = N k^2$ computes circular convolution modulo $N k^2$, which wraps the top index $q = N k^2 \equiv 0 \pmod{N k^2}$ onto the $q = 0$ entry whenever $N \ge 2$ and $k \ge 1$.
   - **Compiling counterexample**: [`Papers.arxiv_2606_04358.gcp_fft_length_mul_sq_wraparound`](Papers/arxiv_2606_04358/GaussCircle.lean) proves at $q = 0$ that $L = N k^2$ produces $7 \ne 1 = \hat{C}(0, 2)$ for $(N, k, L) = (2, 1, 2)$ and $21 \ne 1 = \hat{C}(0, 3)$ for $(N, k, L) = (3, 2, 12)$, whereas $L = N k^2 + 1$ ($L = 3$ and $L = 13$) recovers $\hat{C}(0, N) = 1$.
   - **Formalized statement**: Require DFT length $L \ge N k^2 + 1$ across $N - 1$ dimensions ([`Papers.arxiv_2606_04358.cyclicConv_zeroPad_iter`](Papers/arxiv_2606_04358/GaussCircle.lean)) and $L \ge 2 k^2 + 1$ per single convolution step ([`Papers.arxiv_2606_04358.cyclicConv_zeroPad_step`](Papers/arxiv_2606_04358/GaussCircle.lean) and [`Papers.arxiv_2606_04358.ismWeightedArea_cyclicConv_dft`](Papers/arxiv_2606_04358/WeightedVolume.lean)).

## Source & Attribution

- **Title**: *Gauss Circle Lattices with Geometric Convolutions for Synthesizing High Dimensional Image-Source Room Impulse Responses*
- **Author(s)**: Yuancheng Luo
- **Copyright**: Copyright © 2026 Yuancheng Luo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.04358 (`arXiv:2606.04358v2`); Proceedings of the 29th International Conference on Digital Audio Effects 2026. ISSN: 2413-6689
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization proves every mathematical equation, recurrence, closed-form sum, discrete convolution, zero-padded DFT identity, scaling equivalence, forward/inverse RIR synthesis formula, time-frequency assembly identity, $T_{60}$ calibration relation, and statistical RIR metric in `arXiv:2606.04358v2` under standard Lean axioms (with no additional axioms or `sorry`s). Empirical MATLAB runtime benchmarks and audio waveform plots in Section 3 (`SEC:EXP`) are outside the scope of formal proof, while the underlying mathematical definitions and algebraic identities referenced in Section 3 (phase-flipped reflection weights, Abel–Huang echo density $\eta(t)$, Schroeder's reverse-integration energy decay curve, and P50 energy percentile) are formalized in [`RirMetrics.lean`](Papers/arxiv_2606_04358/RirMetrics.lean).

## Module Map

| Source Section / Equations | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 2 (`EQ:LATTICE`, `EQ:IMAGE_COORDS`, `EQ:IS_GCP_COUNT_MEMO_BOUNDS`) & Appendix (`EQ:APP:MAX_INT`, `EQ:APP:MIN_INT`) | [`BoundsAndExtrema.lean`](Papers/arxiv_2606_04358/BoundsAndExtrema.lean) | `OrthotopeRoom`, `reflectedCoord1D`, `signedOffset1D`, `imageCoord`, `imageDist`, `upperBoundG`, `lowerBoundG`, `upperBoundG_eq_sSup`, `lowerBoundG_eq_sInf`, `monotone_reflectedUnit_iff`, `directSource_closest_1D`, `mem_Icc_ismBounds_iff`, `ismBounds_chain_ineq`, `zero_mem_ismBounds` |
| Sec. 2 (`EQ:GCP`, `EQ:GCP_COUNT`, `EQ:GCP_COUNT_MEMO`, `EQ:GCP_COUNT_MEMO_CONV`, `EQ:GCP_COUNT_MEMO_CONV_FFT`, `FIG:GCP`) | [`GaussCircle.lean`](Papers/arxiv_2606_04358/GaussCircle.lean) | `latticePoint`, `gcpBall`, `gcpCount`, `gcpCount_one`, `gcpCount_succ`, `gcpArea`, `gcpArea_eq_gcpCount_sqrt`, `sqKernel`, `gcpArea_eq_addRingConvolution`, `zeroPad`, `cyclicConv_zeroPad_step`, `cyclicConv_zeroPad_iter`, `gcp_fft_length_mul_sq_wraparound` |
| Sec. 2 & Sec. 2.1 (`EQ:RTF`, `EQ:IS_GCP`, `EQ:IS_GCP_COUNT_MEMO`) | [`ImageSourceCount.lean`](Papers/arxiv_2606_04358/ImageSourceCount.lean) | `posWallCount`, `negWallCount`, `reflWeight1D`, `reflWeight`, `distAtten`, `ismBall`, `ismCount`, `roomTransferFunction`, `roomTransferFunction_eq_sum_init`, `ismCount_succ`, `ismCount_eq_tsum`, `ismArea`, `ismArea_eq_ismCount_sqrt` |
| Sec. 2.1 (`EQ:IS_GCP_MEMO_WT`, `EQ:IS_GCP_MEMO_WT_REFL_BASE`, `EQ:IS_GCP_MEMO_WT_REFL_CONV`, `EQ:IS_GCP_COUNT_MEMO_CONV_FFT`) | [`WeightedVolume.lean`](Papers/arxiv_2606_04358/WeightedVolume.lean) | `ismWeightedArea`, `ismWeightedArea_succ`, `ismWeightedArea_eq_sum_ismBall`, `ismWeightedArea_sub_eq_sum_shell`, `ismWeightedArea_one_closed`, `IntOrthotopeRoom`, `posReflKernel`, `negReflKernel`, `ismWeightedArea_succ_eq_conv`, `ismWeightedArea_eq_addRingConvolution`, `ismWeightedArea_cyclicConv_dft` |
| Sec. 2.2 & Sec. 2.3 (`EQ:SAMPLING_FORWARD`, `EQ:GCP_ISM_SCALE_EQUIV`, `FIG:MEMO_MAP`, `EQ:SAMPLING_FORWARD_LUT`, `EQ:SAMPLING_INV`, `EQ:SAMPLING_INV_LUT`, `EQ:ASSEMBLE_FREQ`, `EQ:RT60`) | [`RirSynthesis.lean`](Papers/arxiv_2606_04358/RirSynthesis.lean) | `scaleRoom`, `ismCount_scaleRoom`, `ismWeightedArea_scaleRoom`, `scaledLutBinCount_natCast`, `forwardRIR`, `forwardRIRLut`, `forwardRIRLut_eq_forwardRIR_of_int_sq`, `normSinc`, `lanczosKernel`, `inverseRIRJumpSum`, `inverseRIRLut`, `inverseRIRLut_eq_shell_sum`, `quantizedDelay_error_le`, `assembleTimeFreqRIR`, `assembleTimeFreqRIR_eq_sum_idft`, `rt60ReflDb`, `rt60ReflMag`, `rt60_axial_attenuation` |
| Sec. 1 & Sec. 3 (`FIG:INVERSE_GCP_HIGH_REFL`, `SEC:INTRO`, `SEC:EXP`) | [`RirMetrics.lean`](Papers/arxiv_2606_04358/RirMetrics.lean) | `reflWeight_neg_both`, `reflWeight_neg_pos`, `reflWeight_alt`, `gaussianTailFraction`, `windowRMS`, `echoDensity`, `schroederEDC`, `schroederEDCDb`, `p50EnergyIndex` |
| Root umbrella module | [`../arxiv_2606_04358.lean`](Papers/arxiv_2606_04358/) | Re-exports all six formalization modules |

## Verification

All Lean 4 modules build cleanly with zero errors, zero warnings, and zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and pass all Lean environment linters and module-system checks (`Papers.arxiv_2606_04358`).

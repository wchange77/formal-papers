# Rate-Distortion under Neural Tracking of Speech: A Directed Redundancy Approach

## Formalization Notes

### 1. Section 3, Lemma 1 (Equation (3))

- **Source location (`arXiv:2501.16762v1`)**: Section 3 (*Directed Redundancy*), Definition 1
  (Equation (2)) and Lemma 1 (Equation (3)).
- **Source statement**: Definition 1 defines the transfer-entropy measurable causal redundancy
  provided to a target process $Z$ via source processes $X$ and $Y$ driven by a hidden redundancy
  process $\phi$ as
  $$I^{\mathrm{red}}(X; Y; Z) \triangleq \min\bigl(\mathbb{TE}(\phi \to Z),
  \mathbb{TE}(\phi \to T_{XZ}), \mathbb{TE}(\phi \to T_{YZ}), \mathbb{TE}(T_{XZ} \to Z),
  \mathbb{TE}(T_{YZ} \to Z), I(T_{XZ}; T_{YZ})\bigr),$$
  where $T_{XZ}$ and $T_{YZ}$ are causal minimal sufficient statistics of $X$ and $Y$ with respect
  to $Z$ satisfying $X^{n-1}|_{Z^{n-1}} - T_{XZ}^{n-1}|_{Z^{n-1}} - Z_n|_{Z^{n-1}}$ and
  $I(T_{XZ}^{n-1}; Z_n \mid Z^{n-1}) = I(X^{n-1}; Z_n \mid Z^{n-1})$ for all $n$. The prose
  preceding Lemma 1 notes: *"The causal sufficient statistics, $T_{XZ}$ and $T_{YZ}$ are
  generally hard to compute and it was suggested in [34] to replace them by their corresponding
  processes. This would then lead to an upper bound on the directed information."* Lemma 1 then
  states:
  $$I^{\mathrm{red}}(X; Y; Z) \leq \min\bigl(\mathbb{TE}(\phi \to Z), \mathbb{TE}(\phi \to X),
  \mathbb{TE}(\phi \to Y), \mathbb{TE}(X \to Z), \mathbb{TE}(Y \to Z)\bigr).$$
- **Mathematical analysis**:
  1. **Process-replacement interpretation ($T_{XZ} = X, T_{YZ} = Y$)**: Replacing $T_{XZ}$ and
     $T_{YZ}$ in Definition 1 by their corresponding processes $X$ and $Y$ (which are always valid
     causal sufficient statistics) and omitting the nonnegative term $I(X; Y)$ yields Equation (3)
     unconditionally (and likewise underlies Section 5, Equation (12), where $T_{E(j) \hat{S}}$
     is replaced by $E(j)$).
  2. **General causal sufficient-statistic interpretation ($T_{XZ} \neq X$)**: For an arbitrary
     causal sufficient statistic $T_{XZ}$ of $X$ with respect to $Z$, sufficiency guarantees
     $\mathbb{TE}(T_{XZ} \to Z) = \mathbb{TE}(X \to Z)$, so the three-term bound
     $$I^{\mathrm{red}}(X; Y; Z) \leq \min\bigl(\mathbb{TE}(\phi \to Z), \mathbb{TE}(X \to Z),
     \mathbb{TE}(Y \to Z)\bigr)$$
     holds unconditionally. However, in the transfer entropy
     $\mathbb{TE}(\phi \to T_{XZ}) = I(\phi^{n-1}; (T_{XZ})_n \mid T_{XZ}^{n-1})$, replacing $X$ by
     a statistic $T_{XZ}$ coarsens the conditioning past $T_{XZ}^{n-1}$ relative to $X^{n-1}$.
     When $X^{n-1}$ contains an auxiliary component that is irrelevant to $Z_n$ (and hence
     discarded by a minimal causal sufficient statistic $T_{XZ}^{n-1}$) but deterministically
     predicts $X_n$, conditioning on $X^{n-1}$ makes $X_n$ deterministic ($\mathbb{TE}(\phi \to X)
     = 0$) whereas conditioning on the reduced past $T_{XZ}^{n-1}$ leaves $(T_{XZ})_n$ informative
     about $\phi^{n-1}$ ($\mathbb{TE}(\phi \to T_{XZ}) > 0$).
- **Counterexample and amended statements in Lean**:
  - **Process-wide `ℝ`-valued counterexample for $T_{XZ} \neq X$**:
    `Papers.arxiv_2501_16762.exists_real_causalSufficientStatProcess_directedRedundancy_gt_upperBound`
    in `Papers/arxiv_2501_16762/DirectedRedundancyCounterexample.lean` constructs two independent
    fair coins $(U, W)$ on `Bool × Bool` with real-valued processes encoded via
    `pairReal(u, w) = 2u + w` and `bitReal(b) ∈ {0, 1}`: $\phi_0 = 2U + W$, $\phi_{k+1} = 0$,
    $X_0 = 2U + W$, $X_1 = W$, $X_{k+2} = 0$, $Y = -X$, $Z_0 = 0$, $Z_1 = U$, $Z_{k+2} = W$, and
    causal minimal sufficient statistics $(T_{XZ})_0 = U$, $(T_{XZ})_1 = W$, $(T_{XZ})_{k+2} = 0$,
    $T_{YZ} = -T_{XZ}$. The proof verifies `Y ≠ X`, `T_XZ ≠ X`, `T_YZ ≠ Y`, the causal Markov graph
    $\phi \to (X, Y) \to Z$ at all $k : \mathbb{N}$, `IsCausalSufficientStatProcess` for all
    $k : \mathbb{N}$, and minimality of $T_{XZ}, T_{YZ}$ under both the literal Definition 1
    transfer-entropy objective and the information-bottleneck objective
    $I(S^{k-1}; X^{k-1} \mid Z^{k-1})$ at all $k : \mathbb{N}$, while at horizon `k = 1`,
    $I^{\mathrm{red}}(X; Y; Z) = \log 2 > 0$ and the five-term minimum on the right-hand side of
    Equation (3) equals $0$.
  - **Unconditional process-replacement bound ($T_{XZ} = X, T_{YZ} = Y$)**:
    `Papers.arxiv_2501_16762.directedRedundancy_self_le_upperBound` (and process-wide
    `directedRedundancyProcess_self_le_upperBound`) in
    `Papers/arxiv_2501_16762/DirectedRedundancy.lean` proves Equation (3) unconditionally when
    $T_{XZ} = X$ and $T_{YZ} = Y$.
  - **Unconditional three-term bound and repaired five-term bound for general $T_{XZ}, T_{YZ}$**:
    `Papers.arxiv_2501_16762.directedRedundancy_le_three_term_min` (and
    `directedRedundancyProcess_le_three_term_min`) proves the unconditional three-term bound for
    all causal sufficient statistics, and `Papers.arxiv_2501_16762.directedRedundancy_le_upperBound`
    (and `directedRedundancyProcess_le_upperBound`) proves the full five-term bound under
    $\mathbb{TE}(\phi \to T_{XZ}) \le \mathbb{TE}(\phi \to X)$ and
    $\mathbb{TE}(\phi \to T_{YZ}) \le \mathbb{TE}(\phi \to Y)$.

## Source & Attribution

- **Title**: *Rate-Distortion under Neural Tracking of Speech: A Directed Redundancy Approach*
- **Author(s)**: Jan Østergaard, Sangeeth Geetha Jayaprakash, Rodrigo Ordoñez
- **Copyright**: Copyright © 2025 Jan Østergaard, Sangeeth Geetha Jayaprakash, Rodrigo Ordoñez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.16762 (`arXiv:2501.16762v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Mathematical Scope

This directory contains a modular Lean 4 formalization of the mathematical definitions, equations,
and theorems of `arXiv:2501.16762v1`, verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero custom axioms, built on canonical
information-theoretic and statistical infrastructure from `Mathlib`, `TauCeti`, and `PaperLib`
(including `PaperLib.InformationTheory.KullbackLeibler.SelfMutualInfo`,
`PaperLib.InformationTheory.KullbackLeibler.BlockGaussian`,
`PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInfo`,
`PaperLib.Statistics.Bayesian.RidgePrecision`, `PaperLib.Statistics.Dependence.Correlation`,
and `PaperLib.Statistics.LinearModel.MultipleOLS`):

- **Core Definitions (`Papers/arxiv_2501_16762/Defs.lean`)**:
  Discrete-time past/present/prefix trajectory operators (`processPast`, `processCurr`,
  `processTuple`, `prefixSlice`); `ℝ≥0∞`-valued Schreiber transfer entropy `transferEntropy`
  (Eq. (1)) over arbitrary standard Borel spaces `[StandardBorelSpace] [Nonempty]`
  (including `ℝ`); fixed-horizon and process-wide causal sufficient statistics
  (`IsCausalSufficientStat`, `IsCausalSufficientStatProcess`); 6-term and 8-term directed
  redundancy (`directedRedundancy`, `directedRedundancyExt`, Definition 1, Eq. (2)) and the
  5-term upper-bound expression (`directedRedundancyUpperBound`, Lemma 1, Eq. (3)); the
  6-electrode left-temporal ($\mathcal{LT}$) layout (`LTElectrode`, `leftTemporalRegion`, Eq. (4),
  Fig. 1(a)); backward linear reconstruction and lagged design matrices (`reconstructStimulus`,
  `reconstructStimulusShift`, `laggedResponseMatrix`, `laggedResponseMatrixShift`, Eq. (5));
  ridge decoder objective and estimator (`ridgeDecoderObjective`, `ridgeLinearDecoder`, Eq. (6));
  correlation distortion (`correlationDistortion`, `correlationDistortionDB`,
  `rvCorrelationDistortion`, `rvCorrelationDistortionDB`, Eq. (8) and Fig. 3); and the Section 5
  EEG transfer-entropy rates (`rateElectrodeToRecon`, `rateStimulusToElectrode`,
  `rateStimulusToRecon`, `eegDirectedRedundancyBound`, Eqs. (9)–(12)).
- **Transfer Entropy Calculus (`Papers/arxiv_2501_16762/TransferEntropy.lean`)**:
  General `ℝ≥0∞`-valued calculus over arbitrary standard Borel alphabets (zero measure, `P`-a.e.
  congruence, self-vanishing, deterministic autoregression vanishing, conditional independence
  equivalence, first-argument conditional mutual information chain rule, joint-past decomposition,
  past-transformation DPI, `Fin 2` and `Fin 1` horizon reductions) together with finite-alphabet
  bridges to discrete `condMutualInfoRVReal` and `shannonEntropyRVReal`.
- **Causal Sufficient Statistics and Lemma 1 (`Papers/arxiv_2501_16762/DirectedRedundancy.lean`,
  `Papers/arxiv_2501_16762/DirectedRedundancyCounterexample.lean`)**:
  Fixed-horizon and process-wide (`∀ k`) properties including literal Definition 1 variational
  minimization (`IsCausalSufficientStatProcess.isMinOn_sufficiencyConstraint`), unconditional
  Lemma 1 under the process substitution $T_{XZ} = X, T_{YZ} = Y$
  (`directedRedundancy_self_le_upperBound`), unconditional 3-term bound
  (`directedRedundancy_le_three_term_min`), repaired 5-term bound
  (`directedRedundancy_le_upperBound`), and a full `ℝ`-valued process-wide counterexample
  (`exists_real_causalSufficientStatProcess_directedRedundancy_gt_upperBound`) when
  $T_{XZ} \neq X$ (see `## Formalization Notes`).
- **Stimulus Reconstruction and Correlation Distortion (`Papers/arxiv_2501_16762/StimulusReconstruction.lean`)**:
  Matrix-vector and shift-indexed equivalences for backward stimulus reconstruction (Eq. (5)),
  strict positive definiteness (`posDef_ridgeDecoderMatrix`), regularized normal equations,
  completion of the square, and unique global optimality for both matrix-form and shift-indexed
  ridge decoders as well as unregularized OLS at $\lambda = 0$ (Eq. (6)); scalar, Hilbert-space,
  `EuclideanSpace ℝ ι`, and empirical normalized MSE–correlation identities
  $\frac{1}{2}\mathbb{E}[\|\hat{S} - S\|^2] = 1 - \rho$ (Eq. (7)); and sign-invariant and
  decibel correlation distortion properties (Eq. (8), Fig. 3), plus the Rademacher benchmark.
- **EEG Rate Redundancy and Deterministic Reconstruction (`Papers/arxiv_2501_16762/EEGRateRedundancy.lean`)**:
  `ℝ≥0∞` EEG rate properties (zero-measure, congruence, `Fin 1` vanishing, finite-alphabet
  finiteness and Shannon-entropy bridges), Section 6 rate-support ordering and exceedance measure
  domination, exact pairwise Lemma 1 characterization
  (`eegDirectedRedundancyBound_eq_inf_pairwise_upperBound`), and Section 5 (remark following
  Eq. (9)) deterministic reconstruction vs. single-electrode mutual-information results (both the
  general continuous / standard-Borel `{0, ⊤}` dichotomy
  `mutualInfo_deterministic_joint_eq_zero_or_top` / `mutualInfo_reconstructStimulus_joint_eq_zero_or_top`
  and the finite-alphabet entropy-finiteness theorem
  `mutualInfo_deterministic_joint_and_single_electrode_le`).
- **Continuous Gaussian Neural Tracking Model (`Papers/arxiv_2501_16762/Witnesses.lean`)**:
  Explicit `ℝ`-valued 6-electrode Gaussian model (`exists_ltElectrode_real_gaussian_tracking_model`)
  on `EuclideanSpace ℝ (Fin 14)` with pairwise distinct `LTElectrode` channels, backward
  reconstruction via `reconstructStimulusShift`, verified zero-mean unit-variance Eq. (7)
  identity, correlation distortion $D = \frac{22}{25}$, negative decibel distortion $D_{\mathrm{dB}} < 0$,
  joint MI `= ⊤` vs. single-electrode MI `< ⊤`, and strict rate ordering
  $0 < R = R_{S \to E} = \frac{1}{2}\log\frac{146}{145} < R_{S \to \hat{S}} = \frac{1}{2}\log\frac{25}{24} < R_{E \to \hat{S}} = \frac{1}{2}\log\frac{29}{24} < \infty$.
- **Empirical Simulation Scope Note**:
  Section 6 (*Simulation Study*, including Table 1 and Figures 2–3) reports
  empirical histograms, binned distortion-rate curves, and MATLAB `mTRF-Toolbox` / `fitlm` linear
  regression $p$-values computed on the 15-subject, 60-trial EEG dataset of Fuglsang et al. (2017).
  Those experimental dataset outputs are empirical observations rather than mathematical theorems;
  all mathematical definitions, rate-support domination inequalities, and decibel correlation
  distortion properties referenced in Section 6 are formalized in `StimulusReconstruction.lean`,
  `EEGRateRedundancy.lean`, and `Witnesses.lean`.

## Section-to-Module Mapping

| Paper Section / Item (`arXiv:2501.16762v1`) | Lean Module | Primary Declarations |
|:--- |:--- |:--- |
| Section 2: Process notation $X^n, X^{n-1}, X_n$ | `Papers/arxiv_2501_16762/Defs.lean` | `processPast`, `processCurr`, `processTuple`, `prefixSlice` |
| Section 3, Eq. (1): Transfer entropy | `Papers/arxiv_2501_16762/Defs.lean`, `Papers/arxiv_2501_16762/TransferEntropy.lean` | `transferEntropy`, `transferEntropy_self`, `transferEntropy_eq_zero_iff`, `transferEntropy_comp_past_le`, `transferEntropy_fin_two`, `toReal_transferEntropy_eq_cond_sub` |
| Section 3, Definition 1 (Eq. (2)): Causal sufficient statistics & directed redundancy | `Papers/arxiv_2501_16762/Defs.lean`, `Papers/arxiv_2501_16762/DirectedRedundancy.lean` | `IsCausalSufficientStat`, `IsCausalSufficientStatProcess`, `IsCausalSufficientStatProcess.isMinOn_sufficiencyConstraint`, `directedRedundancy`, `directedRedundancyExt` |
| Section 3, Lemma 1 (Eq. (3)): Process upper bound & `ℝ`-valued counterexample | `Papers/arxiv_2501_16762/DirectedRedundancy.lean`, `Papers/arxiv_2501_16762/DirectedRedundancyCounterexample.lean` | `directedRedundancyUpperBound`, `directedRedundancy_self_le_upperBound`, `directedRedundancy_le_three_term_min`, `directedRedundancy_le_upperBound`, `exists_real_causalSufficientStatProcess_directedRedundancy_gt_upperBound` |
| Section 4, Eq. (4) & Fig. 1(a): Left-temporal ($\mathcal{LT}$) electrodes | `Papers/arxiv_2501_16762/Defs.lean` | `LTElectrode`, `leftTemporalRegion`, `card_ltElectrode`, `card_leftTemporalRegion`, `sum_ltElectrode` |
| Section 4.1, Eqs. (5)–(6): Backward stimulus reconstruction & ridge decoder | `Papers/arxiv_2501_16762/Defs.lean`, `Papers/arxiv_2501_16762/StimulusReconstruction.lean` | `reconstructStimulus`, `reconstructStimulusShift`, `laggedResponseMatrix`, `laggedResponseMatrixShift`, `ridgeLinearDecoder`, `ridgeDecoderObjective_unique_min`, `isMinOn_reconstructStimulusShift_iff_eq_ridgeLinearDecoder`, `isMinOn_reconstructStimulusShift_zero_iff_eq_ridgeLinearDecoder` |
| Section 4.1, Eqs. (7)–(8) & Fig. 3: Normalized MSE–correlation identity & distortion | `Papers/arxiv_2501_16762/Defs.lean`, `Papers/arxiv_2501_16762/StimulusReconstruction.lean` | `half_mse_eq_one_sub_pearsonCorr`, `half_expected_normSq_sub_euclidean_div_card_eq_one_sub_avg_pearsonCorr`, `empirical_half_mse_eq_one_sub_corr`, `correlationDistortion`, `rvCorrelationDistortion`, `correlationDistortionDB`, `rvCorrelationDistortionDB_lt_zero_of_pos_abs`, `rademacherBool_zero_mean_unit_var_distortion` |
| Section 5, Eqs. (9)–(12) (and remark following Eq. (9)), & Section 6 (rate-support domination) | `Papers/arxiv_2501_16762/EEGRateRedundancy.lean`, `Papers/arxiv_2501_16762/Witnesses.lean` | `rateElectrodeToRecon`, `rateStimulusToElectrode`, `rateStimulusToRecon`, `eegDirectedRedundancyBound`, `support_eegDirectedRedundancyBound_subset_rateStimulusToRecon`, `eegDirectedRedundancyBound_eq_inf_pairwise_upperBound`, `mutualInfo_reconstructStimulus_joint_eq_zero_or_top`, `mutualInfo_deterministic_joint_and_single_electrode_le`, `exists_ltElectrode_real_gaussian_tracking_model` |

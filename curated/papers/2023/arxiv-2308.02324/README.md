# Formalization of `arXiv:2308.02324v3`

Lean 4 formalization of the multi-point intermittent block fading channel model, capacity limits, non-coherent joint transmission (NCJT), phase diversity, Alamouti space-time coding, and coarse OFDM time-synchronization analysis from `arXiv:2308.02324v3`.

## Source & Attribution

- **Title**: *Robust mmWave/sub-THz multi-connectivity using minimal coordination and coarse synchronization*
- **Author(s)**: Lorenzo Miretti, Giuseppe Caire, Sławomir Stańczak
- **Copyright**: Copyright © 2023 Lorenzo Miretti, Giuseppe Caire, Sławomir Stańczak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.02324 (`arXiv:2308.02324v3`); arXiv cs.IT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2308_02324`, contain zero `sorry`, and are proved **under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)** with no external megatheorems or conjecture axioms.

- **Compiled TeX scope**: Every mathematical definition, proposition, lemma, corollary, and analytical remark in the compiled body of `macrodiversity.tex` (up to `\end{document}`, excluding `%`-commented draft blocks and numerical Monte-Carlo simulation plots) is formalized faithfully. Operational Gaussian codebook and scalar decoding formulas taken as starting rate definitions in the paper (e.g., Eq. `(1)` / `(2)`, OFDM DFT decoupling, and Alamouti orthogonal combining) are modeled directly as the paper defines them.
- **Section IV hypothesis repair (`1 / 2 ≤ τ_max`)**: As stated under `τ_max > 0` alone, the four worst-case coarse-synchronization identities (Propositions 8–10 and 12: `prop:C_worstcase`, `prop:C_out_worstcase`, `prop:R_worstcase`, `prop:R_out_worstcase`) fail when `0 < τ_max < 1 / 2`. We formalize explicit counterexamples for `0 < τ_max < 1 / 2` (and concretely `τ_max = 1 / 4`) and prove the sharp repaired statements under `1 / 2 ≤ τ_max`; see [Formalization Notes](#formalization-notes).

## Module Map

| Module | Paper Section | Key Formalized Definitions and Theorems |
| :--- | :--- | :--- |
| [`../arxiv_2308_02324.lean`](Papers/arxiv_2308_02324/) | Umbrella | Exports all eight submodules below. |
| [`Model.lean`](Papers/arxiv_2308_02324/Model.lean) | Sec. II.B | `blockageKernel`, `blockageProb`, `blockageStationaryMeasure`, `blockageKernel_invariant`, `eq_blockageStationaryMeasure_of_invariant`, `hasLaw_eval_of_invariant_markovChainLaw`, `activeCount`, `hasLaw_activeCount_binomial`, `prob_activeCount_pos`, `channelCoeff`, `channelVec`, `IsAdmissibleCSITPolicy`, `instCapacityRate`, `phaseMeasure`, `modelMeasure` |
| [`LogCosineIntegral.lean`](Papers/arxiv_2308_02324/LogCosineIntegral.lean) | App. A (Lemma 1 `lem:closedform`, Lemma 2 `lem:monotone`) | `integral_zero_two_pi_log_one_add_mul_cos`, `integral_zero_pi_log_one_add_mul_cos`, `expected_log_one_add_norm_sq_phaseShift`, `expected_log_one_add_mul_norm_sq_phaseShift`, `closedFormGain`, `strictMonoOn_closedFormGain`, `closedFormGain_pos_gt` |
| [`Capacity.lean`](Papers/arxiv_2308_02324/Capacity.lean) | Sec. II.C (Prop. 1 `prop:C`, Cor. 1, Prop. 2 `prop:C_out`, Fig. 2 CCDF) | `ergodicCapacity`, `ergodicCapacity_eq_sum_binomial`, `IsAdmissibleCSITPolicyAE`, `integral_prod_blockage_phase`, `integral_re_quadForm_channelVec`, `ergodicCapacity_eq_sSup_csit`, `ergodicCapacity_eq_sSup_csit_ae`, `ergodicCapacity_eq_sSup_noCSIT`, `outageRate`, `outageCapacity`, `outageCapacity_eq_max`, `ergodicCapacity_eq_integral_ccdf`, `outageCapacity_le_ergodicCapacity`, `ergodicCapacity_nonvacuity_modelMeasure` |
| [`NonCoherentRates.lean`](Papers/arxiv_2308_02324/NonCoherentRates.lean) | Sec. III.A–B, App. A–B (Prop. 3 `prop:monotonicity`, Prop. 4 `prop:R_NCJT`) | `IsValidTxSelection`, `txSelectionChoice`, `txSelectionPolicy`, `txSelectionErgodicRate`, `ncjtCovMatrix`, `ncjtEffChannel`, `rBar`, `ncjtErgodicRate`, `rBar_strictMono`, `tendsto_prob_inv_mul_norm_sq_phase_sum_ge_one`, `le_liminf_rBar_div_log`, `tendsto_rBar_atTop`, `ncjtErgodicRate_ge_txSelection`, `ncjtErgodicRate_strictMono`, `tendsto_ncjtErgodicRate_atTop` |
| [`PhaseDiversityAndAlamouti.lean`](Papers/arxiv_2308_02324/PhaseDiversityAndAlamouti.lean) | Sec. III.C–D, App. C (Prop. 5 `prop:lln`, Prop. 6 & Cor. 2, Prop. 7, CDD, Alamouti, NCJA) | `phaseDivEffChannel`, `phaseDivInstRate`, `phaseDivInstRate_tail_le`, `phaseDivInstRate_tendstoInProbability`, `rBar_lt_log`, `rBarOut`, `rBarOut_eq_max`, `rBarOut_ge_txSelection`, `rBarOut_le_outageCapacity`, `phaseDiv_ergodicRate_eq_ncjt`, `cddPhase`, `cdd_ergodicRate_eq_ncjt`, `alamoutiTwo_ergodicRate_eq_capacity`, `alamoutiTwo_outageRate_eq_outageCapacity`, `twoTxSelErgodicRate_eq`, `txSelection_lt_twoTxSel`, `ncjaInstRate`, `ncjaBar`, `ncja_ergodicRate_eq_two_mul`, `ncja_tendstoInProbability_two_mul`, `phaseDiv_and_ncja_nonvacuity_productMeasure` |
| [`CoarseSync.lean`](Papers/arxiv_2308_02324/CoarseSync.lean) | Sec. IV | `triPulse`, `delayInt`, `delayFrac`, `fracDelayDFT`, `dft_triPulse_shift_eq`, `subcarrierChannelCoeff`, `normSq_fracDelayDFT`, `normSq_fracDelayDFT_half_le`, `normSq_fracDelayDFT_half_lt`, `ofdmCapacityRateAtDelay`, `ofdmWorstCaseErgodicCap`, `halfDelayCapacityRate`, `halfDelayCapacityLimit`, `ofdmOutageCapAtDelay`, `ofdmWorstCaseOutageCap`, `halfDelayOutageCap`, `halfDelayOutageCapLimit`, `ofdmNCJTRateAtDelay`, `ofdmWorstCaseNCJTRate`, `halfDelayNCJTRate`, `halfDelayNCJTRateLimit`, `ofdmPhaseDivSubcarrierRate`, `rBarSubcarrier`, `ofdmPhaseDivOutageAtDelay`, `ofdmWorstCasePhaseDivOutage`, `rBarSubcarrierHalf`, `halfDelayPhaseDivOutage`, `rBarAsync`, `halfDelayPhaseDivOutageLimit`, `tendsto_avg_log_one_add_half_cos` |
| [`CoarseSyncCapacity.lean`](Papers/arxiv_2308_02324/CoarseSyncCapacity.lean) | Sec. IV.A, App. D (Prop. 8 `prop:C_worstcase`, Prop. 9 `prop:C_out_worstcase`, 6 dB remark) | `counterexample_prop_C_worstcase_of_lt_half`, `counterexample_prop_C_worstcase`, `counterexample_prop_C_out_worstcase_of_lt_half`, `counterexample_prop_C_out_worstcase`, `halfDelayCapacityRate_le_ergodicCapacity`, `prop_C_worstcase_finite`, `prop_C_worstcase_tendsto`, `prop_C_out_worstcase_finite`, `prop_C_out_worstcase_tendsto`, `snr_margin_six_dB`, `prop_C_worstcase_nonvacuity` |
| [`CoarseSyncNCJT.lean`](Papers/arxiv_2308_02324/CoarseSyncNCJT.lean) | Sec. IV.B, App. E–F (Prop. 10 `prop:R_worstcase`, Prop. 11 `prop:hoeffding`, Prop. 12 `prop:R_out_worstcase`) | `rBarSubcarrier_half_le`, `counterexample_prop_R_worstcase_of_lt_half`, `counterexample_prop_R_worstcase`, `counterexample_prop_R_out_worstcase_of_lt_half`, `counterexample_prop_R_out_worstcase`, `prop_R_worstcase_finite`, `prop_R_worstcase_tendsto`, `prop_hoeffding_tail_le`, `prop_hoeffding_tendstoInProbability`, `prop_R_out_worstcase_finite`, `prop_R_out_worstcase_tendsto`, `prop_hoeffding_nonvacuity_productMeasure` |

## Verification

Build the full umbrella module and inspect its axiom usage:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2308_02324
lake exe axioms --module Papers.arxiv_2308_02324
```

## Formalization Notes

This section records statement discrepancies identified between the compiled LaTeX source (`macrodiversity.tex`, `arXiv:2308.02324v3`) and the Lean 4 formalization in `Papers.arxiv_2308_02324`. All counterexample theorems and repaired propositions below compile under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Missing `1 / 2 ≤ τ_max` Hypothesis in Worst-Case Coarse-Synchronization Rates

- **Affected source locations (`macrodiversity.tex`)**:
  - Standing hypothesis `τ_max > 0` (`macrodiversity.tex:498`), CP constraint `D ≥ ⌈τ_max⌉ + 1` (`macrodiversity.tex:520`), and worst-case infima over `τ ∈ [0, τ_max]^L` (Eq. `(8)` `eq:C_worstcase_def` at `535`, Eq. `(9)` `eq:C_out_worstcase_def` at `561`, `eq:R_worstcase_def` at `592`, `eq:R_out_worstcase_def` at `637`).
  - Proposition 8 (`prop:C_worstcase`, `macrodiversity.tex:540–549`, Appendix D `proof:C_worstcase` at `973–986`).
  - Proposition 9 (`prop:C_out_worstcase`, `macrodiversity.tex:566–578`).
  - Proposition 10 (`prop:R_worstcase`, `macrodiversity.tex:595–605`, Appendix E `proof:R_worstcase` at `1001–1009`).
  - Proposition 12 (`prop:R_out_worstcase`, `macrodiversity.tex:640–659`).

- **Discrepancy**:
  In Appendix D (`proof:C_worstcase`, `macrodiversity.tex:978`), the worst-case infimum over `τ ∈ [0, τ_max]^L` is rewritten as an infimum over all fractional delays `δ ∈ [0, 1)^L` and evaluated at the half-sample point `δ_l = 1/2` for all `l`. That rewrite requires `[0, 1)^L` to be covered modulo `ℕ` (or at least requires `1/2` to belong to `[0, τ_max]`). Under the stated assumption `τ_max > 0` alone, whenever `0 < τ_max < 1/2`, every `τ ∈ [0, τ_max]^L` has integer part `d_l = 0` and fractional part `δ_l = τ_l ∈ [0, τ_max]`, so `1/2` is outside `[0, τ_max]^L`. On nonzero subcarriers (`K ≥ 2`), the subcarrier gain `|G_l[k]|^2 = δ_l^2 + (1 - δ_l)^2 + 2 δ_l (1 - δ_l) cos(2π k / K)` decreases strictly on `[0, 1/2]`, making all four worst-case infima **strictly greater** than the claimed half-sample formulas when `0 < τ_max < 1/2` (and `L ≥ 1, K ≥ 2, P > 0, p_B < 1`).

- **Verified Lean 4 counterexamples (`Papers.arxiv_2308_02324`)**:
  Using the concrete configuration `L = 1`, `K = 2`, `D = 2` (satisfying `⌈τ_max⌉ + 1 = 2 ≤ D` via `cp_length_two_sufficient_of_le_one` and `cp_length_two_sufficient_quarter`), `p_B = 1/2`, `P = 1`, and `τ_max = 1/4` (as well as every `0 < τ_max < 1/2`), the half-sample rate equals `(1/8) * log 2` while every delay in `[0, τ_max]` achieves at least `(1/8) * (log 2 + log (1 + (1 - 2 * τ_max)^2)) > (1/8) * log 2`:
  - `CoarseSyncCapacity.lean`:
    - `counterexample_prop_C_worstcase_of_lt_half` and `counterexample_prop_C_worstcase` (refutes Proposition 8 `prop:C_worstcase` for `0 < τ_max < 1/2`)
    - `counterexample_prop_C_out_worstcase_of_lt_half` and `counterexample_prop_C_out_worstcase` (refutes Proposition 9 `prop:C_out_worstcase` for `0 < τ_max < 1/2`)
  - `CoarseSyncNCJT.lean`:
    - `counterexample_prop_R_worstcase_of_lt_half` and `counterexample_prop_R_worstcase` (refutes Proposition 10 `prop:R_worstcase` for `0 < τ_max < 1/2`)
    - `counterexample_prop_R_out_worstcase_of_lt_half` and `counterexample_prop_R_out_worstcase` (refutes Proposition 12 `prop:R_out_worstcase` for `0 < τ_max < 1/2`)

- **Sharp repair (`1 / 2 ≤ τ_max`)**:
  Adding the minimal condition `1 / 2 ≤ τ_max` makes `(1/2, ..., 1/2) ∈ [0, τ_max]^L` admissible while remaining globally minimal over all `τ ∈ ℝ^L`, restoring both the finite-`K` equalities and the large-`K` limits (`prop_C_worstcase_finite`, `prop_C_worstcase_tendsto`, `prop_C_out_worstcase_finite`, `prop_C_out_worstcase_tendsto`, `prop_R_worstcase_finite`, `prop_R_worstcase_tendsto`, `prop_R_out_worstcase_finite`, `prop_R_out_worstcase_tendsto`). Joint non-vacuity of the repaired hypotheses is verified in `prop_C_worstcase_nonvacuity` and `prop_hoeffding_nonvacuity_productMeasure`.

### 2. Minor Notational and Hypothesis Formalization Notes

These local refinements make implicit source conventions explicit without contradicting any mathematical claim:

- **One-step Markov transitions and non-degeneracy (`macrodiversity.tex:127, 140`)**: The compiled formula writes `p := Pr(β_{l,t+i} = 0 | β_{l,t} = 1)` (with `i` denoting a one-step lag) and defines `p_B := p / (p + q)`. `Model.lean` models the one-step transition kernel `blockageKernel p q` and requires `0 < (p : ℝ) + (q : ℝ)` for uniqueness of `blockageStationaryMeasure`.
- **Two-sided limit vs. `liminf` in Appendix A (`macrodiversity.tex:843, 851`)**: Equation (`843`) has a minor subscript typo `\theta_{i+i}` for `\theta_{i+1}`, and (`851`) writes `\lim_{i→∞} \bar{R}(i)/\log(1+iP) ≥ e^{-1}` whereas the argument proves the `liminf` lower bound `exp (-1) ≤ Filter.liminf (fun i ↦ rBar i P / Real.log (1 + i * P)) Filter.atTop` (`le_liminf_rBar_div_log`), which directly yields `tendsto_rBar_atTop` (Proposition 3 `prop:monotonicity`) without needing separate proof that the ratio limit exists.
- **Even transmitter count in NCJA (`macrodiversity.tex:477–488`)**: Pairing transmitters into `(1, ..., L/2)` and `(L/2 + 1, ..., L)` implicitly assumes `L` is even; `PhaseDiversityAndAlamouti.lean` states the two-cluster NCJA results (Proposition 7) both for general paired sizes `M` (`ncja_ergodicRate_eq`, `ncja_tendstoInProbability`) and for `L = 2 * M` via `firstHalf`/`secondHalf` (`ncja_ergodicRate_eq_two_mul`, `ncja_tendstoInProbability_two_mul`).

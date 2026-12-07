# Achieving Low Latency at Low Outage: Multilevel Coding for mmWave Channels

Lean 4 formalization of the mathematical model, closed-form probability mass functions, channel
polarization asymptotics, symmetric multilevel coding (`MC`), low-complexity reduced-complexity
multilevel coding (`MC-RC`), and quality-of-service (`QoS`) outage guarantees from Mine Gokce Dogan,
Jaimin Shah, Martina Cardone, Christina Fragouli, Wei Mao, Hosein Nikopour, and Rath Vannithamby,
*Achieving Low Latency at Low Outage: Multilevel Coding for mmWave Channels* (`arXiv:2402.06941v1`).

## Source & Attribution

- **Title**: *Achieving Low Latency at Low Outage: Multilevel Coding for mmWave Channels*
- **Author(s)**: Mine Gokce Dogan, Jaimin Shah, Martina Cardone, Christina Fragouli, Wei Mao, Hosein Nikopour, Rath Vannithamby
- **Copyright**: Copyright © 2024 Mine Gokce Dogan, Jaimin Shah, Martina Cardone, Christina Fragouli, Wei Mao, Hosein Nikopour, Rath Vannithamby (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.06941 (`arXiv:2402.06941v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

- **Scope**: All mathematical definitions, derivations, propositions, remarks, optimization
  formulations, and analytical system guarantees in `ICC2023_v1MC.tex`
  (`arXiv:2402.06941v1`) are formalized. Numerical simulation plots (`Fig. 2`–`Fig. 7` empirical
  Monte Carlo curves) are non-theorem experimental evaluations and are outside the formal theorem
  scope, while the analytical design equations and guarantees accompanying them are proved.

## Module Map

- [`Papers/arxiv_2402_06941.lean`](Papers/arxiv_2402_06941/): Root umbrella re-exporting all
  formalization modules.
- [`Papers/arxiv_2402_06941/Defs.lean`](Papers/arxiv_2402_06941/Defs.lean): Discrete-time Poisson-arrival constant-duration
  blockage model, single-path and multi-path packet reception PMFs, outage probability, average
  information rate, transmission delay, and feasible coding simplices (`MC`, `MC-RC`, `EC-RO`,
  `MC-QoS`).
- [`Papers/arxiv_2402_06941/ChannelPMF.lean`](Papers/arxiv_2402_06941/ChannelPMF.lean): Poisson arrival slot-blockage link
  (`eq:eps_alpha`), cylinder probability factorization on `BlockageTrace L T`, exact single-path
  packet reception PMF (`Proposition 1`, `prop:pmf`, `Appendix B`), closed-form polynomial
  representations (`Appendix C`), and multi-path PMF convolution normalization.
- [`Papers/arxiv_2402_06941/AsymptoticsAndCoding.lean`](Papers/arxiv_2402_06941/AsymptoticsAndCoding.lean): Asymptotic
  channel polarization regimes as `T → ∞` (`Proposition 2`, `Appendix C`), `MC` average rate
  identities (`Remark 2`), strict concavity, uniqueness, and rate-diversity monotonicity of `MC`
  optimization (`Section IV-A`), subset optimality of `MC-RC` (`Section IV-B`), and `EC-RO` vs `MC`
  QoS rate guarantees (`Section V`).
- [`Papers/arxiv_2402_06941/SystemGuarantees.lean`](Papers/arxiv_2402_06941/SystemGuarantees.lean): End-to-end multi-path
  trace distribution equivalence, Cauchy-Schwarz diversity support bound, large-`μ` full-support
  theorem, graceful rate degradation and priority-level outage guarantees, and concrete parameter
  witnesses (`Fig. 4`, `Section V`).

## Source-to-Lean Correspondence

| Paper Location (`ICC2023_v1MC.tex`) | Mathematical Result | Lean Declaration(s) (`Papers.arxiv_2402_06941`) |
|:--- |:--- |:--- |
| Section II–III, `eq:eps_alpha` | Poisson arrival slot-blockage probability `ε_j = 1 - exp(-α_j)` | `slotBlockageProb`, `poisson_zero_prob`, `poisson_at_least_one_prob` |
| Section III, `prop:pmf`, Appendix B | Single-path packet reception PMF `P_{X_j}(r)` for `L ≥ T` | `prop_pmf`, `prop_pmf_pos`, `prop_pmf_zero` |
| Appendix C, eq. (14) | Closed-form polynomial expressions and normalization of `singlePathPMF` | `singlePathZeroProb_closed`, `singlePathPosProb_lt_closed`, `singlePathPosProb_top_closed`, `sum_singlePathPMFFun`, `singlePathPMF` |
| Section III, `eq:P_X` | Multi-path total packet reception convolution PMF and trace equivalence | `pmfConv`, `multiPathPMF`, `sum_multiPathPMF_eq_one`, `multiPath_traceEventProb_eq_multiPathPMF`, `poisson_multiPath_traceEventProb` |
| Section III, `eq:outage`, `eq:R_EC` | Outage probability `P_out(k)`, erasure channel rate `R_EC(k)`, and transmission delay | `outageProb`, `successProb`, `erasureAvgRate`, `transmissionDelay` |
| Section III–IV, `prop:asymp`, Appendix C | Asymptotic channel polarization (`ε_j T → c_j` vs `ε_j T → ∞`) and multi-path concentration | `prop_asymptotic_regime_one`, `prop_asymptotic_regime_two`, `multipath_polarization_concentration` |
| Section IV, `eq:R_MC`, `Remark 2` | Symmetric multilevel coding instantaneous rate and expected rate equivalence | `mcInstRate`, `mcAvgRate`, `mcAvgRate_eq_sum_erasureAvgRate`, `mcAvgRate_eq_expectation` |
| Section IV-A, `eq:MC_opt` | Concavity, unique maximizer, `μ = 0` specialization, tradeoff monotonicity, and full support for `μ > H T / 2` | `mcObjective`, `mcSimplex`, `exists_mcObjective_maximizer`, `mcObjective_strictly_concave`, `unique_mcObjective_maximizer`, `mcObjective_zero_mu_le_single`, `mcObjective_tradeoff_mono`, `inv_sum_sq_le_activeCodeCount`, `strict_support_of_large_mu` |
| Section IV-B, `eq:MC_RC_opt` | Reduced-complexity `MC-RC` subset (`|supp(f)| ≤ H`) and rate-diversity suboptimality | `mcrcSupport`, `mcrcSimplex`, `card_mcrcSupport`, `mcrc_le_mc_optimal` |
| Section V, `eq:EC_RO`, `eq:MC_QoS` | `EC-RO` baseline vs `MC` QoS optimization, graceful rate degradation, and priority-level outage guarantees | `ecroIndex`, `ecroRate`, `mcQoSSimplex`, `mcQoS_rate_guarantee`, `rateOutageProb`, `mc_priority_level_outage_le`, `exists_unique_mcQoS_maximizer`, `mcQoS_outage_prob_le`, `ecroRate_infeasible_anti`, `witness_fig4_design`, `witness_section5_qos` |

## Building & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2402_06941'
lake exe axioms --module 'Papers.arxiv_2402_06941'
```

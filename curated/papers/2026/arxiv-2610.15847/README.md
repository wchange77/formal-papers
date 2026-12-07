# Residual-Information Generalization Bounds Under Selective Privacy: Extended Version

Formalization of Amirreza Zamani, Parastoo Sadeghi, and Mikael Skoglund,
*"Residual-Information Generalization Bounds Under Selective Privacy: Extended Version"*
(`arXiv:2610.15847v1`), under standard Lean axioms.

## Source & Attribution

- **Title**: *Residual-Information Generalization Bounds Under Selective Privacy: Extended Version*
- **Author(s)**: Amirreza Zamani, Parastoo Sadeghi, Mikael Skoglund
- **Copyright**: Copyright © 2026 Amirreza Zamani, Parastoo Sadeghi, Mikael Skoglund (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.15847 (`arXiv:2610.15847v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview and Scope

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, and appendix
derivations of `arXiv:2610.15847v1` (Sections I–XI and Appendices A–P; Section XII is a concluding
discussion with no formal claims) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with no external axiomatized megatheorems or unproved conjecture hypotheses.

Given i.i.d. private-task pairs $(X_i, Y_i)_{i=1}^n \sim P_{XY}^{\otimes n}$ on finite alphabets, a
randomized learner producing $W$ in a general standard Borel space $\mathcal{W}$ under a selective
mutual-information privacy constraint $I(W; X^n) \le \epsilon_n$, and a measurable loss function
$\ell : \mathcal{W} \times \mathcal{Y} \to \mathbb{R}$ that is $\sigma^2$-sub-Gaussian under the
task marginal $P_Y$, the paper bridges the mismatched privacy and task coordinates via the
residual-information certificate
$$\mathsf{h}_\epsilon(P_{XY}) = \min\{H(Y), H(Y \mid X) + \epsilon\}$$
and establishes:

1. **Residual-Information Transfer & Selective-Privacy Generalization (Sections I–IV)**:
   - Without any Markov condition on $(U, X, Y)$ (for any standard Borel $U$), $I(U; X) \le \epsilon$
     implies $I(U; Y) \le \mathsf{h}_\epsilon(P_{XY})$, and at blocklength $n$ under i.i.d. data,
     $$I(W; Y^n) \le \min\{n H(Y), n H(Y \mid X) + \epsilon_n\}$$
     and
     $$|\mathbb{E}[\mathrm{gen}(W, Y^n)]| \le
       \sqrt{2\sigma^2 \min\left\{H(Y), H(Y \mid X) + \frac{\epsilon_n}{n}\right\}}.$$
   - Task-compression budgets $I(W; Y^n) \le \rho_n$ remove the residual floor $H(Y \mid X)$, while
     coordinatewise budgets $I(W; X_i) \le \epsilon_i$ yield an individual-sample refinement that
     reduces to the block bound via superadditivity $\sum_{i=1}^n I(W; X_i) \le I(W; X^n)$,
     concavity of $u \mapsto \sqrt{\mathsf{h}_u(P_{XY})}$, and doubly-stochastic majorization.
2. **Obstruction, Exact Transfer Achievability & Generalization Rate Tightness (Section III)**:
   - For an independent-residual source $Y = (X, N)$ with $N \perp X$, releasing $W = N^n$ leaks
     zero private information ($I(W; X^n) = 0$) while retaining $I(W; Y^n) = n H(N) = n H(Y \mid X)$.
   - Explicit Bernoulli erasure-channel constructions attain the information-transfer bound
     $\mathsf{h}_\epsilon(P_{XY})$ and its blocklength-$n$ counterpart for both deterministic-task
     sources $Y = f(X)$ and independent-residual sources $Y = (X, N)$.
   - For odd $n = 2m + 1$ and uniform $X = Y \in \{-1, +1\}$, passing the majority vote
     $T_n = \mathrm{sign}(\sum_{i=1}^n Y_i)$ through a binary symmetric channel with correlation
     $\eta \in [0, 1]$ yields $I(W; X^n) = I(W; Y^n) = d(\eta)$,
     $\mathbb{E}[\mathrm{gen}(W, Y^n)] = \frac{\eta}{2n} \mathbb{E}|S_n|$ with exact closed form
     $\mathbb{E}|S_{2m+1}| = \frac{2m+1}{4^m}\binom{2m}{m} \sim \sqrt{2n/\pi}$, achieved-to-block
     bound ratio converging to $\sqrt{2 / \pi}$ along $\eta_n \downarrow 0$, coordinatewise
     information $I(W; X_i) = I(W; Y_i) = d(q_n)$ with $q_n = \frac{\eta}{n} \mathbb{E}|S_n|$, and
     asymptotically exact individual-sample bound ratio converging to $1$.
3. **Posterior-Variation Guarantee, Rate Classification & Inverse Design (Sections V–VII)**:
   - Bounding the $\ell_1$ posterior variation $\|P_{X_i \mid W = w} - P_X\|_1 \le \delta_i$ (via
     regular conditional distributions `condDistrib` for standard Borel $W$, and via explicit
     elementary posteriors `posteriorMeasure` for finite $W$) implies
     $D(P_{X_i \mid W = w} \| P_X) \le \chi^2(P_{X_i \mid W = w} \| P_X) \le \delta_i^2 / p_{\min}$
     and $I(W; X_i) \le \delta_i^2 / p_{\min}$.
   - Necessary and sufficient conditions for the privacy-only certificate to vanish as $n \to \infty$
     ($H(Y \mid X) = 0$ and $\epsilon_n / n \to 0$), vanishing under sublinear task compression
     $\rho_n / n \to 0$, polynomial scaling regimes, and exact inversion of the certificate for a
     target gap $\gamma > 0$ in terms of the information tolerance $\tau_\gamma = \gamma^2 / (2\sigma^2)$.
4. **Fixed-Horizon Adaptive Application, Schedules, Task Reduction & Binary Illustration
   (Sections VIII–XI)**:
   - Roundwise conditional mutual-information ledgers $I(V_k; X^n \mid \Pi_{k-1}) \le e_{n,k}$ and
     $I(V_k; Y^n \mid \Pi_{k-1}) \le r_{n,k}$ on standard Borel transcripts sum over $K$ adaptive
     rounds by the chain rule and transfer to any randomized post-processing $W_K$ of $\Pi_K$.
   - The one-time-pad XOR synergy diagnostic ($V_1 = R$, $V_2 = B \oplus R$) demonstrates that zero
     marginal leakages ($I(V_1; B) = I(V_2; B) = 0$) can coexist with full joint and conditional
     leakage $I((V_1, V_2); B) = I(V_2; B \mid V_1) = H(B) = \log 2$.
   - Constant, geometric, harmonic, summable $p$-series ($p > 1$), and polynomial update schedules,
     full-sample conditional ledgers, loss-aware task reduction $R = \phi(Y)$, Fano predictability
     upper bounds via a decoder $g : \mathcal{X} \to \mathcal{Y}$, the binary symmetric task channel
     $Y = X \oplus N$ with $X \sim \mathrm{Bernoulli}(1/2)$ and $N \sim \mathrm{Bernoulli}(\theta)$,
     and a joint non-vacuity witness on the continuous standard Borel learner space $W = \mathbb{R}$.

## Section-to-Module Mapping

| Paper Section / Appendix | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Sections I–II & Appendices B, O (Risk model, $\mathsf{h}_\epsilon$, Proposition 1 `\label{prop:h-properties}`, Lemma 2 `\label{lem:transfer}`, full-sample identity `\eqref{eq:full-sample-identity}`) | `Papers/arxiv_2610_15847/Transfer.lean` | `populationRisk`, `empiricalRisk`, `genError`, `centeredEmpiricalAvg`, `IsSubgaussianLoss`, `isSubgaussianLoss_of_mem_Icc`, `residualInfoCert`, `residualInfoCertRV`, `residualInfoCert_eq_add_min`, `continuous_residualInfoCert`, `monotone_residualInfoCert`, `concaveOn_residualInfoCert`, `lipschitzWith_residualInfoCert`, `residualInfoCert_zero`, `residualInfoCert_of_mutualInfo_le`, `toReal_mutualInfoRV_le_residualInfoCertRV`, `toReal_mutualInfoRV_block_le_residualInfoCertRV`, `toReal_mutualInfoRV_prod_right_eq_add_condMutualInfoRV`, `toReal_mutualInfoRV_postprocess_le_residualInfoCertRV` |
| Sections II–IV & Appendices A, C, E, F (Lemma 1 `\label{lem:mi-gen}`, Theorem 1 `\label{thm:main}`, Theorem 3 `\label{thm:compression}`, `\eqref{eq:ismi}`, Theorem 4 `\label{thm:individual}`, block superadditivity `\eqref{eq:block-individual}`) | `Papers/arxiv_2610_15847/Generalization.lean` | `IsIIDSample`, `abs_integral_genError_le_sqrt_mutualInfoRV`, `abs_integral_genError_le_sum_sqrt_mutualInfoRV`, `IsSelectivelyPrivate`, `shannonEntropyRVReal_iid_eq`, `condEntropyRVReal_iid_eq`, `thm_main_info_le`, `thm_main_gen_le`, `thm_compression_info_le`, `thm_compression_gen_le`, `thm_individual_coord_info_le`, `thm_individual_gen_le`, `sum_toReal_mutualInfoRV_le_block` |
| Section III & Appendices D, K (Proposition 2 `\label{prop:obstruction}`, Theorem 2 `\label{thm:transfer-tight}`) | `Papers/arxiv_2610_15847/Achievability.lean` | `prop_obstruction_private_info_eq_zero`, `prop_obstruction_task_info_eq`, `prop_obstruction_block_condMutualInfo_eq`, `erasureChannel`, `thm_transfer_tight_deterministic`, `thm_transfer_tight_independent_residual`, `thm_transfer_tight_block_deterministic`, `thm_transfer_tight_block_independent_residual` |
| Section III-A & Appendix K (Proposition 3 `\label{prop:gen-tight}`, noisy-majority rate tightness and individual-sample asymptotic exactness) | `Papers/arxiv_2610_15847/RateTightness.lean` | `binarySymInfo`, `binarySymInfo_sub_half_sq_bounds`, `tendsto_binarySymInfo_div_sq`, `noisyMajority`, `prop_gen_tight_mutualInfo_eq`, `prop_gen_tight_expected_genError_eq`, `prop_gen_tight_main_bound_rhs`, `prop_gen_tight_coord_corr_eq`, `prop_gen_tight_coord_mutualInfo_eq`, `prop_gen_tight_individual_bound_rhs`, `integral_abs_majoritySum_eq_centralBinom`, `tendsto_expected_abs_majoritySum_div_sqrt`, `prop_gen_tight_tendsto_div_sqrt_pi`, `prop_gen_tight_tendsto_div_main_bound`, `prop_gen_tight_individual_tendsto_one` |
| Sections IV–V & Appendices F, G, L (Majorization, Jensen reduction, nonuniform budgets, Corollary 1 `\label{cor:tv}`) | `Papers/arxiv_2610_15847/PosteriorVariation.lean` | `concaveOn_Ici_sqrt_residualInfoCert`, `sum_sqrt_residualInfoCert_le_of_doublyStochastic`, `sum_sqrt_residualInfoCert_le_of_sum_le`, `individual_bound_le_main_bound`, `deterministicIndividualBound`, `deterministicIndividualBound_le_sqrt_sum`, `deterministicIndividualBound_active_subset`, `minPosMass`, `tvDist_eq_sum_abs_real`, `toReal_chiSqDiv_eq_sum_of_ac`, `discreteKLDiv_le_toReal_chiSqDiv`, `toReal_chiSqDiv_le_sq_tvDist_div_minPosMass`, `toReal_mutualInfoRV_le_div_minPosMass_of_condDistrib_l1`, `cor_tv_gen_le`, `cor_tv_gen_le_deterministic_uniform`, `posteriorMeasure`, `cor_tv_gen_le_discrete` |
| Sections VI–VII & Appendices H, M, P (Proposition 4 `\label{prop:rates}`, polynomial regimes, Corollary 2 `\label{cor:inverse-design}`) | `Papers/arxiv_2610_15847/RatesAndDesign.lean` | `prop_rates_tendsto_limit`, `prop_rates_vanish_iff`, `prop_rates_compression_vanish`, `poly_privacy_gen_le`, `poly_compression_gen_le`, `poly_update_gen_le`, `infoTolerance`, `cor_inverse_design_privacy_iff`, `cor_inverse_design_combined_iff`, `cor_inverse_design_sample_iff`, `cor_inverse_design_impossible` |
| Sections VIII–IX & Appendices I, N (Corollary 3 `\label{cor:adaptive}`, XOR synergy diagnostic, update schedules incl. $p$-series, full-sample ledger) | `Papers/arxiv_2610_15847/Adaptive.lean` | `transcriptPrefix`, `toReal_mutualInfoRV_transcript_eq_sum`, `toReal_mutualInfoRV_transcript_le_sum`, `condMutualInfoRV_postprocess_seed_eq_zero`, `toReal_mutualInfoRV_postprocess_seed_le`, `cor_adaptive_privacy_gen_le`, `cor_adaptive_combined_gen_le`, `synergyMeasure`, `synergy_marginal_first_eq_zero`, `synergy_marginal_second_eq_zero`, `synergy_joint_eq_shannonEntropy`, `synergy_cond_eq_shannonEntropy`, `sum_constant_schedule`, `sum_geometric_schedule_le`, `sum_harmonic_schedule_le`, `summable_pSeries_schedule`, `sum_pSeries_schedule_le`, `adaptive_poly_horizon_gen_le`, `cor_adaptive_full_ledger_gen_le` |
| Sections X–XI & Appendix J (Corollary 4 `\label{cor:task-reduction}`, Corollary 5 `\label{cor:fano}`, binary symmetric illustration, joint non-vacuity witness) | `Papers/arxiv_2610_15847/ReductionAndIllustration.lean` | `populationRisk_comp_eq`, `genError_comp_eq`, `cor_task_reduction_info_le`, `cor_task_reduction_gen_le`, `shannonEntropyRVReal_comp_le_self`, `condEntropyRVReal_comp_left_le`, `residualInfoCertRV_comp_le`, `predictionError`, `condEntropyReal_swap_le_fano`, `cor_fano_gen_le`, `bernoulliBoolMeasure`, `binarySymmetricJoint`, `shannonEntropyReal_snd_binarySymmetricJoint`, `condEntropyReal_swap_binarySymmetricJoint`, `binary_illustration_gen_le`, `binary_illustration_compression_gen_le`, `hasDerivAt_binEntropy_pos`, `strictMonoOn_binEntropy_Icc`, `main_theorems_nonvacuity_witness` |

## Formalization Notes

None.

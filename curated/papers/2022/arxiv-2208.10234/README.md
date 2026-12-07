# Time Encoding via Unlimited Sampling: Theory, Algorithms and Hardware Validation (`arXiv:2208.10234v1`)

Lean 4 formalization of Dorian Florescu and Ayush Bhandari, *Time Encoding via Unlimited Sampling: Theory, Algorithms and Hardware Validation* (`arXiv:2208.10234v1`, Section I–IV and Section VI).

## Source & Attribution

- **Title**: *Time Encoding via Unlimited Sampling: Theory, Algorithms and Hardware Validation*
- **Author(s)**: Dorian Florescu, Ayush Bhandari
- **Copyright**: Copyright © 2022 Dorian Florescu, Ayush Bhandari (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.10234 (`arXiv:2208.10234v1`); DOI: https://doi.org/10.1109/TSP.2022.3210748; arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Covered scope**: All mathematical definitions, lemmas, propositions, theorems, and Algorithm 1 in Sections I–IV and Section VI of `main_new_AB_Arxiv.tex` (`arXiv:2208.10234v1`), including the ASDM encoder, modulo-hysteresis operator, nonuniform divided-difference calculus, single- and multi-fold thresholding and greedy clustering recovery, sufficient recovery conditions, and global `L²(ℝ)` reconstruction error bounds.
- **Repaired statement discrepancies**: Four statements in the preprint require tightened parameter ranges, corrected indices, or strengthened hypotheses to hold in full generality (`h ∈ (0, λ)` for sign dichotomy and output range containment in Definition 1, `lem:km_kM` threshold index `ϕ_{1,k+1}`, `(N + 1)`-interval fold separation `S2PlusOneCond` for sequential greedy clustering, and the small-amplitude guard `N = 2 ∨ λ_h ≤ e N g_∞` in Lemma 3 Item 2). Each discrepancy is documented with a compiling counterexample and a sharp theorem in [Formalization Notes](#formalization-notes).
- **Modeling conventions**:
  - Real `Ω`-band-limited Paley–Wiener signals `PW_Ω` are represented by continuous functions satisfying `MeasureTheory.IsRealBandLimited Ω g`.
  - ASDM trigger sequences `IsASDMTriggerSeq δ b x t` are indexed bi-infinitely over `k : ℤ` with `t 0 = 0`, matching the steady-state initialization `y₀ = -δ` implicit when applying the `t`-transform for `k ≥ 0` in Section III-C.
- **Out-of-scope empirical sections**: Section V (*Numerical and Hardware Experiments*, lines 719–799) reports synthetic numerical plots and hardware prototype oscilloscope measurements rather than mathematical theorems and is not formalized in Lean.

## Module Map

### Paper Modules (`Papers.arxiv_2208_10234`)

| Module | Contents |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2208_10234/Defs.lean) | `supNorm`, `idealModulo`, `lambdaH`, `hStar`, `foldResidual`, `primG`, `primFoldResidual`, `asdmCharge`, `IsASDMTriggerSeq`, `asdmSampleX`, `fwdDiff`, `nonuniformDiff`, `muKernel`, `betaKernel`, `phi0`, `phi1`, `psiThreshold`, `exceedanceSet`, `estFoldSign`, `estFoldTime`, `sequentialClusters`, `S1Cond`, `S2Cond`, `S2PlusOneCond`, `kappaFactor` |
| [`ModuloHysteresis.lean`](Papers/arxiv_2208_10234/ModuloHysteresis.lean) | Fold sets (`firstFoldSet`, `nextFoldSet`), `sInf` attainment, jump dichotomy, `moduloFoldChain`, Lemma 1 (`moduloFoldChain_separation`) |
| [`ModuloOutput.lean`](Papers/arxiv_2208_10234/ModuloOutput.lean) | Finiteness on `PW_Ω` (`exists_moduloFoldChain_eq_none` for `0 ≤ h < lam`), `moduloFoldList`, `moduloResidual`, `moduloHysteresisOut`, amplitude containment (`abs_moduloHysteresisOut_le` for `0 < h < lam`), backwards compatibility (`moduloHysteresisOut_eq_self_of_abs_lt` for `0 ≤ h < lam`), zero-net-sign balance, `h = 0` counterexample (`moduloHysteresisOut_zero_hyst_counterexample`) |
| [`ASDMEncoder.lean`](Papers/arxiv_2208_10234/ASDMEncoder.lean) | Existence and uniqueness of `asdmTriggerSeq`, inter-spike bounds (`eq:ISIbounds`), `IsSeparatedSamplingGrid` certification, MEDS sample equation (`eq:expanded_Z`), standalone ASDM iterative reconstruction (`tendsto_asdm_localAverageIter`) |
| [`NonuniformDiff.lean`](Papers/arxiv_2208_10234/NonuniformDiff.lean) | Uniform limit `nonuniformDiff_uniform_eq`, polynomial annihilation, Proposition 1 (`prop_boundDG`), Proposition 2 (`prop2_Eg_mu_beta`), Section VI kernel support/sign/edge/interior/threshold bounds |
| [`SingleFold.lean`](Papers/arxiv_2208_10234/SingleFold.lean) | Envelope minimax bounds, Lemma 2 (`lem_km_kM`), Theorem 1 (`th_convergence_tau_of_cluster`, `th_convergence_tau`), threshold counterexample (`lem_km_kM_paper_counterexample`) |
| [`SufficientConditions.lean`](Papers/arxiv_2208_10234/SufficientConditions.lean) | `foldBin`, multi-fold support (`supp_nonuniformDiff_primFoldResidual`), Lemma 3 Item 1 & Item 2 (`S1Cond_implies_abs_nonuniformDiff_primG_lt`, `S2PlusOneCond_implies_fold_separation`, `sufficient_conditions_item2`), small-amplitude counterexample (`sufficient_conditions_item2_counterexample`) |
| [`SequentialRecovery.lean`](Papers/arxiv_2208_10234/SequentialRecovery.lean) | Finite exceedance sets, `IsRecoveredFoldCluster`, sequential greedy recovery (`sequentialClusters_eq_of_separated_folds`, `meds_sequential_fold_recovery`), `S₂` clustering counterexample (`S2Cond_sequentialClusters_counterexample`) |
| [`InputReconstruction.lean`](Papers/arxiv_2208_10234/InputReconstruction.lean) | Algorithm 1 (`estFoldsFromSeq`, `estFoldResidual`, `medsClusters`, `estDeltaG`, `medsReconstructIter`), Proposition 3 (`prop_final_error_bound`, `prop_final_error_bound_of_item2`), backwards compatibility (`meds_backwards_compatible_of_abs_lt`), joint non-vacuity witness (`exists_meds_recovery_witness`) |

### Shared Harmonic-Analysis Foundations (`PaperLib.Analysis.Fourier.*`)

- `PaperLib.Analysis.Fourier.BernsteinInequality`: $L^\infty$ Bernstein derivative bounds and Paley–Wiener $C^\infty$ / decay-at-infinity lemmas for `MeasureTheory.IsRealBandLimited`.
- `PaperLib.Analysis.Fourier.BandLimitedSinc`: compact-interval endpoint and midpoint Wirtinger inequalities and reproducing `L²` theory of `MeasureTheory.bandlimitedSinc`.
- `PaperLib.Analysis.Fourier.SpectralBernstein`: derivative closure and $L^2$ Plancherel–Bernstein inequalities for `IsBandLimited` and `IsRealBandLimited`.
- `PaperLib.Analysis.Fourier.LocalAverageSampling`: `IsSeparatedSamplingGrid`, `localAverageSeq`, Bessel midpoint sinc synthesis `sincMidpointSynthesis`, Gröchenig's contraction estimate, and geometric/perturbed convergence of `localAverageIter`.

## Source-to-Lean Correspondence

| Compiled Source Item (`main_new_AB_Arxiv.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Section II-A–B (`eq:ttransform`, `eq:IFdynrange`, `eq:rec_local_av`) | `IsASDMTriggerSeq`, `asdmTriggerSeq`, `isASDMTriggerSeq_asdmTriggerSeq`, `IsASDMTriggerSeq.eq_asdmTriggerSeq`, `tendsto_asdm_localAverageIter` |
| Section III-A–B, Definition 1 (`eq:fold`, `def:cont_modulo`, `eq:zt`) | `idealModulo`, `lambdaH`, `hStar`, `firstFoldSet`, `nextFoldSet`, `moduloFoldChain`, `exists_moduloFoldChain_eq_none`, `moduloFoldList`, `moduloResidual`, `moduloHysteresisOut`, `abs_moduloHysteresisOut_le`, `moduloFoldList_sum_snd_eq_zero`, `moduloHysteresisOut_zero_hyst_counterexample` |
| Lemma 1 (`lem:separation`, `eq:deltatau`) | `moduloFoldChain_separation`, `moduloFoldList_separation` |
| Section III-C (`eq:mod-IF`, `eq:nonunif_sampling`, `eq:expanded_Z`, L377) | `asdmCharge`, `asdmSampleX`, `asdmSampleX_moduloHysteresisOut_eq`, `fwdDiff_one_asdmSampleX_moduloHysteresisOut_eq`, `meds_backwards_compatible_of_abs_lt` |
| Section IV-A, Proposition 1 (`eq:NFD`, `prop:boundDG`, `eq:boundG`) | `nonuniformDiff`, `nonuniformDiff_uniform_eq`, `prop_boundDG`, `fwdDiff_primG_uniform_abs_le` |
| Section IV-B, Proposition 2 (`prop2:Eg_mu_beta`, `eq:mu_k_beta_k`, `eq:supp_Eg`) | `muKernel`, `betaKernel`, `nonuniformDiff_primFoldResidual_singleton`, `prop2_Eg_mu_beta`, `supp_nonuniformDiff_primFoldResidual_singleton` |
| Lemma 2 (`lem:km_kM`, `eq:def_phi01`, `eq:km_kM`) | `phi0`, `phi1`, `psiThreshold`, `exceedanceSet`, `lem_km_kM` (repaired; counterexample `lem_km_kM_paper_counterexample`) |
| Theorem 1 (`th:convergence_tau`, `eq:s_1`, `eq:tau1_err1`, `eq:tau1_err2`) | `estFoldSign`, `estFoldTime`, `th_convergence_tau_of_cluster`, `th_convergence_tau` |
| Section IV-C (`eq:supp_Eg_multi`, `eq:k_m1_k_M1`–`eq:k_mr_k_Mr`) | `foldBin`, `supp_nonuniformDiff_primFoldResidual`, `sequentialClusters`, `IsRecoveredFoldCluster`, `sequentialClusters_eq_of_separated_folds`, `meds_sequential_fold_recovery` (repaired; counterexample `S2Cond_sequentialClusters_counterexample`) |
| Lemma 3 (`lem:sufficient_conditions`, `eq:ISIbounds`) | `asdmRatioC`, `S1Cond`, `S2Cond`, `S2PlusOneCond`, `kappaFactor`, `IsASDMTriggerSeq.step_bounds`, `S1Cond_implies_abs_nonuniformDiff_primG_lt`, `S2PlusOneCond_implies_fold_separation`, `sufficient_conditions_item2`, `sufficient_conditions_item2_plusOne` (repaired; counterexample `sufficient_conditions_item2_counterexample`) |
| Section IV-D, Algorithm 1 & Proposition 3 (`alg:1`, `prop:final_error_bound`) | `estFoldsFromSeq`, `estFoldResidual`, `medsClusters`, `estDeltaG`, `medsReconstructIter`, `MedsL2ErrorBound`, `prop_final_error_bound`, `prop_final_error_bound_of_folds_nonempty`, `prop_final_error_bound_of_item2`, `exists_meds_recovery_witness` |
| Section VI, Proposition 4 (`eq:supp_mu_beta`–`eq:mid_bound_beta`) | `support_muKernel`, `support_betaKernel`, `realSign_muKernel_mul_succ_nonpos`, `realSign_betaKernel_mul_succ_nonpos`, `realSign_muKernel_mul_betaKernel_nonpos`, `abs_muKernel_edge_bounds`, `abs_betaKernel_edge_bounds`, `abs_muKernel_second_le`, `abs_betaKernel_penult_le` |

## Formalization Notes

All references below are to the compiled LaTeX source `main_new_AB_Arxiv.tex` of Dorian Florescu and Ayush Bhandari, *Time Encoding via Unlimited Sampling: Theory, Algorithms and Hardware Validation* (`arXiv:2208.10234v1`). Each discrepancy below is accompanied by a compiling counterexample in `Papers.arxiv_2208_10234` instantiating the relevant statement hypotheses—specifically, the section-local single-fold and strictly increasing grid hypotheses of Lemma 2 (`lem:km_kM`) in item 1, the section-local separated-grid and prescribed-fold `S₁`/`S₂` hypotheses of Section IV-C (`subsect:MultipleFolds`) in item 2, the full MEDS / Lemma 3 hypotheses in item 3, and the `h = 0` endpoint of Definition 1 (`def:cont_modulo`) in item 4—verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Index Shift in the Adaptive Threshold $\Psi^N[k]$ (`lem:km_kM`)

- **Compiled location**: Section IV-B, Lemma 2 (`lem:km_kM`, lines 498–512 of `main_new_AB_Arxiv.tex`).
- **Compiled statement**: The paper defines the time-varying threshold
  $$\Psi^N[k] = \lambda_h \cdot \min\{\phi_{0, k+N-1},\, \phi_{0, k+N-2},\, \phi_{1, k-1},\, \phi_{1, k}\}$$
  and asserts that whenever $|\mathscr{D}^N G(t_k)| < \Psi^N[k]$ for all $k \in \mathbb{Z}$, the minimum and maximum exceedance indices $k_m, k_M$ satisfy $k_m \in \{K_1 - N + 1, K_1 - N + 2\}$ and $k_M \in \{K_1 - 1, K_1\}$.
- **Mathematical discrepancy**: In the right-endpoint minimax lower bound (`eq:lower_bounds_E2` and line 917), one needs $\Psi^N[k] \le \lambda_h \phi_{1, K_1}$ for both $k = K_1$ and $k = K_1 - 1$. Solving $k = K_1 - 1$ for $K_1$ gives $K_1 = k + 1$, requiring $\phi_{1, k+1}$ in the third entry of the minimum rather than $\phi_{1, k-1}$. On a uniform grid $\phi_{1, k-1} = \phi_{1, k+1}$ identically, whereas on a general strictly increasing grid where $t_{k+3} - t_{k+2}$ is large while spacing up to $t_{k+2}$ is small, $\phi_{1, k+1}$ can be much smaller than $\min\{\phi_{0, k+N-1}, \phi_{0, k+N-2}, \phi_{1, k-1}, \phi_{1, k}\}$, causing both $K_1 - 1$ and $K_1$ to fall below $\Psi^N_{\mathrm{paper}}[k]$.
- **Compiling counterexample**: `Papers.arxiv_2208_10234.lem_km_kM_paper_counterexample` (`Papers/arxiv_2208_10234/SingleFold.lean`) instantiates the section-local hypotheses of `lem:km_kM` with `N = 3`, `lam = 1`, `h = 1/2`, a prescribed strictly increasing grid `t` with `t 0 = 0` and steps `t (k + 1) - t k = 10` at `k = 10`, `2` at `k = 11`, `5` at `k = 12`, and `1` elsewhere, a continuous `10⁻⁴`-band-limited signal `g x = A * bandlimitedSinc (1/10000) (x - 18)`, and a single isolated fold `τ₁ = 13.7 ∈ [t 10, t 11)` (`K₁ = 10`, `s₁ = 1`) rather than deriving `(folds, t)` from `(moduloFoldList, asdmTriggerSeq)` (by `moduloFoldList_sum_snd_eq_zero`, a nonzero-fold `moduloFoldList` on `PW_Ω` always has even fold count and net sign zero). The literal hypotheses of `lem:km_kM` hold (`∀ k, |𝒟³ G(t_k)| < Ψ_paper³[k]`), yet `9 ∉ exceedanceSetPaper`, `10 ∉ exceedanceSetPaper`, and `sSup (exceedanceSetPaper ...) = 8 < 10 - 1`.
- **Formalized repair**: `psiThreshold` (`Papers/arxiv_2208_10234/Defs.lean`) replaces `phi1 t N (k - 1)` by `phi1 t N (k + 1)`, under which `lem_km_kM` and `th_convergence_tau` (`Papers/arxiv_2208_10234/SingleFold.lean`) hold for every strictly increasing grid `t` and every `N ≥ 2`.

---

### 2. Fold Separation Required for Sequential Greedy Clustering (`subsect:MultipleFolds`)

- **Compiled location**: Section IV-C (`subsect:MultipleFolds`, lines 584–606, `eq:bound_separation`, `eq:k_m1_k_M1`–`eq:k_mr_k_Mr`) and Lemma 3 Condition $S_2$ (`lem:sufficient_conditions`, line 616 of `main_new_AB_Arxiv.tex`).
- **Compiled statement**: The text asserts that disjointness of the support sets $\mathbb{S}_N^r = \{K_r - N + 1, \dots, K_r\}$, guaranteed by at least $N$ trigger times between $\tau_r$ and $\tau_{r+1}$ ($\tau_{r+1} - \tau_r \ge N T_{\max}$, condition $S_2$: $h^* / (\Omega g_\infty) \ge N T_{\max}$), allows sequential recovery of each cluster $(k_m^r, k_M^r)$ via
  $$k_m^r = \min\{k > k_M^{r-1} \mid |X_k^N| \ge \Psi^N[k]\}, \qquad k_M^r = \max\{k \le k_m^r + N - 1 \mid |X_k^N| \ge \Psi^N[k]\}.$$
- **Mathematical discrepancy**: While $\tau_{r+1} - \tau_r \ge N T_{\max}$ ensures $K_{r+1} - K_r \ge N$ (and hence $\mathbb{S}_N^r \cap \mathbb{S}_N^{r+1} = \emptyset$), the equality case $K_{r+1} - K_r = N$ satisfies $S_2$ yet causes cluster overlap under greedy search: when $k_m^r = K_r - N + 2$ (a valid Case 2/3 left endpoint in Lemma 2), the search window $[k_m^r, k_m^r + N - 1] = [K_r - N + 2, K_r + 1]$ includes $K_r + 1 = K_{r+1} - N + 1 \in \mathbb{S}_N^{r+1}$. Whenever that index also exceeds $\Psi^N$, the greedy rule assigns $k_M^r = K_r + 1$, merging the start of fold $r + 1$ into cluster $r$ and corrupting $\widetilde{\tau}_r$. Notably, Figure 7(b) (`fig:thresholding_illustration`, caption line 579) itself illustrates $N + 1 = 3$ trigger times between folds for $N = 2$.
- **Compiling counterexample**: `Papers.arxiv_2208_10234.S2Cond_sequentialClusters_counterexample` (`Papers/arxiv_2208_10234/SequentialRecovery.lean`) instantiates Section IV-C's separated-grid and prescribed-fold hypotheses (`IsSeparatedSamplingGrid` with the uniform grid `t k = k`, `Tmin = Tmax = 1`, `N = 2`, `lam = 1`, `h = 1/2`, `δ = 1/2`, `b = 2`, `Ω = 1/100`, continuous `Ω`-band-limited `g x = bandlimitedSinc (1/100) (x - 5)`, and two prescribed folds `[(3/4, 1), (11/4, -1)]` with `K₁ = 0`, `K₂ = 2`, separation `τ₂ - τ₁ = 2 = N * Tmax`, `h^* / (Ω g_∞) ≥ N T_max`, `S1Cond`, `S2Cond`, and `∀ k, |𝒟² G(t_k)| < Ψ²[k]`), using a prescribed grid and folds rather than deriving `(folds, t)` from `(moduloFoldList, asdmTriggerSeq)`. Yet `exceedanceFinset = {0, 1, 2}` and `sequentialClusters 2 {0, 1, 2} = [(0, 1), (2, 2)]`, yielding `estFoldTime t 2 0 1 = 3/2 ∉ [t 0, t 1]` and `|τ₁ - 3/2| = 3/4 > 1/2 = Tmax / 2`.
- **Formalized repair**: `S2PlusOneCond` (`(N + 1) * (2δ Ω g_∞ / (b - λ)) ≤ h^*`, matching Figure 7(b)) ensures $K_{r+1} - K_r \ge N + 1$, separating every cluster search window from $\mathbb{S}_N^{r+1}$ and proving full sequential recovery and `L²` error bounds in `meds_sequential_fold_recovery` (`SequentialRecovery.lean`) and `prop_final_error_bound` (`InputReconstruction.lean`).

---

### 3. Small-Amplitude Regime in Lemma 3, Item 2 (`lem:sufficient_conditions`)

- **Compiled location**: Section IV-C, Lemma 3 (`lem:sufficient_conditions`), Item 2 and its proof in Section IV-C (lines 619–626 and 641–646 of `main_new_AB_Arxiv.tex`).
- **Compiled statement**: Item 2 asserts unconditionally (for $N \ge 2$) that if
  $$\delta < \frac{(b - \lambda) h^* \kappa}{2 N \Omega g_\infty}, \qquad \kappa = \min\left\{1,\, \frac{\lambda_h}{e^2 h^* C^{2 + \frac{1}{N - 1}}}\right\},$$
  then both $S_1$ and $S_2$ are satisfied.
- **Mathematical discrepancy**: Comparing the explicit threshold $B_1(N) = \frac{b-\lambda}{C^2 \Omega e}\bigl(\frac{\lambda_h}{g_\infty C N e}\bigr)^{1/(N-1)}$ for $S_1$ with $B_2(N) = \frac{(b-\lambda)h^*}{N \Omega g_\infty}$ for $S_2$, the proof's key inequality $B_1(N)\,\frac{e^2 h^* C^{2 + 1/(N-1)}}{\lambda_h} \ge B_2(N)$ simplifies to
  $$\frac{B_1(N) \cdot e^2 h^* C^{2 + 1/(N-1)} / \lambda_h}{B_2(N)} = \left(\frac{e N g_\infty}{\lambda_h}\right)^{\frac{N-2}{N-1}}.$$
  When $N = 2$ the exponent $(N - 2)/(N - 1)$ vanishes and equality holds unconditionally. When $N \ge 3$, the inequality holds if and only if $\lambda_h \le e N g_\infty$ (in particular whenever $\lambda \le g_\infty$, which automatically holds whenever at least one fold occurs). When $N \ge 3$ and $\lambda_h > e N g_\infty$ (a non-folding small-signal regime), $B_1(N) / 2 < \frac{(b - \lambda) h^* \kappa}{2 N \Omega g_\infty}$, so values of $\delta$ exist strictly below the Item 2 bound that violate $S_1$.
- **Compiling counterexample**: `Papers.arxiv_2208_10234.sufficient_conditions_item2_counterexample` (`Papers/arxiv_2208_10234/SufficientConditions.lean`) takes `N = 3`, `lam = 1`, `h = 1/2`, `b = 2`, `Ω = 1`, and `g x = (1/100) * bandlimitedSinc 1 x` (`supNorm g = 1 / (100 * π) > 0`), exhibiting `δ > 0` with `δ < (b - lam) * hStar lam h * kappaFactor lam h b 3 / (2 * 3 * Ω * supNorm g)` such that `¬ S1Cond lam h δ b Ω 3 (supNorm g)`.
- **Formalized repair**: `sufficient_conditions_item2` and `sufficient_conditions_item2_plusOne` (`Papers/arxiv_2208_10234/SufficientConditions.lean`) add the sharp regularity guard `N = 2 ∨ lambdaH lam h ≤ Real.exp 1 * N * gInf` (implied by `N = 2 ∨ lam ≤ gInf` in `sufficient_conditions_item2_of_lam_le`, and discharged automatically whenever `moduloFoldList lam h g τ₀ ≠ []` in `prop_final_error_bound_of_item2`).

---

### 4. Boundary Behavior at $h = 0$ in Definition 1 (`def:cont_modulo`)

- **Compiled location**: Section III-B, Definition 1 (`def:cont_modulo`, lines 330–342 of `main_new_AB_Arxiv.tex`).
- **Compiled statement**: Definition 1 states $h \in [0, \lambda)$ with recursive fold rule
  $$\tau_1 = \min\{t > \tau_0 \mid \mathscr{M}_\lambda(g(t) + \lambda) = 0\}, \qquad \tau_{r+1} = \min\{t > \tau_r \mid \mathscr{M}_\lambda(g(t) - g(\tau_r) + h s_r) = 0\},$$
  and $s_r = \mathrm{sign}(g(\tau_r) - g(\tau_{r-1}))$, $\varepsilon_g(t) = 2 \lambda_h \sum_r s_r \mathbf{1}_{[\tau_r, \infty)}(t)$, and output $x(t) = g(t) - \varepsilon_g(t)$.
- **Mathematical discrepancy**: For `g ∈ PW_Ω`, fold-chain termination (`exists_moduloFoldChain_eq_none`), fold ordering (`moduloFoldList_gt_tauZero`, `moduloFoldList_pairwise_lt`), Lemma 1 separation (`moduloFoldChain_separation`, `moduloFoldList_separation`), `lam ≤ supNorm g` when folds occur (`supNorm_ge_lam_of_moduloFoldList_ne_nil`), and sub-threshold backwards compatibility (`moduloFoldList_eq_nil_of_abs_lt`, `moduloHysteresisOut_eq_self_of_abs_lt`) hold over the entire half-open interval `0 ≤ h < lam`. However, at the endpoint `h = 0`, Definition 1's recursion yields $\mathscr{M}_\lambda(g(t) - g(\tau_r)) = 0$ whenever $g(t) = g(\tau_r)$—triggering a spurious fold at the return crossing after a local extremum where $|g(t) - g(\tau_r)| < 2\lambda$, yielding $s_{r+1} = \mathrm{sign}(0) = 0 \notin \{1, -1\}$, breaking zero-net-sign balance, and violating the output range bound $|x(t)| \le \lambda$.
- **Compiling counterexample**: `Papers.arxiv_2208_10234.moduloHysteresisOut_zero_hyst_counterexample` (`Papers/arxiv_2208_10234/ModuloOutput.lean`) takes `Ω = 1`, `lam = 1`, `h = 0`, `τ₀ = 0`, and `g x = (3 * Real.pi / 2) * bandlimitedSinc 1 (x - 10)` (a smooth `1`-band-limited input with `supNorm g = 3/2`), proving `moduloFoldList 1 0 g 0 = [(τ₁, 1), (τ₂, 0)]` where `τ₂ = 20 - τ₁` satisfies `g τ₂ = g τ₁ = 1`, so `(τ₂, 0) ∈ moduloFoldList`, `((moduloFoldList 1 0 g 0).map Prod.snd).sum = 1 ≠ 0`, and `|moduloHysteresisOut 1 0 g 0 (10 + Real.pi)| = 2 > 1 = lam`.
- **Formalized scope**: `Papers/arxiv_2208_10234/ModuloOutput.lean` proves finiteness, ordering, separation, `lam ≤ supNorm g` on folding inputs, and backwards compatibility over the full source domain `0 ≤ h < lam`, while retaining the sharp `0 < h < lam` requirement for `moduloFoldList_sign_mem`, `moduloFoldList_jump_cases`, `moduloFoldList_deriv_sign_nonneg`, `abs_moduloHysteresisOut_le_of_ge`, `abs_moduloHysteresisOut_le`, and `moduloFoldList_sum_snd_eq_zero` (which all hold throughout recovery because `S₂` entails `0 < hStar lam h ≤ h`).

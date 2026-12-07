# Model-Free Selective Inference Under Covariate Shift via Weighted Conformal P-Values (`arXiv:2307.09291v1`)

Lean 4 formalization of Ying Jin and Emmanuel J. Candès, *"Model-free selective inference under covariate shift via weighted conformal p-values"*, `arXiv:2307.09291v1` (the source archive), proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2307_09291`.

## Formalization Notes

All references below refer to the compiled LaTeX source of Jin and Candès, *"Model-free selective inference under covariate shift via weighted conformal p-values"*, `arXiv:2307.09291v1` (the source archive).

### 1. Strict-Inequality Conformal P-Values Under Score Ties (Algorithm 1, Theorems 3.1 & 3.5, Corollary 5.1, Theorem 6.5)

- **Compiled locations**:
  - `sec3_method.tex:8` (Section 3.1 deterministic weighted conformal p-value definition), `sec3_method.tex:117-131` (Theorem 3.1), `sec3_method.tex:280-290` (Theorem 3.5)
  - `ite.tex:79-86` (Corollary 5.1)
  - `outlier.tex:137, 177-183` (Algorithm 2, Theorem 6.5)
  - `appendix.tex:1104` ($p_j^* \le \bar{p}_j$), `appendix.tex:1735-1745` ($\hat{W}_- + \hat{W}_+$)
- **Note**: The deterministic weighted conformal p-value display in Section 3.1 (`sec3_method.tex:8`) uses strict inequality $V_i < \hat{V}_{n+j}$ in the numerator, whereas the oracle randomized p-value $p_j^*$ in `appendix.tex:1099` includes $U_j \sum_{i=1}^n w(X_i)\mathbf{1}\{V_i = V_{n+j}\}$. Whenever $V_i = V_{n+j}$ with positive probability, the inequality $p_j^* \le \bar{p}_j$ asserted at `appendix.tex:1104` fails (for $U_j > 0$), breaking super-uniformity of the deterministic p-value and FDR control in Algorithm 1, Theorem 3.1, Theorem 3.5, Corollary 5.1, and Theorem 6.5. Similarly, `appendix.tex:1735-1745` writes $\hat{W}_- + \hat{W}_+ = \sum_{i=1}^n \hat{w}(X_i) + \hat{w}(X_{n+j})$, which omits $\{i : V_i = V_{n+j}\}$.
- **Counterexamples**:
  - `Papers.arxiv_2307_09291.wcsAlg_strict_tie_counterexample` (`Papers/arxiv_2307_09291/FiniteSampleWitnesses.lean`): `Bool × ℝ` covariate-shifted model (`n = 1`, `m = 1`, `q = 3/4`, `P ≠ Q`, `V(x, y) = y`, `Y = c_test = 0` a.s.) satisfying all standing and local hypotheses of Theorem 3.1, where all three strict-`<` Algorithm 1 selectors (`wcsAlgDtmSet`, `wcsAlgHomoSet`, `wcsAlgHeteSet`) incur `FDR = 1 > 3/4` while tie-inclusive `wcsAlgTieDtmSet` has `FDR = 0`.
  - `Papers.arxiv_2307_09291.wcsAlg_estWeight_strict_tie_counterexample` (`Papers/arxiv_2307_09291/EstimatedWeightsFDR.lean`): extension showing that strict-`<` Theorem 3.5 fails even when $\hat{w} = w$ ($\hat{\gamma} = 1$).
  - `Papers.arxiv_2307_09291.ite_randomized_bh_strict_tie_counterexample` (`Papers/arxiv_2307_09291/CausalITEObservational.lean`): completely randomized ITE instance (`n = 1`, `m = 1`, `q = 3/4`, $O(1) = O(0) = 0$) where strict-`<` BH gives `FDR = 1 > 3/4` while tie-inclusive BH gives `FDR = 0`.
- **Repairs**:
  - Replacing `<` with $\le$ (`tieInclusiveConformalPVal`, `wcsAlgTie{FirstStep,Hete,Homo,Dtm}Set`, `condWcsAlgTie*`) yields unconditional finite-sample FDR control matching `appendix.tex:1104` and `appendix.tex:1735-1745` (`wcsAlgTie*Set_fdr_le`, `wcsAlgTie*Set_estWeight_fdr_le_of_bound`, `ite_randomized_bh_tieInclusive_fdr_le`, `condWcsAlgTie*Set_fdr_le`).
  - Keeping strict `<` holds verbatim under almost-sure absence of score ties (`*_of_ae_ne`) or atomless score distributions (`*_of_atomless`).

### 2. Omitted Atomlessness Hypothesis in Lemma B.2 (`appendix.tex:694-768`)

- **Compiled locations**: `appendix.tex:694-703` (Lemma B.2), proof at `appendix.tex:764-765`.
- **Note**: The proof asserts at `appendix.tex:764-765` that because $U_j \sim \mathrm{Unif}([0,1])$ is independent of the data, $F(V_j^0, U_j)$ has a continuous distribution. When $Q(V(X,Y) = V(X,C)) = 0$ and $C$ puts positive mass on a point $c_0$ (for example $C \equiv 1/2$), $F(V(X,C), U)$ ignores $U$ and puts a point mass at $Q(V(X,Y) < V(X,c_0))$, so uniform almost-sure convergence of the empirical CDF on $t \in [0, 1]$ fails.
- **Counterexample**: `Papers.arxiv_2307_09291.tau_conv_atom_counterexample` (`Papers/arxiv_2307_09291/AsymptoticBHBase.lean`) exhibits a covariate-shifted `Bool × ℝ` model (`P ≠ Q`, `w ≤ 3/2`, `V(x, y) = y`, `C ≡ 1/2`) where `asympPValCDF Q Q_XYC V (1/2) = 1` and uniform empirical CDF convergence on `[0, 1]` fails with positive probability.
- **Formalization**: `tendsto_sSup_bhEmpiricalCDF_ae` (`AsymptoticBHBase.lean`) explicitly assumes `[NullSingletonClass (asympPValLaw Q Q_XYC V)]` (derived from either atomless $V(X,Y)$ or atomless $V(X,C)$ via `nullSingletonClass_asympPValLaw_of_absolutelyContinuous` / `nullSingletonClass_asympPValLaw_of_atoms`). Theorems 2.5 and A.3 themselves (`AsymptoticBHThreshold.lean`, `AsymptoticBH.lean`) hold without adding a global atomlessness hypothesis because the left-crossing hypothesis (`hleft`) forces `asympPValLaw` to have zero mass at the limiting BH threshold $t^*$.

### 3. Plateau Atoms of `F(V(X, C))` Under Atomless Scores in Lemma C.4 (`appendix.tex:1411-1429`)

- **Compiled locations**: `appendix.tex:1411-1429` (Lemma C.4).
- **Note**: Proposition 3.4 assumes that the calibration scores $V(X_i, Y_i)$ and test threshold scores $V(X_{n+j}, c_{n+j})$ have no point masses. Even when both score distributions are atomless, the calibration score CDF $F(v) = Q(V(X,Y) \le v)$ can be flat on an interval where $V(X_{n+j}, c_{n+j})$ has positive mass. Then $F(V(X_{n+j}, c_{n+j}))$ has a point mass and uniform empirical CDF convergence over $t \in [0, 1]$ fails.
- **Counterexample**: `Papers.arxiv_2307_09291.tau_conv2_plateau_counterexample` (`Papers/arxiv_2307_09291/AsymptoticEquivBase.lean`) exhibits a covariate-shifted `Bool × ℝ` model (`P ≠ Q`, `w ≤ 3/2`, $Y$ supported on $[-2,-1] \cup [1,2]$, $C \sim \mathrm{Unif}[-1/2, 1/2]$, `V(x, y) = y`) where all three score laws `P.map (uncurry V)`, `Q.map (uncurry V)`, and `Q_XC.map (uncurry V)` are atomless (`NullSingletonClass`), yet `asympNoTiePValCDF Q Q_XC V (1/2) = 1` and the expected supremum error is at least $1/2$ for all $(m, n)$.
- **Formalization**: The uniform empirical CDF convergence lemmas in `AsymptoticEquivBase.lean` (`tendsto_sSup_weightedConformalPVal_empCDF_ae`, `tendsto_sSup_randWeightedConformalPVal_empCDF_ae`, `tendsto_sSup_auxWeightedPVal_empCDF_ae`, `tendsto_sSup_auxWeightedPValVec_empCDF_ae`) assume `[NullSingletonClass (asympNoTiePValLaw Q Q_XC V)]`. Proposition 3.4(i)–(ii) itself (`AsymptoticEquivFixedM.lean`, `AsymptoticEquiv.lean`, `AsymptoticEquivJoint.lean`) still holds without adding global atomlessness of `asympNoTiePValLaw`: fixed-$m$ equivalence (i) needs only score atomlessness, and joint equivalence (ii) obtains continuity at $t^*$ directly from the left-crossing hypothesis (`asympNoTiePValLaw_singleton_threshold_eq_zero`).

### 4. Parenthesization Typo in Corollary 5.4 Propensity Odds Ratio (`ite.tex:159-160`)

- **Compiled locations**: `ite.tex:159-160` (Corollary 5.4).
- **Note**: The paper defines $\hat{w}(x) \propto (1 - \hat{e}(x))/\hat{e}(x)$ while $w(x) \propto (1 - e(x))/e(x)$, so $\max\{\hat{w}(x)/w(x), w(x)/\hat{w}(x)\}$ equals $\max\{\frac{(1 - \hat{e}(x)) e(x)}{\hat{e}(x)(1 - e(x))}, \frac{(1 - e(x))\hat{e}(x)}{e(x)(1 - \hat{e}(x))}\}$. However, `ite.tex:159-160` prints `(1 - e(x)\hat{e}(x)) / (e(x)(1 - \hat{e}(x)))` and its reciprocal, missing parentheses around $(1 - e(x))$ and misplacing $\hat{e}(x)$.
- **Counterexample**: `Papers.arxiv_2307_09291.ite_propensity_ratio_typo_counterexample` (`Papers/arxiv_2307_09291/CausalITE.lean`) proves that the printed expression evaluates to $3 \ne 1$ when $e = \hat{e} = 1/2$ and to $7/4 < 4$ when $e = 2/3$, $\hat{e} = 1/3$ (understating the true maximum distortion factor $4$).
- **Formalization**: `propensityOddsRatioSup` and `ite_estPropensity_{tieDtm,tieHomo,tieHete}_fdr_le` (`CausalITE.lean`, `CausalITEObservational.lean`) use the true propensity odds ratio $\frac{(1 - e(x))\hat{e}(x)}{e(x)(1 - \hat{e}(x))}$.

### 5. Minor Display and Index Typos in Appendix B.3 and Sections 5–6

- **Appendix B.3 (`appendix.tex:423, 438, 442, 460, 485, 498`)**:
  - `appendix.tex:423, 460, 485`: the rewritten inequalities on $1 - U_2$ print $\ge$ instead of $\le$.
  - `appendix.tex:438`: $\mathrm{Unif}([\tilde{W}_1, \tilde{W}_2])$ swaps the interval endpoints ($\tilde{W}_2 < \tilde{W}_1$).
  - `appendix.tex:442`: $(\tilde{W}_1 - \tilde{W}_1)^2$ is a typographic slip for $(\tilde{W}_1 - \tilde{W}_2)^2$.
  - `appendix.tex:498`: the leading numerator term in the conditional expectation polynomial prints $5\tilde{W}_1^2$ instead of $(5/3)\tilde{W}_1^2$.
  All final numerical probabilities ($547/72000$, $47/4800$, $361/72000$, $533/18000$) and Proposition 2.4 (`prop_counter_PRDS`) are exact and proved in `NonPRDSIntegrals.lean` and `NonPRDS.lean`.
- **Section 5–6 notation (`ite.tex:125, 134`, `outlier.tex:209, 217`)**:
  - `ite.tex:125` prints $O(0)\mid T=1$ in the denominator distribution where $P = \mathcal{P}_{X,O(1)\mid T=1}$ (`ite.tex:54`); `ite.tex:134` prints $\{X_{n+j} : T_{n+j}=1\}_{j=1}^m$ for the control test units $T_{n+j}=0$ (`ite.tex:40, 56, 135`).
  - `outlier.tex:209` prints "Assumption 2" (a misdirected cross-reference to Algorithm 2) instead of Assumption 6.1, and `outlier.tex:217` shifts the conditional score by constant $M$ ($V(x) = M - \hat{\mu}(x)$ vs. $V(x,0) = -\hat{\mu}(x)$), which leaves all score order comparisons and p-values identical.

## Source & Attribution

- **Title**: *Model-free selective inference under covariate shift via weighted conformal p-values*
- **Author(s)**: Ying Jin, Emmanuel J. Candès
- **Copyright**: Copyright © 2023 Ying Jin, Emmanuel J. Candès (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.09291 (`arXiv:2307.09291v1`); arXiv stat.ME (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: Formalizes the mathematical definitions, assumptions, lemmas, propositions, theorems, corollaries, examples, and proofs in Sections 1–3, Sections 5–6, and Appendices A–D of `arXiv:2307.09291v1`:
  - Section 1–2 & Appendix A–B: Covariate shift (`IsCovariateShift`), monotone nonconformity scores (Definition 2.1), randomized/deterministic/unweighted conformal p-values, finite-sample super-uniformity (Lemma 2.2), quantile-inversion connection to weighted conformal prediction (Remark A.1), weighted FDR control for unweighted conformal p-values (Theorem A.2), the `n = 2` non-PRDS counterexample with exact 4D Lebesgue integrals (Definition 2.3, Proposition 2.4, Appendix B.3), and fixed-`m` and joint `(m, n) → (∞, ∞)` asymptotic BH FDR and power analysis (Theorems 2.5 and A.3, Lemma B.2).
  - Section 3 & Appendix C–D: Weighted Conformalized Selection (Algorithm 1, `wcsAlg{FirstStep,Hete,Homo,Dtm}Set` and tie-inclusive `wcsAlgTie*`), eBH equivalence (Remark 3.3), PRDS ray-scaling and pruning FDR reductions (Lemmas C.1, C.2, C.5, C.6), finite-sample FDR control with known and estimated weights (Theorems 3.1 and 3.5), weighted uniform strong law of large numbers (Lemma D.1), uniform p-value convergence (Lemmas B.1, C.3), and fixed-`m` and joint `(m, n) → (∞, ∞)` asymptotic equivalence between Algorithm 1 and BH (Proposition 3.4, Lemma C.4).
  - Section 5 (Individual Treatment Effects): Super-population formulation, randomized-experiment unweighted BH (Corollary 5.1), strong ignorability covariate shift (`ProbabilityTheory.IsUnconfounded`, Assumption 5.2), known-propensity WCS (Corollary 5.3), and estimated-propensity WCS (Corollary 5.4).
  - Section 6 (Outlier Detection & Conditional Shift): Hypothesis-conditional covariate shift (Assumption 6.1), binary classification, outlier detection, and concept-shift detection (Examples 6.2–6.4), Hypothesis-conditional WCS (Algorithm 2), conditional FDR control (Theorem 6.5), and binary power/p-value comparison with Algorithm 1 (Section 6.1.3).
- **Non-theorem prose and empirical scope**: Section 4 (`drug.tex`) and the empirical simulation and real-data subsections (`ite.tex:186-474`, `outlier.tex:274-461`, `appendix.tex:136-156`) report computational experiments and empirical figures (`figs/*.pdf`) rather than mathematical theorems and are outside the scope of formalization. Motivational FDR displays in Section 1 and the unweighted recap in Appendix A.1 are background context subsumed by `unweightedConformalPVal`, `bhWeightedFDR`, and `ite_randomized_bh_fdr_le`.
- **Statement refinements (`## Formalization Notes`)**: Five compiled discrepancies in `arXiv:2307.09291v1` have explicit compiling counterexamples and adjusted formulations in the formalization:
  1. Strict-`<` conformal p-values in Section 3.1 / Algorithm 1, Theorem 3.1, Theorem 3.5, Corollary 5.1, and Theorem 6.5 fail under score ties; proved unconditionally for tie-inclusive `≤` p-values (`wcsAlgTie*`, `condWcsAlgTie*`, `ite_randomized_bh_tieInclusive_fdr_le`) and under a.s. no score ties or atomless score distributions for strict-`<` p-values (`*_of_ae_ne`, `*_of_atomless`).
  2. Appendix B.4 Lemma B.2 requires `[NullSingletonClass (asympPValLaw Q Q_XYC V)]` (while Theorems 2.5 and A.3 hold without adding any global atomlessness hypothesis).
  3. Appendix C.3 Lemma C.4 requires `[NullSingletonClass (asympNoTiePValLaw Q Q_XC V)]` (while Proposition 3.4 holds under the paper's score-atomlessness and crossing assumptions).
  4. Corollary 5.4 (`ite.tex:159`) prints `(1 - e(x)\hat{e}(x)) / (e(x)(1 - \hat{e}(x)))` instead of the true odds-ratio factor `((1 - e(x))\hat{e}(x)) / (e(x)(1 - \hat{e}(x)))` (`propensityOddsRatioSup`).
  5. Minor intermediate display typos in Appendix B.3 (`appendix.tex:423-498`) and Section 5/6 exposition leave all final integrals and Proposition 2.4 unchanged.

## Module Architecture

Root entry point: `Papers/arxiv_2307_09291.lean` (publicly exports all 27 modules below).

| Module | Mathematical Role |
|:--- |:--- |
| `WeightedPValues.lean` | Covariate shift (`IsCovariateShift`), monotone scores (`IsMonotoneScore`), randomized/strict/tie-inclusive/unweighted conformal p-values, Remark A.1 |
| `WeightedPValuesMeasure.lean` | Finite-bag uniformity & marginal super-uniformity (Lemma 2.2), `selectiveFDP`, `selectiveFDR`, `weightedSelectiveFDP`, antitone threshold inequalities |
| `WeightedBH.lean` | Weighted FDR control for unweighted conformal p-values (Appendix A.3 Theorem A.2: `bhWeightedFDR`) and `[Nontrivial]` `Fin 2` witness |
| `Pruning.lean` | PRDS (`IsPRDSKernel`, `IsTailPRDS`), Lemma C.2 ray-scaling PRDS, second-step pruning (`wcsHeteSet`, `wcsHomoSet`, `wcsDtmSet`), eBH equivalence (Remark 3.3) |
| `PruningFDR.lean` | Second-step pruning leave-one-out FDR reduction lemmas (Lemmas C.1, C.5, C.6) and `[Nontrivial]` `Fin 2` witness |
| `AlgorithmWCS.lean` | Algorithm 1 (`wcsCalibBHSet`, `wcsLOOCount`, `wcsAlgFirstStepSet`, `wcsAlg{Hete,Homo,Dtm}Set`), leave-one-out and oracle invariance identities |
| `NonPRDSBase.lean` | `n = 2` non-PRDS counterexample model (`Bool × ℝ` / `[0,1]`), coordinate p-values, marginal uniformity, and 4D Lebesgue reduction |
| `NonPRDSIntegrals.lean` | Exact 4D integrals for Appendix B.3 (`547/72000`, `47/4800`, `361/72000`) |
| `NonPRDS.lean` | Total probability `533/18000`, failure of `IsTailPRDS` and `condDistrib` PRDS, Proposition 2.4 (`prop_counter_PRDS`) |
| `WeightedULLN.lean` | Weighted SLLN, weighted ULLN (Appendix D Lemma D.1), limit CDF `limitWeightedPValCDF`, uniform p-value convergence (Lemmas B.1 and C.3) |
| `FiniteSampleOracle.lean` | Tie-inclusive Algorithm 1 (`wcsAlgTie*`), decoupled oracle leave-one-out bounds (`integral_oracleTieInclusive_div_oracleLOOCount_le_of_map_indep`), pruning independence |
| `FiniteSampleFDR.lean` | Theorem 3.1 FDR control (`wcsAlgTie*`, `*_of_ae_ne`, `*_of_atomless`) and Remark 3.3 null e-value expectation bounds |
| `FiniteSampleWitnesses.lean` | Strict-`<` Theorem 3.1 tie counterexample (`wcsAlg_strict_tie_counterexample`) and `[Nontrivial]` `Fin 2` witness (`wcsAlgTie_witness_fin2`) |
| `EstimatedWeightsOracle.lean` | Weight distortion `weightRatioSup`, inflation factor `estWeightFDRFactor`, pointwise comparison and decoupled oracle bounds for Theorem 3.5 |
| `EstimatedWeightsFDR.lean` | Theorem 3.5 fixed and random estimated-weight FDR bounds (`wcsAlgTie*` and `*_of_ae_ne`), tie counterexample, and witness |
| `AsymptoticBHBase.lean` | Storey BH threshold (`storeyBHThreshold`), `asympPValLaw`, Lemma B.2 (`tendsto_sSup_bhEmpiricalCDF_ae`), and atom counterexample (`tau_conv_atom_counterexample`) |
| `AsymptoticBHThreshold.lean` | Theorems 2.5 & A.3(i)–(ii-a) fixed-`m` and joint FDR bounds, `asympBHRatio`, `asympBHThreshold`, and threshold convergence (`tendsto_storeyBHThreshold_ae`) |
| `AsymptoticBH.lean` | Appendix A.4 Theorem A.3(ii-b) exact asymptotic FDR & power (a.s., limit, `limsup`) and deterministic `weightedConformalPVal` counterparts |
| `AsymptoticBHWitness.lean` | `[Nontrivial]` joint covariate-shifted witness (`fdr_asymp_witness`) for Theorem A.3(ii-b) and deterministic p-values |
| `AsymptoticEquivBase.lean` | Tie-free limit law (`asympNoTiePValLaw`), Lemma C.4 empirical CDF convergence, and plateau counterexample (`tau_conv2_plateau_counterexample`) |
| `AsymptoticEquivFixedM.lean` | Proposition 3.4(i) fixed-`m` selection equivalence (`tendsto_prob_bh_eq_all_wcsAlg_fixed_m`) via score-separation & Berry–Esseen concentration |
| `AsymptoticEquiv.lean` | Proposition 3.4(ii) threshold convergence and leave-one-out count limits (`tendsto_storeyBHThreshold_rand_ae`, `tendsto_sSup_wcsLOOCount_div_ae`) |
| `AsymptoticEquivJoint.lean` | Proposition 3.4(ii) normalized symmetric-difference limits (`tendsto_card_symmDiff_firstStep_bh_div_ae`, `tendstoInMeasure_card_symmDiff_homo`), deterministic/tie-inclusive versions, and witness |
| `CausalITE.lean` | Section 5 ITE inference: strong ignorability covariate shift (`iteCovariateShift_of_isUnconfounded`), Corollary 5.1/5.3/5.4 tie-inclusive bounds, odds-ratio counterexample, witness |
| `CausalITEObservational.lean` | Deterministic BH Corollary 5.1, strict-tie counterexample (`ite_randomized_bh_strict_tie_counterexample`), atomless Corollary 5.3, homogeneous/heterogeneous Corollary 5.4 |
| `OutlierDetection.lean` | Section 6 Algorithm 2 (`condWcsAlg*`, `condWcsAlgTie*`), `IsFeatureCovariateShift`, Theorem 6.5, Example 6.2 (`isCovariateShift_cond_snd`), Section 6.1.3 comparison, witness |
| `OutlierDetectionCond.lean` | Line 165 null super-uniformity, Theorem 6.5 strict-`<` (`*_of_ae_ne`, `*_of_atomless`) & conditional `homo`/`hete` bounds, Examples 6.3–6.4 (`outlier`, `conceptShift`) |

## Paper-to-Lean Correspondence

| Paper Reference (`arXiv:2307.09291v1`) | Primary Lean Declaration(s) |
|:--- |:--- |
| Section 1, covariate shift & FDR definitions | `IsCovariateShift`, `selectiveFDP`, `selectiveFDR` |
| Section 2.1, Definition 2.1, randomized weighted conformal p-values | `IsMonotoneScore`, `randWeightedConformalPVal`, `oracleRandWeightedConformalPVal` |
| Section 2.1, Lemma 2.2, Appendix B.1 | `sum_weight_oracleTieInclusiveConformalPVal_le`, `measureReal_oracleRandWeightedConformalPVal_eq`, `measureReal_oracleTieInclusiveConformalPVal_le`, `measureReal_randWeightedConformalPVal_le_of_map`, `measureReal_randWeightedConformalPVal_randomThreshold_le`, `measureReal_tieInclusiveConformalPVal_le_of_map`, `measureReal_tieInclusiveConformalPVal_randomThreshold_le` |
| Section 2.2, Def 2.3, Prop 2.4, Appendix B.3 | `IsPRDSKernel`, `IsTailPRDS`, `nonPRDS_prob_one_tenth_nine_tenths`, `nonPRDS_prob_one_tenth_three_fifths`, `prop_counter_PRDS` |
| Section 2.3 & App A.4, Theorems 2.5 & A.3 | `eventually_bh_randWeightedConformalPVal_fdr_le`, `eventually_joint_bh_randWeightedConformalPVal_fdr_le`, `tendsto_joint_bh_fdr`, `tendsto_joint_bh_power`, `fdr_asymp_witness` |
| Section 3.1, deterministic weighted conformal p-values, Algorithm 1 | `weightedConformalPVal`, `tieInclusiveConformalPVal`, `wcsAlg{FirstStep,Hete,Homo,Dtm}Set`, `wcsAlgTie{FirstStep,Hete,Homo,Dtm}Set` |
| Section 3.1 & App C.1, Theorem 3.1 | `wcsAlgTie{Dtm,Homo,Hete}Set_fdr_le`, `wcsAlg{Dtm,Homo,Hete}Set_fdr_le_of_ae_ne`, `wcsAlg{Dtm,Homo,Hete}Set_fdr_le_of_atomless`, `wcsAlgTie_witness_fin2` |
| Section 3.2, Remark 3.3 (e-value representation) | `ebhSet`, `wcsEValue`, `wcsAlg{Dtm,Hete,Homo}Set_eq_ebhSet`, `wcsAlgTie_eValue_null_integral_le_one` |
| Section 3.3 & App C.3, Proposition 3.4 | `tendsto_prob_bh_eq_all_wcsAlg_fixed_m`, `tendsto_card_symmDiff_firstStep_bh_div_ae`, `tendstoInMeasure_card_symmDiff_homo`, `tendsto_bhDet_and_tieInclusive_equiv`, `asymp_equiv_witness` |
| Section 3.3 & App C.4, Theorem 3.5 | `weightRatioSup`, `estWeightFDRFactor`, `wcsAlgTie{Dtm,Homo,Hete}Set_estWeight_fdr_le_of_bound`, `wcsAlgTie{Dtm,Homo,Hete}Set_randomEstWeight_fdr_le`, `wcsEstWeight_witness_fin2` |
| Section 5.1, Corollary 5.1 | `iteCovariateShift_of_indepFun`, `ite_randomized_bh_fdr_le`, `ite_randomized_bh_tieInclusive_fdr_le`, `ite_randomized_bh_det_fdr_le_of_atomless` |
| Section 5.2, Assumption 5.2, Corollaries 5.3 & 5.4 | `iteWeight`, `iteCovariateShift_of_isUnconfounded`, `ite_weight_{tieDtm,tieHomo,tieHete}_fdr_le`, `ite_weight_{Dtm,Homo,Hete}_fdr_le_of_atomless`, `propensityOddsRatioSup`, `ite_estPropensity_{tieDtm,tieHomo,tieHete}_fdr_le`, `ite_estPropensity_{Dtm,Homo,Hete}_fdr_le_of_atomless`, `ite_weight_witness_fin2` |
| Section 6.1, Assumption 6.1, Ex 6.2–6.4, Alg 2, Thm 6.5 | `IsFeatureCovariateShift`, `isCovariateShift_cond_snd`, `condWcsAlgTie{Dtm,Homo,Hete}Set_fdr_le`, `condWcsAlg{Dtm,Homo,Hete}Set_fdr_le_of_atomless`, `condWcsAlgTie{Dtm,Homo,Hete}Set_cond_fdr_le`, `condWcsAlgTie{Dtm,Homo,Hete}Set_{outlier,conceptShift}_fdr_le`, `condWcs_outlier_witness_fin2` |
| Section 6.1.3, monotone binary linear score separation | `binaryLinearScore`, `binaryLinearScore_one_gt_zero`, `weightedConformalPVal_binaryLinear_{lt,div}_cond`, `tieInclusiveConformalPVal_binaryLinear_{lt,div}_cond` |
| Appendix A.2 Remark A.1 & A.3 Theorem A.2 | `weightedNegScoreCDF`, `weightedPValFromScores_le_iff_one_sub_le_weightedNegScoreCDF`, `bhWeightedFDR`, `bhWeightedFDR_witness_fin2` |
| Appendix C & D Supporting Lemmas | `integral_wcsEmpiricalFDP_wcs{Dtm,Homo,Hete}Set_le` (C.1/C.5), `scaledRay_isTailPRDS` (C.2), `integral_wcs{Dtm,Homo,Hete}Set_fdp_le` (C.6), `tendsto_sSup_weightedEmpiricalCDF_ae` (D.1), `tendsto_sSup_randWeightedPValFromScores_ae` (B.1/C.3) |

## Canonical Upstream Foundations Reused

- `PaperLib.Statistics.MultipleTesting.{StepUp,BenjaminiHochberg}` (`stepUpCount`, `stepUpSet`, `bhCount`, `bhRejectionSet`, `bhThreshold`)
- `PaperLib.Statistics.Nonparametric.EmpiricalCdf` (`sSup` Glivenko–Cantelli uniform convergence)
- `PaperLib.Statistics.Causal.PotentialOutcome` (`ProbabilityTheory.IsUnconfounded`, `ProbabilityTheory.propensityScore`)
- `PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate` (Berry–Esseen Gaussian concentration rate for Proposition 3.4(i))
- `TauCeti.Probability.{Independence.Conditional,Distributions.Uniform.Basic}` and `TauCeti.MeasureTheory.Constructions.Pi`
- `Mathlib.MeasureTheory` and `Mathlib.Probability` (`Measure.withDensity`, `rnDeriv`, `iIndepFun`, `IndepFun`, `cond`, `condDistrib`, `Measure.infinitePi`, `TendstoInMeasure`)

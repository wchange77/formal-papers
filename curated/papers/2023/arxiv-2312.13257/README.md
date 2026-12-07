# Formalization of `arXiv:2312.13257`

**Paper**: Pierre C. Bellec and Takuya Koriyama, *"Error estimation and adaptive tuning for
unregularized robust M-estimator"*, `arXiv:2312.13257` (December 20, 2023; JMLR 26 (2025), 1–50,
paper ID `24-0060`).
**Original language**: English.
**Umbrella module**: [`Papers/arxiv_2312_13257.lean`](Papers/arxiv_2312_13257/) (`namespace Papers.arxiv_2312_13257`).

## Scope & Overview

All definitions, lemmas, propositions, theorems, and corollaries from the compiled paper
(`main.tex`, `arXiv:2312.13257`), together with concrete
loss/noise/boundary witnesses, are formalized in Lean 4 (`sorry`-free) strictly under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with both the CGMT M-estimator asymptotics
theorem (`ProbabilityTheory.cgmt_mEstimator_norm_sq_tendstoInProbability`) and the cited
two-equation nonlinear system theorem (`\label{th:system}`, `main.tex:1232–1255`, citing
`arXiv:2312.13254`) proved unconditionally under standard Lean axioms
(`Papers.arxiv_2312_13257.th_system` / `ProbabilityTheory.mEstimatorSystem_existsUnique_and_bound`)
and with two Case-1 repairs documented under `## Formalization Notes` (`(Sigma n).PosDef` and the
finite-`n` moment bound `\eqref{concl_vanishing_noise}`).

Section 4 (`\label{sec:numeric}`, `main.tex:879–990`) and Appendix C
(`\label{sec:additional_simulation}`, `main.tex:2173–2328`) contain empirical simulation figures
(`Figure/*.png`) generated with Python/`scipy.optimize.fsolve`. The underlying closed-form
scaled-Huber proximal identity and nonlinear system equations (`\label{rm:how_to_solve_system}`,
`main.tex:1266–1287`) and the concrete loss/noise witnesses (`scalarHuberLoss 1`, `pseudoHuberLoss`,
`N(0,1) ∗ Cauchy(0,1)`) are formalized in [`AdaptiveTuning.lean`](Papers/arxiv_2312_13257/AdaptiveTuning.lean) and
[`LossWitnesses.lean`](Papers/arxiv_2312_13257/LossWitnesses.lean).

## Formalization Notes

### 1. Case-1 Repairable Discrepancy (Positive-Definiteness on $\Sigma$)

- **Location**: `main.tex:514-515` (`arXiv:2312.13257`, model setup),
  `main.tex:645-652`, `main.tex:663-676`,
  `main.tex:682-692`, `main.tex:756-764`,
  `main.tex:858-868`, and `main.tex:994` (whitening step).
- **Observation**: The linear-model setup at `main.tex:514-515` specifies only that the feature
  covariance matrix $\Sigma \in \mathbb{R}^{p \times p}$ is symmetric positive semidefinite
  (*"we do not require any assumptions on $(\beta^\star, \Sigma)$."*), whereas the proof at
  `main.tex:994` performs covariance whitening $G = X \Sigma^{-1/2}$ assuming $\Sigma$ is
  invertible. When $\Sigma = 0$, the data design satisfies $X = 0$ almost surely and the true
  out-of-sample risk satisfies $R_n = \|\Sigma^{1/2}(\hat\beta - \beta^*)\|^2 = 0$ identically,
  whereas for the unit Huber loss `scalarHuberLoss 1` and standard normal noise `gaussianReal 0 1` with
  $p_n / n \to 1/2$, the observable risk estimator satisfies
  $\hat R_n \to^p \frac{1}{2} \frac{\mathbb{E}[\psi(Z)^2]}{\mathbb{P}(|Z| < 1)^2} > 0$.
- **Lean Counterexample (standard Lean axioms only)**:
  Formalized in [`ErrataWitness.lean`](Papers/arxiv_2312_13257/ErrataWitness.lean):
  - `Papers.arxiv_2312_13257.psd_sigma_zero_standing_hypotheses` verifies that `Sigma = fun _ ↦ 0`
    (symmetric positive semidefinite), `βStar = fun _ ↦ 0`, `p n = (n + 1) / 2`, `scalarHuberLoss 1`,
    `gaussianReal 0 1`, and `minNormMEstimator` satisfy every literal standing hypothesis.
  - `Papers.arxiv_2312_13257.estOutOfSampleRisk_sigma_zero_tendstoInProbability` proves that
    `estOutOfSampleRisk` converges in probability to `(1 / 2) * m₂ / q₁ ^ 2 > 0`.
  - `Papers.arxiv_2312_13257.refute_th_ofs_of_posSemidef_sigma` proves unconditionally under
    standard Lean axioms that consistency fails under the literal PSD-only statement.
- **Sharp Repair**: Require `(Sigma n).PosDef` (positive definite covariance) in all unwhitened
  asymptotic theorems (`th_ofs_limits`, `th_ofs`, `prop_relaxed_limits`, `prop_relaxed`,
  `cor_tuning`, `cor_tuning_relaxed`, `prop_scaled_control`, `lm_tr_lambda_bound`,
  `lm_psi_lambda_lip`, `lm_tr_lambda_lip`, `lm_tuning_delta`, and `th_lambda_tuning`). Joint
  satisfiability with positive-definite covariance is witnessed by
  `Papers.arxiv_2312_13257.exists_joint_standing_assumptions` (`LossWitnesses.lean`) and the
  unit-covariance `Sigma = 1` construction inside `th_alpha_lipschitz` (`AdaptiveTuning.lean`).

### 2. Case-1 Repairable Discrepancy (Vanishing-Noise Moment Bound `\eqref{concl_vanishing_noise}`)

- **Location**: `main.tex:1619-1644` (`arXiv:2312.13257`,
  `\begin{lemma}[Vanishing noise component]\label{lemma_vanishing}`, display
  `\label{concl_vanishing_noise}`; echoed in `main.tex:1647, 1673, 1699, 1705`).
- **Observation**: Display `\eqref{concl_vanishing_noise}` (`main.tex:1629-1644`) states the
  explicit moment inequality
  $$\mathbb{E}\Bigl[\frac{|\operatorname{tr}[\mathbf{V}-\mathbf{V}_\mu]|}{n}\Bigr] \le \mathbb{E}\Bigl[\min\Bigl(2, \frac{\|\phi'(\mathbf{z})\|}{\sqrt n} \|\mathbf{h}_\mu\| \|\mathbf{h}-\mathbf{h}_\mu\|\Bigr)\Bigr] + \frac{2 \|\phi''\|_\infty \|\psi\|_\infty}{\sigma_n \sqrt n} + \frac{2}{\sqrt n},$$
  dropping a square root on $\|\mathbf{h}_\mu\|\|\mathbf{h}-\mathbf{h}_\mu\|$ when taking the
  square root of $\|\psi_\mu - \psi\|^2 \le n \mu \|\mathbf{h}_\mu\| \|\mathbf{h} - \mathbf{h}_\mu\|$
  (`main.tex:1636, 1699`), and printing $\|\phi''\|_\infty$ in place of $\|\phi''\|_\infty^{1/2}$
  from the second-order Stein bound (`main.tex:1641, 1673, 1705`). Both changes yield a strictly
  smaller right-hand side whenever $\|\mathbf{h}_\mu\|\|\mathbf{h}-\mathbf{h}_\mu\| < 1$ or
  $B = \|\phi''\|_\infty < 1$. In fact, taking $\rho$ to be `scalarHuberLoss 1`, $p_n = \lfloor n/4\rfloor$,
  $\mu_n = n^{-1/16}$, $\sigma_n = n^{-1/32} = \sqrt{\mu_n} \to 0$, $\delta_i \equiv 0$, and
  $z_i \sim \mathcal{N}(0, n^{-1/4})$ ($B_n = n^{1/4}$), the literal right-hand side is
  $O(n^{-3/16})$ while the left-hand side is $\Omega(n^{-1/16})$, violating literal
  `\eqref{concl_vanishing_noise}` for all sufficiently large $n$ (and likewise along sequences
  with $B_n < 1$).
- **Lean Counterexample (standard Lean axioms only)**:
  Formalized in [`ErrataWitnessVanishing.lean`](Papers/arxiv_2312_13257/ErrataWitnessVanishing.lean):
  - `Papers.arxiv_2312_13257.vanishing_concl_counterexample_eventually` verifies all standing
    and local hypotheses (including `p n / n → 1/4 ∈ (0, 1)`, `μ n = n ^ (-1/16)`,
    `σ n = n ^ (-1/32) → 0`, `√(μ n) ≤ σ n`, `AsLoss (scalarHuberLoss 1)`, `ContDiff ℝ 2 (φ n)`,
    `|φ''| ≤ B n`, `[IsProbabilityMeasure (logDensityMeasure (φ n))]`, `[IsProbabilityMeasure F_tilde]`,
    and `minNormMEstimator`) and proves that literal `\eqref{concl_vanishing_noise}` fails strictly
    eventually in `n`.
  - `Papers.arxiv_2312_13257.refute_literal_concl_vanishing_noise` disproves the literal finite-`n`
    statement of `\eqref{concl_vanishing_noise}` unconditionally under standard Lean axioms.
- **Sharp Repair**: Restore both missing square roots — replacing `‖h_μ‖ * ‖h₀ - h_μ‖` by
  `Real.sqrt (‖h_μ‖ * ‖h₀ - h_μ‖)` and `B` by `Real.sqrt B` — in
  `Papers.arxiv_2312_13257.lemma_vanishing_moment_bound` (`SmoothedVanishing.lean:166`), and
  deduce the full asymptotic conclusion `Papers.arxiv_2312_13257.lemma_vanishing`
  (`SmoothedVanishing.lean:519`) cleanly from the repaired bound.

### 3. Minor Internal Proof-Step and Constant Adjustments (Stated Conclusions Hold)

The following minor typographical discrepancies occur in intermediate proof expressions or bounds in
`main.tex` (`arXiv:2312.13257`); the theorem statements themselves
hold and are proved cleanly:

1. **Cross-term factor `n` (`main.tex:1407`, `SmoothedConvergence.lean`)**: `main.tex:1407` omits
   the factor `n` in the cross-term bound; applying `2 n ‖h_μ‖ b ≤ n ‖h_μ‖^2 + n b^2` still
   yields `O(n^{2c}) ≤ O(n^{1-c})` for `c ∈ (0, 1/4]`.
2. **Trace sign (`main.tex:1572`, `SmoothedConsistency.lean`)**: `main.tex:1572` prints
   `φ'(z)ᵀ (ψ_μ - ψ) - tr[V - V_μ]` instead of `φ'(z)ᵀ (ψ_μ - ψ) - (tr[V_μ] - tr[V])`
   (cf. `main.tex:1199`).
3. **Squared `‖φ''‖_∞` (`main.tex:1579, 1582`, `SmoothedConsistency.lean`)**: `‖φ''‖_∞` is printed
   squared (`B^2` instead of sharp `B` in `B M^2 + L_E^2`).
4. **Trace sign everywhere (`main.tex:1678-1679`, `SmoothedVanishing.lean`)**: the proof writes
   `0 ≤ tr[V] ≤ n` and `0 ≤ tr[V_μ] ≤ n` pointwise; pointwise everywhere only `|tr[V]| ≤ n` and
   `|tr[V_μ]| ≤ n` hold, giving `|tr[V] - tr[V_μ]| ≤ 2 n` everywhere.
5. **Curvature parameter convention (`main.tex:1748, 1754`, `TraceLowerBound.lean`)**: writes
   `η^2` in `ψ^2 / ‖ψ‖_∞^2 + ψ' ≥ η^2` whereas `main.tex:573` (`AsLoss`) uses `η`.
6. **Ratio `p/n` vs `γ` (`main.tex:1792, 1812`, `TraceLowerBound.lean`)**: treats `n - p` as
   `n (1 - γ)` directly; under `p n / n → γ < 1`, replacing `γ` by `(1 + 3 γ) / 4` eventually
   yields the explicit constant `lbTraceConst γ = min ((1 - γ)^2 / 8) (γ (1 - γ) / 16) > 0`.
7. **Duplicate equation reference (`main.tex:1810`, `TraceLowerBound.lean`)**: prints
   `\eqref{eq:omega} and \eqref{eq:omega}` instead of `\eqref{eq:omega} and \eqref{eq:omega_comp}`.
8. **Decomposition label (`main.tex:1824`, `OutOfSampleConsistency.lean`)**: `\eqref{decomposition}`
   prints `‖ĥ‖²` instead of `‖h_μ‖²`.
9. **Scaled curvature inequality (`main.tex:1960-1961`, `AdaptiveTuningBoundsSub.lean`)**: omits
   the square on `‖ψ_λ‖_∞` and writes `η^2` instead of `η`.
10. **Hölder exponents and grid tolerance (`main.tex:2060, 2070, 2073, 2078, 2133, 2135`,
    `AdaptiveTuning.lean`)**: prints `1 + λ^{1/2} + λ̃^{1/2}` instead of
    `1 + λ^{3/2} + λ̃^{3/2}`, `n/p` instead of `p/n`, `λ̃` instead of `λ̃²`, and `4 L λ_max`
    instead of `4 L^2 λ_max` in `δ^2 / (4 L^2 λ_max)`.

## Module Map

| Module | Paper Coverage (`main.tex`) | Key Declarations (`Papers.arxiv_2312_13257.*`) |
| --- | --- | --- |
| [`Asymptotics.lean`](Papers/arxiv_2312_13257/Asymptotics.lean) | Sec. 2.1 (`500–506`) | `TendstoInProbability`, `IsLittleOP`, `IsBigOP`, `isBigOP_forall_ge_one` |
| [`Defs.lean`](Papers/arxiv_2312_13257/Defs.lean) | Sec. 2.1–2.2, 3 (`493–590, 700–786, 842–852`) | `AsLoss`, `AsNoise`, `AsTuning`, `linearModelDataLaw`, `outOfSampleRisk`, `estOutOfSampleRisk`, `ridgeEstRisk`, `logGrid`, `pseudoHuberLoss` |
| [`Invariance.lean`](Papers/arxiv_2312_13257/Invariance.lean) | Sec. 2.1–2.2, App. A (`636–642, 700–741, 994–1013, 1232–1255`) | `minNormMEstimator`, `AsLoss.scaledLoss`, `AsTuning.scaledLoss`, `whitenDesign`, `measurePreserving_whitenPair`, `rm_system_condition_satisfied`, `th_system` (`th:system`), `systemAlpha`, `systemKappa` |
| [`LossWitnesses.lean`](Papers/arxiv_2312_13257/LossWitnesses.lean) | Sec. 2.1, 3.2 (`540–591, 787–800`) | `asTuning_of_contDiff_two` (`eq:sufficient`), `asLoss_huberLoss`, `asTuning_huberLoss`, `asLoss_pseudoHuberLoss`, `asTuning_pseudoHuberLoss`, `asNoise_gaussianReal_conv_cauchy`, `exists_joint_standing_assumptions` |
| [`ErrataWitness.lean`](Papers/arxiv_2312_13257/ErrataWitness.lean) | Counterexample (`514–515, 645–652, 994`) | `psd_sigma_zero_standing_hypotheses`, `estOutOfSampleRisk_sigma_zero_tendstoInProbability`, `refute_th_ofs_of_posSemidef_sigma` |
| [`ErrataWitnessVanishingSub.lean`](Papers/arxiv_2312_13257/ErrataWitnessVanishingSub.lean) | Counterexample helpers (`1619–1644`) | `scaledGaussianPotential`, `measurePreserving_jointReduction`, `minNormMEstimator_huber_eq_and_trace`, `ridgeMEstimator_huber_eq_and_trace`, `prob_opNorm_stdGaussianMatrix_gt_le`, `exists_sphere_covering_finset`, `prob_sphere_net_bad_le` |
| [`ErrataWitnessVanishing.lean`](Papers/arxiv_2312_13257/ErrataWitnessVanishing.lean) | Counterexample (`1619–1644`) | `vanishing_concl_counterexample_eventually`, `refute_literal_concl_vanishing_noise` |
| [`SmoothedConvergenceSub.lean`](Papers/arxiv_2312_13257/SmoothedConvergenceSub.lean) | App. A (`1291–1553`) | `toReal_ne_zero_pos_of_ne_dirac`, `existsUnique_systemSol_of_ne_dirac`, `lm_h_diff_cgmt`, `lm_h_diff` (`lm:h_diff`), `lm_psi_diff_cgmt`, `lm_psi_diff` (`lm:psi_diff`), `absContinuous_iidNoiseMeasure` |
| [`SmoothedConvergence.lean`](Papers/arxiv_2312_13257/SmoothedConvergence.lean) | App. A (`1085–1095, 1291–1553`) | `str_smoothed_ratio_prob_bound`, `lm_str_smoothed_cgmt`, `lm_str_smoothed` (`lm:str_smoothed`) |
| [`SmoothedConsistencySub.lean`](Papers/arxiv_2312_13257/SmoothedConsistencySub.lean) | App. A (`1555–1740`) | `measurable_unregJacobianTrace`, `measurable_ridgeJacobianTrace`, `abs_unregJacobianTrace_le`, `lm_psi_increasing`, `lem_phi_concentrates` |
| [`SmoothedConsistency.lean`](Papers/arxiv_2312_13257/SmoothedConsistency.lean) | App. A (`1555–1605`) | `secondOrderStein_resid_diff_fixed`, `secondOrderStein_resid_diff_joint`, `lm_diff_V` (`lm:diff_V`) |
| [`SmoothedVanishing.lean`](Papers/arxiv_2312_13257/SmoothedVanishing.lean) | App. A (`1619–1709`) | `lemma_vanishing_moment_bound` (`concl_vanishing_noise`), `lemma_vanishing` (`lemma_vanishing`) |
| [`TraceLowerBound.lean`](Papers/arxiv_2312_13257/TraceLowerBound.lean) | App. A (`1744–1815`) | `lbTraceConst`, `lm_lb_trace_cgmt`, `lm_lb_trace` (`lm:lb_trace`), `lm_lb_trace_exists` |
| [`OutOfSampleConsistency.lean`](Papers/arxiv_2312_13257/OutOfSampleConsistency.lean) | Sec. 2.2, App. A (`645–692, 1817–1884`) | `th_ofs_limits`, `th_ofs` (`th:ofs`), `prop_relaxed_limits`, `prop_relaxed` (`prop:relaxed`), `cor_tuning`, `cor_tuning_relaxed` (`cor:tuning`) |
| [`AdaptiveTuningBoundsSub.lean`](Papers/arxiv_2312_13257/AdaptiveTuningBoundsSub.lean) | Sec. 3, App. B (`756–764, 1898–1981`) | `scaledLoss_alpha_sq_le`, `prop_scaled_control` (`prop:scaled_control`), `lm_tr_lambda_bound` (`lm:tr_lambda_bound`), `opNorm_stdGaussianMatrix_tail` |
| [`AdaptiveTuningBounds.lean`](Papers/arxiv_2312_13257/AdaptiveTuningBounds.lean) | App. B (`1983–2049`) | `lm_psi_lambda_lip_whitened`, `lm_psi_lambda_lip` (`lm:psi_lambda_lip`), `lm_tr_lambda_lip_whitened`, `lm_tr_lambda_lip` (`lm:tr_lambda_lip`) |
| [`AdaptiveTuning.lean`](Papers/arxiv_2312_13257/AdaptiveTuning.lean) | Sec. 3, App. A–B (`801–877, 1266–1287, 2051–2170`) | `th_alpha_lipschitz` (`th:alpha_lipschitz`), `continuousOn_systemAlphaSq_Icc`, `exists_isMinOn_systemAlphaSq_Icc`, `lm_tuning_delta` (`lm:tuning_delta`), `th_lambda_tuning` (`th:lambda_tuning`), `rm_how_to_solve_system` (`rm:how_to_solve_system`) |

## Supporting Reusable Infrastructure (`PaperLib`)

Reusable paper-independent carriers and lemmas used by this formalization live in
`PaperLib.Statistics.HighDimensional.MEstimator.*` (`ScalarProx`, `GaussianStein`,
`ChiSquareSmooth`, `GaussianChiSquare`, `ChiSquareRatio`, `LogDensityStein`,
`SecondOrderStein`, `Differentiability`, `SmoothedDerivatives`, `NonlinearSystem.Defs`,
`MoreauSaddle`, `SystemBeta`, `SystemProfile`, `SystemExistence`, `MoreauGordonBridge`,
`EmpiricalCoercivity`, `GordonConcentration`, `NonlinearSystem`),
`PaperLib.Statistics.Whitening.Basic`,
`PaperLib.Probability.RandomMatrix.GaussianComparison`,
`PaperLib.Probability.CentralLimitTheorem.ProductWeakLaw`, and
`PaperLib.Probability.GaussianComparison.MatrixSmallBall`.

## Source & Attribution

- **Title**: *Error estimation and adaptive tuning for unregularized robust M-estimator*
- **Authors / Creators**: Pierre C. Bellec, Takuya Koriyama (attribution parties: Pierre C. Bellec,
  Department of Statistics, Rutgers University; Takuya Koriyama, Booth School of Business, The
  University of Chicago)
- **Copyright**: Copyright © 2023 the author(s) (Pierre C. Bellec, Takuya Koriyama)
- **Source & Identifiers**: <https://arxiv.org/abs/2312.13257> (`arXiv:2312.13257`; Journal of
  Machine Learning Research 26 (2025), 1–50, `24-0060`)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  <https://creativecommons.org/licenses/by/4.0/> (full legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The original work and this adapted formalization are provided
  as-is without warranties of any kind (see Section 5 of the CC BY 4.0 legal code at
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Adaptation Notice**: Adapted (AI-generated Lean 4 formalization and documentation) from the
  compiled LaTeX source of `arXiv:2312.13257` (`main.tex`),
  translating mathematical definitions, statements, and proofs into Lean 4 and applying the
  `(Sigma n).PosDef` and `\eqref{concl_vanishing_noise}` repairs documented under
  `## Formalization Notes`.
- **Non-Endorsement**: No endorsement of this adaptation by the original authors or publisher is
  implied.

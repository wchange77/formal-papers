# Formalization of `arXiv:2607.03610v1`: Observer-Quotient Security

## Source & Attribution

- **Title**: *Observer-Quotient Security: Composable Leakage Bounds for Hidden State Continuations*
- **Author(s)**: Faruk Alpay, Levent Sarioglu
- **Copyright**: Copyright © 2026 Faruk Alpay, Levent Sarioglu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.03610 (`arXiv:2607.03610v1`); arXiv cs.CR, math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

- **Scope**: Formalization of all compiled definitions, constructions, lemmas, propositions, theorems, corollaries, examples, and case studies in `main.tex` (`arXiv:2607.03610v1`, 1,865 lines), including the synthetic side-channel and LTI observer-design benchmarks in `anc/`. All declarations live strictly inside `namespace Papers.arxiv_2607_03610` and build on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers with zero `sorry`. Four localized statement nuances encountered during formalization (clipped entropy-spending deficit, non-overshoot guard for input-to-state leakage floors, KKT box-multiplier sign in relaxed LTI sensor design, and `C^2` vs. `C^{2,1}` second-order radialization remainder) are witnessed by compiling counterexamples under all standing assumptions and proved in repaired sharp form (see `## Formalization Notes` below).
- **Build & verification**: Verified via scoped `lake build`, `lake exe runLinter --no-build`, and `lake env .lake/build/bin/module-system Papers.arxiv_2607_03610`.

## Module & Declaration Map

| Module | Sections / Topics | Key Public Declarations |
| :--- | :--- | :--- |
| `Papers.arxiv_2607_03610` (`Papers/arxiv_2607_03610.lean`) | Top-level re-export | Re-exports all 21 submodules |
| `Defs.lean` | Sec 3, 4, 8.1: Observer spaces, OQSGs, quotient compatibility | `ObserverChannel`, `observerDist`, `ObsQuotient`, `quotientMap`, `HasDetHiddenContinuation`, `HasKernelHiddenContinuation`, `OQSGExperiment`, `oqsgAdvantage`, `IsOQSGSecure`, `IsQuotientCompatible`, `inducedQuotientKernel` |
| `QuotientDynamics.lean` | Sec 8.2: Non-adaptive and adaptive trace lifting | `quotObsTrajectoryKernel`, `quotient_trace_lifting`, `isOQSGSecure_zero_of_quotient_trace_lifting`, `adaptive_observer_lifting` |
| `TraceAndComposability.lean` | Sec 8.3, 9, 10, App A: Defect, hidden continuations, composability, Blackwell order | `quotientDefect`, `telescoping_trace_bound`, `noninjective_observer_admits_hidden_continuation`, `linear_kernel_invisible_direction`, `oneStep_obsFixed_not_trace_secure`, `hiddenContinuationSet`, `local_monoid_hiddenContinuation`, `observer_post_processing`, `hybrid_composition_bound`, `observerDist_mono_subset`, `epsObsEquiv_post_processing`, `BlackwellMoreInformative`, `obsEquiv_blackwell_refinement` |
| `ConcreteExamples.lean` | Sec 4, 10, 20: Bit encryption, LTI sensor, delayed counter, side-channel & plant case studies | `indBitEnc_isOQSGSecure`, `ltiSensorSec_isOQSGSecure`, `counter_delayed_separation`, `sideEnc_refinement_invalidates_security`, `plant_hidden_drives_safety`, `plant_telemetry_compatibility_and_detection` |
| `ControlInterpretation.lean` | Sec 12: Linear observability & stealthy attacks | `IsEqualityReflecting`, `observabilityTrajectoryMap`, `observabilityStackMatrix`, `observability_eq_equality_reflection`, `finite_horizon_stealth_iff` |
| `LTISensorTemplate.lean` | Sec 13: 3D LTI template, row improvement, Gaussian output TV | `ltiTemplateA`, `ltiTemplateC0`, `ltiTemplateC1`, `sensor_row_improvement`, `gaussianOutputGap` |
| `LTISensorRelaxation.lean` | Sec 13: Relaxed sensor design, KKT, Loewner reduction | `sensorGramian`, `infoMatrix`, `kkt_stationarity_relaxed_observer_design`, `observer_redesign_advantage_reduction` |
| `ComputationalAndHybrids.lean` | Sec 5, 21: Computational OQSG, hybrid averaging, negligible security | `CompOQSG`, `compObserverDist`, `HasBoundaryAdvantageBound`, `averaging_indexed_hybrids`, `resourceBoundedObserverDist`, `resource_monotonicity`, `IsNegligibleOQSGSecure`, `ind_security_as_oqsg_special_case` |
| `InteractiveInterfaces.lean` | Sec 6: Interactive OQSG interface, scheduler, context, ideal functionality | `InteractiveOQSG`, `IdealQuotientFunctionality`, `scheduling_interface`, `representative_sampling`, `abort_synchronization`, `leakage_label_consistency` |
| `InteractiveEmulation.lean` | Sec 6: Post-processing closure, OQSG morphisms, emulation | `IsPostProcessingClosed`, `OQSGMorphism`, `hopWrapper`, `IsRealIdealEmulation`, `observer_quotient_emulation`, `expanded_hybrid_localization` |
| `CryptoInstantiations.lean` | Sec 7.1: IND-CPA with adaptive timing leakage | `TimingQueryState`, `timingObsChannel`, `timingBoundary`, `indCpaTimingReduction`, `ind_cpa_with_adaptive_timing`, `ind_cpa_with_adaptive_timing_gaussian` |
| `DeterministicAndAEInstantiations.lean` | Sec 7.2–7.3: Deterministic encryption entropy ledgers & nonce-refreshing AE | `condMinEntropyBits`, `IsSmoothCondMinEntropyGe`, `isSmoothCondMinEntropyGe_alphabet_ledger`, `isSmoothCondMinEntropyGe_maxInfo_ledger`, `exists_worstCase_minEntropy_of_avg`, `entropyDeficit_tendsto_zero_of_net_refresh`, `detEnc_advantage_of_entropyDeficit`, `AEState`, `aeRefresh_hasDetHiddenContinuation`, `ae_quotient_compatibility_defect`, `ae_real_ideal_advantage_bound` |
| `SideChannelRefinement.lean` | Sec 11, 26.1: Operational side-channel classes & Gaussian benchmark | `SideChannelObservers`, `ProfiledCalibration`, `simultaneous_subgaussian_calibration`, `LeakageRegime`, `finite_state_leakage_refinement`, `regression_criterion_revision` |
| `UtilityLeakageDesign.lean` | Sec 14, 26.2: Utility–leakage design & LTI audit benchmark | `exists_optimal_finite_observer`, `kkt_finite_leakage_design`, `dynamic_observer_control_monotone` |
| `BoundaryFunctionals.lean` | Sec 15–16: Boundary functionals, PL rates, ISS floor, augmented gates | `SecureQuotientManifold`, `IsSeparatingQuotientBoundaryGap`, `IsQuotientBoundaryDissipative`, `persistent_drift_forces_decay_zero`, `boundary_bounded_quotient_security`, `cryptographic_advantage_boundary_consequence`, `HasBoundaryPL`, `boundary_rate_constant_gain`, `boundary_rate_diminishing_gain`, `boundary_rate_diminishing_gain_critical`, `iss_leakage_floor_of_dissipative`, `AugmentedSecurityGateState`, `augmented_gate_reduction` |
| `SafetyFilters.lean` | Sec 17: Oracle-free sensor control & safety filters | `IsBoundaryAdmissibleAction`, `one_step_realization`, `safety_compatible_quotient_surrogate`, `projected_surrogate_dichotomy` |
| `RadializationAndFiniteAudit.lean` | Sec 18–19: Orientation-free excitation, radialization, finite audit | `IsCondOrientationFree`, `directional_cancellation`, `radialization_conditional_littleO_repaired`, `radialization_conditional_bigO_repaired`, `boundaryObservedSideChannelHardening`, `finite_audit_bound` |
| `ObserverLatticeAndAlgorithms.lean` | Sec 22–24: Observer lattice, fixed points, finite partition refinement | `ObserverPreorder`, `obsEquiv_union_iff`, `obsEquiv_postClosure_iff`, `IsObserverStable`, `IsQuotientFixedPoint`, `finite_quotient_recurrence`, `monotone_observer_closure_fixedPoints`, `finite_compatibility_test`, `correctness_stable_quotient_refinement` |
| `ErrataEntropyAndISS.lean` | Counterexamples & sharp repairs for Sec 7.2 and Sec 16 | `entropyDeficit`, `entropySpending_counterexample`, `entropySpending_repaired`, `iss_leakage_floor_overshoot_counterexample`, `iss_leakage_floor_repaired`, `iss_leakage_floor_linear_pl_repaired` |
| `ErrataKKT.lean` | Counterexample & sharp repair for Sec 13 KKT sign | `kktSign_counterexample`, `kktSign_repaired`, `kktSign_repaired_witness`, `kktSign_repaired_nondegenerate_witness` |
| `ErrataRadialization.lean` | Counterexample & sharp `o(σ²)` / `O(σ³)` repairs for Sec 18 | `radializationRemainder_counterexample`, `radialization_littleO_repaired`, `radialization_bigO_repaired` |

## Synthetic Benchmarks & Ancillary Reference Notes

- `anc/` contains two synthetic Python verification scripts (`synthetic_observer_quotient_benchmark.py` and `lti_observer_redesign_audit.py`) plus generated CSV/JSON logs referenced in Section 26 (`Finite-State Reproducibility Artifact`) of `main.tex`. Their underlying exact equations (Gaussian pairwise advantage `2 Φ(|Δμ| √n / (2σ)) - 1`, simultaneous sub-Gaussian Bonferroni margin, observability Gramian eigenvalues, regularized log-det, kernel dimension reduction, and residual-floor monotone advantage reduction) are proved symbolically in `SideChannelRefinement.lean`, `LTISensorTemplate.lean`, `LTISensorRelaxation.lean`, and `UtilityLeakageDesign.lean`.

## Formalization Notes

Four localized statement discrepancies between `main.tex` (`arXiv:2607.03610v1`) and the Lean 4 formalization were identified, witnessed by concrete counterexamples on genuine carriers under all standing and local assumptions, and proved in sharp repaired form under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

| # | Compiled Source Location | Counterexample Theorem | Repaired Theorem(s) |
| :--- | :--- | :--- | :--- |
| 1 | Section 7.2, Proposition 7.2 ("Entropy-spending boundary functional", `main.tex:529-535`) | `Papers.arxiv_2607_03610.entropySpending_counterexample`, `Papers.arxiv_2607_03610.entropySpending_trajectory_counterexample` | `Papers.arxiv_2607_03610.entropySpending_repaired`, `Papers.arxiv_2607_03610.entropy_spending_one_step`, `Papers.arxiv_2607_03610.entropy_spending_ledger_step` |
| 2 | Section 16, Proposition 16.3 ("Input-to-state leakage floor", `main.tex:1208-1230`; cf. Theorem 16.2 item 1, `main.tex:1188-1194`) | `Papers.arxiv_2607_03610.iss_leakage_floor_overshoot_counterexample` | `Papers.arxiv_2607_03610.iss_leakage_floor_repaired`, `Papers.arxiv_2607_03610.iss_leakage_floor_finite_horizon_repaired`, `Papers.arxiv_2607_03610.iss_leakage_floor_linear_pl_repaired`, `Papers.arxiv_2607_03610.iss_leakage_floor_of_dissipative` |
| 3 | Section 13, Theorem 13.2 ("KKT stationarity for relaxed observer design", `main.tex:970-982`) | `Papers.arxiv_2607_03610.kktSign_counterexample` | `Papers.arxiv_2607_03610.kkt_stationarity_relaxed_observer_design`, `Papers.arxiv_2607_03610.kktSign_repaired`, `Papers.arxiv_2607_03610.kktSign_repaired_witness`, `Papers.arxiv_2607_03610.kktSign_repaired_nondegenerate_witness` |
| 4 | Section 18, Lemma 18.3 ("Second-order radialization", `main.tex:1372-1383`) | `Papers.arxiv_2607_03610.radializationRemainder_counterexample` | `Papers.arxiv_2607_03610.radialization_littleO_repaired`, `Papers.arxiv_2607_03610.radialization_bigO_repaired`, `Papers.arxiv_2607_03610.radialization_conditional_littleO_repaired`, `Papers.arxiv_2607_03610.radialization_conditional_bigO_repaired` |

### 1. Clipped Recursion for the Entropy-Spending Boundary Functional (Section 7.2)

- **Source reference**: Section 7.2 (*Deterministic encryption with entropy leakage*), Proposition 7.2 (*Entropy-spending boundary functional*), `main.tex:529-535` (`arXiv:2607.03610v1`).
- **Mathematical observation**: For $Z_t = (h_{\mathrm{req}} - H_t)_+$ and one-step entropy evolution $H_{t+1} \ge H_t + r_t - \ell_t - \xi_t$, `main.tex:532` writes $Z_{t+1} \le Z_t - (r_t - \ell_t) + \xi_t$. Whenever $H_t \ge h_{\mathrm{req}}$ (or $Z_t < r_t - \ell_t - \xi_t$) and net refresh $r_t - \ell_t > \xi_t$, $Z_t$ is clipped at $0$, so the unclipped right-hand side is strictly negative while $Z_{t+1} \ge 0$.
- **Counterexamples (`ErrataEntropyAndISS.lean`)**:
  - `Papers.arxiv_2607_03610.entropySpending_counterexample` instantiates $h_{\mathrm{req}} = 4$, $H_0 = 6$, $r_0 = 2$, $\ell_0 = 1$, $\xi_0 = 0$, $H_1 = 7$, where $Z_0 = Z_1 = 0$ and the unclipped inequality asserts $0 \le -1$.
  - `Papers.arxiv_2607_03610.entropySpending_trajectory_counterexample` exhibits the trajectory $H_t = 6 + t$, $r_t = 2$, $\ell_t = 1$, $\xi_t = 0$, where the unclipped inequality fails at every step $t \in \mathbb{N}$.
- **Sharp repair (`ErrataEntropyAndISS.lean`, `DeterministicAndAEInstantiations.lean`)**:
  - `Papers.arxiv_2607_03610.entropySpending_repaired` (and `entropy_spending_one_step`, `entropy_spending_ledger_step`) proves $Z_{t+1} \le \max(0, Z_t - (r_t - \ell_t) + \xi_t)$, which simplifies to the literal source inequality on the active deficit region $Z_t \ge r_t - \ell_t - \xi_t$ and preserves the asymptotic convergence conclusion `entropyDeficit_tendsto_zero_of_net_refresh`.

### 2. Non-Overshoot Step-Size Guard for Input-to-State Leakage Floors (Section 16)

- **Source reference**: Section 16 (*Rates, Residual Leakage, and Augmented Gates*), Proposition 16.3 (*Input-to-state leakage floor*, `main.tex:1208-1230`), `arXiv:2607.03610v1`. Note that Theorem 16.2 item 1 (*Boundary rates*, `main.tex:1188-1194`) already includes the step-size guard $0 < a \mu < 1$ in `main.tex`, whereas Proposition 16.3 omitted a non-overshoot guard.
- **Mathematical observation**: Theorem 16.2 item 1 already includes $0 < a\mu < 1$ in `main.tex` (so its constant-gain linear-PL bound holds as stated, and in fact extends to $a\mu \le 1$ in `boundary_rate_constant_gain`). By contrast, Proposition 16.3 omits a non-overshoot constraint on $a$ and $\varphi$: for $m_k = \mathbb{E}[z_k]$ obeying $m_{k+1} \le m_k - a \varphi(m_k) + \bar{\chi}$, the proof establishes negative drift above $r^\star = \varphi^{-1}(\bar{\chi}/a)$ and concludes $\limsup_{k\to\infty} m_k \le r^\star$. Without ensuring that the step $x \mapsto x - a \varphi(x)$ cannot jump from $m_k \le r^\star$ across the equilibrium to values strictly above $r^\star$, the trajectory can oscillate between $0$ and $1 > r^\star$.
- **Counterexample (`ErrataEntropyAndISS.lean`)**:
  - `Papers.arxiv_2607_03610.iss_leakage_floor_overshoot_counterexample` constructs a genuine deterministic Markov chain $X_{k+1} = \max(0, 1 - X_k)$ started at $X_0 = 0$ under $\mathbb{P} = \delta_0$, with separating boundary gap $B_{\mathrm{gap}}(x) = |x|$, adapted surrogate $z_k = \max(0, X_k)$, linear-PL $\varphi(r) = r$ ($\mu = 1$), $a_k \equiv 2$, and $\chi_k \equiv 1 = \bar{\chi}$. All dissipativity and convexity hypotheses hold with $r^\star = 1/2$, yet $\mathbb{E}[z_0] = 0$, $\mathbb{E}[z_1] = 1 > 1/2$, and $\limsup_{k\to\infty} \mathbb{E}[z_k] = 1 > r^\star$.
- **Sharp repair (`ErrataEntropyAndISS.lean`, `BoundaryFunctionals.lean`)**:
  - `Papers.arxiv_2607_03610.iss_leakage_floor_repaired` and `iss_leakage_floor_of_dissipative` restore $\limsup_{k\to\infty} \mathbb{E}[z_k] \le r^\star$ under the non-overshoot monotonicity hypothesis $x - a \varphi(x) \le y - a \varphi(y)$ for $0 \le x \le y$.
  - `Papers.arxiv_2607_03610.iss_leakage_floor_finite_horizon_repaired` and `iss_leakage_floor_linear_pl_repaired` recover the finite-horizon bound $\mathbb{E}[z_T] \le (1 - a \mu)^T \mathbb{E}[z_0] + \bar{\chi}/(a\mu)$ and $\limsup_{k\to\infty} \mathbb{E}[z_k] \le \bar{\chi}/(a\mu)$ under $a \mu \le 1$.

### 3. Box-Multiplier Signs in Relaxed LTI Sensor Design KKT Stationarity (Section 13)

- **Source reference**: Section 13 (*A Worked LTI Sensor-Design Template*), Theorem 13.2 (*KKT stationarity for relaxed observer design*), `main.tex:970-982` (`arXiv:2607.03610v1`).
- **Mathematical observation**: For the convex minimization problem over $s \in [0, 1]^m$ subject to $c^\top s \le C_{\max}$, with nonnegative box multipliers $\nu_i^+ \ge 0$ (for $-s_i \le 0$) and $\nu_i^- \ge 0$ (for $s_i - 1 \le 0$), the Lagrangian is
  $$L(s, \lambda, \nu^+, \nu^-) = J(s) + \lambda(c^\top s - C_{\max}) - \sum_i \nu_i^+ s_i + \sum_i \nu_i^- (s_i - 1).$$
  First-order stationarity $\partial L / \partial s_i = 0$ therefore has signs $-\nu_i^+ + \nu_i^-$, whereas `main.tex:975` writes $+\nu_i^+ - \nu_i^-$.
- **Counterexample (`ErrataKKT.lean`)**:
  - `Papers.arxiv_2607_03610.kktSign_counterexample` constructs the 1-state, 1-sensor LTI instance $A = [0]$, $\bar{C}_1 = [1]$, $T = 0$, $\theta = 1$, $\alpha = 1$, $\beta = 0$, $\gamma = 0$, $c = [1]$, $C_{\max} = 2$, which has $G(s) = [[1 + s_0]] \succ 0$ on $[0, 1]$, convex $C^2$ objective $J(s) = -\log(1 + s_0)$, strict Slater point $s_0 = [1/2]$, and unique minimizer $s^\star = [1]$. Every nonnegative multiplier triple obeying complementary slackness makes the source's $+\nu_0^+ - \nu_0^-$ stationarity expression $\le -1/2 < 0$, whereas $-\nu_0^+ + \nu_0^- = 0$ has the unique solution $(\lambda, \nu^+, \nu^-) = (0, [0], [1/2])$.
- **Sharp repair (`LTISensorRelaxation.lean`, `ErrataKKT.lean`)**:
  - `Papers.arxiv_2607_03610.kkt_stationarity_relaxed_observer_design`, `Papers.arxiv_2607_03610.kktSign_repaired`, `Papers.arxiv_2607_03610.kktSign_repaired_witness`, and `Papers.arxiv_2607_03610.kktSign_repaired_nondegenerate_witness` formalize and witness the corrected stationarity equation with $-\nu_i^+ + \nu_i^-$.

### 4. Regularity and Remainder Order in Second-Order Radialization (Section 18)

- **Source reference**: Section 18 (*Orientation-Free Excitation and Hidden-Manifold Example*), Lemma 18.3 (*Second-order radialization*), `main.tex:1372-1383` (`arXiv:2607.03610v1`).
- **Mathematical observation**: Assuming only $h \in C^2$ near $x$ and finite third moment for an orientation-free perturbation $\eta$, `main.tex:1375-1376` writes
  $$\mathbb{E}[h(x + \sigma \eta) - h(x) \mid \mathcal{F}^y] = \frac{\sigma^2}{2}\operatorname{tr}\bigl(\nabla^2 h(x)\mathbb{E}[\eta\eta^\top \mid \mathcal{F}^y]\bigr) + O(\sigma^3).$$
  Under $C^2$ regularity alone, Taylor's theorem gives an $o(\sigma^2)$ remainder (requiring bounded $D^2 h$ and $\mathbb{E}[\|\eta\|^2] < \infty$ when $\eta$ has unbounded support), while an $O(\sigma^3)$ remainder requires Lipschitz continuity of $D^2 h$ ($C^{2,1}$ regularity).
- **Counterexample (`ErrataRadialization.lean`)**:
  - `Papers.arxiv_2607_03610.radializationRemainder_counterexample` constructs $h(t) = |t|^{5/2}$ on $\mathbb{R}$ ($d = 1$) and symmetric Rademacher perturbation $\eta \in \{\pm 1\}$ under `rademacherBoolMeasure`: $h$ is globally $C^2$ with $h'(0) = h''(0) = 0$ and $\eta$ has finite third moment, yet $\mathbb{E}[h(\sigma\eta) - h(0)] = \sigma^{5/2}$ for all $\sigma > 0$, which is not $O(\sigma^3)$ as $\sigma \to 0^+$.
- **Sharp repairs (`ErrataRadialization.lean`, `RadializationAndFiniteAudit.lean`)**:
  - `Papers.arxiv_2607_03610.radialization_littleO_repaired` and `radialization_conditional_littleO_repaired` prove the sharp $o(\sigma^2)$ remainder under global $C^2$ regularity with bounded $D^2 h$ and finite second moment.
  - `Papers.arxiv_2607_03610.radialization_bigO_repaired`, `radialization_trace_bigO_repaired`, and `radialization_conditional_bigO_repaired` prove the $O(\sigma^3)$ remainder (with explicit conditional bound $\frac{L}{2} \mathbb{E}[\|\eta\|^3 \mid m] |\sigma|^3$) under global $C^2$ regularity with $L$-Lipschitz second derivative $D^2 h$ and finite third moment.

### Minor Statement & Hypothesis Clarifications

In addition to the four counterexample-backed notes above, the following minor implicit conventions and bookkeeping terms are made explicit in the formalization:

- **Theorem 6.13 (`Papers.arxiv_2607_03610.observer_quotient_emulation`, `InteractiveEmulation.lean`)**: Retains the terminal statistical residual `+ η T` from the boundary-to-advantage bound $\operatorname{Adv}_T \le \rho_T(\mathbb{E}[Z_T]) + \eta_T$, and adds the non-overshoot guard `a * μ ≤ 1` for the linear-PL residual-floor bound.
- **Theorem 8.6 (`Papers.arxiv_2607_03610.telescoping_trace_bound`, `TraceAndComposability.lean`)**: Holds on general measurable state spaces `X` when $K_0$ is quotient-compatible (`telescoping_trace_bound_of_compatible`); for general (possibly incompatible) kernels, `telescoping_trace_bound` adds `[Countable X] [MeasurableSingletonClass X]` to support maximal coupling lifting across quotient fibers.
- **Theorem 13.3 (`Papers.arxiv_2607_03610.observer_redesign_advantage_reduction`, `LTISensorRelaxation.lean`)**: Explicitly assumes the tested continuation set `V` is nonempty and bounded away from `0`, ensuring the denominator $\max\{\|G(s)^{1/2} v\|, \theta^{1/2}\|v\|\}$ is uniformly bounded away from zero and the supremum $R(s)$ is well-defined and finite.
- **Proposition 19.1 (`Papers.arxiv_2607_03610.finite_audit_bound`, `RadializationAndFiniteAudit.lean`)**: Clarifies that summing post-processing closure defects across steps $t \in \{0, \ldots, T\}$ yields `(T + 1) * δ_post`, assumes `1 ≤ T`, and makes the terminal surrogate discrepancy $\mathbb{E}[|z_T - B_\Pi|]$ explicit in the bound.

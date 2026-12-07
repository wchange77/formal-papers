# Quantized Adam with Error Feedback (`arXiv:2004.14180v2`)

Lean 4 formalization of the mathematical definitions, algorithms, lemmas, theorems, and corollaries
of *Quantized Adam with Error Feedback* (`arXiv:2004.14180v2`, `sample-acmsmall.tex`).

## Formalization Notes

- **Paper**: Congliang Chen, Li Shen, Haozhi Huang, Wei Liu, *"Quantized Adam with Error
  Feedback"*, `arXiv:2004.14180v2` (submitted 2020-04-29, revised 2021-06-15).

The notes below record statement adjustments made during formalization of `arXiv:2004.14180v2`
under the paper's standing assumptions, together with the corresponding Lean 4 counterexamples in
`Papers/arxiv_2004_14180/Witnesses.lean`.

---

### 1. Definition of `γ` in Assumption 4 and Lemma 4.2

- **Location in `arXiv:2004.14180v2`**: `sample-acmsmall.tex:350-355` (Assumption 4) and
  `sample-acmsmall.tex:564-590` (Lemma 4.2).
- **Printed statement**: Assumption 4 assumes `β_t ∈ [0, β]` with `0 < β < 1`,
  `θ_t = 1 - θ / t`, `α_t = α / √t`, and `β^2 < θ' < 1`, and writes `γ = β / θ'` (with
  `C_1 = ∏_{j=1}^N θ_j / θ'` where `N = max{j | θ_j < θ'}`). Lemma 4.2
  (`sample-acmsmall.tex:569`) then asserts coordinatewise that
  `m_t^2 ≤ v_t / (C_1 (1 - γ) (1 - θ_t))`, and Theorems 3.1–3.3 divide by `1 - √γ`.
- **Issue**: The hypothesis `β^2 < θ' < 1` does not imply `β / θ' < 1`. Whenever
  `β^2 < θ' < β` (for example `β = 1/2`, `θ = 1/2`, `θ' = 3/8`), `γ_printed = β / θ' = 4/3 > 1`,
  so `1 - γ_printed = -1/3 < 0` and the right-hand side of Lemma 4.2 is strictly negative whenever
  `g_{1,k} ≠ 0`, whereas `m_{1,k}^2 > 0`.
- **Counterexample**: `Papers.arxiv_2004_14180.erratum_assumption4_gamma_counterexample` in
  `Papers/arxiv_2004_14180/Witnesses.lean` instantiates `β = 1/2`, `θ = 1/2`, `θ' = 3/8`, and
  `g_1 = (1, 0) ∈ EuclideanSpace ℝ (Fin 2)` and refutes Lemma 4.2 with `γ_printed = β / θ'`.
- **Formalization**: Matching the paper's own proof of Lemma 4.2 (`sample-acmsmall.tex:579-587`,
  which bounds `β^2 / θ_i ≤ β^2 / θ' < 1`), `AdamSchedule.gamma` in `Defs.lean` defines
  `γ := β^2 / θ'`, for which `β^2 < θ'` implies `0 ≤ γ < 1` (`AdamSchedule.gamma_lt_one`) and
  `sq_firstMoment_le_secondMoment_div` holds unconditionally.

---

### 2. Server Update Sign in Algorithm 2, Line 4

- **Location in `arXiv:2004.14180v2`**: `sample-acmsmall.tex:447-448` (Algorithm 2, Lines 3–4),
  `sample-acmsmall.tex:471` (Algorithm 3, Line 6), `sample-acmsmall.tex:320` (Algorithm 1, Line 5),
  and `sample-acmsmall.tex:1110` (Notation 3).
- **Printed statement**: In Algorithm 3 Line 6, worker `i` sends
  `δ_t^{(i)} = Q_g(α_t m_t^{(i)} / √(v_t^{(i)} + ε) + e_t^{(i)})`; Algorithm 2 Line 3 gathers
  `δ̂_t = (1/N) ∑_{i=1}^N δ_t^{(i)}`, and Algorithm 2 Line 4 updates `x_{t+1} = x_t + δ̂_t`.
- **Issue**: Because `δ_t^{(i)}` quantizes the unsigned Adam step
  `+α_t m_t^{(i)} / √(v_t^{(i)} + ε) + e_t^{(i)}`, adding `+δ̂_t` performs gradient ascent rather
  than gradient descent, conflicting with Algorithm 1 Line 5 (`x_{t+1} = x_t - Q_g(...)`),
  Notation 3 (`sample-acmsmall.tex:1110`: `x_{t+1} = x_t - (1/N) ∑_i Q_g(-Δ_t^{(i)} + e_t^{(i)})`),
  and Theorem 3.3.
- **Counterexample**: `Papers.arxiv_2004_14180.erratum_algorithm2_ascent_sign_counterexample` in
  `Papers/arxiv_2004_14180/Witnesses.lean` constructs the smooth lower-bounded objective
  `f(x) = √(x_0^2 + 1) - 1` on `EuclideanSpace ℝ (Fin 2)` (`L = 1`, `f^* = 0`, `N = 1`,
  `Q_x = id` with additive `δ_x = 0`, `Q_g = id` with contractive `δ_g = 1`, `x_1 = (1, 0)`,
  deterministic exact gradients `‖g_t‖ ≤ 1`, and bounded iterates `‖x_t‖ ≤ D` on `{1, ..., T}`)
  and proves that the printed ascent recursion `multiServerAscentIterate` (`x_{t+1} = x_t + δ̂_t`)
  keeps `‖∇f(x_t)‖^2 ≥ 1/2` for all `t ≥ 1`, violating Theorem 3.3's upper bound (`constC10 = 0`
  at `δ_x = 0`) for sufficiently large `T`.
- **Formalization**: `multiServerIterate` in `Papers/arxiv_2004_14180/Algorithms.lean` implements
  the descent update `x_{t+1} = x_t - δ̂_t` from Algorithm 1 Line 5 and Notation 3, under which
  Theorem 3.3 (`multiWorker_convergence`) and Corollary 3.3.1 (`multiWorker_constLR_convergence`,
  `multiWorker_sample_complexity`) hold.

---

### 3. Routine Positivity and Constant-Horizon Schedule Guards

- **Positivity of `δ_g` and `θ_1`**: Assumption 2 (`sample-acmsmall.tex:294`) writes `δ_g ≥ 0`
  while Theorems 3.1 and 3.3 and Lemma 4.5 divide by `δ_g`; `IsContractiveQuantizer` requires
  `0 < δ_g`. Likewise, `AdamSchedule` requires `0 < θ < 1` so `θ_1 = 1 - θ > 0` (appearing in the
  denominator of `C_2` at `sample-acmsmall.tex:669`) and `θ_t = 1 - θ / t ∈ (0, 1)`.
- **Constant-horizon parameters in Corollaries 3.1.1, 3.2.1, and 3.3.1**: The printed corollary
  statements (`sample-acmsmall.tex:392, 427, 516`) specialize to `α_t = 1 / √T` and
  `θ_t = 1 - 1 / T`, whereas their proofs (`sample-acmsmall.tex:936, 1078, 1269`) use the general
  parameters `α_t = α / √T` and `θ_t = 1 - θ / T`. The formalization establishes the general form
  (`AdamSchedule.constSchedule`) under the horizon guard `θ' ≤ 1 - θ / T`
  (`T ≥ ⌈θ / (1 - θ')⌉₊`), which ensures `θ_t ≥ θ'` on every step `t ∈ {1, ..., T}`.

## Source & Attribution

- **Title**: *Quantized Adam with Error Feedback*
- **Author(s)**: Congliang Chen, Li Shen, Haozhi Huang, Wei Liu
- **Copyright**: Copyright © 2020 Congliang Chen, Li Shen, Haozhi Huang, Wei Liu (retained under
  CC BY 4.0).
- **Source**: https://arxiv.org/abs/2004.14180 (`arXiv:2004.14180v2`, submitted 2020-04-29,
  revised 2021-06-15; arXiv cs.LG)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: Every declaration is inside `namespace Papers.arxiv_2004_14180`, organized across
  11 modules under `Papers/arxiv_2004_14180/`.
- **Canonical carriers**: Finite-dimensional Euclidean space `EuclideanSpace ℝ (Fin d)`, Fréchet
  gradients `gradient f` with `TauCeti.HasLipschitzGrad L f (gradient f)` and bounded unbiased
  stochastic gradients `μ[g t | ℱ (t - 1)] =ᵐ[μ] ...` (Assumption 1), contractive gradient
  quantizers (Assumption 2) bridged to `Optimization.IsDetContractiveCompressor`
  (`IsContractiveQuantizer`), additive weight quantizers (Assumption 3) via
  `Optimization.IsDetAbsoluteCompressor` (`IsAdditiveQuantizer`), Adam hyperparameter schedules
  via `Statistics.AdamSchedule` (`AdamSchedule`), measure-theoretic filtrations
  `MeasureTheory.Filtration ℕ m0`, and product stopping measure `μ.prod (uniformIccMeasure T)` for
  `τ ~ Unif{1, ..., T}`.
- **Empirical experiments**: Section 5 (`sample-acmsmall.tex:1289-1425`, Tables 1–2 and
  Figures 1–2 reporting ResNet-101 on CIFAR-100 and VGG16 on CIFAR-10 benchmarks) consists of
  empirical benchmarks rather than mathematical claims and is outside the formalization scope.

## Module Map

| File | Description |
|:--- |:--- |
| `Papers/arxiv_2004_14180/Defs.lean` | Quantizers (`IsQuantizer`), contractive gradient quantizers (Assumption 2), additive weight quantizers (Assumption 3), ternary quantizer witness, Adam schedules (Assumption 4), and constants `C_1`–`C_{10}`, `C`, `C'`, `C_5'`, `C_7'`, `C_8'`, `C_{10}'` |
| `Papers/arxiv_2004_14180/ErrorFeedback.lean` | Single-worker and multi-worker error-feedback cross-sum bounds (Lemma 4.5, Lemma 4.10), moment ratio (Lemma 4.2), and cumulative step-norm bounds (Lemmas 4.4, 4.7, 4.9) |
| `Papers/arxiv_2004_14180/DescentAlgebra.lean` | Weighted stationarity norm averaging (Lemma 4.3, Lemma 4.11) and recursive potential unrolling (Lemma 4.6) |
| `Papers/arxiv_2004_14180/DescentTerms.lean` | Coordinatewise five-term decomposition `A_t^1`–`A_t^5` of Adam updates and Young's inequality bounds (Lemma 4.6) |
| `Papers/arxiv_2004_14180/Algorithms.lean` | Uniform stopping law `uniformIccMeasure`, single-machine and distributed Quantized Generic Adam (Algorithms 1–3), virtual iterates (Notations 1–3), concrete Lemmas 4.2, 4.4, 4.5, 4.7, 4.9, and adaptedness |
| `Papers/arxiv_2004_14180/StochasticDescent.lean` | Conditional second-moment proxy `condVh` (Notations 1–3), coordinate step proxy `condEtaHat`, shared conditional inner-product descent inequality (Equations (3)–(5)), and concrete Lemma 4.10 |
| `Papers/arxiv_2004_14180/GradQuant.lean` | Single-machine gradient-quantized Adam (Lemma 4.3, Lemma 4.6, Theorem 3.1, Corollary 3.1.1) |
| `Papers/arxiv_2004_14180/WeightQuant.lean` | Single-machine weight-quantized Adam under additive weight quantization (Lemma 4.8, Theorem 3.2, Corollary 3.2.1) |
| `Papers/arxiv_2004_14180/MultiWorkerBase.lean` | Multi-worker potential `M_t` (Notation 3), shared helpers, Lemma 4.11, and Lemma 4.12 |
| `Papers/arxiv_2004_14180/MultiWorker.lean` | Multi-worker parameter-server Quantized Adam under additive weight quantization (Theorem 3.3, Corollary 3.3.1) |
| `Papers/arxiv_2004_14180/Witnesses.lean` | Joint intended-domain non-vacuity witnesses for Theorems 3.1–3.3 and counterexamples for `## Formalization Notes` |

## Paper-to-Lean Correspondence

| Paper Item (`arXiv:2004.14180v2`, `sample-acmsmall.tex`) | Lean Declaration(s) (`Papers.arxiv_2004_14180`) | Module |
|:--- |:--- |:--- |
| Assumption 1 (`L274-276`: `L`-Lipschitz `∇f`, lower bound `f^*`, bounded unbiased `g_t`) | `TauCeti.HasLipschitzGrad L f (gradient f)`, `StronglyMeasurable[ℱ t]`, `‖g t ω‖ ≤ G`, `μ[g t \| ℱ (t - 1)] =ᵐ[μ] ...` | `Algorithms.lean`, `GradQuant.lean` |
| Assumption 2 (`L291-295`: `δ_g`-contractive gradient quantizer `Q_g`) | `IsContractiveQuantizer`, `IsContractiveQuantizer.to_isDetContractiveCompressor` | `Defs.lean` |
| Assumption 3 (`L296-299`: `δ_x`-additive weight quantizer `Q_x`, `E[g_t] = ∇f(Q_x(x_t))`) | `IsAdditiveQuantizer` (`Optimization.IsDetAbsoluteCompressor`), conditional unbiasedness `μ[g t \| ℱ (t - 1)] =ᵐ[μ] ∇f(Q_x(x_t))` | `Defs.lean`, `WeightQuant.lean`, `MultiWorker.lean` |
| Assumption 4 (`L350-355`: Generic Adam schedules & `C_1`, `γ`) | `AdamSchedule`, `StepSchedule`, `AdamSchedule.decaySchedule`, `AdamSchedule.constSchedule` | `Defs.lean` |
| Algorithm 1 (`L309-324`) & Notations 1–2 (`L533-541`, `L963-966`) | `adamFirstMom`, `adamSecondMom`, `adamDelta`, `singleAdamError`, `singleAdamIterate`, `singleAdamVirtualIterate` | `Algorithms.lean` |
| Algorithms 2–3 (`L440-475`) & Notation 3 (`L1100-1113`) | `multiWorkerSent`, `multiServerGathered`, `multiServerIterate`, `multiBroadcastWeight`, `multiAvgDelta`, `multiVirtualIterate` | `Algorithms.lean` |
| Lemma 4.2 (`L564-590`: `m_t^2` vs `v_t` moment ratio) | `sq_adamFirstMom_le`, `sq_firstMoment_le_secondMoment_div` | `Algorithms.lean`, `ErrorFeedback.lean` |
| Lemma 4.3 (`L592-618`: single-machine stationarity norm averaging) | `singleAdam_avg_expected_norm_sq_le`, `avg_expected_norm_sq_le` | `GradQuant.lean`, `DescentAlgebra.lean` |
| Lemma 4.4 (`L620-632`: `∑ ‖Δ_t‖^2` bound) | `sum_norm_adamDelta_sq_le`, `sum_norm_delta_sq_le` | `Algorithms.lean`, `ErrorFeedback.lean` |
| Lemma 4.5 (`L634-658`: single-machine error feedback) | `sum_singleAdamError_mul_norm_adamDelta_le`, `sum_norm_err_mul_norm_delta_le` | `Algorithms.lean`, `ErrorFeedback.lean` |
| Notation 1 (`L533-541`) & Equations (3)–(5) (`L714`, `L1000`, `L1187`) | `condVh`, `sum_condVh_ae_le`, `adamCoord_split`, `expected_inner_adamDelta_diff_le`, `expected_inner_adamDelta_diff_of_bdd_le` | `DescentTerms.lean`, `StochasticDescent.lean` |
| Lemma 4.6 (`L660-883`: `∑ M_t` bound for gradient quantization) | `gradQuantM`, `sum_gradQuantM_le` | `GradQuant.lean` |
| **Theorem 3.1** (`L363-375`, proof `L901-930`: gradient quantization rate) | `gradQuant_convergence` | `GradQuant.lean` |
| **Corollary 3.1.1** (`L377-395`, proof `L935-957`: constant-LR rate & `O(1/ξ^2)` complexity) | `gradQuant_constLR_convergence`, `gradQuant_sample_complexity` | `GradQuant.lean` |
| Lemma 4.7 (`L969-983`: `∑ ‖Δ_t‖` bounds) | `sum_norm_adamDelta_le`, `sum_norm_adamDelta_const_le`, `sum_norm_delta_le`, `sum_norm_delta_const_le` | `Algorithms.lean`, `ErrorFeedback.lean` |
| Lemma 4.8 (`L985-1038`: `∑ M_t` bound for weight quantization) | `weightQuantM`, `sum_weightQuantM_le` | `WeightQuant.lean` |
| **Theorem 3.2** (`L398-411`, proof `L1040-1075`: weight quantization rate) | `weightQuant_convergence` | `WeightQuant.lean` |
| **Corollary 3.2.1** (`L413-431`, proof `L1077-1096`: constant-LR rate & `O(1/ξ^2)` complexity) | `weightQuant_constLR_convergence`, `weightQuant_sample_complexity` | `WeightQuant.lean` |
| Lemma 4.9 (`L1115-1127`: `∑ ‖Δ̂_t‖^2` bound) | `sum_norm_multiAvgDelta_sq_le`, `sum_norm_multiDeltaHat_sq_le` | `Algorithms.lean`, `ErrorFeedback.lean` |
| Lemma 4.10 (`L1129-1154`: multi-worker error-feedback cross bound) | `expected_multi_singleAdamError_cross_le`, `sum_multi_err_cross_le`, `expected_multi_err_cross_le` | `StochasticDescent.lean`, `ErrorFeedback.lean` |
| Lemma 4.11 (`L1156-1164`: multi-worker stationarity averaging) | `multiWorker_avg_expected_norm_sq_le`, `avg_expected_multi_norm_sq_le` | `MultiWorkerBase.lean`, `DescentAlgebra.lean` |
| Lemma 4.12 (`L1166-1232`: `∑ M_t` bound for multi-worker Quantized Adam) | `multiWorkerM`, `sum_multiWorkerM_le` | `MultiWorkerBase.lean` |
| **Theorem 3.3** (`L485-497`, proof `L1234-1265`: multi-worker rate) | `multiWorker_convergence` | `MultiWorker.lean` |
| **Corollary 3.3.1** (`L501-517`, proof `L1268-1286`: constant-LR rate & `O(1/ξ^2)` complexity) | `multiWorker_constLR_convergence`, `multiWorker_sample_complexity` | `MultiWorker.lean` |

(Lemma 4.1 at `sample-acmsmall.tex:544-562` is the elementary finite-sum Cauchy–Schwarz inequality
available in Mathlib as `sq_sum_le_card_mul_sum_sq`. `Defs.lean` also provides `IsQuantizer` and
`ternaryQuantizer` as a concrete finite-dictionary contractive quantizer witnessing Assumption 2
in `Witnesses.lean`.)

## Notes on Reconciliations

1. **Constant `C_{10}` (`constC10`)**: In Theorem 3.3 (`sample-acmsmall.tex:496`), `C_{10}` is
   stated with numerator factor `4`, whereas the proof (`sample-acmsmall.tex:1261`) derives the
   looser factor `8`. `Defs.constC10` uses the sharper main-text factor `4`, and
   `multiWorker_convergence` proves Theorem 3.3 with factor `4` by splitting on `δ_x L ≥ G / 4` vs
   `δ_x L < G / 4` (expanding the momentum recursion around the unquantized server gradient
   `∇f(x_t)` in the small-error regime).
2. **Unused hypotheses in Theorem 3.3 and Corollary 3.3.1**: Theorem 3.3 (`sample-acmsmall.tex:488`)
   mentions an iterate bound `‖x_t‖ ≤ D` and Section 3.2 (`sample-acmsmall.tex:479`) mentions
   workers operating independently. Under additive weight quantization (`‖x - Q_x(x)‖ ≤ δ_x`),
   neither hypothesis appears in `C_8`, `C_9`, `C_{10}`, `C_8'`, `C_{10}'`, or the proof
   (`sample-acmsmall.tex:1129-1286`), so `multiWorker_convergence`, `multiWorker_constLR_convergence`,
   and `multiWorker_sample_complexity` omit both unused hypotheses (while the Algorithm 2 sign-typo
   counterexample `erratum_algorithm2_ascent_sign_counterexample` explicitly satisfies `‖x_t‖ ≤ D`).
3. **Notation 2/3 and Lemma 4.5 minor typos**: Notation 2 (`sample-acmsmall.tex:965`) and
   Notation 3 (`sample-acmsmall.tex:1107`) omit the weight-quantization factor `δ_x` in the last
   summand of `M_t`, whereas Lemmas 4.8 and 4.12 (`L989, L1171`) include `δ_x`; `weightQuantM` and
   `multiWorkerM` include `δ_x` so full-precision weights (`δ_x = 0`) incur zero bias. The proof of
   Lemma 4.5 (`L642`) indexes `e_t` shifted by one step relative to Algorithm 1 (`L321`), and our
   formalization proves the stated inequality directly for the Algorithm 1 recursion.
4. **Axiom footprint**: Every theorem compiles with zero `sorry`s and depends strictly on standard
   Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

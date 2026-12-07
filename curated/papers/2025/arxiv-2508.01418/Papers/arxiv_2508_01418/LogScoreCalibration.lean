module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Graham Gibson, "Bayesian Conformal
   Prediction via the Bayesian Bootstrap", arXiv:2508.01418 (v1),
   https://arxiv.org/abs/2508.01418. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.StrongLaw
public import PaperLib.Probability.EmpiricalProcess.UniformStrongLaw
public import PaperLib.Statistics.Asymptotic.MEstimator
public import Papers.arxiv_2508_01418.BayesianBootstrap

/-!
# Conformal Calibration and Consistency of Log-Score Tuning for Predictive Distributions

Formalization of Section 2.3, Section 2.5, Section 3.1, and Appendix A.2 (Theorem 1) of Graham
Gibson, *Bayesian Conformal Prediction via the Bayesian Bootstrap* (`arXiv:2508.01418v1`), under
standard Lean axioms:

1. **Log-Score API & M-Estimation**: `pointwiseLogScore`, `validationLogScore`, `expectedLogScore`,
   maximizer predicates, unbiasedness, pointwise SLLN, and deterministic M-estimation bounds
   including convergence under `ProbabilityTheory.IsWellSeparatedMaximizer`.
2. **Compactified $[0, 1]$ Extension & Global Uniform SLLN on $(0, \infty)$**:
   `compactifiedPredictive`, `compactifiedLogScore`, `continuousOn_compactifiedPredictive_Icc`,
   `isCaratheodoryOn_compactifiedLogScore`, and `ae_tendstoUniformlyOn_validationLogScore_Ioi` via
   `ProbabilityTheory.uniform_strong_law_ae_compact`.
3. **Theorem 1 (Appendix A.2)**: global $(0, \infty)$ (`ae_tendsto_logScore_tuning_consistency_Ioi`,
   `ae_tendsto_logScore_tuning_consistency_unique_Ioi`), compact $K \subseteq (0, \infty)$
   (`exists_isValidationLogScoreMaximizer_compact`, `exists_isExpectedLogScoreMaximizer_compact`,
   `ae_tendsto_logScore_tuning_consistency_compact`,
   `ae_tendsto_logScore_tuning_consistency_unique_compact`), and guarded finite grids
   (`ae_tendsto_logScore_tuning_consistency_finset`,
   `ae_tendsto_logScore_tuning_consistency_unique_finset`).
4. **Empirical Coverage Calibration (Section 2.3 & Section 3.1)** and **Non-Vacuity Witness**
   (`exists_nontrivial_logScore_calibration_model` on `Fin 2`, `Bool × Bool`, and
   `Measure.infinitePi` with unique interior maximizer $\alpha^* = 1/2$).

## Source correspondence

Source: `main.tex` (`arXiv:2508.01418v1`).

- Section 2.3 (lines 62–65) & Section 3.1 (line 92): `pointwiseLogScore`, `validationLogScore`,
  `expectedLogScore`, `empiricalValidationCoverage`, `expectedCoverage`,
  `integral_empiricalValidationCoverage_eq_expectedCoverage`,
  `ae_tendsto_empiricalValidationCoverage_expectedCoverage`.
- Section 2.5 (lines 83–86) & Appendix A.2, Theorem 1 (lines 226–252):
  `IsValidationLogScoreMaximizer`, `IsExpectedLogScoreMaximizer`,
  `integral_validationLogScore_eq_expectedLogScore`,
  `ae_tendsto_validationLogScore_expectedLogScore`, `ae_tendstoUniformlyOn_validationLogScore_Ioi`,
  `ae_tendsto_logScore_tuning_consistency_Ioi`, `ae_tendsto_logScore_tuning_consistency_unique_Ioi`,
  `ae_tendsto_logScore_tuning_consistency_compact`,
  `ae_tendsto_logScore_tuning_consistency_unique_compact`,
  `ae_tendsto_logScore_tuning_consistency_finset`,
  `ae_tendsto_logScore_tuning_consistency_unique_finset`,
  `exists_nontrivial_logScore_calibration_model`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_01418

open Filter MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory Set Topology
open scoped ENNReal NNReal

/-! ### Appendix A.2: Validation Log-Score and Population Expected Log-Score -/

section LogScoreDefinitions

variable {ι X Y Ω : Type*} [Fintype ι]

/-- Pointwise log-score $\log p_{\mathrm{BB},\alpha}(y \mid x, \mathcal{D}_n)$. -/
def pointwiseLogScore (α : ℝ) (p : X → Y → EuclideanSpace ℝ ι → ℝ) (x : X) (y : Y) : ℝ :=
  Real.log (bayesianBootstrapPredictive α p x y)

/-- Defining formula for `pointwiseLogScore`. -/
theorem pointwiseLogScore_def (α : ℝ) (p : X → Y → EuclideanSpace ℝ ι → ℝ) (x : X) (y : Y) :
    pointwiseLogScore α p x y = Real.log (bayesianBootstrapPredictive α p x y) := by rfl

/-- Exponentiating `pointwiseLogScore` recovers `bayesianBootstrapPredictive` when positive. -/
theorem exp_pointwiseLogScore {α : ℝ} {p : X → Y → EuclideanSpace ℝ ι → ℝ} {x : X} {y : Y}
    (hpos : 0 < bayesianBootstrapPredictive α p x y) :
    Real.exp (pointwiseLogScore α p x y) = bayesianBootstrapPredictive α p x y :=
  Real.exp_log hpos

/-- Average validation log-score $S_{\mathrm{val}, m}(\alpha) = \frac{1}{m} \sum_{j=0}^{m-1}
\log p_{\mathrm{BB},\alpha}(y_j^{\mathrm{val}} \mid x_j^{\mathrm{val}}, \mathcal{D}_n)$. -/
def validationLogScore (α : ℝ) (p : X → Y → EuclideanSpace ℝ ι → ℝ)
    (x_val : ℕ → X) (y_val : ℕ → Y) (m : ℕ) : ℝ :=
  (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, pointwiseLogScore α p (x_val j) (y_val j)

/-- Defining formula for `validationLogScore`. -/
theorem validationLogScore_def (α : ℝ) (p : X → Y → EuclideanSpace ℝ ι → ℝ)
    (x_val : ℕ → X) (y_val : ℕ → Y) (m : ℕ) :
    validationLogScore α p x_val y_val m =
      (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, pointwiseLogScore α p (x_val j) (y_val j) := by rfl

/-- At $m = 0$, `validationLogScore` is zero. -/
@[simp, grind =]
theorem validationLogScore_zero (α : ℝ) (p : X → Y → EuclideanSpace ℝ ι → ℝ)
    (x_val : ℕ → X) (y_val : ℕ → Y) : validationLogScore α p x_val y_val 0 = 0 := by
  simp [validationLogScore_def]

/-- At $m = 1$, `validationLogScore` equals the pointwise log-score on the first pair. -/
@[simp, grind =]
theorem validationLogScore_one (α : ℝ) (p : X → Y → EuclideanSpace ℝ ι → ℝ)
    (x_val : ℕ → X) (y_val : ℕ → Y) :
    validationLogScore α p x_val y_val 1 = pointwiseLogScore α p (x_val 0) (y_val 0) := by
  simp [validationLogScore_def]

variable [MeasurableSpace Ω]

/-- Population expected log-score
$S_{\mathrm{pop}}(\alpha) = \mathbb{E}[\log p_{\mathrm{BB},\alpha}(Y^* \mid X^*, \mathcal{D}_n)]$.
-/
def expectedLogScore (μ : Measure Ω) (α : ℝ) (p : X → Y → EuclideanSpace ℝ ι → ℝ)
    (X_star : Ω → X) (Y_star : Ω → Y) : ℝ :=
  ∫ ω, pointwiseLogScore α p (X_star ω) (Y_star ω) ∂μ

/-- Defining formula for `expectedLogScore`. -/
theorem expectedLogScore_def (μ : Measure Ω) (α : ℝ) (p : X → Y → EuclideanSpace ℝ ι → ℝ)
    (X_star : Ω → X) (Y_star : Ω → Y) :
    expectedLogScore μ α p X_star Y_star =
      ∫ ω, pointwiseLogScore α p (X_star ω) (Y_star ω) ∂μ := by rfl

/-- Predicate that $\hat{\alpha} \in A$ maximizes $S_{\mathrm{val}, m}(\alpha)$ over $A$. -/
def IsValidationLogScoreMaximizer (A : Set ℝ) (p : X → Y → EuclideanSpace ℝ ι → ℝ)
    (x_val : ℕ → X) (y_val : ℕ → Y) (m : ℕ) (α_hat : ℝ) : Prop :=
  α_hat ∈ A ∧ ∀ α ∈ A,
    validationLogScore α p x_val y_val m ≤ validationLogScore α_hat p x_val y_val m

/-- Defining equivalence for `IsValidationLogScoreMaximizer`. -/
@[simp, grind =]
theorem isValidationLogScoreMaximizer_iff (A : Set ℝ) (p : X → Y → EuclideanSpace ℝ ι → ℝ)
    (x_val : ℕ → X) (y_val : ℕ → Y) (m : ℕ) (α_hat : ℝ) :
    IsValidationLogScoreMaximizer A p x_val y_val m α_hat ↔
      α_hat ∈ A ∧ ∀ α ∈ A,
        validationLogScore α p x_val y_val m ≤ validationLogScore α_hat p x_val y_val m := by rfl

/-- Predicate that $\alpha^* \in A$ maximizes $S_{\mathrm{pop}}(\alpha)$ over $A$. -/
def IsExpectedLogScoreMaximizer (μ : Measure Ω) (A : Set ℝ)
    (p : X → Y → EuclideanSpace ℝ ι → ℝ) (X_star : Ω → X) (Y_star : Ω → Y)
    (α_star : ℝ) : Prop :=
  α_star ∈ A ∧ ∀ α ∈ A,
    expectedLogScore μ α p X_star Y_star ≤ expectedLogScore μ α_star p X_star Y_star

/-- Defining equivalence for `IsExpectedLogScoreMaximizer`. -/
@[simp, grind =]
theorem isExpectedLogScoreMaximizer_iff (μ : Measure Ω) (A : Set ℝ)
    (p : X → Y → EuclideanSpace ℝ ι → ℝ) (X_star : Ω → X) (Y_star : Ω → Y) (α_star : ℝ) :
    IsExpectedLogScoreMaximizer μ A p X_star Y_star α_star ↔
      α_star ∈ A ∧ ∀ α ∈ A,
        expectedLogScore μ α p X_star Y_star ≤ expectedLogScore μ α_star p X_star Y_star := by rfl

/-- Existence of an empirical validation log-score maximizer on a nonempty finite grid $s$. -/
theorem exists_isValidationLogScoreMaximizer_finset {s : Finset ℝ} (hs : s.Nonempty)
    (p : X → Y → EuclideanSpace ℝ ι → ℝ) (x_val : ℕ → X) (y_val : ℕ → Y) (m : ℕ) :
    ∃ α_hat : ℝ, IsValidationLogScoreMaximizer (s : Set ℝ) p x_val y_val m α_hat := by
  obtain ⟨α_hat, hmem, hmax⟩ := s.exists_max_image (fun α ↦ validationLogScore α p x_val y_val m) hs
  exact ⟨α_hat, hmem, fun α hα ↦ hmax α hα⟩

/-- Existence of a population expected log-score maximizer on a nonempty finite grid $s$. -/
theorem exists_isExpectedLogScoreMaximizer_finset (μ : Measure Ω) {s : Finset ℝ} (hs : s.Nonempty)
    (p : X → Y → EuclideanSpace ℝ ι → ℝ) (X_star : Ω → X) (Y_star : Ω → Y) :
    ∃ α_star : ℝ, IsExpectedLogScoreMaximizer μ (s : Set ℝ) p X_star Y_star α_star := by
  obtain ⟨α_star, hmem, hmax⟩ :=
    s.exists_max_image (fun α ↦ expectedLogScore μ α p X_star Y_star) hs
  exact ⟨α_star, hmem, fun α hα ↦ hmax α hα⟩

end LogScoreDefinitions

/-! ### Unbiasedness, Pointwise SLLN, and Deterministic M-Estimation Bounds -/

section UnbiasednessAndMEstimation

variable {ι X Y Ω : Type*} [Fintype ι] [MeasurableSpace Ω]

/-- **Unbiasedness of the Validation Log-Score (Appendix A.2)**: for $m \ge 1$,
$\mathbb{E}_{\mathcal{D}_{\mathrm{val}}}[S_{\mathrm{val}, m}(\alpha)] = S_{\mathrm{pop}}(\alpha)$.
-/
theorem integral_validationLogScore_eq_expectedLogScore (μ : Measure Ω) (α : ℝ)
    (p : X → Y → EuclideanSpace ℝ ι → ℝ) (X_val : ℕ → Ω → X) (Y_val : ℕ → Ω → Y)
    (X_star : Ω → X) (Y_star : Ω → Y) {m : ℕ} (hm : m ≠ 0)
    (hint : Integrable (fun ω ↦ pointwiseLogScore α p (X_star ω) (Y_star ω)) μ)
    (hident : ∀ j < m, IdentDistrib (fun ω ↦ pointwiseLogScore α p (X_val j ω) (Y_val j ω))
      (fun ω ↦ pointwiseLogScore α p (X_star ω) (Y_star ω)) μ μ) :
    (∫ ω, validationLogScore α p (fun j ↦ X_val j ω) (fun j ↦ Y_val j ω) m ∂μ) =
      expectedLogScore μ α p X_star Y_star := by
  simp only [validationLogScore_def, expectedLogScore_def]
  rw [integral_const_mul, integral_finsetSum (Finset.range m)
      (fun j hj ↦ (hident j (Finset.mem_range.mp hj)).integrable_iff.mpr hint),
    Finset.sum_congr rfl (fun j hj ↦ (hident j (Finset.mem_range.mp hj)).integral_eq),
    Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hm)]

/-- **Pointwise Strong Law of Large Numbers (Appendix A.2)**:
$S_{\mathrm{val}, m}(\alpha) \to S_{\mathrm{pop}}(\alpha)$ almost surely as $m \to \infty$. -/
theorem ae_tendsto_validationLogScore_expectedLogScore (μ : Measure Ω) (α : ℝ)
    (p : X → Y → EuclideanSpace ℝ ι → ℝ) (X_val : ℕ → Ω → X) (Y_val : ℕ → Ω → Y)
    (X_star : Ω → X) (Y_star : Ω → Y)
    (hint : Integrable (fun ω ↦ pointwiseLogScore α p (X_star ω) (Y_star ω)) μ)
    (hindep : Pairwise fun i j ↦ (fun ω ↦ pointwiseLogScore α p (X_val i ω) (Y_val i ω)) ⟂ᵢ[μ]
      (fun ω ↦ pointwiseLogScore α p (X_val j ω) (Y_val j ω)))
    (hident : ∀ j : ℕ, IdentDistrib (fun ω ↦ pointwiseLogScore α p (X_val j ω) (Y_val j ω))
      (fun ω ↦ pointwiseLogScore α p (X_star ω) (Y_star ω)) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun m : ℕ ↦ validationLogScore α p (fun j ↦ X_val j ω) (fun j ↦ Y_val j ω) m)
      atTop (𝓝 (expectedLogScore μ α p X_star Y_star)) := by
  let L : ℕ → Ω → ℝ := fun j ω ↦ pointwiseLogScore α p (X_val j ω) (Y_val j ω)
  filter_upwards [ProbabilityTheory.strong_law_ae L ((hident 0).integrable_iff.mpr hint) hindep
    (fun j ↦ (hident j).trans (hident 0).symm)] with ω hω
  rw [expectedLogScore_def, ← (hident 0).integral_eq]
  simpa only [validationLogScore_def, L, smul_eq_mul] using hω

/-- Uniform $\varepsilon$-approximation on $A$ bounds
$|S_{\mathrm{val}, m}(\hat{\alpha}) - S_{\mathrm{pop}}(\alpha^*)| \le \varepsilon$. -/
theorem abs_validationLogScore_sub_expectedLogScore_maximizer_le (μ : Measure Ω) (A : Set ℝ)
    (p : X → Y → EuclideanSpace ℝ ι → ℝ) (x_val : ℕ → X) (y_val : ℕ → Y)
    (X_star : Ω → X) (Y_star : Ω → Y) (m : ℕ) {α_hat α_star ε : ℝ}
    (hhat : IsValidationLogScoreMaximizer A p x_val y_val m α_hat)
    (hstar : IsExpectedLogScoreMaximizer μ A p X_star Y_star α_star)
    (hunif : ∀ α ∈ A,
      |validationLogScore α p x_val y_val m - expectedLogScore μ α p X_star Y_star| ≤ ε) :
    |validationLogScore α_hat p x_val y_val m - expectedLogScore μ α_star p X_star Y_star| ≤ ε := by
  rw [abs_le]; constructor <;>
    linarith [abs_le.mp (hunif α_hat hhat.1), abs_le.mp (hunif α_star hstar.1),
      hhat.2 α_star hstar.1, hstar.2 α_hat hhat.1]

/-- Uniform $\varepsilon$-approximation on $A$ bounds
$|S_{\mathrm{pop}}(\hat{\alpha}) - S_{\mathrm{pop}}(\alpha^*)| \le 2\varepsilon$. -/
theorem abs_expectedLogScore_sub_expectedLogScore_maximizer_le (μ : Measure Ω) (A : Set ℝ)
    (p : X → Y → EuclideanSpace ℝ ι → ℝ) (x_val : ℕ → X) (y_val : ℕ → Y)
    (X_star : Ω → X) (Y_star : Ω → Y) (m : ℕ) {α_hat α_star ε : ℝ}
    (hhat : IsValidationLogScoreMaximizer A p x_val y_val m α_hat)
    (hstar : IsExpectedLogScoreMaximizer μ A p X_star Y_star α_star)
    (hunif : ∀ α ∈ A,
      |validationLogScore α p x_val y_val m - expectedLogScore μ α p X_star Y_star| ≤ ε) :
    |expectedLogScore μ α_hat p X_star Y_star - expectedLogScore μ α_star p X_star Y_star| ≤
      2 * ε := by
  rw [abs_le]; constructor <;>
    linarith [abs_le.mp (hunif α_hat hhat.1),
      abs_le.mp (abs_validationLogScore_sub_expectedLogScore_maximizer_le μ A p x_val y_val
        X_star Y_star m hhat hstar hunif)]

/-- **Deterministic Limit Step of Theorem 1 (Appendix A.2)**: uniform convergence on $A$ implies
$S_{\mathrm{pop}}(\hat{\alpha}_m) - S_{\mathrm{val}, m}(\hat{\alpha}_m) \to 0$ and both achieve
$S_{\mathrm{pop}}(\alpha^*)$ in the limit. -/
theorem tendsto_logScore_tuning_of_uniform (μ : Measure Ω) (A : Set ℝ)
    (p : X → Y → EuclideanSpace ℝ ι → ℝ) (x_val : ℕ → X) (y_val : ℕ → Y)
    (X_star : Ω → X) (Y_star : Ω → Y) (α_hat : ℕ → ℝ) {α_star : ℝ}
    (hhat : ∀ᶠ m in atTop, IsValidationLogScoreMaximizer A p x_val y_val m (α_hat m))
    (hstar : IsExpectedLogScoreMaximizer μ A p X_star Y_star α_star)
    (hunif : ∀ ε > 0, ∀ᶠ m in atTop, ∀ α ∈ A,
      |validationLogScore α p x_val y_val m - expectedLogScore μ α p X_star Y_star| < ε) :
    Tendsto (fun m : ℕ ↦ expectedLogScore μ (α_hat m) p X_star Y_star -
      validationLogScore (α_hat m) p x_val y_val m) atTop (𝓝 0) ∧
    Tendsto (fun m : ℕ ↦ validationLogScore (α_hat m) p x_val y_val m)
      atTop (𝓝 (expectedLogScore μ α_star p X_star Y_star)) ∧
    Tendsto (fun m : ℕ ↦ expectedLogScore μ (α_hat m) p X_star Y_star)
      atTop (𝓝 (expectedLogScore μ α_star p X_star Y_star)) := by
  have h1 : Tendsto (fun m : ℕ ↦ expectedLogScore μ (α_hat m) p X_star Y_star -
      validationLogScore (α_hat m) p x_val y_val m) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hhat.and (hunif ε hε))
    exact ⟨N, fun m hm ↦ by
      rw [Real.dist_eq, sub_zero, abs_sub_comm]; exact (hN m hm).2 _ (hN m hm).1.1⟩
  have h2 : Tendsto (fun m : ℕ ↦ validationLogScore (α_hat m) p x_val y_val m)
      atTop (𝓝 (expectedLogScore μ α_star p X_star Y_star)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hhat.and (hunif (ε / 2) (half_pos hε)))
    refine ⟨N, fun m hm ↦ ?_⟩
    rw [Real.dist_eq]
    linarith [abs_validationLogScore_sub_expectedLogScore_maximizer_le μ A p x_val y_val
      X_star Y_star m (hN m hm).1 hstar (fun α hα ↦ ((hN m hm).2 α hα).le)]
  exact ⟨h1, h2, by simpa only [sub_add_cancel, zero_add] using h1.add h2⟩

private theorem tendsto_of_uniform_wellSeparatedMaximizer {A : Set ℝ} {F : ℕ → ℝ → ℝ} {M : ℝ → ℝ}
    {θ_hat : ℕ → ℝ} {θ₀ : ℝ} (hθ₀ : θ₀ ∈ A)
    (hsep : IsWellSeparatedMaximizer (fun θ : A ↦ M (θ : ℝ)) ⟨θ₀, hθ₀⟩)
    (hopt : ∀ᶠ m in atTop, θ_hat m ∈ A ∧ F m θ₀ ≤ F m (θ_hat m))
    (hunif : ∀ δ > 0, ∀ᶠ m in atTop, ∀ θ ∈ A, |F m θ - M θ| < δ) :
    Tendsto θ_hat atTop (𝓝 θ₀) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ, hgap⟩ := (isWellSeparatedMaximizer_iff.mp hsep) ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hopt.and (hunif (δ / 2) (half_pos hδ)))
  refine ⟨N, fun m hm ↦ ?_⟩
  rcases hN m hm with ⟨⟨hmem, hge⟩, hclose⟩
  by_contra hfar
  linarith [hgap ⟨θ_hat m, hmem⟩ (not_lt.mp hfar),
    abs_lt.mp (hclose (θ_hat m) hmem), abs_lt.mp (hclose θ₀ hθ₀)]

/-- Deterministic parameter convergence under uniform convergence on $A$ and
`ProbabilityTheory.IsWellSeparatedMaximizer` at $\alpha^* \in A$. -/
theorem tendsto_maximizer_of_uniform_of_isWellSeparatedMaximizer (μ : Measure Ω) (A : Set ℝ)
    (p : X → Y → EuclideanSpace ℝ ι → ℝ) (x_val : ℕ → X) (y_val : ℕ → Y)
    (X_star : Ω → X) (Y_star : Ω → Y) (α_hat : ℕ → ℝ) {α_star : ℝ} (hα_star : α_star ∈ A)
    (hhat : ∀ᶠ m in atTop, IsValidationLogScoreMaximizer A p x_val y_val m (α_hat m))
    (hsep : IsWellSeparatedMaximizer (fun α : A ↦ expectedLogScore μ (α : ℝ) p X_star Y_star)
      ⟨α_star, hα_star⟩)
    (hunif : ∀ ε > 0, ∀ᶠ m in atTop, ∀ α ∈ A,
      |validationLogScore α p x_val y_val m - expectedLogScore μ α p X_star Y_star| < ε) :
    Tendsto α_hat atTop (𝓝 α_star) :=
  tendsto_of_uniform_wellSeparatedMaximizer hα_star hsep
    (hhat.mono fun _ hm ↦ ⟨hm.1, hm.2 α_star hα_star⟩) hunif

end UnbiasednessAndMEstimation

/-! ### Compactified Extension on $[0, 1]$ and Global Uniform SLLN on $(0, \infty)$ -/

section CompactifiedUSLLN

variable {ι X Y Ω : Type*} [Fintype ι]

/-- Continuous compactification of `bayesianBootstrapPredictive` onto $[0, 1]$ via
$t = \alpha / (1 + \alpha)$ ($\alpha = t / (1 - t)$), with boundary limits at $t = 0$
($\alpha \to 0^+$) and $t = 1$ ($\alpha \to +\infty$). -/
def compactifiedPredictive (p : X → Y → EuclideanSpace ℝ ι → ℝ) (xy : X × Y) (t : ℝ) : ℝ :=
  if t ≤ 0 then (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, p xy.1 xy.2 (EuclideanSpace.basisFun ι ℝ i)
  else if t < 1 then bayesianBootstrapPredictive (t / (1 - t)) p xy.1 xy.2
  else p xy.1 xy.2 (uniformWeightVector ι)

/-- Defining formula for `compactifiedPredictive`. -/
theorem compactifiedPredictive_def (p : X → Y → EuclideanSpace ℝ ι → ℝ) (xy : X × Y) (t : ℝ) :
    compactifiedPredictive p xy t =
      if t ≤ 0 then (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, p xy.1 xy.2 (EuclideanSpace.basisFun ι ℝ i)
      else if t < 1 then bayesianBootstrapPredictive (t / (1 - t)) p xy.1 xy.2
      else p xy.1 xy.2 (uniformWeightVector ι) := by rfl

/-- Evaluation of `compactifiedPredictive` at $t = 0$ ($\alpha \to 0^+$). -/
@[simp, grind =]
theorem compactifiedPredictive_zero (p : X → Y → EuclideanSpace ℝ ι → ℝ) (xy : X × Y) :
    compactifiedPredictive p xy 0 =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, p xy.1 xy.2 (EuclideanSpace.basisFun ι ℝ i) := by
  simp [compactifiedPredictive_def]

/-- Evaluation of `compactifiedPredictive` at $t = 1$ ($\alpha \to +\infty$). -/
@[simp, grind =]
theorem compactifiedPredictive_one (p : X → Y → EuclideanSpace ℝ ι → ℝ) (xy : X × Y) :
    compactifiedPredictive p xy 1 = p xy.1 xy.2 (uniformWeightVector ι) := by
  simp [compactifiedPredictive_def]

/-- Evaluation of `compactifiedPredictive` on $(0, 1)$. -/
theorem compactifiedPredictive_of_mem_Ioo (p : X → Y → EuclideanSpace ℝ ι → ℝ) (xy : X × Y)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    compactifiedPredictive p xy t = bayesianBootstrapPredictive (t / (1 - t)) p xy.1 xy.2 := by
  rw [compactifiedPredictive_def]; split_ifs with h0 h1
  · exact (not_le_of_gt ht.1 h0).elim
  · rfl
  · exact (h1 ht.2).elim

private theorem div_one_add_mem_Ioo {α : ℝ} (hα : 0 < α) : α / (1 + α) ∈ Ioo (0 : ℝ) 1 :=
  ⟨div_pos hα (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

private theorem div_one_sub_div_one_add {α : ℝ} (hα : 0 < α) :
    (α / (1 + α)) / (1 - α / (1 + α)) = α := by
  have h1 : (1 + α : ℝ) ≠ 0 := by linarith
  field_simp [h1]; ring

/-- Along $t = \alpha / (1 + \alpha)$, `compactifiedPredictive` recovers
`bayesianBootstrapPredictive`. -/
theorem compactifiedPredictive_div_one_add (p : X → Y → EuclideanSpace ℝ ι → ℝ) (xy : X × Y)
    {α : ℝ} (hα : 0 < α) :
    compactifiedPredictive p xy (α / (1 + α)) = bayesianBootstrapPredictive α p xy.1 xy.2 := by
  rw [compactifiedPredictive_of_mem_Ioo p xy (div_one_add_mem_Ioo hα), div_one_sub_div_one_add hα]

/-- Compactified pointwise log-score on $[0, 1]$. -/
def compactifiedLogScore (p : X → Y → EuclideanSpace ℝ ι → ℝ) (xy : X × Y) (t : ℝ) : ℝ :=
  Real.log (compactifiedPredictive p xy t)

/-- Defining formula for `compactifiedLogScore`. -/
theorem compactifiedLogScore_def (p : X → Y → EuclideanSpace ℝ ι → ℝ) (xy : X × Y) (t : ℝ) :
    compactifiedLogScore p xy t = Real.log (compactifiedPredictive p xy t) := by rfl

/-- For $\alpha > 0$, `compactifiedLogScore` at $\alpha / (1 + \alpha)$ equals
`pointwiseLogScore α`. -/
theorem compactifiedLogScore_div_one_add (p : X → Y → EuclideanSpace ℝ ι → ℝ) (xy : X × Y)
    {α : ℝ} (hα : 0 < α) :
    compactifiedLogScore p xy (α / (1 + α)) = pointwiseLogScore α p xy.1 xy.2 := by
  rw [compactifiedLogScore_def, pointwiseLogScore_def, compactifiedPredictive_div_one_add p xy hα]

private theorem expectedLogScore_eq_integral_compactified [MeasurableSpace Ω] (μ : Measure Ω)
    (p : X → Y → EuclideanSpace ℝ ι → ℝ) (X_star : Ω → X) (Y_star : Ω → Y) {α : ℝ} (hα : 0 < α) :
    expectedLogScore μ α p X_star Y_star =
      ∫ ω, compactifiedLogScore p (X_star ω, Y_star ω) (α / (1 + α)) ∂μ := by
  rw [expectedLogScore_def]
  exact integral_congr_ae (Eventually.of_forall fun ω ↦
    (compactifiedLogScore_div_one_add p (X_star ω, Y_star ω) hα).symm)

/-- Continuity of `compactifiedPredictive p xy` on $[0, 1]$ whenever $w \mapsto p(x, y, w)$ is
continuous. -/
theorem continuousOn_compactifiedPredictive_Icc [Nonempty ι]
    (p : X → Y → EuclideanSpace ℝ ι → ℝ) (xy : X × Y) (hcont : Continuous (p xy.1 xy.2)) :
    ContinuousOn (compactifiedPredictive p xy) (Icc (0 : ℝ) 1) := by
  intro t ht
  by_cases ht0 : t = 0
  · subst ht0
    have hins : insert (0 : ℝ) (Ioc (0 : ℝ) 1) = Icc (0 : ℝ) 1 := by
      ext s; simp only [mem_insert_iff, mem_Ioc, mem_Icc]; constructor
      · rintro (rfl | ⟨h1, h2⟩) <;> [exact ⟨le_rfl, zero_le_one⟩; exact ⟨h1.le, h2⟩]
      · rintro ⟨h1, h2⟩; rcases eq_or_lt_of_le h1 with rfl | hlt
        exacts [Or.inl rfl, Or.inr ⟨hlt, h2⟩]
    rw [← hins, continuousWithinAt_insert_self, ContinuousWithinAt, compactifiedPredictive_zero]
    have hmap : Tendsto (fun s : ℝ ↦ s / (1 - s)) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by
        have hc : ContinuousAt (fun s : ℝ ↦ s / (1 - s)) 0 :=
          continuousAt_id.div ((continuousAt_const (y := (1 : ℝ))).sub continuousAt_id)
            (by norm_num)
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds) (by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)]
          with s hs0 hs1
        exact div_pos hs0 (sub_pos.mpr hs1))
    exact (((tendsto_bayesianBootstrapPredictive_atBot p xy.1 xy.2 hcont).comp hmap).congr'
      (by filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)]
            with s hs0 hs1
          exact (compactifiedPredictive_of_mem_Ioo p xy ⟨hs0, hs1⟩).symm)).mono_left
      (nhdsWithin_mono 0 Ioc_subset_Ioi_self)
  · by_cases ht1 : t = 1
    · subst ht1
      have hins : insert (1 : ℝ) (Ico (0 : ℝ) 1) = Icc (0 : ℝ) 1 := by
        ext s; simp only [mem_insert_iff, mem_Ico, mem_Icc]; constructor
        · rintro (rfl | ⟨h1, h2⟩) <;> [exact ⟨zero_le_one, le_rfl⟩; exact ⟨h1, h2.le⟩]
        · rintro ⟨h1, h2⟩; rcases eq_or_lt_of_le h2 with rfl | hlt
          exacts [Or.inl rfl, Or.inr ⟨h1, hlt⟩]
      rw [← hins, continuousWithinAt_insert_self, ContinuousWithinAt, compactifiedPredictive_one]
      have hsub : Tendsto (fun s : ℝ ↦ 1 - s) (𝓝[<] 1) (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by
          have hc : ContinuousAt (fun s : ℝ ↦ 1 - s) 1 :=
            (continuousAt_const (y := (1 : ℝ))).sub continuousAt_id
          simpa using hc.tendsto.mono_left nhdsWithin_le_nhds) (by
          filter_upwards [self_mem_nhdsWithin] with s hs; exact sub_pos.mpr hs)
      have hmap : Tendsto (fun s : ℝ ↦ s / (1 - s)) (𝓝[<] 1) atTop := by
        have h1 : Tendsto (fun s : ℝ ↦ s) (𝓝[<] 1) (𝓝 1) :=
          continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
        simpa only [div_eq_mul_inv, Function.comp_def] using
          h1.pos_mul_atTop zero_lt_one (tendsto_inv_nhdsGT_zero.comp hsub)
      exact (((tendsto_bayesianBootstrapPredictive_atTop p xy.1 xy.2 hcont).comp hmap).congr'
        (by filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)]
              with s hs1 hs0
            exact (compactifiedPredictive_of_mem_Ioo p xy ⟨hs0, hs1⟩).symm)).mono_left
        (nhdsWithin_mono 1 Ico_subset_Iio_self)
    · have ht_Ioo : t ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩
      have hdiv : ContinuousAt (fun s : ℝ ↦ s / (1 - s)) t :=
        continuousAt_id.div ((continuousAt_const (y := (1 : ℝ))).sub continuousAt_id)
          (sub_ne_zero.mpr ht_Ioo.2.ne')
      have hbb : ContinuousAt (fun α : ℝ ↦ bayesianBootstrapPredictive α p xy.1 xy.2)
          (t / (1 - t)) :=
        (continuousOn_bayesianBootstrapPredictive p xy.1 xy.2 hcont).continuousAt
          (Ioi_mem_nhds (div_pos ht_Ioo.1 (sub_pos.mpr ht_Ioo.2)))
      exact ((ContinuousAt.comp (f := fun s : ℝ ↦ s / (1 - s)) hbb hdiv).congr (by
        filter_upwards [isOpen_Ioo.mem_nhds ht_Ioo] with s hs
        exact (compactifiedPredictive_of_mem_Ioo p xy hs).symm)).continuousWithinAt

private theorem basisFun_simplex (i : ι) :
    (∀ j : ι, 0 ≤ EuclideanSpace.basisFun ι ℝ i j) ∧
      ∑ j : ι, EuclideanSpace.basisFun ι ℝ i j = 1 := by
  classical
  refine ⟨fun j ↦ ?_, by simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single,
    PiLp.single_apply]⟩
  simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.single_apply]
  split_ifs <;> norm_num

private theorem le_compactifiedPredictive [Nonempty ι] (p : X → Y → EuclideanSpace ℝ ι → ℝ)
    (xy : X × Y) {c t : ℝ} (hcont : Continuous (p xy.1 xy.2))
    (hle : ∀ w : EuclideanSpace ℝ ι, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → c ≤ p xy.1 xy.2 w) :
    c ≤ compactifiedPredictive p xy t := by
  rw [compactifiedPredictive_def]; split_ifs with h0 h1
  · calc c = (Fintype.card ι : ℝ)⁻¹ * ∑ _ : ι, c := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ hle _ (basisFun_simplex i).1 (basisFun_simplex i).2)
          (inv_nonneg.mpr (Nat.cast_nonneg _))
  · exact le_bayesianBootstrapPredictive (div_pos (not_le.mp h0) (sub_pos.mpr h1)) p xy.1 xy.2
      hcont fun w hw hsum ↦ hle w (fun i ↦ (hw i).le) hsum
  · exact hle _ (fun _ ↦ by simp) (sum_uniformWeightVector ι)

private theorem compactifiedPredictive_le [Nonempty ι] (p : X → Y → EuclideanSpace ℝ ι → ℝ)
    (xy : X × Y) {C t : ℝ} (hcont : Continuous (p xy.1 xy.2))
    (hle : ∀ w : EuclideanSpace ℝ ι, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → p xy.1 xy.2 w ≤ C) :
    compactifiedPredictive p xy t ≤ C := by
  rw [compactifiedPredictive_def]; split_ifs with h0 h1
  · calc (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, p xy.1 xy.2 (EuclideanSpace.basisFun ι ℝ i)
        ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ _ : ι, C := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ hle _ (basisFun_simplex i).1 (basisFun_simplex i).2)
          (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = C := by simp [Finset.sum_const, nsmul_eq_mul]
  · exact bayesianBootstrapPredictive_le (div_pos (not_le.mp h0) (sub_pos.mpr h1)) p xy.1 xy.2
      hcont fun w hw hsum ↦ hle w (fun i ↦ (hw i).le) hsum
  · exact hle _ (fun _ ↦ by simp) (sum_uniformWeightVector ι)

/-- Strict positivity of `compactifiedPredictive p xy t` for every $t \in \mathbb{R}$. -/
theorem compactifiedPredictive_pos [Nonempty ι] (p : X → Y → EuclideanSpace ℝ ι → ℝ)
    (xy : X × Y) (t : ℝ) (hcont : Continuous (p xy.1 xy.2))
    (hpos : ∀ w : EuclideanSpace ℝ ι, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → 0 < p xy.1 xy.2 w) :
    0 < compactifiedPredictive p xy t := by
  rw [compactifiedPredictive_def]; split_ifs with h0 h1
  · exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)) (Finset.sum_pos
      (fun i _ ↦ hpos _ (basisFun_simplex i).1 (basisFun_simplex i).2) Finset.univ_nonempty)
  · exact bayesianBootstrapPredictive_pos (div_pos (not_le.mp h0) (sub_pos.mpr h1)) p xy.1 xy.2
      hcont fun w hw hsum ↦ hpos w (fun i ↦ (hw i).le) hsum
  · exact hpos _ (fun _ ↦ by simp) (sum_uniformWeightVector ι)

private theorem abs_compactifiedLogScore_le [Nonempty ι] (p : X → Y → EuclideanSpace ℝ ι → ℝ)
    (xy : X × Y) {M t : ℝ} (hcont : Continuous (p xy.1 xy.2))
    (hpos : ∀ w : EuclideanSpace ℝ ι, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → 0 < p xy.1 xy.2 w)
    (hbound : ∀ w : EuclideanSpace ℝ ι, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
      |Real.log (p xy.1 xy.2 w)| ≤ M) : |compactifiedLogScore p xy t| ≤ M := by
  have hlo : Real.exp (-M) ≤ compactifiedPredictive p xy t :=
    le_compactifiedPredictive p xy hcont fun w hw hsum ↦ by
      simpa only [Real.exp_log (hpos w hw hsum)] using
        Real.exp_le_exp.mpr (abs_le.mp (hbound w hw hsum)).1
  have hhi : compactifiedPredictive p xy t ≤ Real.exp M :=
    compactifiedPredictive_le p xy hcont fun w hw hsum ↦ by
      simpa only [Real.exp_log (hpos w hw hsum)] using
        Real.exp_le_exp.mpr (abs_le.mp (hbound w hw hsum)).2
  rw [compactifiedLogScore_def, abs_le]
  exact ⟨by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos (-M)) hlo,
    by simpa only [Real.log_exp] using
      Real.log_le_log (compactifiedPredictive_pos p xy t hcont hpos) hhi⟩

/-- Carathéodory regularity of `compactifiedLogScore p` on $[0, 1]$ from joint measurability,
continuity in $w$, and strict positivity on the closed simplex. -/
theorem isCaratheodoryOn_compactifiedLogScore [Nonempty ι] [MeasurableSpace X] [MeasurableSpace Y]
    (p : X → Y → EuclideanSpace ℝ ι → ℝ)
    (hmeas_p : Measurable (fun q : (X × Y) × EuclideanSpace ℝ ι ↦ p q.1.1 q.1.2 q.2))
    (hcont : ∀ x y, Continuous (p x y))
    (hpos : ∀ x y (w : EuclideanSpace ℝ ι), (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → 0 < p x y w) :
    IsCaratheodoryOn (Icc (0 : ℝ) 1) (compactifiedLogScore p) := by
  rw [isCaratheodoryOn_iff]
  refine ⟨fun t _ ↦ Real.measurable_log.comp ?_, fun xy ↦
    (continuousOn_compactifiedPredictive_Icc p xy (hcont xy.1 xy.2)).log fun t _ ↦
      (compactifiedPredictive_pos p xy t (hcont xy.1 xy.2) (hpos xy.1 xy.2)).ne'⟩
  have hmeas_eval : ∀ w, Measurable (fun xy : X × Y ↦ p xy.1 xy.2 w) :=
    fun w ↦ hmeas_p.comp (measurable_id.prodMk measurable_const)
  by_cases h0 : t ≤ 0
  · have heq : (fun xy : X × Y ↦ compactifiedPredictive p xy t) =
        fun xy ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, p xy.1 xy.2 (EuclideanSpace.basisFun ι ℝ i) :=
      funext fun xy ↦ by rw [compactifiedPredictive_def, ite_eq_left_iff.mpr fun h ↦ (h h0).elim]
    rw [heq]; exact (Finset.measurable_sum Finset.univ fun i _ ↦ hmeas_eval _).const_mul _
  · by_cases h1 : t < 1
    · have heq : (fun xy : X × Y ↦ compactifiedPredictive p xy t) =
          fun xy ↦ ∫ w, p xy.1 xy.2 w ∂symmetricDirichletMeasure ι (t / (1 - t)) :=
        funext fun xy ↦ by
          rw [compactifiedPredictive_of_mem_Ioo p xy ⟨not_le.mp h0, h1⟩,
            bayesianBootstrapPredictive_def]
      rw [heq]
      let _ : IsProbabilityMeasure (symmetricDirichletMeasure ι (t / (1 - t))) :=
        isProbabilityMeasure_symmetricDirichletMeasure (div_pos (not_le.mp h0) (sub_pos.mpr h1))
      exact hmeas_p.stronglyMeasurable.integral_prod_right'.measurable
    · have heq : (fun xy : X × Y ↦ compactifiedPredictive p xy t) =
          fun xy ↦ p xy.1 xy.2 (uniformWeightVector ι) :=
        funext fun xy ↦ by
          rw [compactifiedPredictive_def, ite_eq_right_iff.mpr fun h ↦ (h0 h).elim,
            ite_eq_right_iff.mpr fun h ↦ (h1 h).elim]
      rw [heq]; exact hmeas_eval _

/-- Continuity of $\alpha \mapsto S_{\mathrm{pop}}(\alpha)$ on $(0, \infty)$. -/
theorem continuousOn_expectedLogScore_Ioi [Nonempty ι] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : X → Y → EuclideanSpace ℝ ι → ℝ) (X_star : Ω → X) (Y_star : Ω → Y)
    (hstar_meas : AEMeasurable (fun ω ↦ (X_star ω, Y_star ω)) μ)
    (hmeas_p : Measurable (fun q : (X × Y) × EuclideanSpace ℝ ι ↦ p q.1.1 q.1.2 q.2))
    (hcont : ∀ x y, Continuous (p x y))
    (hpos : ∀ x y (w : EuclideanSpace ℝ ι), (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → 0 < p x y w)
    (hΔ : ∃ Δ : X × Y → ℝ, Integrable (fun ω ↦ Δ (X_star ω, Y_star ω)) μ ∧
      ∀ x y (w : EuclideanSpace ℝ ι), (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
        |Real.log (p x y w)| ≤ Δ (x, y)) :
    ContinuousOn (fun α : ℝ ↦ expectedLogScore μ α p X_star Y_star) (Ioi (0 : ℝ)) := by
  obtain ⟨Δ, hΔ_int, hΔ_le⟩ := hΔ
  have hcont_Icc := (isCaratheodoryOn_compactifiedLogScore p hmeas_p hcont
    hpos).continuousOn_integral_comp hstar_meas isCompact_Icc
    ⟨Δ, hΔ_int, fun xy _ _ ↦ abs_compactifiedLogScore_le p xy
      (hcont xy.1 xy.2) (hpos xy.1 xy.2) (hΔ_le xy.1 xy.2)⟩
  have hmap : ContinuousOn (fun α : ℝ ↦ α / (1 + α)) (Ioi (0 : ℝ)) :=
    continuousOn_id.div (continuousOn_const.add continuousOn_id) fun α hα ↦ by linarith [hα.out]
  exact (hcont_Icc.comp hmap fun α hα ↦ Ioo_subset_Icc_self (div_one_add_mem_Ioo hα)).congr
    fun α hα ↦ expectedLogScore_eq_integral_compactified μ p X_star Y_star hα

private theorem exists_measurable_envelope_Icc {E : Type*} [MeasurableSpace E]
    {v : E → ℝ → ℝ} (hv : IsCaratheodoryOn (Icc (0 : ℝ) 1) v) {Δ : E → ℝ}
    (hΔ : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, |v x t| ≤ Δ x) :
    ∃ Δ₀ : E → ℝ, Measurable Δ₀ ∧ (∀ x, 0 ≤ Δ₀ x ∧ Δ₀ x ≤ Δ x) ∧
      (∀ x, ∀ t ∈ Icc (0 : ℝ) 1, |v x t| ≤ Δ₀ x) := by
  let Q0 := {q : ℚ // (q : ℝ) ∈ Icc (0 : ℝ) 1}
  let Δ₀_enn : E → ℝ≥0∞ := fun x ↦ ⨆ q : Q0, ENNReal.ofReal |v x q.1|
  let Δ₀ : E → ℝ := fun x ↦ (Δ₀_enn x).toReal
  have hmeas : Measurable Δ₀ :=
    (Measurable.iSup fun q : Q0 ↦
      (continuous_abs.measurable.comp (hv.measurable_fst q.2)).ennreal_ofReal).ennreal_toReal
  have henn_le : ∀ x, Δ₀_enn x ≤ ENNReal.ofReal (Δ x) :=
    fun x ↦ iSup_le fun q ↦ ENNReal.ofReal_le_ofReal (hΔ x q.1 q.2)
  have hfin : ∀ x, Δ₀_enn x ≠ ⊤ := fun x ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top (henn_le x)
  refine ⟨Δ₀, hmeas, fun x ↦ ⟨ENNReal.toReal_nonneg,
    ENNReal.toReal_le_of_le_ofReal ((abs_nonneg (v x 0)).trans (hΔ x 0 ⟨le_rfl, zero_le_one⟩))
      (henn_le x)⟩, fun x t ht ↦ ?_⟩
  by_contra hlt; push Not at hlt
  have hcwa : ContinuousWithinAt (fun θ ↦ |v x θ|) (Icc (0 : ℝ) 1) t :=
    hv.abs.continuousOn_snd x t ht
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp hcwa
    (|v x t| - Δ₀ x) (sub_pos.mpr hlt)
  obtain ⟨q, hqa, hqb⟩ := exists_rat_btwn (show max (0 : ℝ) (t - δ / 2) < min (1 : ℝ) (t + δ / 2) by
    simp only [lt_min_iff, max_lt_iff]
    exact ⟨⟨zero_lt_one, by linarith [ht.2]⟩, ⟨by linarith [ht.1], by linarith⟩⟩)
  have hq_Icc : (q : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨(le_max_left _ _).trans hqa.le, hqb.le.trans (min_le_left _ _)⟩
  have hclose := hball hq_Icc (by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [le_max_right (0 : ℝ) (t - δ / 2)],
      by linarith [min_le_right (1 : ℝ) (t + δ / 2)]⟩)
  rw [Real.dist_eq, abs_lt] at hclose
  have hle_q : |v x (q : ℝ)| ≤ Δ₀ x := (ENNReal.ofReal_le_iff_le_toReal (hfin x)).mp
    (le_iSup (fun r : Q0 ↦ ENNReal.ofReal |v x r.1|) ⟨q, hq_Icc⟩)
  linarith

/-- Almost sure uniform convergence of the compactified empirical validation log-score on $[0, 1]$
via `ProbabilityTheory.uniform_strong_law_ae_compact`. -/
theorem ae_tendstoUniformlyOn_compactifiedLogScore_Icc [Nonempty ι]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p : X → Y → EuclideanSpace ℝ ι → ℝ)
    (X_val : ℕ → Ω → X) (Y_val : ℕ → Ω → Y) (X_star : Ω → X) (Y_star : Ω → Y)
    (hZ_meas : ∀ j, AEMeasurable (fun ω ↦ (X_val j ω, Y_val j ω)) μ)
    (hindep : Pairwise fun i j ↦
      (fun ω ↦ (X_val i ω, Y_val i ω)) ⟂ᵢ[μ] (fun ω ↦ (X_val j ω, Y_val j ω)))
    (hident : ∀ j : ℕ,
      IdentDistrib (fun ω ↦ (X_val j ω, Y_val j ω)) (fun ω ↦ (X_star ω, Y_star ω)) μ μ)
    (hmeas_p : Measurable (fun q : (X × Y) × EuclideanSpace ℝ ι ↦ p q.1.1 q.1.2 q.2))
    (hcont : ∀ x y, Continuous (p x y))
    (hpos : ∀ x y (w : EuclideanSpace ℝ ι), (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → 0 < p x y w)
    (hΔ : ∃ Δ : X × Y → ℝ, Integrable (fun ω ↦ Δ (X_star ω, Y_star ω)) μ ∧
      ∀ x y (w : EuclideanSpace ℝ ι), (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
        |Real.log (p x y w)| ≤ Δ (x, y)) :
    ∀ᵐ ω ∂μ, TendstoUniformlyOn
      (fun (m : ℕ) (t : ℝ) ↦
        (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, compactifiedLogScore p (X_val j ω, Y_val j ω) t)
      (fun t : ℝ ↦ ∫ ω', compactifiedLogScore p (X_star ω', Y_star ω') t ∂μ)
      atTop (Icc (0 : ℝ) 1) := by
  obtain ⟨Δ, hΔ_int, hΔ_le⟩ := hΔ
  have hcara := isCaratheodoryOn_compactifiedLogScore p hmeas_p hcont hpos
  obtain ⟨Δ₀, hΔ₀_meas, hΔ₀_bounds, hΔ₀_dom⟩ := exists_measurable_envelope_Icc hcara
    (fun xy _ _ ↦ abs_compactifiedLogScore_le p xy (hcont xy.1 xy.2) (hpos xy.1 xy.2)
      (hΔ_le xy.1 xy.2))
  have hΔ₀_star : Integrable (fun ω ↦ Δ₀ (X_star ω, Y_star ω)) μ :=
    hΔ_int.mono' (hΔ₀_meas.comp_aemeasurable (hident 0).aemeasurable_snd).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (hΔ₀_bounds _).1]; exact (hΔ₀_bounds _).2)
  filter_upwards [PaperLib.ProbabilityTheory.uniform_strong_law_ae_compact hZ_meas hindep
    (fun j ↦ (hident j).trans (hident 0).symm) isCompact_Icc hcara
    ⟨Δ₀, ((hident 0).comp hΔ₀_meas).integrable_iff.mpr hΔ₀_star, hΔ₀_dom⟩] with ω hω
  exact hω.congr_right fun t ht ↦ ((hident 0).comp (hcara.measurable_fst ht)).integral_eq

/-- **Global Uniform Strong Law of Large Numbers on $(0, \infty)$**:
$S_{\mathrm{val}, m}(\alpha) \to S_{\mathrm{pop}}(\alpha)$ almost surely uniformly over ALL
$\alpha \in (0, \infty)$. -/
theorem ae_tendstoUniformlyOn_validationLogScore_Ioi [Nonempty ι]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p : X → Y → EuclideanSpace ℝ ι → ℝ)
    (X_val : ℕ → Ω → X) (Y_val : ℕ → Ω → Y) (X_star : Ω → X) (Y_star : Ω → Y)
    (hZ_meas : ∀ j, AEMeasurable (fun ω ↦ (X_val j ω, Y_val j ω)) μ)
    (hindep : Pairwise fun i j ↦
      (fun ω ↦ (X_val i ω, Y_val i ω)) ⟂ᵢ[μ] (fun ω ↦ (X_val j ω, Y_val j ω)))
    (hident : ∀ j : ℕ,
      IdentDistrib (fun ω ↦ (X_val j ω, Y_val j ω)) (fun ω ↦ (X_star ω, Y_star ω)) μ μ)
    (hmeas_p : Measurable (fun q : (X × Y) × EuclideanSpace ℝ ι ↦ p q.1.1 q.1.2 q.2))
    (hcont : ∀ x y, Continuous (p x y))
    (hpos : ∀ x y (w : EuclideanSpace ℝ ι), (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → 0 < p x y w)
    (hΔ : ∃ Δ : X × Y → ℝ, Integrable (fun ω ↦ Δ (X_star ω, Y_star ω)) μ ∧
      ∀ x y (w : EuclideanSpace ℝ ι), (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
        |Real.log (p x y w)| ≤ Δ (x, y)) :
    ∀ᵐ ω ∂μ, TendstoUniformlyOn
      (fun (m : ℕ) (α : ℝ) ↦ validationLogScore α p (fun j ↦ X_val j ω) (fun j ↦ Y_val j ω) m)
      (fun α : ℝ ↦ expectedLogScore μ α p X_star Y_star) atTop (Ioi (0 : ℝ)) := by
  filter_upwards [ae_tendstoUniformlyOn_compactifiedLogScore_Icc μ p X_val Y_val X_star Y_star
    hZ_meas hindep hident hmeas_p hcont hpos hΔ] with ω hω
  rw [Metric.tendstoUniformlyOn_iff] at hω ⊢
  intro ε hε
  filter_upwards [hω ε hε] with m hm α hα
  have ht := hm (α / (1 + α)) (Ioo_subset_Icc_self (div_one_add_mem_Ioo hα))
  have hval : (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m,
      compactifiedLogScore p (X_val j ω, Y_val j ω) (α / (1 + α)) =
      validationLogScore α p (fun j ↦ X_val j ω) (fun j ↦ Y_val j ω) m := by
    simp only [validationLogScore_def, compactifiedLogScore_div_one_add p _ hα]
  rwa [hval, ← expectedLogScore_eq_integral_compactified μ p X_star Y_star hα] at ht

end CompactifiedUSLLN

/-! ### Appendix A.2: Theorem 1 (Global $(0, \infty)$, Compact $K$, and Finite Grid $s$) -/

section Theorem1LogScoreConsistency

variable {ι X Y Ω : Type*} [Fintype ι] [MeasurableSpace Ω]

private theorem tendstoUniformlyOn_to_forall_abs {A : Set ℝ} {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (h : TendstoUniformlyOn F f atTop A) :
    ∀ ε > 0, ∀ᶠ m in atTop, ∀ α ∈ A, |F m α - f α| < ε := by
  rw [Metric.tendstoUniformlyOn_iff] at h; intro ε hε
  filter_upwards [h ε hε] with m hm α hα
  rw [abs_sub_comm, ← Real.dist_eq]; exact hm α hα

private theorem isWellSeparatedMaximizer_compactified [Nonempty ι]
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : X → Y → EuclideanSpace ℝ ι → ℝ) (X_star : Ω → X) (Y_star : Ω → Y) {t_star : ℝ}
    (hstar_meas : AEMeasurable (fun ω ↦ (X_star ω, Y_star ω)) μ)
    (hmeas_p : Measurable (fun q : (X × Y) × EuclideanSpace ℝ ι ↦ p q.1.1 q.1.2 q.2))
    (hcont : ∀ x y, Continuous (p x y))
    (hpos : ∀ x y (w : EuclideanSpace ℝ ι), (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → 0 < p x y w)
    (hΔ : ∃ Δ : X × Y → ℝ, Integrable (fun ω ↦ Δ (X_star ω, Y_star ω)) μ ∧
      ∀ x y (w : EuclideanSpace ℝ ι), (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
        |Real.log (p x y w)| ≤ Δ (x, y))
    (ht_Icc : t_star ∈ Icc (0 : ℝ) 1)
    (hstar_strict : ∀ t ∈ Icc (0 : ℝ) 1, t ≠ t_star →
      (∫ ω, compactifiedLogScore p (X_star ω, Y_star ω) t ∂μ) <
        ∫ ω, compactifiedLogScore p (X_star ω, Y_star ω) t_star ∂μ) :
    IsWellSeparatedMaximizer (fun t : Icc (0 : ℝ) 1 ↦
      ∫ ω, compactifiedLogScore p (X_star ω, Y_star ω) (t : ℝ) ∂μ) ⟨t_star, ht_Icc⟩ := by
  obtain ⟨Δ, hΔ_int, hΔ_le⟩ := hΔ
  let _ : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact isWellSeparatedMaximizer_of_compact
    (continuousOn_iff_continuous_domRestrict.mp
      ((isCaratheodoryOn_compactifiedLogScore p hmeas_p hcont hpos).continuousOn_integral_comp
        hstar_meas isCompact_Icc ⟨Δ, hΔ_int, fun xy _ _ ↦
          abs_compactifiedLogScore_le p xy (hcont xy.1 xy.2) (hpos xy.1 xy.2)
            (hΔ_le xy.1 xy.2)⟩)).upperSemicontinuous
    fun t ht ↦ hstar_strict t.1 t.2 (fun h ↦ ht (Subtype.ext h))

/-- **Theorem 1 on any subset $K \subseteq (0, \infty)$ (Appendix A.2)**: empirical maximizers over
$K$ satisfy the three log-score consistency limits almost surely. -/
theorem ae_tendsto_logScore_tuning_consistency_compact [Nonempty ι]
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {K : Set ℝ} (hK_pos : K ⊆ Ioi (0 : ℝ))
    (p : X → Y → EuclideanSpace ℝ ι → ℝ) (X_val : ℕ → Ω → X) (Y_val : ℕ → Ω → Y)
    (X_star : Ω → X) (Y_star : Ω → Y) (α_hat : ℕ → Ω → ℝ) {α_star : ℝ}
    (hZ_meas : ∀ j, AEMeasurable (fun ω ↦ (X_val j ω, Y_val j ω)) μ)
    (hindep : Pairwise fun i j ↦
      (fun ω ↦ (X_val i ω, Y_val i ω)) ⟂ᵢ[μ] (fun ω ↦ (X_val j ω, Y_val j ω)))
    (hident : ∀ j : ℕ,
      IdentDistrib (fun ω ↦ (X_val j ω, Y_val j ω)) (fun ω ↦ (X_star ω, Y_star ω)) μ μ)
    (hmeas_p : Measurable (fun q : (X × Y) × EuclideanSpace ℝ ι ↦ p q.1.1 q.1.2 q.2))
    (hcont : ∀ x y, Continuous (p x y))
    (hpos : ∀ x y (w : EuclideanSpace ℝ ι), (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → 0 < p x y w)
    (hΔ : ∃ Δ : X × Y → ℝ, Integrable (fun ω ↦ Δ (X_star ω, Y_star ω)) μ ∧
      ∀ x y (w : EuclideanSpace ℝ ι), (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
        |Real.log (p x y w)| ≤ Δ (x, y))
    (hhat : ∀ᵐ ω ∂μ, ∀ᶠ m in atTop,
      IsValidationLogScoreMaximizer K p (fun j ↦ X_val j ω) (fun j ↦ Y_val j ω) m (α_hat m ω))
    (hstar : IsExpectedLogScoreMaximizer μ K p X_star Y_star α_star) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun m : ℕ ↦ expectedLogScore μ (α_hat m ω) p X_star Y_star -
        validationLogScore (α_hat m ω) p (fun j ↦ X_val j ω) (fun j ↦ Y_val j ω) m)
        atTop (𝓝 0) ∧
      Tendsto (fun m : ℕ ↦
        validationLogScore (α_hat m ω) p (fun j ↦ X_val j ω) (fun j ↦ Y_val j ω) m)
        atTop (𝓝 (expectedLogScore μ α_star p X_star Y_star)) ∧
      Tendsto (fun m : ℕ ↦ expectedLogScore μ (α_hat m ω) p X_star Y_star)
        atTop (𝓝 (expectedLogScore μ α_star p X_star Y_star)) := by
  filter_upwards [hhat, ae_tendstoUniformlyOn_validationLogScore_Ioi μ p X_val Y_val X_star Y_star
    hZ_meas hindep hident hmeas_p hcont hpos hΔ] with ω hω_hat hω_unif
  exact tendsto_logScore_tuning_of_uniform μ K p (fun j ↦ X_val j ω) (fun j ↦ Y_val j ω)
    X_star Y_star (fun m ↦ α_hat m ω) hω_hat hstar
    (tendstoUniformlyOn_to_forall_abs (hω_unif.mono hK_pos))

/-- **Theorem 1 on all $\alpha \in (0, \infty)$ (Appendix A.2)**: empirical maximizers over
$(0, \infty)$ achieve the population maximum $S_{\mathrm{pop}}(\alpha^*)$ almost surely. -/
theorem ae_tendsto_logScore_tuning_consistency_Ioi [Nonempty ι]
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p : X → Y → EuclideanSpace ℝ ι → ℝ)
    (X_val : ℕ → Ω → X) (Y_val : ℕ → Ω → Y) (X_star : Ω → X) (Y_star : Ω → Y)
    (α_hat : ℕ → Ω → ℝ) {α_star : ℝ}
    (hZ_meas : ∀ j, AEMeasurable (fun ω ↦ (X_val j ω, Y_val j ω)) μ)
    (hindep : Pairwise fun i j ↦
      (fun ω ↦ (X_val i ω, Y_val i ω)) ⟂ᵢ[μ] (fun ω ↦ (X_val j ω, Y_val j ω)))
    (hident : ∀ j : ℕ,
      IdentDistrib (fun ω ↦ (X_val j ω, Y_val j ω)) (fun ω ↦ (X_star ω, Y_star ω)) μ μ)
    (hmeas_p : Measurable (fun q : (X × Y) × EuclideanSpace ℝ ι ↦ p q.1.1 q.1.2 q.2))
    (hcont : ∀ x y, Continuous (p x y))
    (hpos : ∀ x y (w : EuclideanSpace ℝ ι), (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → 0 < p x y w)
    (hΔ : ∃ Δ : X × Y → ℝ, Integrable (fun ω ↦ Δ (X_star ω, Y_star ω)) μ ∧
      ∀ x y (w : EuclideanSpace ℝ ι), (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
        |Real.log (p x y w)| ≤ Δ (x, y))
    (hhat : ∀ᵐ ω ∂μ, ∀ᶠ m in atTop, IsValidationLogScoreMaximizer (Ioi (0 : ℝ)) p
      (fun j ↦ X_val j ω) (fun j ↦ Y_val j ω) m (α_hat m ω))
    (hstar : IsExpectedLogScoreMaximizer μ (Ioi (0 : ℝ)) p X_star Y_star α_star) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun m : ℕ ↦ expectedLogScore μ (α_hat m ω) p X_star Y_star -
        validationLogScore (α_hat m ω) p (fun j ↦ X_val j ω) (fun j ↦ Y_val j ω) m)
        atTop (𝓝 0) ∧
      Tendsto (fun m : ℕ ↦
        validationLogScore (α_hat m ω) p (fun j ↦ X_val j ω) (fun j ↦ Y_val j ω) m)
        atTop (𝓝 (expectedLogScore μ α_star p X_star Y_star)) ∧
      Tendsto (fun m : ℕ ↦ expectedLogScore μ (α_hat m ω) p X_star Y_star)
        atTop (𝓝 (expectedLogScore μ α_star p X_star Y_star)) :=
  ae_tendsto_logScore_tuning_consistency_compact μ Subset.rfl p X_val Y_val X_star Y_star α_hat
    hZ_meas hindep hident hmeas_p hcont hpos hΔ hhat hstar

/-- **Theorem 1 with Parameter Convergence on all $\alpha \in (0, \infty)$ (Appendix A.2)**:
if $\alpha^* > 0$ strictly maximizes the compactified expected log-score over all $t \in [0, 1]$
at $t^* = \alpha^* / (1 + \alpha^*)$, then almost surely $\hat{\alpha}_m(\omega) \to \alpha^*$
and all three log-score limits hold. -/
theorem ae_tendsto_logScore_tuning_consistency_unique_Ioi [Nonempty ι]
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p : X → Y → EuclideanSpace ℝ ι → ℝ)
    (X_val : ℕ → Ω → X) (Y_val : ℕ → Ω → Y) (X_star : Ω → X) (Y_star : Ω → Y)
    (α_hat : ℕ → Ω → ℝ) {α_star : ℝ}
    (hZ_meas : ∀ j, AEMeasurable (fun ω ↦ (X_val j ω, Y_val j ω)) μ)
    (hindep : Pairwise fun i j ↦
      (fun ω ↦ (X_val i ω, Y_val i ω)) ⟂ᵢ[μ] (fun ω ↦ (X_val j ω, Y_val j ω)))
    (hident : ∀ j : ℕ,
      IdentDistrib (fun ω ↦ (X_val j ω, Y_val j ω)) (fun ω ↦ (X_star ω, Y_star ω)) μ μ)
    (hmeas_p : Measurable (fun q : (X × Y) × EuclideanSpace ℝ ι ↦ p q.1.1 q.1.2 q.2))
    (hcont : ∀ x y, Continuous (p x y))
    (hpos : ∀ x y (w : EuclideanSpace ℝ ι), (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → 0 < p x y w)
    (hΔ : ∃ Δ : X × Y → ℝ, Integrable (fun ω ↦ Δ (X_star ω, Y_star ω)) μ ∧
      ∀ x y (w : EuclideanSpace ℝ ι), (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
        |Real.log (p x y w)| ≤ Δ (x, y))
    (hhat : ∀ᵐ ω ∂μ, ∀ᶠ m in atTop, IsValidationLogScoreMaximizer (Ioi (0 : ℝ)) p
      (fun j ↦ X_val j ω) (fun j ↦ Y_val j ω) m (α_hat m ω))
    (hα_star : α_star ∈ Ioi (0 : ℝ))
    (hstar_strict : ∀ t ∈ Icc (0 : ℝ) 1, t ≠ α_star / (1 + α_star) →
      (∫ ω, compactifiedLogScore p (X_star ω, Y_star ω) t ∂μ) <
        ∫ ω, compactifiedLogScore p (X_star ω, Y_star ω) (α_star / (1 + α_star)) ∂μ) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun m : ℕ ↦ α_hat m ω) atTop (𝓝 α_star) ∧
      Tendsto (fun m : ℕ ↦ expectedLogScore μ (α_hat m ω) p X_star Y_star -
        validationLogScore (α_hat m ω) p (fun j ↦ X_val j ω) (fun j ↦ Y_val j ω) m)
        atTop (𝓝 0) ∧
      Tendsto (fun m : ℕ ↦
        validationLogScore (α_hat m ω) p (fun j ↦ X_val j ω) (fun j ↦ Y_val j ω) m)
        atTop (𝓝 (expectedLogScore μ α_star p X_star Y_star)) ∧
      Tendsto (fun m : ℕ ↦ expectedLogScore μ (α_hat m ω) p X_star Y_star)
        atTop (𝓝 (expectedLogScore μ α_star p X_star Y_star)) := by
  let t_star : ℝ := α_star / (1 + α_star)
  have ht_Ioo : t_star ∈ Ioo (0 : ℝ) 1 := div_one_add_mem_Ioo hα_star
  have ht_Icc : t_star ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht_Ioo
  have hstar : IsExpectedLogScoreMaximizer μ (Ioi (0 : ℝ)) p X_star Y_star α_star :=
    ⟨hα_star, fun α hα ↦ by
      rw [expectedLogScore_eq_integral_compactified μ p X_star Y_star hα,
        expectedLogScore_eq_integral_compactified μ p X_star Y_star hα_star]
      rcases eq_or_ne (α / (1 + α)) t_star with h | h
      · rw [h]
      · exact (hstar_strict _ (Ioo_subset_Icc_self (div_one_add_mem_Ioo hα)) h).le⟩
  have hsep := isWellSeparatedMaximizer_compactified μ p X_star Y_star
    (hident 0).aemeasurable_snd hmeas_p hcont hpos hΔ ht_Icc hstar_strict
  filter_upwards [hhat,
    ae_tendsto_logScore_tuning_consistency_Ioi μ p X_val Y_val X_star Y_star α_hat
      hZ_meas hindep hident hmeas_p hcont hpos hΔ hhat hstar,
    ae_tendstoUniformlyOn_compactifiedLogScore_Icc μ p X_val Y_val X_star Y_star
      hZ_meas hindep hident hmeas_p hcont hpos hΔ] with ω hω_hat hω_scores hω_unif
  have ht_tend : Tendsto (fun m : ℕ ↦ α_hat m ω / (1 + α_hat m ω)) atTop (𝓝 t_star) :=
    tendsto_of_uniform_wellSeparatedMaximizer ht_Icc hsep (hω_hat.mono fun m hm ↦
      ⟨Ioo_subset_Icc_self (div_one_add_mem_Ioo hm.1), by
        simpa only [validationLogScore_def, t_star, compactifiedLogScore_div_one_add p _ hα_star,
          compactifiedLogScore_div_one_add p _ hm.1] using hm.2 α_star hα_star⟩)
      (tendstoUniformlyOn_to_forall_abs hω_unif)
  have hinv : ContinuousAt (fun t : ℝ ↦ t / (1 - t)) t_star :=
    continuousAt_id.div ((continuousAt_const (y := (1 : ℝ))).sub continuousAt_id)
      (sub_ne_zero.mpr ht_Ioo.2.ne')
  have hcomp := hinv.tendsto.comp ht_tend
  rw [div_one_sub_div_one_add hα_star] at hcomp
  exact ⟨hcomp.congr' (hω_hat.mono fun _ hm ↦ div_one_sub_div_one_add hm.1),
    hω_scores.1, hω_scores.2.1, hω_scores.2.2⟩

/-- Existence of an empirical validation log-score maximizer on nonempty compact
$K \subseteq (0, \infty)$. -/
theorem exists_isValidationLogScoreMaximizer_compact [Nonempty ι]
    {K : Set ℝ} (hK : IsCompact K) (hKne : K.Nonempty) (hK_pos : K ⊆ Ioi (0 : ℝ))
    (p : X → Y → EuclideanSpace ℝ ι → ℝ) (x_val : ℕ → X) (y_val : ℕ → Y) (m : ℕ)
    (hcont : ∀ j < m, Continuous (p (x_val j) (y_val j)))
    (hpos : ∀ j < m, ∀ w : EuclideanSpace ℝ ι, (∀ i, 0 < w i) → ∑ i, w i = 1 →
      0 < p (x_val j) (y_val j) w) :
    ∃ α_hat : ℝ, IsValidationLogScoreMaximizer K p x_val y_val m α_hat := by
  have hcont_val : ContinuousOn (fun α : ℝ ↦ validationLogScore α p x_val y_val m) K := by
    simp only [validationLogScore_def, pointwiseLogScore_def]
    refine ContinuousOn.const_mul (continuousOn_finsetSum _ fun j hj ↦ ?_) _
    have hjm : j < m := Finset.mem_range.mp hj
    exact ((continuousOn_bayesianBootstrapPredictive p (x_val j) (y_val j)
      (hcont j hjm)).mono hK_pos).log fun α hα ↦
        (bayesianBootstrapPredictive_pos (hK_pos hα) p (x_val j) (y_val j) (hcont j hjm)
          (hpos j hjm)).ne'
  obtain ⟨α_hat, hmem, hmax⟩ := hK.exists_isMaxOn hKne hcont_val
  exact ⟨α_hat, hmem, fun α hα ↦ hmax hα⟩

/-- Existence of a population expected log-score maximizer on nonempty compact
$K \subseteq (0, \infty)$. -/
theorem exists_isExpectedLogScoreMaximizer_compact [Nonempty ι]
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {K : Set ℝ} (hK : IsCompact K) (hKne : K.Nonempty)
    (hK_pos : K ⊆ Ioi (0 : ℝ)) (p : X → Y → EuclideanSpace ℝ ι → ℝ)
    (X_star : Ω → X) (Y_star : Ω → Y)
    (hstar_meas : AEMeasurable (fun ω ↦ (X_star ω, Y_star ω)) μ)
    (hmeas_p : Measurable (fun q : (X × Y) × EuclideanSpace ℝ ι ↦ p q.1.1 q.1.2 q.2))
    (hcont : ∀ x y, Continuous (p x y))
    (hpos : ∀ x y (w : EuclideanSpace ℝ ι), (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → 0 < p x y w)
    (hΔ : ∃ Δ : X × Y → ℝ, Integrable (fun ω ↦ Δ (X_star ω, Y_star ω)) μ ∧
      ∀ x y (w : EuclideanSpace ℝ ι), (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
        |Real.log (p x y w)| ≤ Δ (x, y)) :
    ∃ α_star : ℝ, IsExpectedLogScoreMaximizer μ K p X_star Y_star α_star := by
  obtain ⟨α_star, hmem, hmax⟩ := hK.exists_isMaxOn hKne
    ((continuousOn_expectedLogScore_Ioi μ p X_star Y_star hstar_meas hmeas_p hcont hpos hΔ).mono
      hK_pos)
  exact ⟨α_star, hmem, fun α hα ↦ hmax hα⟩

/-- **Theorem 1 with Parameter Convergence on Compact $K \subseteq (0, \infty)$ (Appendix A.2)**:
on any compact $K \subseteq (0, \infty)$ with unique population maximizer $\alpha^* \in K$, almost
surely $\hat{\alpha}_m(\omega) \to \alpha^*$ and all three log-score limits hold. -/
theorem ae_tendsto_logScore_tuning_consistency_unique_compact [Nonempty ι]
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {K : Set ℝ} (hK : IsCompact K)
    (hK_pos : K ⊆ Ioi (0 : ℝ)) (p : X → Y → EuclideanSpace ℝ ι → ℝ)
    (X_val : ℕ → Ω → X) (Y_val : ℕ → Ω → Y) (X_star : Ω → X) (Y_star : Ω → Y)
    (α_hat : ℕ → Ω → ℝ) {α_star : ℝ}
    (hZ_meas : ∀ j, AEMeasurable (fun ω ↦ (X_val j ω, Y_val j ω)) μ)
    (hindep : Pairwise fun i j ↦
      (fun ω ↦ (X_val i ω, Y_val i ω)) ⟂ᵢ[μ] (fun ω ↦ (X_val j ω, Y_val j ω)))
    (hident : ∀ j : ℕ,
      IdentDistrib (fun ω ↦ (X_val j ω, Y_val j ω)) (fun ω ↦ (X_star ω, Y_star ω)) μ μ)
    (hmeas_p : Measurable (fun q : (X × Y) × EuclideanSpace ℝ ι ↦ p q.1.1 q.1.2 q.2))
    (hcont : ∀ x y, Continuous (p x y))
    (hpos : ∀ x y (w : EuclideanSpace ℝ ι), (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → 0 < p x y w)
    (hΔ : ∃ Δ : X × Y → ℝ, Integrable (fun ω ↦ Δ (X_star ω, Y_star ω)) μ ∧
      ∀ x y (w : EuclideanSpace ℝ ι), (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
        |Real.log (p x y w)| ≤ Δ (x, y))
    (hhat : ∀ᵐ ω ∂μ, ∀ᶠ m in atTop,
      IsValidationLogScoreMaximizer K p (fun j ↦ X_val j ω) (fun j ↦ Y_val j ω) m (α_hat m ω))
    (hα_star : α_star ∈ K)
    (hstar_unique : ∀ α ∈ K, α ≠ α_star →
      expectedLogScore μ α p X_star Y_star < expectedLogScore μ α_star p X_star Y_star) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun m : ℕ ↦ α_hat m ω) atTop (𝓝 α_star) ∧
      Tendsto (fun m : ℕ ↦ expectedLogScore μ (α_hat m ω) p X_star Y_star -
        validationLogScore (α_hat m ω) p (fun j ↦ X_val j ω) (fun j ↦ Y_val j ω) m)
        atTop (𝓝 0) ∧
      Tendsto (fun m : ℕ ↦
        validationLogScore (α_hat m ω) p (fun j ↦ X_val j ω) (fun j ↦ Y_val j ω) m)
        atTop (𝓝 (expectedLogScore μ α_star p X_star Y_star)) ∧
      Tendsto (fun m : ℕ ↦ expectedLogScore μ (α_hat m ω) p X_star Y_star)
        atTop (𝓝 (expectedLogScore μ α_star p X_star Y_star)) := by
  have hstar : IsExpectedLogScoreMaximizer μ K p X_star Y_star α_star :=
    ⟨hα_star, fun α hα ↦ by rcases eq_or_ne α α_star with rfl | hne; exacts [le_rfl,
      (hstar_unique α hα hne).le]⟩
  have hsep : IsWellSeparatedMaximizer (fun α : K ↦ expectedLogScore μ (α : ℝ) p X_star Y_star)
      ⟨α_star, hα_star⟩ := by
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
    exact isWellSeparatedMaximizer_of_compact
      (continuousOn_iff_continuous_domRestrict.mp
        ((continuousOn_expectedLogScore_Ioi μ p X_star Y_star (hident 0).aemeasurable_snd hmeas_p
          hcont hpos hΔ).mono hK_pos)).upperSemicontinuous
      fun α hα ↦ hstar_unique α.1 α.2 (fun h ↦ hα (Subtype.ext h))
  filter_upwards [hhat,
    ae_tendsto_logScore_tuning_consistency_compact μ hK_pos p X_val Y_val X_star Y_star α_hat
      hZ_meas hindep hident hmeas_p hcont hpos hΔ hhat hstar,
    ae_tendstoUniformlyOn_validationLogScore_Ioi μ p X_val Y_val X_star Y_star
      hZ_meas hindep hident hmeas_p hcont hpos hΔ] with ω hω_hat hω_scores hω_unif
  exact ⟨tendsto_maximizer_of_uniform_of_isWellSeparatedMaximizer μ K p
    (fun j ↦ X_val j ω) (fun j ↦ Y_val j ω) X_star Y_star (fun m ↦ α_hat m ω) hα_star hω_hat
    hsep (tendstoUniformlyOn_to_forall_abs (hω_unif.mono hK_pos)),
    hω_scores.1, hω_scores.2.1, hω_scores.2.2⟩

/-- **Theorem 1 on a finite positive candidate grid $s \subset (0, \infty)$ (Appendix A.2)**:
guarded by $0 < \alpha$ and strict positivity of $p_{\mathrm{BB},\alpha}$ on $s$. -/
theorem ae_tendsto_logScore_tuning_consistency_finset (μ : Measure Ω) (s : Finset ℝ)
    (p : X → Y → EuclideanSpace ℝ ι → ℝ) (X_val : ℕ → Ω → X) (Y_val : ℕ → Ω → Y)
    (X_star : Ω → X) (Y_star : Ω → Y) (α_hat : ℕ → Ω → ℝ) {α_star : ℝ}
    (hs_pos : ∀ α ∈ s, 0 < α)
    (hpos : ∀ α ∈ s, ∀ x y, 0 < bayesianBootstrapPredictive α p x y)
    (hint : ∀ α ∈ s, Integrable (fun ω ↦ pointwiseLogScore α p (X_star ω) (Y_star ω)) μ)
    (hindep : ∀ α ∈ s, Pairwise fun i j ↦
      (fun ω ↦ pointwiseLogScore α p (X_val i ω) (Y_val i ω)) ⟂ᵢ[μ]
        (fun ω ↦ pointwiseLogScore α p (X_val j ω) (Y_val j ω)))
    (hident : ∀ α ∈ s, ∀ j : ℕ,
      IdentDistrib (fun ω ↦ pointwiseLogScore α p (X_val j ω) (Y_val j ω))
        (fun ω ↦ pointwiseLogScore α p (X_star ω) (Y_star ω)) μ μ)
    (hhat : ∀ᵐ ω ∂μ, ∀ᶠ m in atTop, IsValidationLogScoreMaximizer (s : Set ℝ) p
      (fun j ↦ X_val j ω) (fun j ↦ Y_val j ω) m (α_hat m ω))
    (hstar : IsExpectedLogScoreMaximizer μ (s : Set ℝ) p X_star Y_star α_star) :
    ∀ᵐ ω ∂μ,
      (∀ᶠ m in atTop, 0 < α_hat m ω ∧ ∀ x y,
        Real.exp (pointwiseLogScore (α_hat m ω) p x y) =
          bayesianBootstrapPredictive (α_hat m ω) p x y) ∧
      Tendsto (fun m : ℕ ↦ expectedLogScore μ (α_hat m ω) p X_star Y_star -
        validationLogScore (α_hat m ω) p (fun j ↦ X_val j ω) (fun j ↦ Y_val j ω) m)
        atTop (𝓝 0) ∧
      Tendsto (fun m : ℕ ↦
        validationLogScore (α_hat m ω) p (fun j ↦ X_val j ω) (fun j ↦ Y_val j ω) m)
        atTop (𝓝 (expectedLogScore μ α_star p X_star Y_star)) ∧
      Tendsto (fun m : ℕ ↦ expectedLogScore μ (α_hat m ω) p X_star Y_star)
        atTop (𝓝 (expectedLogScore μ α_star p X_star Y_star)) := by
  have hslln_all : ∀ᵐ ω ∂μ, ∀ α ∈ s, Tendsto (fun m : ℕ ↦
      validationLogScore α p (fun j ↦ X_val j ω) (fun j ↦ Y_val j ω) m)
      atTop (𝓝 (expectedLogScore μ α p X_star Y_star)) := by
    rw [Filter.eventually_all_finset s]
    exact fun α hα ↦ ae_tendsto_validationLogScore_expectedLogScore μ α p X_val Y_val X_star Y_star
      (hint α hα) (hindep α hα) (hident α hα)
  filter_upwards [hhat, hslln_all] with ω hω_hat hω_slln
  have hlims := tendsto_logScore_tuning_of_uniform μ (s : Set ℝ) p (fun j ↦ X_val j ω)
    (fun j ↦ Y_val j ω) X_star Y_star (fun m ↦ α_hat m ω) hω_hat hstar fun ε hε ↦ by
      simp only [Finset.mem_coe, Filter.eventually_all_finset s]; intro α hα
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hω_slln α hα)) ε hε
      exact eventually_atTop.mpr ⟨N, fun m hm ↦ by simpa only [Real.dist_eq] using hN m hm⟩
  exact ⟨hω_hat.mono fun _ hm ↦ ⟨hs_pos _ hm.1, fun x y ↦ exp_pointwiseLogScore (hpos _ hm.1 x y)⟩,
    hlims⟩

/-- **Theorem 1 with unique maximizer on a finite positive candidate grid $s \subset (0, \infty)$**:
almost surely $\hat{\alpha}_m(\omega) = \alpha^*$ for all sufficiently large $m$. -/
theorem ae_tendsto_logScore_tuning_consistency_unique_finset (μ : Measure Ω) (s : Finset ℝ)
    (p : X → Y → EuclideanSpace ℝ ι → ℝ) (X_val : ℕ → Ω → X) (Y_val : ℕ → Ω → Y)
    (X_star : Ω → X) (Y_star : Ω → Y) (α_hat : ℕ → Ω → ℝ) {α_star : ℝ}
    (hs_pos : ∀ α ∈ s, 0 < α)
    (hpos : ∀ α ∈ s, ∀ x y, 0 < bayesianBootstrapPredictive α p x y)
    (hint : ∀ α ∈ s, Integrable (fun ω ↦ pointwiseLogScore α p (X_star ω) (Y_star ω)) μ)
    (hindep : ∀ α ∈ s, Pairwise fun i j ↦
      (fun ω ↦ pointwiseLogScore α p (X_val i ω) (Y_val i ω)) ⟂ᵢ[μ]
        (fun ω ↦ pointwiseLogScore α p (X_val j ω) (Y_val j ω)))
    (hident : ∀ α ∈ s, ∀ j : ℕ,
      IdentDistrib (fun ω ↦ pointwiseLogScore α p (X_val j ω) (Y_val j ω))
        (fun ω ↦ pointwiseLogScore α p (X_star ω) (Y_star ω)) μ μ)
    (hhat : ∀ᵐ ω ∂μ, ∀ᶠ m in atTop, IsValidationLogScoreMaximizer (s : Set ℝ) p
      (fun j ↦ X_val j ω) (fun j ↦ Y_val j ω) m (α_hat m ω))
    (hstar_mem : α_star ∈ s)
    (hstar_unique : ∀ α ∈ s, α ≠ α_star →
      expectedLogScore μ α p X_star Y_star < expectedLogScore μ α_star p X_star Y_star) :
    ∀ᵐ ω ∂μ,
      (∀ᶠ m in atTop, α_hat m ω = α_star) ∧
      Tendsto (fun m : ℕ ↦ α_hat m ω) atTop (𝓝 α_star) ∧
      Tendsto (fun m : ℕ ↦ expectedLogScore μ (α_hat m ω) p X_star Y_star -
        validationLogScore (α_hat m ω) p (fun j ↦ X_val j ω) (fun j ↦ Y_val j ω) m)
        atTop (𝓝 0) := by
  have hstar : IsExpectedLogScoreMaximizer μ (s : Set ℝ) p X_star Y_star α_star :=
    ⟨hstar_mem, fun α hα ↦ by rcases eq_or_ne α α_star with rfl | hne; exacts [le_rfl,
      (hstar_unique α hα hne).le]⟩
  have hslln_all : ∀ᵐ ω ∂μ, ∀ α ∈ s, Tendsto (fun m : ℕ ↦
      validationLogScore α p (fun j ↦ X_val j ω) (fun j ↦ Y_val j ω) m)
      atTop (𝓝 (expectedLogScore μ α p X_star Y_star)) := by
    rw [Filter.eventually_all_finset s]
    exact fun α hα ↦ ae_tendsto_validationLogScore_expectedLogScore μ α p X_val Y_val X_star Y_star
      (hint α hα) (hindep α hα) (hident α hα)
  filter_upwards [hhat, hslln_all,
    ae_tendsto_logScore_tuning_consistency_finset μ s p X_val Y_val X_star Y_star α_hat
      hs_pos hpos hint hindep hident hhat hstar] with ω hω_hat hω_slln hω_cons
  have hev_all : ∀ α ∈ s.erase α_star, ∀ᶠ m in atTop,
      validationLogScore α p (fun j ↦ X_val j ω) (fun j ↦ Y_val j ω) m <
        validationLogScore α_star p (fun j ↦ X_val j ω) (fun j ↦ Y_val j ω) m := fun α hα ↦
    Tendsto.eventually_lt (hω_slln α (Finset.mem_of_mem_erase hα)) (hω_slln α_star hstar_mem)
      (hstar_unique α (Finset.mem_of_mem_erase hα) (Finset.ne_of_mem_erase hα))
  rw [← Filter.eventually_all_finset (s.erase α_star)] at hev_all
  have hev_eq : ∀ᶠ m in atTop, α_hat m ω = α_star := by
    filter_upwards [hω_hat, hev_all] with m hm_hat hm_lt
    by_contra hne
    linarith [hm_lt (α_hat m ω) (Finset.mem_erase.mpr ⟨hne, hm_hat.1⟩), hm_hat.2 α_star hstar_mem]
  exact ⟨hev_eq, tendsto_const_nhds.congr' (hev_eq.mono fun _ hm ↦ hm.symm), hω_cons.2.1⟩

end Theorem1LogScoreConsistency

/-! ### Section 2.3 & Section 3.1: Empirical Interval Coverage Calibration -/

section EmpiricalCoverageCalibration

variable {X Y Ω : Type*} [MeasurableSpace Ω]

/-- Empirical validation coverage $\widehat{C}_{\mathrm{val}, m}(\alpha) = \frac{1}{m}
\sum_{j=0}^{m-1} \mathbf{1}\{y_j^{\mathrm{val}} \in I_\alpha(x_j^{\mathrm{val}})\}$. -/
def empiricalValidationCoverage (α : ℝ) (I : ℝ → X → Set Y)
    (x_val : ℕ → X) (y_val : ℕ → Y) (m : ℕ) : ℝ :=
  (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, (I α (x_val j)).indicator (fun _ ↦ (1 : ℝ)) (y_val j)

/-- Defining formula for `empiricalValidationCoverage`. -/
theorem empiricalValidationCoverage_def (α : ℝ) (I : ℝ → X → Set Y)
    (x_val : ℕ → X) (y_val : ℕ → Y) (m : ℕ) :
    empiricalValidationCoverage α I x_val y_val m =
      (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, (I α (x_val j)).indicator (fun _ ↦ (1 : ℝ)) (y_val j) := by
  rfl

/-- Every empirical validation coverage lies in $[0, 1]$. -/
theorem empiricalValidationCoverage_mem_Icc (α : ℝ) (I : ℝ → X → Set Y)
    (x_val : ℕ → X) (y_val : ℕ → Y) (m : ℕ) :
    empiricalValidationCoverage α I x_val y_val m ∈ Set.Icc (0 : ℝ) 1 := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [empiricalValidationCoverage_def]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  rw [empiricalValidationCoverage_def, Set.mem_Icc]
  refine ⟨mul_nonneg (inv_nonneg.mpr hm_pos.le)
    (Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _), ?_⟩
  calc (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, (I α (x_val j)).indicator (fun _ ↦ (1 : ℝ)) (y_val j)
      ≤ (m : ℝ)⁻¹ * ∑ _ ∈ Finset.range m, (1 : ℝ) := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun j _ ↦ by by_cases h : y_val j ∈ I α (x_val j) <;> simp [h])
        (inv_nonneg.mpr hm_pos.le)
    _ = 1 := by simp [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel₀ hm_pos.ne']

/-- Population frequentist coverage
$C_{\mathrm{pop}}(\alpha) = \mathbb{E}[\mathbf{1}\{Y^* \in I_\alpha(X^*)\}]$. -/
def expectedCoverage (μ : Measure Ω) (α : ℝ) (I : ℝ → X → Set Y)
    (X_star : Ω → X) (Y_star : Ω → Y) : ℝ :=
  ∫ ω, (I α (X_star ω)).indicator (fun _ ↦ (1 : ℝ)) (Y_star ω) ∂μ

/-- Defining formula for `expectedCoverage`. -/
theorem expectedCoverage_def (μ : Measure Ω) (α : ℝ) (I : ℝ → X → Set Y)
    (X_star : Ω → X) (Y_star : Ω → Y) :
    expectedCoverage μ α I X_star Y_star =
      ∫ ω, (I α (X_star ω)).indicator (fun _ ↦ (1 : ℝ)) (Y_star ω) ∂μ := by rfl

/-- Unbiasedness of `empiricalValidationCoverage` for $m \ge 1$. -/
theorem integral_empiricalValidationCoverage_eq_expectedCoverage (μ : Measure Ω) (α : ℝ)
    (I : ℝ → X → Set Y) (X_val : ℕ → Ω → X) (Y_val : ℕ → Ω → Y) (X_star : Ω → X)
    (Y_star : Ω → Y) {m : ℕ} (hm : m ≠ 0)
    (hint : Integrable (fun ω ↦ (I α (X_star ω)).indicator (fun _ ↦ (1 : ℝ)) (Y_star ω)) μ)
    (hident : ∀ j < m,
      IdentDistrib (fun ω ↦ (I α (X_val j ω)).indicator (fun _ ↦ (1 : ℝ)) (Y_val j ω))
        (fun ω ↦ (I α (X_star ω)).indicator (fun _ ↦ (1 : ℝ)) (Y_star ω)) μ μ) :
    (∫ ω, empiricalValidationCoverage α I (fun j ↦ X_val j ω) (fun j ↦ Y_val j ω) m ∂μ) =
      expectedCoverage μ α I X_star Y_star := by
  simp only [empiricalValidationCoverage_def, expectedCoverage_def]
  rw [integral_const_mul, integral_finsetSum (Finset.range m)
      (fun j hj ↦ (hident j (Finset.mem_range.mp hj)).integrable_iff.mpr hint),
    Finset.sum_congr rfl (fun j hj ↦ (hident j (Finset.mem_range.mp hj)).integral_eq),
    Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hm)]

/-- Almost sure convergence of `empiricalValidationCoverage` to `expectedCoverage`. -/
theorem ae_tendsto_empiricalValidationCoverage_expectedCoverage (μ : Measure Ω) (α : ℝ)
    (I : ℝ → X → Set Y) (X_val : ℕ → Ω → X) (Y_val : ℕ → Ω → Y) (X_star : Ω → X)
    (Y_star : Ω → Y)
    (hint : Integrable (fun ω ↦ (I α (X_star ω)).indicator (fun _ ↦ (1 : ℝ)) (Y_star ω)) μ)
    (hindep : Pairwise fun i j ↦
      (fun ω ↦ (I α (X_val i ω)).indicator (fun _ ↦ (1 : ℝ)) (Y_val i ω)) ⟂ᵢ[μ]
        (fun ω ↦ (I α (X_val j ω)).indicator (fun _ ↦ (1 : ℝ)) (Y_val j ω)))
    (hident : ∀ j : ℕ,
      IdentDistrib (fun ω ↦ (I α (X_val j ω)).indicator (fun _ ↦ (1 : ℝ)) (Y_val j ω))
        (fun ω ↦ (I α (X_star ω)).indicator (fun _ ↦ (1 : ℝ)) (Y_star ω)) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun m : ℕ ↦
      empiricalValidationCoverage α I (fun j ↦ X_val j ω) (fun j ↦ Y_val j ω) m)
      atTop (𝓝 (expectedCoverage μ α I X_star Y_star)) := by
  let C : ℕ → Ω → ℝ := fun j ω ↦ (I α (X_val j ω)).indicator (fun _ ↦ (1 : ℝ)) (Y_val j ω)
  filter_upwards [ProbabilityTheory.strong_law_ae C ((hident 0).integrable_iff.mpr hint) hindep
    (fun j ↦ (hident j).trans (hident 0).symm)] with ω hω
  rw [expectedCoverage_def, ← (hident 0).integral_eq]
  simpa only [empiricalValidationCoverage_def, C, smul_eq_mul] using hω

end EmpiricalCoverageCalibration

/-! ### Genuine Intended-Domain Non-Vacuity Witness -/

section NonVacuityWitness

private def witnessDensity (x y : Bool) (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if y = x then 1 / 4 + 2 * (w 0 - 1 / 2) ^ 2 else 3 / 4 - 2 * (w 0 - 1 / 2) ^ 2

private theorem witnessDensity_simplex (x : Bool) (w : EuclideanSpace ℝ (Fin 2))
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) :
    (∀ y : Bool, 1 / 4 ≤ witnessDensity x y w ∧ witnessDensity x y w ≤ 3 / 4) ∧
      ∑ y : Bool, witnessDensity x y w = 1 := by
  have hsum2 : w 0 + w 1 = 1 := by simpa [Fin.sum_univ_two] using hsum
  have hsq_le : (w 0 - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith [hw 0, hw 1]
  refine ⟨fun y ↦ ?_, by cases x <;> simp [witnessDensity] <;> ring⟩
  unfold witnessDensity; split_ifs <;> constructor <;> linarith [sq_nonneg (w 0 - 1 / 2)]

private theorem witnessPredictive_eq {α : ℝ} (hα : 0 < α) (x y : Bool) :
    bayesianBootstrapPredictive α witnessDensity x y =
      if y = x then 1 / 4 + 1 / (2 * (2 * α + 1)) else 3 / 4 - 1 / (2 * (2 * α + 1)) := by
  let _ : IsProbabilityMeasure (symmetricDirichletMeasure (Fin 2) α) :=
    isProbabilityMeasure_symmetricDirichletMeasure hα
  have hmeas : AEMeasurable (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0)
      (symmetricDirichletMeasure (Fin 2) α) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable.aemeasurable
  have hvar := variance_eval_symmetricDirichletMeasure (ι := Fin 2) hα 0
  rw [ProbabilityTheory.variance_eq_integral hmeas,
    integral_eval_symmetricDirichletMeasure hα 0, Fintype.card_fin] at hvar
  norm_num at hvar
  have hsq : ∫ w : EuclideanSpace ℝ (Fin 2), (w 0 - 1 / 2) ^ 2
      ∂symmetricDirichletMeasure (Fin 2) α = 1 / (4 * (2 * α + 1)) := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using hvar
  have hint_sq : Integrable (fun w : EuclideanSpace ℝ (Fin 2) ↦ 2 * (w 0 - 1 / 2) ^ 2)
      (symmetricDirichletMeasure (Fin 2) α) :=
    integrable_of_continuous_symmetricDirichletMeasure hα (continuous_const.mul
      ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).sub continuous_const).pow 2))
  have hden : (2 * α + 1 : ℝ) ≠ 0 := by linarith
  rw [bayesianBootstrapPredictive_def]; unfold witnessDensity; split_ifs
  · rw [integral_add (integrable_const _) hint_sq, integral_const, probReal_univ, one_smul,
      integral_const_mul, hsq]; field_simp [hden]; ring
  · rw [integral_sub (integrable_const _) hint_sq, integral_const, probReal_univ, one_smul,
      integral_const_mul, hsq]; field_simp [hden]; ring

private theorem witnessCompactified_eq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x y : Bool) :
    compactifiedPredictive witnessDensity (x, y) t =
      if y = x then 1 / 4 + (1 - t) / (2 * (1 + t)) else 3 / 4 - (1 - t) / (2 * (1 + t)) := by
  by_cases ht0 : t ≤ 0
  · obtain rfl : t = 0 := le_antisymm ht0 ht.1
    rw [compactifiedPredictive_zero]
    simp only [Fintype.card_fin, Fin.sum_univ_two, witnessDensity, EuclideanSpace.basisFun_apply,
      EuclideanSpace.single, PiLp.single_apply]
    split_ifs <;> norm_num
  · by_cases ht1 : t < 1
    · rw [compactifiedPredictive_of_mem_Ioo witnessDensity (x, y) ⟨not_le.mp ht0, ht1⟩,
        witnessPredictive_eq (div_pos (not_le.mp ht0) (sub_pos.mpr ht1)) x y]
      have h1mt : (1 - t : ℝ) ≠ 0 := (sub_pos.mpr ht1).ne'
      have h1pt : (1 + t : ℝ) ≠ 0 := by linarith [ht.1]
      have hden : 2 * (t / (1 - t)) + 1 = (1 + t) / (1 - t) := by field_simp [h1mt]; ring
      split_ifs <;> rw [hden] <;> field_simp [h1mt, h1pt]
    · obtain rfl : t = 1 := le_antisymm ht.2 (not_lt.mp ht1)
      rw [compactifiedPredictive_one]
      simp only [witnessDensity, uniformWeightVector_apply, Fintype.card_fin]
      split_ifs <;> norm_num

/-- Genuine intended-domain non-vacuity witness on $\iota = \mathrm{Fin}\ 2$,
$X = Y = \mathrm{Bool}$, and $\mu = Q^{\otimes \mathbb{N}}$ (`Measure.infinitePi`) with uniform
marginal $Q$ on $\mathrm{Bool} \times \mathrm{Bool}$:
1. normalized probability density on the closed simplex with nontrivial dependence on $x, y, w$;
2. exact closed-form normalized `bayesianBootstrapPredictive`;
3. exact `expectedLogScore` strictly maximized at the unique interior point $\alpha^* = 1/2$
   (beating all other $t \in [0, 1]$ including both boundary limits $t = 0$ and $t = 1$);
4. jointly satisfies all hypotheses of `ae_tendsto_logScore_tuning_consistency_unique_Ioi` and
   `ae_tendsto_logScore_tuning_consistency_unique_compact` (on $K = [1/4, 2]$) with empirical
   maximizers converging almost surely to $\alpha^* = 1/2$. -/
theorem exists_nontrivial_logScore_calibration_model :
    ∃ (p : Bool → Bool → EuclideanSpace ℝ (Fin 2) → ℝ)
      (μ : Measure (ℕ → Bool × Bool)) (_ : IsProbabilityMeasure μ)
      (X_val : ℕ → (ℕ → Bool × Bool) → Bool) (Y_val : ℕ → (ℕ → Bool × Bool) → Bool)
      (X_star : (ℕ → Bool × Bool) → Bool) (Y_star : (ℕ → Bool × Bool) → Bool)
      (α_hat_K α_hat_Ioi : ℕ → (ℕ → Bool × Bool) → ℝ),
      (∀ x w, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
        (∀ y, 1 / 4 ≤ p x y w ∧ p x y w ≤ 3 / 4) ∧ ∑ y : Bool, p x y w = 1) ∧
      p true true ≠ p false true ∧ p true true ≠ p true false ∧
      p true true (EuclideanSpace.basisFun (Fin 2) ℝ 0) ≠
        p true true (uniformWeightVector (Fin 2)) ∧
      (∀ α > 0, ∀ x y, bayesianBootstrapPredictive α p x y =
        if y = x then 1 / 4 + 1 / (2 * (2 * α + 1)) else 3 / 4 - 1 / (2 * (2 * α + 1))) ∧
      (∀ α > 0, ∀ x, ∑ y : Bool, bayesianBootstrapPredictive α p x y = 1) ∧
      (∀ α > 0, expectedLogScore μ α p X_star Y_star =
        (1 / 2) * Real.log ((1 / 4 + 1 / (2 * (2 * α + 1))) *
          (3 / 4 - 1 / (2 * (2 * α + 1))))) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, t ≠ (1 / 2 : ℝ) / (1 + 1 / 2) →
        (∫ ω, compactifiedLogScore p (X_star ω, Y_star ω) t ∂μ) <
          ∫ ω, compactifiedLogScore p (X_star ω, Y_star ω) ((1 / 2 : ℝ) / (1 + 1 / 2)) ∂μ) ∧
      IsCaratheodoryOn (Icc (0 : ℝ) 1) (compactifiedLogScore p) ∧
      (∀ m ω, IsValidationLogScoreMaximizer (Icc (1 / 4 : ℝ) 2) p
        (fun j ↦ X_val j ω) (fun j ↦ Y_val j ω) m (α_hat_K m ω)) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun m : ℕ ↦ α_hat_K m ω) atTop (𝓝 (1 / 2 : ℝ))) ∧
      (∀ᵐ ω ∂μ, ∀ᶠ m in atTop, IsValidationLogScoreMaximizer (Ioi (0 : ℝ)) p
        (fun j ↦ X_val j ω) (fun j ↦ Y_val j ω) m (α_hat_Ioi m ω)) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun m : ℕ ↦ α_hat_Ioi m ω) atTop (𝓝 (1 / 2 : ℝ))) := by
  let Q : Measure (Bool × Bool) := (4 : ℝ≥0∞)⁻¹ • Measure.count
  have hQ_prob : IsProbabilityMeasure Q :=
    ⟨by simp [Q, Measure.count_univ, ENNReal.inv_mul_cancel]⟩
  let μ : Measure (ℕ → Bool × Bool) := Measure.infinitePi fun _ : ℕ ↦ Q
  let X_val : ℕ → (ℕ → Bool × Bool) → Bool := fun j ω ↦ (ω j).1
  let Y_val : ℕ → (ℕ → Bool × Bool) → Bool := fun j ω ↦ (ω j).2
  let X_star : (ℕ → Bool × Bool) → Bool := fun ω ↦ (ω 0).1
  let Y_star : (ℕ → Bool × Bool) → Bool := fun ω ↦ (ω 0).2
  have heval : ∀ j : ℕ, MeasurePreserving (fun ω : ℕ → Bool × Bool ↦ ω j) μ Q :=
    fun j ↦ measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) j
  have hZ_meas : ∀ j, AEMeasurable (fun ω ↦ (X_val j ω, Y_val j ω)) μ :=
    fun j ↦ (measurable_pi_apply j).aemeasurable
  have hindep : Pairwise fun i j ↦
      (fun ω ↦ (X_val i ω, Y_val i ω)) ⟂ᵢ[μ] (fun ω ↦ (X_val j ω, Y_val j ω)) :=
    fun _ _ hij ↦ (iIndepFun_infinitePi (P := fun _ : ℕ ↦ Q) (X := fun _ ↦ id)
      (fun _ ↦ measurable_id)).indepFun hij
  have hident : ∀ j : ℕ,
      IdentDistrib (fun ω ↦ (X_val j ω, Y_val j ω)) (fun ω ↦ (X_star ω, Y_star ω)) μ μ :=
    fun j ↦ ⟨hZ_meas j, hZ_meas 0, by rw [(heval j).map_eq, (heval 0).map_eq]⟩
  have hcont : ∀ x y : Bool, Continuous (witnessDensity x y) := fun x y ↦ by
    unfold witnessDensity
    have hc : Continuous (fun w : EuclideanSpace ℝ (Fin 2) ↦ 2 * (w 0 - 1 / 2) ^ 2) :=
      continuous_const.mul ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).sub
        continuous_const).pow 2)
    split_ifs <;> [exact continuous_const.add hc; exact continuous_const.sub hc]
  have hmeas_p : Measurable (fun q : (Bool × Bool) × EuclideanSpace ℝ (Fin 2) ↦
      witnessDensity q.1.1 q.1.2 q.2) := by
    let _ : TopologicalSpace (Bool × Bool) := ⊥
    have _ : DiscreteTopology (Bool × Bool) := ⟨rfl⟩
    have _ : OpensMeasurableSpace (Bool × Bool) := ⟨fun _ _ ↦ MeasurableSet.of_discrete⟩
    exact (continuous_prod_of_discrete_left.mpr fun xy ↦ hcont xy.1 xy.2).measurable
  have hpos : ∀ x y w, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → 0 < witnessDensity x y w :=
    fun x y w hw hsum ↦ lt_of_lt_of_le (by norm_num) ((witnessDensity_simplex x w hw hsum).1 y).1
  have hΔ : ∃ Δ : Bool × Bool → ℝ, Integrable (fun ω ↦ Δ (X_star ω, Y_star ω)) μ ∧
      ∀ x y w, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → |Real.log (witnessDensity x y w)| ≤ Δ (x, y) := by
    refine ⟨fun _ ↦ Real.log 4, integrable_const _, fun x y w hw hsum ↦ ?_⟩
    obtain ⟨hlo, hhi⟩ := (witnessDensity_simplex x w hw hsum).1 y
    rw [abs_le]
    exact ⟨by rw [← show Real.log (1 / 4 : ℝ) = -Real.log 4 by rw [one_div, Real.log_inv]]
              exact Real.log_le_log (by norm_num) hlo,
      Real.log_le_log (lt_of_lt_of_le (by norm_num) hlo) (by linarith)⟩
  have hcomp_exp : ∀ t ∈ Icc (0 : ℝ) 1,
      (∫ ω, compactifiedLogScore witnessDensity (X_star ω, Y_star ω) t ∂μ) =
        (1 / 2) * Real.log ((1 / 4 + (1 - t) / (2 * (1 + t))) *
          (3 / 4 - (1 - t) / (2 * (1 + t)))) := by
    intro t ht
    have hmap := integral_map (hZ_meas 0)
      (measurable_of_finite
        (fun xy ↦ compactifiedLogScore witnessDensity xy t)).aestronglyMeasurable
    rw [(heval 0).map_eq] at hmap; rw [← hmap]
    simp only [Q, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul,
      integral_count, Fintype.sum_prod_type, Fintype.sum_bool, compactifiedLogScore_def,
      witnessCompactified_eq ht, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
    have h1 : 0 ≤ (1 - t) / (2 * (1 + t)) := div_nonneg (sub_nonneg.mpr ht.2) (by linarith [ht.1])
    have h2 : (1 - t) / (2 * (1 + t)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith [ht.1]) (by norm_num)]; linarith [ht.1]
    rw [Real.log_mul (by linarith) (by linarith)]; ring
  have hexp_eq : ∀ α > 0, expectedLogScore μ α witnessDensity X_star Y_star =
      (1 / 2) * Real.log ((1 / 4 + 1 / (2 * (2 * α + 1))) *
        (3 / 4 - 1 / (2 * (2 * α + 1)))) := fun α hα ↦ by
    rw [expectedLogScore_eq_integral_compactified μ witnessDensity X_star Y_star hα,
      hcomp_exp _ (Ioo_subset_Icc_self (div_one_add_mem_Ioo hα))]
    have h1a : (1 + α : ℝ) ≠ 0 := by linarith
    have h2a : (2 * α + 1 : ℝ) ≠ 0 := by linarith
    rw [show (1 - α / (1 + α)) / (2 * (1 + α / (1 + α))) = 1 / (2 * (2 * α + 1)) by
      field_simp [h1a, h2a]; ring]
  have hstar_strict : ∀ t ∈ Icc (0 : ℝ) 1, t ≠ (1 / 2 : ℝ) / (1 + 1 / 2) →
      (∫ ω, compactifiedLogScore witnessDensity (X_star ω, Y_star ω) t ∂μ) <
        ∫ ω, compactifiedLogScore witnessDensity (X_star ω, Y_star ω)
          ((1 / 2 : ℝ) / (1 + 1 / 2)) ∂μ := by
    intro t ht hne
    rw [show (1 / 2 : ℝ) / (1 + 1 / 2) = 1 / 3 by norm_num] at hne ⊢
    rw [hcomp_exp t ht, hcomp_exp (1 / 3) (by norm_num),
      show (1 / 4 + (1 - (1 / 3 : ℝ)) / (2 * (1 + 1 / 3))) *
        (3 / 4 - (1 - 1 / 3) / (2 * (1 + 1 / 3))) = 1 / 4 by norm_num]
    refine mul_lt_mul_of_pos_left (Real.log_lt_log ?_ ?_) (by norm_num)
    · have h1 : 0 ≤ (1 - t) / (2 * (1 + t)) := div_nonneg (sub_nonneg.mpr ht.2) (by linarith [ht.1])
      have h2 : (1 - t) / (2 * (1 + t)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by linarith [ht.1]) (by norm_num)]; linarith [ht.1]
      nlinarith
    · set q := 1 / 4 + (1 - t) / (2 * (1 + t))
      have hq_ne : q - 1 / 2 ≠ 0 := by
        have h1pt : (1 + t : ℝ) ≠ 0 := by linarith [ht.1]
        rw [show q - 1 / 2 = (1 - 3 * t) / (4 * (1 + t)) by simp only [q]; field_simp [h1pt]; ring]
        exact div_ne_zero (fun h ↦ hne (by linarith)) (by linarith [ht.1])
      have hid : q * (3 / 4 - (1 - t) / (2 * (1 + t))) = 1 / 4 - (q - 1 / 2) ^ 2 := by
        simp only [q]; ring
      linarith [sq_pos_of_ne_zero hq_ne]
  have hK_pos : Icc (1 / 4 : ℝ) 2 ⊆ Ioi (0 : ℝ) := fun α hα ↦ by
    change (0 : ℝ) < α; linarith [hα.1]
  choose α_hat_K hα_hat_K using fun (m : ℕ) ω ↦
    exists_isValidationLogScoreMaximizer_compact isCompact_Icc ⟨1 / 2, by norm_num⟩ hK_pos
      witnessDensity (fun j ↦ X_val j ω) (fun j ↦ Y_val j ω) m (fun _ _ ↦ hcont _ _)
      (fun _ _ w hw hsum ↦ hpos _ _ w (fun i ↦ (hw i).le) hsum)
  have hα_K_tend : ∀ᵐ ω ∂μ, Tendsto (fun m : ℕ ↦ α_hat_K m ω) atTop (𝓝 (1 / 2 : ℝ)) := by
    have huniq_K : ∀ α ∈ Icc (1 / 4 : ℝ) 2, α ≠ 1 / 2 →
        expectedLogScore μ α witnessDensity X_star Y_star <
          expectedLogScore μ (1 / 2) witnessDensity X_star Y_star := fun α hα hne ↦ by
      have hα_pos : 0 < α := hK_pos hα
      rw [expectedLogScore_eq_integral_compactified μ witnessDensity X_star Y_star hα_pos,
        expectedLogScore_eq_integral_compactified μ witnessDensity X_star Y_star (by norm_num)]
      refine hstar_strict _ (Ioo_subset_Icc_self (div_one_add_mem_Ioo hα_pos)) fun h ↦ hne ?_
      rw [div_eq_div_iff (by linarith) (by norm_num)] at h; linarith
    exact (ae_tendsto_logScore_tuning_consistency_unique_compact μ isCompact_Icc hK_pos
      witnessDensity X_val Y_val X_star Y_star α_hat_K hZ_meas hindep hident hmeas_p hcont hpos hΔ
      (Eventually.of_forall fun ω ↦ Eventually.of_forall fun m ↦ hα_hat_K m ω)
      (by norm_num) huniq_K).mono fun _ hω ↦ hω.1
  have hcara := isCaratheodoryOn_compactifiedLogScore witnessDensity hmeas_p hcont hpos
  choose t_hat ht_mem ht_max using fun (m : ℕ) (ω : ℕ → Bool × Bool) ↦
    isCompact_Icc.exists_isMaxOn (s := Icc (0 : ℝ) 1) ⟨(0 : ℝ), by norm_num⟩
      ((continuousOn_finsetSum (Finset.range m) fun j _ ↦
        hcara.continuousOn_snd (X_val j ω, Y_val j ω)).const_mul (m : ℝ)⁻¹)
  let α_hat_Ioi : ℕ → (ℕ → Bool × Bool) → ℝ := fun m ω ↦ t_hat m ω / (1 - t_hat m ω)
  have hsep_Icc := isWellSeparatedMaximizer_compactified μ witnessDensity X_star Y_star
    (hident 0).aemeasurable_snd hmeas_p hcont hpos hΔ
    (Ioo_subset_Icc_self (div_one_add_mem_Ioo (by norm_num))) hstar_strict
  have hhat_Ioi : ∀ᵐ ω ∂μ, ∀ᶠ m in atTop, IsValidationLogScoreMaximizer (Ioi (0 : ℝ))
      witnessDensity (fun j ↦ X_val j ω) (fun j ↦ Y_val j ω) m (α_hat_Ioi m ω) := by
    filter_upwards [ae_tendstoUniformlyOn_compactifiedLogScore_Icc μ witnessDensity X_val Y_val
      X_star Y_star hZ_meas hindep hident hmeas_p hcont hpos hΔ] with ω hω_unif
    have ht_star_Ioo : (1 / 2 : ℝ) / (1 + 1 / 2) ∈ Ioo (0 : ℝ) 1 :=
      div_one_add_mem_Ioo (by norm_num)
    have ht_tend : Tendsto (fun m : ℕ ↦ t_hat m ω) atTop (𝓝 ((1 / 2 : ℝ) / (1 + 1 / 2))) :=
      tendsto_of_uniform_wellSeparatedMaximizer (Ioo_subset_Icc_self ht_star_Ioo) hsep_Icc
        (Eventually.of_forall fun m ↦
          ⟨ht_mem m ω, ht_max m ω (Ioo_subset_Icc_self ht_star_Ioo)⟩)
        (tendstoUniformlyOn_to_forall_abs hω_unif)
    filter_upwards [ht_tend.eventually (isOpen_Ioo.mem_nhds ht_star_Ioo)] with m hm_Ioo
    have hα_pos : 0 < α_hat_Ioi m ω := div_pos hm_Ioo.1 (sub_pos.mpr hm_Ioo.2)
    have hback : α_hat_Ioi m ω / (1 + α_hat_Ioi m ω) = t_hat m ω := by
      simp only [α_hat_Ioi]; have h1m : (1 - t_hat m ω : ℝ) ≠ 0 := (sub_pos.mpr hm_Ioo.2).ne'
      field_simp [h1m]; ring
    refine ⟨hα_pos, fun α hα ↦ ?_⟩
    simp only [validationLogScore_def]
    calc (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m,
          pointwiseLogScore α witnessDensity (X_val j ω) (Y_val j ω)
        = (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m,
          compactifiedLogScore witnessDensity (X_val j ω, Y_val j ω) (α / (1 + α)) := by
          simp only [compactifiedLogScore_div_one_add witnessDensity _ hα]
      _ ≤ (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m,
          compactifiedLogScore witnessDensity (X_val j ω, Y_val j ω) (t_hat m ω) :=
          ht_max m ω (Ioo_subset_Icc_self (div_one_add_mem_Ioo hα))
      _ = _ := by rw [← hback]; simp only [compactifiedLogScore_div_one_add witnessDensity _ hα_pos]
  have hα_Ioi_tend : ∀ᵐ ω ∂μ, Tendsto (fun m : ℕ ↦ α_hat_Ioi m ω) atTop (𝓝 (1 / 2 : ℝ)) :=
    (ae_tendsto_logScore_tuning_consistency_unique_Ioi μ witnessDensity X_val Y_val X_star Y_star
      α_hat_Ioi hZ_meas hindep hident hmeas_p hcont hpos hΔ hhat_Ioi
      (by norm_num : (1 / 2 : ℝ) ∈ Ioi (0 : ℝ)) hstar_strict).mono fun _ hω ↦ hω.1
  refine ⟨witnessDensity, μ, inferInstance, X_val, Y_val, X_star, Y_star, α_hat_K, α_hat_Ioi,
    witnessDensity_simplex,
    fun h ↦ by
      have hv := congrFun h (uniformWeightVector (Fin 2))
      simp [witnessDensity, uniformWeightVector_apply] at hv; norm_num at hv,
    fun h ↦ by
      have hv := congrFun h (uniformWeightVector (Fin 2))
      simp [witnessDensity, uniformWeightVector_apply] at hv; norm_num at hv,
    by simp [witnessDensity, EuclideanSpace.basisFun_apply, EuclideanSpace.single,
        uniformWeightVector_apply]; norm_num,
    fun _ hα ↦ witnessPredictive_eq hα,
    fun _ hα x ↦ by cases x <;> simp [witnessPredictive_eq hα] <;> ring,
    hexp_eq, hstar_strict, hcara, hα_hat_K, hα_K_tend, hhat_Ioi, hα_Ioi_tend⟩

end NonVacuityWitness

end Papers.arxiv_2508_01418

end

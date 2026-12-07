module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Maria Gottschling, Jakob Gawlikowski,
   Michele Caprio, "Deterministic Bounds on Accuracy and Stability of Metric-Space Regression
   and Classification", arXiv:2610.22564 (v1), https://arxiv.org/abs/2610.22564v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Papers.arxiv_2610_22564.ProbabilisticDefs
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Distributional Kernel-Size Identities and Positive Generalization Gaps

Formalizes the exact Euclidean squared-loss bias-variance decomposition and Bayes root-mean-square
error characterization in terms of the distributional analogue average kernel size
`\mathrm{Kersize}(\mathcal{D}_\mu, 2)`, together with population risk lower bounds and positive
generalization-gap lower bounds for metric-space regression, Euclidean regression, and finite
one-hot classification under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_22564.measurable_condMean`,
  `Papers.arxiv_2610_22564.condMean_comp_ae_eq_condExp`: Borel measurability of `m(\bar{x})`
  and almost-everywhere identification `m(\overline{X}) = \mathbb{E}[Y \mid \overline{X}]`.
- `Papers.arxiv_2610_22564.euclidean_squared_loss_identity`: exact Euclidean squared-loss
  Pythagorean decomposition `\mathbb{E}\|Y - \overline{\phi}(\overline{X})\|_2^2 = \frac{1}{2}
  \mathrm{Kersize}(\mathcal{D}_\mu, 2)^2 + \mathbb{E}\|m(\overline{X}) -
  \overline{\phi}(\overline{X})\|_2^2`.
- `Papers.arxiv_2610_22564.bayes_erisk_infi_two`,
  `Papers.arxiv_2610_22564.bayes_rmse_eq_inv_sqrt_two_distKernelSize`: Bayes root-mean-square
  error infimum `\frac{1}{\sqrt{2}} \mathrm{Kersize}(\mathcal{D}_\mu, 2)` and attainment at `m`.
- `Papers.arxiv_2610_22564.half_distKernelSize_le_genRisk`,
  `Papers.arxiv_2610_22564.inv_sqrt_two_mul_distKernelSize_le_genRisk`: population risk lower
  bounds from conditional target ambiguity.
- `Papers.arxiv_2610_22564.regression_generalization_gap`,
  `Papers.arxiv_2610_22564.euclidean_generalization_gap`,
  `Papers.arxiv_2610_22564.classification_generalization_gap`: positive generalization-gap lower
  bounds for regression, Euclidean `L^2` regression, and classification.

## Source correspondence

- `arXiv:2610.22564v1`, `arxiv_draft.tex`:
  - Proposition `\label{prop:bayes-kernel-identity}`: `measurable_condMean`,
    `condMean_comp_ae_eq_condExp`, `integrable_sq_sub_condMean`, `distKernelESizePow_two_lt_top`,
    `euclidean_squared_loss_identity`, `bayes_erisk_infi_two`,
    `bayes_rmse_eq_inv_sqrt_two_distKernelSize`
  - Proposition `\label{thm:gengapbd}`: `half_distKernelSize_le_genRisk`,
    `regression_generalization_gap`, `inv_sqrt_two_mul_distKernelSize_le_genRisk`,
    `euclidean_generalization_gap`, `genAccuracy_le_one_sub_half_distKernelSize`,
    `classification_generalization_gap`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_22564

open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace
open MeasureTheory ProbabilityTheory Metric Set

/-! ### Fiber Hilbert-space variance and disintegration helpers -/

section FiberHilbertHelpers

private lemma integrable_of_integrable_norm_sq {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} [IsFiniteMeasure μ] {u : α → E}
    (hu_meas : AEStronglyMeasurable u μ) (hu2 : Integrable (fun a ↦ ‖u a‖ ^ 2) μ) :
    Integrable u μ := by
  have hdom : Integrable (fun a ↦ (1 : ℝ) + ‖u a‖ ^ 2) μ :=
    ((integrable_const (1 : ℝ)).add hu2).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
  refine hdom.mono' hu_meas (Filter.Eventually.of_forall fun a ↦ ?_)
  nlinarith [sq_nonneg (‖u a‖ - (1 / 2 : ℝ))]

private lemma integrable_norm_sub_sq_of_integrable_norm_sq {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} [IsFiniteMeasure μ] {u : α → E}
    (hu_meas : AEStronglyMeasurable u μ) (hu2 : Integrable (fun a ↦ ‖u a‖ ^ 2) μ) (w : E) :
    Integrable (fun a ↦ ‖u a - w‖ ^ 2) μ := by
  have hdom : Integrable (fun a ↦ 2 * ‖u a‖ ^ 2 + 2 * ‖w‖ ^ 2) μ :=
    ((hu2.const_mul 2).add (integrable_const (2 * ‖w‖ ^ 2))).congr
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hmeas : AEStronglyMeasurable (fun a ↦ ‖u a - w‖ ^ 2) μ :=
    ((hu_meas.sub aestronglyMeasurable_const).norm).pow 2
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun a ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (u a) w) 2
  nlinarith [sq_nonneg (‖u a‖ - ‖w‖)]

private lemma fiber_pythagorean_sq {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ν : Measure α} [IsProbabilityMeasure ν] {u : α → E}
    (hu_meas : AEStronglyMeasurable u ν) (hu2 : Integrable (fun a ↦ ‖u a‖ ^ 2) ν) (w : E) :
    ∫ a, ‖u a - w‖ ^ 2 ∂ν =
      (∫ a, ‖u a - ∫ b, u b ∂ν‖ ^ 2 ∂ν) + ‖(∫ b, u b ∂ν) - w‖ ^ 2 := by
  set m : E := ∫ b, u b ∂ν
  have hu_int : Integrable u ν := integrable_of_integrable_norm_sq hu_meas hu2
  have hsub_int : Integrable (fun a ↦ u a - m) ν :=
    (hu_int.sub (integrable_const m)).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hvar_int : Integrable (fun a ↦ ‖u a - m‖ ^ 2) ν :=
    integrable_norm_sub_sq_of_integrable_norm_sq hu_meas hu2 m
  have hinner_int : Integrable (fun a ↦ 2 * ⟪u a - m, m - w⟫) ν := by
    have hclm : Integrable (fun a ↦ (innerSL ℝ (m - w)) (u a - m)) ν :=
      (innerSL ℝ (m - w)).integrable_comp hsub_int
    exact (hclm.const_mul 2).congr (Filter.Eventually.of_forall fun a ↦ by
      dsimp only
      rw [innerSL_apply_apply, real_inner_comm])
  have hcross_zero : ∫ a, 2 * ⟪u a - m, m - w⟫ ∂ν = 0 := by
    have hclm_eq :
        ∫ a, ⟪u a - m, m - w⟫ ∂ν = (innerSL ℝ (m - w)) (∫ a, (u a - m) ∂ν) := by
      have : (fun a ↦ ⟪u a - m, m - w⟫) = fun a ↦ (innerSL ℝ (m - w)) (u a - m) := by
        ext a
        rw [innerSL_apply_apply, real_inner_comm]
      rw [this, ContinuousLinearMap.integral_comp_comm (innerSL ℝ (m - w)) hsub_int]
    rw [integral_const_mul, hclm_eq, integral_sub hu_int (integrable_const m), integral_const,
      probReal_univ, one_smul, sub_self, map_zero, mul_zero]
  have hsum_int : Integrable (fun a ↦ ‖u a - m‖ ^ 2 + 2 * ⟪u a - m, m - w⟫) ν :=
    (hvar_int.add hinner_int).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hpt :
      (fun a ↦ ‖u a - w‖ ^ 2) =
        fun a ↦ (‖u a - m‖ ^ 2 + 2 * ⟪u a - m, m - w⟫) + ‖m - w‖ ^ 2 := by
    ext a
    have hsplit : u a - w = (u a - m) + (m - w) := by abel
    rw [hsplit, norm_add_sq_real]
  rw [hpt, integral_add hsum_int (integrable_const _), integral_add hvar_int hinner_int,
    hcross_zero, add_zero, integral_const, probReal_univ, one_smul]

private lemma fiber_lintegral_prod_dist_sq {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    (c : EuclideanSpace ℝ (Fin d))
    (hc2 : Integrable (fun y ↦ ‖y - c‖ ^ 2) ν) :
    ∫⁻ yy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (dist yy.1 yy.2 ^ (2 : ℝ)) ∂(ν.prod ν) =
      ENNReal.ofReal (2 * ∫ y, ‖(y - c) - ∫ z, (z - c) ∂ν‖ ^ 2 ∂ν) := by
  have hu_meas : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin d) ↦ y - c) ν :=
    (by fun_prop : Measurable fun y : EuclideanSpace ℝ (Fin d) ↦ y - c).aestronglyMeasurable
  set m : EuclideanSpace ℝ (Fin d) := ∫ z, (z - c) ∂ν
  have hvar_int : Integrable (fun y ↦ ‖(y - c) - m‖ ^ 2) ν :=
    integrable_norm_sub_sq_of_integrable_norm_sq hu_meas hc2 m
  have hvar_nn : 0 ≤ ∫ z, ‖(z - c) - m‖ ^ 2 ∂ν := integral_nonneg fun _ ↦ sq_nonneg _
  have hmeas_prod :
      Measurable fun yy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (dist yy.1 yy.2 ^ (2 : ℝ)) :=
    ((continuous_fst.dist continuous_snd).measurable.pow_const (2 : ℝ)).ennreal_ofReal
  rw [lintegral_prod _ hmeas_prod.aemeasurable]
  have hinner : ∀ y : EuclideanSpace ℝ (Fin d),
      ∫⁻ y', ENNReal.ofReal (dist y y' ^ (2 : ℝ)) ∂ν =
        ENNReal.ofReal ((∫ z, ‖(z - c) - m‖ ^ 2 ∂ν) + ‖(y - c) - m‖ ^ 2) := by
    intro y
    have hy_eq :
        (fun y' : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (dist y y' ^ (2 : ℝ))) =
          fun y' ↦ ENNReal.ofReal (‖(y' - c) - (y - c)‖ ^ 2) := by
      ext y'
      rw [Real.rpow_two, dist_comm, dist_eq_norm, sub_sub_sub_cancel_right]
    rw [hy_eq]
    have hy_int : Integrable (fun y' ↦ ‖(y' - c) - (y - c)‖ ^ 2) ν :=
      integrable_norm_sub_sq_of_integrable_norm_sq hu_meas hc2 (y - c)
    rw [← ofReal_integral_eq_lintegral_ofReal hy_int
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _),
      fiber_pythagorean_sq hu_meas hc2 (y - c), norm_sub_rev m (y - c)]
  simp_rw [hinner]
  have hsum_int :
      Integrable (fun y ↦ (∫ z, ‖(z - c) - m‖ ^ 2 ∂ν) + ‖(y - c) - m‖ ^ 2) ν :=
    ((integrable_const _).add hvar_int).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hsum_nn :
      0 ≤ᵐ[ν] fun y ↦ (∫ z, ‖(z - c) - m‖ ^ 2 ∂ν) + ‖(y - c) - m‖ ^ 2 :=
    Filter.Eventually.of_forall fun _ ↦ add_nonneg hvar_nn (sq_nonneg _)
  rw [← ofReal_integral_eq_lintegral_ofReal hsum_int hsum_nn,
    integral_add (integrable_const _) hvar_int, integral_const, probReal_univ, one_smul, ← two_mul]

private lemma compProd_condTargetKernel_eq_map {Ω X Y : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace X] {M₂ : Set X} [MeasurableSpace M₂] [BorelSpace M₂]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (P : Measure Ω) [IsProbabilityMeasure P] {X_rv : Ω → M₂} {Y_rv : Ω → Y}
    (hX : Measurable X_rv) (hY : Measurable Y_rv) :
    (P.map (quotientInputRV X_rv)) ⊗ₘ condTargetKernel P X_rv Y_rv =
      P.map (fun ω ↦ (quotientInputRV X_rv ω, Y_rv ω)) := by
  rw [condTargetKernel_eq_condDistrib]
  exact compProd_map_condDistrib (measurable_quotientInputRV hX).aemeasurable hY.aemeasurable

private lemma disintegrate_sq_sub {Ω X : Type*} [MeasurableSpace Ω] [PseudoMetricSpace X]
    {M₂ : Set X} [MeasurableSpace M₂] [BorelSpace M₂] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X_rv : Ω → M₂} {Y_rv : Ω → EuclideanSpace ℝ (Fin d)}
    {g : QuotientInput M₂ → EuclideanSpace ℝ (Fin d)}
    (hX : Measurable X_rv) (hY : Measurable Y_rv) (hg : Measurable g)
    (hint : Integrable (fun ω ↦ ‖Y_rv ω - g (quotientInputRV X_rv ω)‖ ^ 2) P) :
    (∀ᵐ xbar ∂P.map (quotientInputRV X_rv),
        Integrable (fun y ↦ ‖y - g xbar‖ ^ 2) (condTargetKernel P X_rv Y_rv xbar)) ∧
      Integrable (fun xbar ↦ ∫ y, ‖y - g xbar‖ ^ 2 ∂condTargetKernel P X_rv Y_rv xbar)
        (P.map (quotientInputRV X_rv)) ∧
      ∫ ω, ‖Y_rv ω - g (quotientInputRV X_rv ω)‖ ^ 2 ∂P =
        ∫ xbar, (∫ y, ‖y - g xbar‖ ^ 2 ∂condTargetKernel P X_rv Y_rv xbar)
          ∂P.map (quotientInputRV X_rv) := by
  have hXbar : Measurable (quotientInputRV X_rv) := measurable_quotientInputRV hX
  have _ : IsProbabilityMeasure (P.map (quotientInputRV X_rv)) :=
    (Measure.isProbabilityMeasure_map_iff hXbar.aemeasurable).mpr inferInstance
  have hcomp := compProd_condTargetKernel_eq_map P hX hY
  have hF_meas :
      Measurable fun p : QuotientInput M₂ × EuclideanSpace ℝ (Fin d) ↦ ‖p.2 - g p.1‖ ^ 2 := by
    fun_prop
  have hF_prod : Integrable (fun p ↦ ‖p.2 - g p.1‖ ^ 2)
      ((P.map (quotientInputRV X_rv)) ⊗ₘ condTargetKernel P X_rv Y_rv) := by
    rw [hcomp]
    exact (integrable_map_measure hF_meas.aestronglyMeasurable
      (hXbar.prodMk hY).aemeasurable).mpr hint
  rcases (Measure.integrable_compProd_iff hF_meas.aestronglyMeasurable).mp hF_prod with
    ⟨hfiber, houter_norm⟩
  have houter : Integrable
      (fun xbar ↦ ∫ y, ‖y - g xbar‖ ^ 2 ∂condTargetKernel P X_rv Y_rv xbar)
      (P.map (quotientInputRV X_rv)) :=
    houter_norm.congr (Filter.Eventually.of_forall fun _ ↦
      integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ Real.norm_of_nonneg (sq_nonneg _)))
  have hint_eq :
      ∫ ω, ‖Y_rv ω - g (quotientInputRV X_rv ω)‖ ^ 2 ∂P =
        ∫ xbar, (∫ y, ‖y - g xbar‖ ^ 2 ∂condTargetKernel P X_rv Y_rv xbar)
          ∂P.map (quotientInputRV X_rv) := by
    rw [← Measure.integral_compProd hF_prod, hcomp,
      integral_map (hXbar.prodMk hY).aemeasurable hF_meas.aestronglyMeasurable]
  exact ⟨hfiber, houter, hint_eq⟩

end FiberHilbertHelpers

/-! ### Proposition `\label{prop:bayes-kernel-identity}`: Euclidean squared-loss identity -/

section EuclideanSquaredLossIdentity

/-- The conditional mean `m(\bar{x}) = \int y\, d\mu_{\bar{x}}(y)` is Borel measurable on the
quotient input space. -/
theorem measurable_condMean {Ω X : Type*} [MeasurableSpace Ω] [PseudoMetricSpace X]
    {M₂ : Set X} {d : ℕ}
    (P : Measure Ω) [IsFiniteMeasure P] (X_rv : Ω → M₂)
    (Y_rv : Ω → EuclideanSpace ℝ (Fin d)) :
    Measurable (condMean P X_rv Y_rv) := by
  have heq : condMean P X_rv Y_rv =
      fun xbar ↦ ∫ y, (fun p : QuotientInput M₂ × EuclideanSpace ℝ (Fin d) ↦ p.2) (xbar, y)
        ∂condDistrib Y_rv (quotientInputRV X_rv) P xbar := by
    ext xbar
    rw [condMean_apply, condTargetKernel_eq_condDistrib]
  rw [heq]
  exact (StronglyMeasurable.integral_condDistrib measurable_snd.stronglyMeasurable).measurable

section EuclideanSectionVars

variable {Ω X : Type*} [MeasurableSpace Ω] [PseudoMetricSpace X]
  {M₂ : Set X} [MeasurableSpace M₂] [BorelSpace M₂] {d : ℕ}

/-- Under finite second moment `\mathbb{E}\|Y\|_2^2 < \infty`, `m(\overline{X})` coincides
`P`-almost everywhere with `\mathbb{E}[Y \mid \overline{X}]`. -/
theorem condMean_comp_ae_eq_condExp {P : Measure Ω} [IsProbabilityMeasure P]
    {X_rv : Ω → M₂} {Y_rv : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : Measurable X_rv) (hY : Measurable Y_rv)
    (hY2 : Integrable (fun ω ↦ ‖Y_rv ω‖ ^ 2) P) :
    (fun ω ↦ condMean P X_rv Y_rv (quotientInputRV X_rv ω)) =ᵐ[P]
      P[Y_rv | MeasurableSpace.comap (quotientInputRV X_rv) inferInstance] := by
  have hXbar : Measurable (quotientInputRV X_rv) := measurable_quotientInputRV hX
  have hY_int : Integrable Y_rv P :=
    integrable_of_integrable_norm_sq hY.aestronglyMeasurable hY2
  filter_upwards [(condExp_ae_eq_integral_condDistrib' hXbar hY_int).symm] with ω hω
  simpa only [condMean_apply, condTargetKernel_eq_condDistrib] using hω

/-- Equivalence between finite extended-real Euclidean `L^2` risk `genERisk P X_rv Y_rv φbar 2 < ⊤`
and integrability of `ω ↦ ‖Y_rv ω - φbar (quotientInputRV X_rv ω)‖ ^ 2`. -/
theorem genERisk_two_lt_top_iff (P : Measure Ω)
    {X_rv : Ω → M₂} {Y_rv : Ω → EuclideanSpace ℝ (Fin d)}
    {φbar : QuotientInput M₂ → EuclideanSpace ℝ (Fin d)}
    (hX : Measurable X_rv) (hY : Measurable Y_rv) (hφbar : Measurable φbar) :
    genERisk P X_rv Y_rv φbar 2 < ⊤ ↔
      Integrable (fun ω ↦ ‖Y_rv ω - φbar (quotientInputRV X_rv ω)‖ ^ 2) P := by
  rw [genERisk_def, ENNReal.rpow_lt_top_iff_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
  have hXbar : Measurable (quotientInputRV X_rv) := measurable_quotientInputRV hX
  have hmeas : Measurable fun ω ↦ ‖Y_rv ω - φbar (quotientInputRV X_rv ω)‖ ^ 2 := by fun_prop
  have heq :
      (fun ω ↦ ENNReal.ofReal (dist (φbar (quotientInputRV X_rv ω)) (Y_rv ω) ^ (2 : ℝ))) =
        fun ω ↦ ENNReal.ofReal (‖Y_rv ω - φbar (quotientInputRV X_rv ω)‖ ^ 2) := by
    ext ω; rw [Real.rpow_two, dist_comm, dist_eq_norm]
  rw [heq]
  refine ⟨fun hlt ↦ ⟨hmeas.aestronglyMeasurable, ?_⟩, fun hint ↦ ?_⟩
  · exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)).mpr hlt
  · exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)).mp hint.2

/-- When `genERisk P X_rv Y_rv φbar 2 < ⊤`, the squared real risk equals the expected squared
Euclidean error `\int \|Y - \overline{\phi}(\overline{X})\|_2^2\, dP`. -/
theorem genRisk_two_sq_eq {P : Measure Ω} {X_rv : Ω → M₂} {Y_rv : Ω → EuclideanSpace ℝ (Fin d)}
    {φbar : QuotientInput M₂ → EuclideanSpace ℝ (Fin d)}
    (hX : Measurable X_rv) (hY : Measurable Y_rv) (hφbar : Measurable φbar)
    (hfin : genERisk P X_rv Y_rv φbar 2 < ⊤) :
    genRisk P X_rv Y_rv φbar 2 ^ 2 =
      ∫ ω, ‖Y_rv ω - φbar (quotientInputRV X_rv ω)‖ ^ 2 ∂P := by
  have hint := (genERisk_two_lt_top_iff P hX hY hφbar).mp hfin
  rw [genRisk_def, genERisk_def, ← ENNReal.toReal_rpow]
  have heq :
      (fun ω ↦ ENNReal.ofReal (dist (φbar (quotientInputRV X_rv ω)) (Y_rv ω) ^ (2 : ℝ))) =
        fun ω ↦ ENNReal.ofReal (‖Y_rv ω - φbar (quotientInputRV X_rv ω)‖ ^ 2) := by
    ext ω; rw [Real.rpow_two, dist_comm, dist_eq_norm]
  rw [heq, ← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
  set I := ∫ ω, ‖Y_rv ω - φbar (quotientInputRV X_rv ω)‖ ^ 2 ∂P
  have hInn : 0 ≤ I := integral_nonneg fun _ ↦ sq_nonneg _
  rw [ENNReal.toReal_ofReal hInn, ← Real.rpow_two, ← Real.rpow_mul hInn]
  norm_num

/-- Under finite second moment `\mathbb{E}\|Y\|_2^2 < \infty`, the residual `Y - m(\overline{X})`
has integrable squared norm. -/
theorem integrable_sq_sub_condMean {P : Measure Ω} [IsProbabilityMeasure P]
    {X_rv : Ω → M₂} {Y_rv : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : Measurable X_rv) (hY : Measurable Y_rv)
    (hY2 : Integrable (fun ω ↦ ‖Y_rv ω‖ ^ 2) P) :
    Integrable (fun ω ↦ ‖Y_rv ω - condMean P X_rv Y_rv (quotientInputRV X_rv ω)‖ ^ 2) P := by
  have hXbar : Measurable (quotientInputRV X_rv) := measurable_quotientInputRV hX
  have _ : IsProbabilityMeasure (P.map (quotientInputRV X_rv)) :=
    (Measure.isProbabilityMeasure_map_iff hXbar.aemeasurable).mpr inferInstance
  have hY2' : Integrable (fun ω ↦ ‖Y_rv ω - (fun _ ↦ 0) (quotientInputRV X_rv ω)‖ ^ 2) P := by
    simpa only [sub_zero] using hY2
  rcases disintegrate_sq_sub hX hY measurable_const hY2' with ⟨hfiber, houter, _⟩
  have hm_meas : Measurable (condMean P X_rv Y_rv) := measurable_condMean P X_rv Y_rv
  have hF_meas :
      Measurable fun p : QuotientInput M₂ × EuclideanSpace ℝ (Fin d) ↦
        ‖p.2 - condMean P X_rv Y_rv p.1‖ ^ 2 := by fun_prop
  have hF_prod : Integrable (fun p ↦ ‖p.2 - condMean P X_rv Y_rv p.1‖ ^ 2)
      ((P.map (quotientInputRV X_rv)) ⊗ₘ condTargetKernel P X_rv Y_rv) := by
    refine (Measure.integrable_compProd_iff hF_meas.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards [hfiber] with xbar hxbar
      have hxbar' : Integrable (fun y ↦ ‖y‖ ^ 2) (condTargetKernel P X_rv Y_rv xbar) := by
        simpa only [sub_zero] using hxbar
      exact integrable_norm_sub_sq_of_integrable_norm_sq
        (by fun_prop : Measurable fun y : EuclideanSpace ℝ (Fin d) ↦ y).aestronglyMeasurable
        hxbar' (condMean P X_rv Y_rv xbar)
    · have hsm : StronglyMeasurable
          (fun xbar ↦ ∫ y, ‖‖y - condMean P X_rv Y_rv xbar‖ ^ 2‖
            ∂condTargetKernel P X_rv Y_rv xbar) := by
        have heq : (fun xbar ↦ ∫ y, ‖‖y - condMean P X_rv Y_rv xbar‖ ^ 2‖
              ∂condTargetKernel P X_rv Y_rv xbar) =
            fun xbar ↦ ∫ y, ‖y - condMean P X_rv Y_rv xbar‖ ^ 2
              ∂condDistrib Y_rv (quotientInputRV X_rv) P xbar := by
          ext xbar; rw [condTargetKernel_eq_condDistrib]
          exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦
            Real.norm_of_nonneg (sq_nonneg _))
        rw [heq]
        exact StronglyMeasurable.integral_condDistrib hF_meas.stronglyMeasurable
      have houter0 :
          Integrable (fun xbar ↦ ∫ y, ‖y‖ ^ 2 ∂condTargetKernel P X_rv Y_rv xbar)
            (P.map (quotientInputRV X_rv)) := by
        simpa only [sub_zero] using houter
      refine houter0.mono' hsm.aestronglyMeasurable ?_
      filter_upwards [hfiber] with xbar hxbar
      have hxbar' : Integrable (fun y ↦ ‖y‖ ^ 2) (condTargetKernel P X_rv Y_rv xbar) := by
        simpa only [sub_zero] using hxbar
      have heq_norm : (∫ y, ‖‖y - condMean P X_rv Y_rv xbar‖ ^ 2‖
            ∂condTargetKernel P X_rv Y_rv xbar) =
          ∫ y, ‖y - condMean P X_rv Y_rv xbar‖ ^ 2 ∂condTargetKernel P X_rv Y_rv xbar :=
        integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ Real.norm_of_nonneg (sq_nonneg _))
      rw [heq_norm, Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
      have hpyth := fiber_pythagorean_sq (ν := condTargetKernel P X_rv Y_rv xbar)
        (by fun_prop : Measurable fun y : EuclideanSpace ℝ (Fin d) ↦ y).aestronglyMeasurable
        hxbar' 0
      simp only [sub_zero, ← condMean_apply] at hpyth
      linarith [sq_nonneg ‖condMean P X_rv Y_rv xbar‖]
  rw [compProd_condTargetKernel_eq_map P hX hY] at hF_prod
  exact (integrable_map_measure hF_meas.aestronglyMeasurable
    (hXbar.prodMk hY).aemeasurable).mp hF_prod

/-- Under finite second moment `\mathbb{E}\|Y\|_2^2 < \infty`, `distKernelESizePow P X_rv Y_rv 2`
equals `ENNReal.ofReal (2 * ∫ ω, ‖Y_rv ω - condMean P X_rv Y_rv (quotientInputRV X_rv ω)‖ ^ 2 ∂P)`.
-/
theorem distKernelESizePow_two_eq {P : Measure Ω} [IsProbabilityMeasure P]
    {X_rv : Ω → M₂} {Y_rv : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : Measurable X_rv) (hY : Measurable Y_rv)
    (hY2 : Integrable (fun ω ↦ ‖Y_rv ω‖ ^ 2) P) :
    distKernelESizePow P X_rv Y_rv 2 =
      ENNReal.ofReal
        (2 * ∫ ω, ‖Y_rv ω - condMean P X_rv Y_rv (quotientInputRV X_rv ω)‖ ^ 2 ∂P) := by
  have hY2' : Integrable (fun ω ↦ ‖Y_rv ω - (fun _ ↦ 0) (quotientInputRV X_rv ω)‖ ^ 2) P := by
    simpa only [sub_zero] using hY2
  rcases disintegrate_sq_sub hX hY measurable_const hY2' with ⟨hfiber, _, _⟩
  rcases disintegrate_sq_sub hX hY (measurable_condMean P X_rv Y_rv)
    (integrable_sq_sub_condMean hX hY hY2) with ⟨_, houter_res, hint_res⟩
  rw [distKernelESizePow_def]
  have hae : ∀ᵐ xbar ∂P.map (quotientInputRV X_rv),
      (∫⁻ yy, ENNReal.ofReal (dist yy.1 yy.2 ^ (2 : ℝ))
          ∂((condTargetKernel P X_rv Y_rv xbar).prod (condTargetKernel P X_rv Y_rv xbar))) =
        ENNReal.ofReal
          (2 * ∫ y, ‖y - condMean P X_rv Y_rv xbar‖ ^ 2 ∂condTargetKernel P X_rv Y_rv xbar) := by
    filter_upwards [hfiber] with xbar hxbar
    have h0 := fiber_lintegral_prod_dist_sq (condTargetKernel P X_rv Y_rv xbar) 0 hxbar
    simpa only [sub_zero, ← condMean_apply] using h0
  rw [lintegral_congr_ae hae,
    ← ofReal_integral_eq_lintegral_ofReal (houter_res.const_mul 2)
      (Filter.Eventually.of_forall fun _ ↦ mul_nonneg zero_le_two
        (integral_nonneg fun _ ↦ sq_nonneg _)),
    integral_const_mul, ← hint_res]

/-- Under finite second moment `\mathbb{E}\|Y\|_2^2 < \infty`, the Euclidean `p = 2`
distributional kernel size power is finite. -/
theorem distKernelESizePow_two_lt_top {P : Measure Ω} [IsProbabilityMeasure P]
    {X_rv : Ω → M₂} {Y_rv : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : Measurable X_rv) (hY : Measurable Y_rv)
    (hY2 : Integrable (fun ω ↦ ‖Y_rv ω‖ ^ 2) P) :
    distKernelESizePow P X_rv Y_rv 2 < ⊤ := by
  rw [distKernelESizePow_two_eq hX hY hY2]
  exact ENNReal.ofReal_lt_top

/-- **Euclidean squared-loss identity**: For `Y` in `\mathbb{R}^d` with
`\mathbb{E}\|Y\|_2^2 < \infty` and every measurable quotient regressor `\overline{\phi}` with finite
squared risk, `\mathbb{E}\|Y - \overline{\phi}(\overline{X})\|_2^2 = \frac{1}{2}
\mathrm{Kersize}(\mathcal{D}_\mu, 2)^2 + \mathbb{E}\|m(\overline{X}) -
\overline{\phi}(\overline{X})\|_2^2`. -/
theorem euclidean_squared_loss_identity {P : Measure Ω} [IsProbabilityMeasure P]
    {X_rv : Ω → M₂} {Y_rv : Ω → EuclideanSpace ℝ (Fin d)}
    {φbar : QuotientInput M₂ → EuclideanSpace ℝ (Fin d)}
    (hX : Measurable X_rv) (hY : Measurable Y_rv)
    (hY2 : Integrable (fun ω ↦ ‖Y_rv ω‖ ^ 2) P)
    (hφbar : Measurable φbar)
    (hφ2 : Integrable (fun ω ↦ ‖Y_rv ω - φbar (quotientInputRV X_rv ω)‖ ^ 2) P) :
    ∫ ω, ‖Y_rv ω - φbar (quotientInputRV X_rv ω)‖ ^ 2 ∂P =
      (1 / 2 : ℝ) * distKernelSize P X_rv Y_rv 2 ^ 2 +
        ∫ ω, ‖condMean P X_rv Y_rv (quotientInputRV X_rv ω) -
          φbar (quotientInputRV X_rv ω)‖ ^ 2 ∂P := by
  have hXbar : Measurable (quotientInputRV X_rv) := measurable_quotientInputRV hX
  have hm_meas : Measurable (condMean P X_rv Y_rv) := measurable_condMean P X_rv Y_rv
  have hY2' : Integrable (fun ω ↦ ‖Y_rv ω - (fun _ ↦ 0) (quotientInputRV X_rv ω)‖ ^ 2) P := by
    simpa only [sub_zero] using hY2
  rcases disintegrate_sq_sub hX hY measurable_const hY2' with ⟨hfiberY, _, _⟩
  have hres_int := integrable_sq_sub_condMean hX hY hY2
  rcases disintegrate_sq_sub hX hY hm_meas hres_int with ⟨_, hvar_outer, hvar_int_eq⟩
  rcases disintegrate_sq_sub hX hY hφbar hφ2 with ⟨_, _, hlhs⟩
  have hdiff_int : Integrable (fun ω ↦
      ‖condMean P X_rv Y_rv (quotientInputRV X_rv ω) -
        φbar (quotientInputRV X_rv ω)‖ ^ 2) P := by
    have hdom : Integrable (fun ω ↦
        2 * ‖Y_rv ω - condMean P X_rv Y_rv (quotientInputRV X_rv ω)‖ ^ 2 +
          2 * ‖Y_rv ω - φbar (quotientInputRV X_rv ω)‖ ^ 2) P :=
      ((hres_int.const_mul 2).add (hφ2.const_mul 2)).congr
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hmeas : Measurable (fun ω ↦
        ‖condMean P X_rv Y_rv (quotientInputRV X_rv ω) -
          φbar (quotientInputRV X_rv ω)‖ ^ 2) := by fun_prop
    refine hdom.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have htri : ‖condMean P X_rv Y_rv (quotientInputRV X_rv ω) - φbar (quotientInputRV X_rv ω)‖ ≤
        ‖Y_rv ω - condMean P X_rv Y_rv (quotientInputRV X_rv ω)‖ +
          ‖Y_rv ω - φbar (quotientInputRV X_rv ω)‖ := by
      have hsplit :
          condMean P X_rv Y_rv (quotientInputRV X_rv ω) - φbar (quotientInputRV X_rv ω) =
            (Y_rv ω - φbar (quotientInputRV X_rv ω)) -
              (Y_rv ω - condMean P X_rv Y_rv (quotientInputRV X_rv ω)) := by abel
      rw [hsplit]
      exact (norm_sub_le _ _).trans_eq (add_comm _ _)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖Y_rv ω - condMean P X_rv Y_rv (quotientInputRV X_rv ω)‖ -
      ‖Y_rv ω - φbar (quotientInputRV X_rv ω)‖)]
  have hbias_meas : Measurable (fun xbar ↦ ‖condMean P X_rv Y_rv xbar - φbar xbar‖ ^ 2) := by
    fun_prop
  have hbias_outer : Integrable (fun xbar ↦ ‖condMean P X_rv Y_rv xbar - φbar xbar‖ ^ 2)
      (P.map (quotientInputRV X_rv)) :=
    (integrable_map_measure hbias_meas.aestronglyMeasurable hXbar.aemeasurable).mpr hdiff_int
  have hpyth_ae : ∀ᵐ xbar ∂P.map (quotientInputRV X_rv),
      (∫ y, ‖y - φbar xbar‖ ^ 2 ∂condTargetKernel P X_rv Y_rv xbar) =
        (∫ y, ‖y - condMean P X_rv Y_rv xbar‖ ^ 2 ∂condTargetKernel P X_rv Y_rv xbar) +
          ‖condMean P X_rv Y_rv xbar - φbar xbar‖ ^ 2 := by
    filter_upwards [hfiberY] with xbar hxbar
    have hxbar' : Integrable (fun y ↦ ‖y‖ ^ 2) (condTargetKernel P X_rv Y_rv xbar) := by
      simpa only [sub_zero] using hxbar
    have hp := fiber_pythagorean_sq (ν := condTargetKernel P X_rv Y_rv xbar)
      (by fun_prop : Measurable fun y : EuclideanSpace ℝ (Fin d) ↦ y).aestronglyMeasurable
      hxbar' (φbar xbar)
    simpa only [← condMean_apply] using hp
  have hvar_eq :
      (∫ xbar, (∫ y, ‖y - condMean P X_rv Y_rv xbar‖ ^ 2 ∂condTargetKernel P X_rv Y_rv xbar)
          ∂P.map (quotientInputRV X_rv)) =
        (1 / 2 : ℝ) * distKernelSize P X_rv Y_rv 2 ^ 2 := by
    rw [← hvar_int_eq, distKernelSize_def, distKernelESizePow_two_eq hX hY hY2]
    set V := ∫ ω, ‖Y_rv ω - condMean P X_rv Y_rv (quotientInputRV X_rv ω)‖ ^ 2 ∂P
    have hVnn : 0 ≤ 2 * V := mul_nonneg zero_le_two (integral_nonneg fun _ ↦ sq_nonneg _)
    rw [ENNReal.toReal_ofReal hVnn, ← Real.rpow_two, ← Real.rpow_mul hVnn]
    norm_num; ring
  have hbias_eq :
      ∫ xbar, ‖condMean P X_rv Y_rv xbar - φbar xbar‖ ^ 2 ∂P.map (quotientInputRV X_rv) =
        ∫ ω, ‖condMean P X_rv Y_rv (quotientInputRV X_rv ω) -
          φbar (quotientInputRV X_rv ω)‖ ^ 2 ∂P :=
    integral_map hXbar.aemeasurable hbias_meas.aestronglyMeasurable
  rw [hlhs, integral_congr_ae hpyth_ae, integral_add hvar_outer hbias_outer, hvar_eq, hbias_eq]

/-- At the conditional mean `m`, the extended-real Euclidean `L^2` risk equals
`\frac{1}{\sqrt{2}} \mathrm{Kersize}(\mathcal{D}_\mu, 2)`. -/
theorem genERisk_condMean_two {P : Measure Ω} [IsProbabilityMeasure P]
    {X_rv : Ω → M₂} {Y_rv : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : Measurable X_rv) (hY : Measurable Y_rv)
    (hY2 : Integrable (fun ω ↦ ‖Y_rv ω‖ ^ 2) P) :
    genERisk P X_rv Y_rv (condMean P X_rv Y_rv) 2 =
      ENNReal.ofReal ((1 / Real.sqrt 2) * distKernelSize P X_rv Y_rv 2) := by
  have hm_meas : Measurable (condMean P X_rv Y_rv) := measurable_condMean P X_rv Y_rv
  have hres_int := integrable_sq_sub_condMean hX hY hY2
  have hfin : genERisk P X_rv Y_rv (condMean P X_rv Y_rv) 2 < ⊤ :=
    (genERisk_two_lt_top_iff P hX hY hm_meas).mpr hres_int
  have hid := euclidean_squared_loss_identity hX hY hY2 hm_meas hres_int
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    integral_zero, add_zero] at hid
  have hsq := (genRisk_two_sq_eq hX hY hm_meas hfin).trans hid
  have hKnn : 0 ≤ distKernelSize P X_rv Y_rv 2 := distKernelSize_nonneg P X_rv Y_rv 2
  have hRnn : 0 ≤ genRisk P X_rv Y_rv (condMean P X_rv Y_rv) 2 := by
    rw [genRisk_def]; exact ENNReal.toReal_nonneg
  have hrhs_nn : 0 ≤ (1 / Real.sqrt 2) * distKernelSize P X_rv Y_rv 2 :=
    mul_nonneg (by positivity) hKnn
  have hsq' : genRisk P X_rv Y_rv (condMean P X_rv Y_rv) 2 ^ 2 =
      ((1 / Real.sqrt 2) * distKernelSize P X_rv Y_rv 2) ^ 2 := by
    rw [hsq, mul_pow, div_pow, one_pow, Real.sq_sqrt zero_le_two]
  have hreq : genRisk P X_rv Y_rv (condMean P X_rv Y_rv) 2 =
      (1 / Real.sqrt 2) * distKernelSize P X_rv Y_rv 2 := by
    nlinarith [sq_eq_sq_iff_eq_or_eq_neg.mp hsq']
  rw [← hreq, genRisk_def, ENNReal.ofReal_toReal hfin.ne]

/-- At the conditional mean `m`, the real-valued Euclidean `L^2` risk equals
`\frac{1}{\sqrt{2}} \mathrm{Kersize}(\mathcal{D}_\mu, 2)`. -/
theorem genRisk_condMean_two {P : Measure Ω} [IsProbabilityMeasure P]
    {X_rv : Ω → M₂} {Y_rv : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : Measurable X_rv) (hY : Measurable Y_rv)
    (hY2 : Integrable (fun ω ↦ ‖Y_rv ω‖ ^ 2) P) :
    genRisk P X_rv Y_rv (condMean P X_rv Y_rv) 2 =
      (1 / Real.sqrt 2) * distKernelSize P X_rv Y_rv 2 := by
  rw [genRisk_def, genERisk_condMean_two hX hY hY2,
    ENNReal.toReal_ofReal (mul_nonneg (by positivity) (distKernelSize_nonneg P X_rv Y_rv 2))]

/-- **Extended-real Bayes RMSE infimum**: over all Borel-measurable quotient regressors
`\overline{\phi}`, the extended-real `L^2` risk infimum equals
`\frac{1}{\sqrt{2}} \mathrm{Kersize}(\mathcal{D}_\mu, 2)` and is attained by `condMean P X_rv Y_rv`.
-/
theorem bayes_erisk_infi_two {P : Measure Ω} [IsProbabilityMeasure P]
    {X_rv : Ω → M₂} {Y_rv : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : Measurable X_rv) (hY : Measurable Y_rv)
    (hY2 : Integrable (fun ω ↦ ‖Y_rv ω‖ ^ 2) P) :
    (⨅ (φbar : QuotientInput M₂ → EuclideanSpace ℝ (Fin d)) (_ : Measurable φbar),
        genERisk P X_rv Y_rv φbar 2) =
      ENNReal.ofReal ((1 / Real.sqrt 2) * distKernelSize P X_rv Y_rv 2) ∧
      genERisk P X_rv Y_rv (condMean P X_rv Y_rv) 2 =
        ENNReal.ofReal ((1 / Real.sqrt 2) * distKernelSize P X_rv Y_rv 2) := by
  have hatt := genERisk_condMean_two hX hY hY2
  refine ⟨le_antisymm ?_ ?_, hatt⟩
  · exact iInf₂_le_of_le (condMean P X_rv Y_rv) (measurable_condMean P X_rv Y_rv) hatt.le
  · refine le_iInf₂ fun φbar hφbar ↦ ?_
    by_cases hfin : genERisk P X_rv Y_rv φbar 2 < ⊤
    · have hint := (genERisk_two_lt_top_iff P hX hY hφbar).mp hfin
      have hid := euclidean_squared_loss_identity hX hY hY2 hφbar hint
      have hsq := (genRisk_two_sq_eq hX hY hφbar hfin).trans hid
      have hbias_nn : 0 ≤ ∫ ω,
          ‖condMean P X_rv Y_rv (quotientInputRV X_rv ω) -
            φbar (quotientInputRV X_rv ω)‖ ^ 2 ∂P :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hKnn : 0 ≤ distKernelSize P X_rv Y_rv 2 := distKernelSize_nonneg P X_rv Y_rv 2
      have hRnn : 0 ≤ genRisk P X_rv Y_rv φbar 2 := by
        rw [genRisk_def]; exact ENNReal.toReal_nonneg
      have hsq_ge : ((1 / Real.sqrt 2) * distKernelSize P X_rv Y_rv 2) ^ 2 ≤
          genRisk P X_rv Y_rv φbar 2 ^ 2 := by
        rw [mul_pow, div_pow, one_pow, Real.sq_sqrt zero_le_two]; linarith
      have hle_real : (1 / Real.sqrt 2) * distKernelSize P X_rv Y_rv 2 ≤
          genRisk P X_rv Y_rv φbar 2 := by
        nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 2) hKnn]
      rw [← ENNReal.ofReal_toReal hfin.ne, ← genRisk_def]
      exact ENNReal.ofReal_le_ofReal hle_real
    · rw [not_lt, top_le_iff] at hfin; rw [hfin]; exact le_top

/-- **Real-valued Bayes RMSE infimum**: over all Borel-measurable quotient regressors
`\overline{\phi}` with finite squared risk, the infimum of `genRisk P X_rv Y_rv φbar 2` equals
`\frac{1}{\sqrt{2}} \mathrm{Kersize}(\mathcal{D}_\mu, 2)` and is attained by `condMean P X_rv Y_rv`.
-/
theorem bayes_rmse_eq_inv_sqrt_two_distKernelSize {P : Measure Ω} [IsProbabilityMeasure P]
    {X_rv : Ω → M₂} {Y_rv : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : Measurable X_rv) (hY : Measurable Y_rv)
    (hY2 : Integrable (fun ω ↦ ‖Y_rv ω‖ ^ 2) P) :
    sInf {r : ℝ | ∃ (φbar : QuotientInput M₂ → EuclideanSpace ℝ (Fin d)),
        Measurable φbar ∧ genERisk P X_rv Y_rv φbar 2 < ⊤ ∧
          r = genRisk P X_rv Y_rv φbar 2} =
      (1 / Real.sqrt 2) * distKernelSize P X_rv Y_rv 2 ∧
      genRisk P X_rv Y_rv (condMean P X_rv Y_rv) 2 =
        (1 / Real.sqrt 2) * distKernelSize P X_rv Y_rv 2 := by
  set S : Set ℝ := {r : ℝ | ∃ (φbar : QuotientInput M₂ → EuclideanSpace ℝ (Fin d)),
    Measurable φbar ∧ genERisk P X_rv Y_rv φbar 2 < ⊤ ∧ r = genRisk P X_rv Y_rv φbar 2}
  set val : ℝ := (1 / Real.sqrt 2) * distKernelSize P X_rv Y_rv 2
  have hatt_real := genRisk_condMean_two hX hY hY2
  have hm_meas := measurable_condMean P X_rv Y_rv
  have hm_fin : genERisk P X_rv Y_rv (condMean P X_rv Y_rv) 2 < ⊤ :=
    (genERisk_two_lt_top_iff P hX hY hm_meas).mpr (integrable_sq_sub_condMean hX hY hY2)
  have hmem : val ∈ S := ⟨condMean P X_rv Y_rv, hm_meas, hm_fin, hatt_real.symm⟩
  have hlb : ∀ r ∈ S, val ≤ r := by
    rintro r ⟨φbar, hφbar, hfin, rfl⟩
    have herisk_le : ENNReal.ofReal val ≤ genERisk P X_rv Y_rv φbar 2 := by
      rw [← (bayes_erisk_infi_two hX hY hY2).1]
      exact iInf₂_le φbar hφbar
    have hval_nn : 0 ≤ val :=
      mul_nonneg (by positivity) (distKernelSize_nonneg P X_rv Y_rv 2)
    have hto := ENNReal.toReal_mono hfin.ne herisk_le
    rwa [ENNReal.toReal_ofReal hval_nn, ← genRisk_def] at hto
  refine ⟨le_antisymm (csInf_le ⟨val, hlb⟩ hmem) (le_csInf ⟨val, hmem⟩ hlb), hatt_real⟩

end EuclideanSectionVars

end EuclideanSquaredLossIdentity

/-! ### Proposition `\label{thm:gengapbd}`: Positive generalization gaps -/

section GeneralizationGaps

/-- On the finite one-hot target space `OneHotTarget C`, the `p = 1` extended-real generalized risk
is bounded above by `1` (hence finite). -/
theorem genERisk_oneHotTarget_le_one {Ω X : Type*} [MeasurableSpace Ω] [PseudoMetricSpace X]
    {M₂ : Set X} {C : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (X_rv : Ω → M₂) (Y_rv : Ω → OneHotTarget C)
    (φbar : QuotientInput M₂ → OneHotTarget C) :
    genERisk P X_rv Y_rv φbar 1 ≤ 1 := by
  rw [genERisk_def, div_self one_ne_zero, ENNReal.rpow_one]
  calc
    ∫⁻ ω, ENNReal.ofReal (dist (φbar (quotientInputRV X_rv ω)) (Y_rv ω) ^ (1 : ℝ)) ∂P
        ≤ ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂P := by
      refine lintegral_mono fun ω ↦ ?_
      rw [Real.rpow_one, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (OneHotTarget.dist_le_one _ _)
    _ = 1 := by rw [lintegral_const, measure_univ, mul_one]

section GapSectionVars

variable {Ω X : Type*} [MeasurableSpace Ω] [PseudoMetricSpace X]
  {M₂ : Set X} [MeasurableSpace M₂] [BorelSpace M₂]

/-- Extended-real population lower bound: for `1 ≤ p` and any measurable quotient regressor
`\overline{\phi}`, `distKernelESizePow P X_rv Y_rv p ^ (1 / p) ≤ 2 * genERisk P X_rv Y_rv φbar p`.
-/
theorem distKernelESizePow_rpow_le_two_mul_genERisk {Y : Type*} [MetricSpace Y]
    [MeasurableSpace Y] [StandardBorelSpace Y]
    (P : Measure Ω) [IsProbabilityMeasure P] {X_rv : Ω → M₂} {Y_rv : Ω → Y}
    {φbar : QuotientInput M₂ → Y} {p : ℝ}
    (hp : 1 ≤ p) (hdist_meas : Measurable fun q : Y × Y ↦ dist q.1 q.2 ^ p)
    (hX : Measurable X_rv) (hY : Measurable Y_rv) (hφbar : Measurable φbar) :
    distKernelESizePow P X_rv Y_rv p ^ (1 / p) ≤ 2 * genERisk P X_rv Y_rv φbar p := by
  have hΩ : Nonempty Ω := by
    by_contra! h
    have h1 := IsProbabilityMeasure.measure_univ (μ := P)
    rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at h1
    exact zero_ne_one h1
  have _ : Nonempty Y := Nonempty.map Y_rv hΩ
  have hp0 : 0 ≤ p := by linarith
  have hp_pos : 0 < p := by linarith
  set μX := P.map (quotientInputRV X_rv)
  set κ := condTargetKernel P X_rv Y_rv
  have hXbar : Measurable (quotientInputRV X_rv) := measurable_quotientInputRV hX
  have hcomp : μX ⊗ₘ κ = P.map (fun ω ↦ (quotientInputRV X_rv ω, Y_rv ω)) :=
    compProd_condTargetKernel_eq_map P hX hY
  have hmeas_single :
      Measurable fun q : QuotientInput M₂ × Y ↦ ENNReal.ofReal (dist (φbar q.1) q.2 ^ p) :=
    (hdist_meas.comp ((hφbar.comp measurable_fst).prodMk measurable_snd)).ennreal_ofReal
  have hpow_le :
      distKernelESizePow P X_rv Y_rv p ≤
        (2 : ℝ≥0∞) ^ p *
          ∫⁻ ω, ENNReal.ofReal (dist (φbar (quotientInputRV X_rv ω)) (Y_rv ω) ^ p) ∂P := by
    rw [distKernelESizePow_def]
    have hfiber : ∀ xbar : QuotientInput M₂,
        ∫⁻ yy : Y × Y, ENNReal.ofReal (dist yy.1 yy.2 ^ p) ∂((κ xbar).prod (κ xbar)) ≤
          (2 : ℝ≥0∞) ^ p *
            ∫⁻ y : Y, ENNReal.ofReal (dist (φbar xbar) y ^ p) ∂(κ xbar) := by
      intro xbar
      have hm_y : Measurable fun y : Y ↦ ENNReal.ofReal (dist (φbar xbar) y ^ p) :=
        hmeas_single.comp (measurable_const.prodMk measurable_id)
      have hpt : ∀ yy : Y × Y,
          ENNReal.ofReal (dist yy.1 yy.2 ^ p) ≤
            (2 : ℝ≥0∞) ^ (p - 1) *
              (ENNReal.ofReal (dist (φbar xbar) yy.1 ^ p) +
                ENNReal.ofReal (dist (φbar xbar) yy.2 ^ p)) := by
        intro yy
        have htri : dist yy.1 yy.2 ≤ dist (φbar xbar) yy.1 + dist (φbar xbar) yy.2 := by
          rw [dist_comm (φbar xbar) yy.1]
          exact dist_triangle yy.1 (φbar xbar) yy.2
        calc
          ENNReal.ofReal (dist yy.1 yy.2 ^ p)
              = ENNReal.ofReal (dist yy.1 yy.2) ^ p :=
            (ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp0).symm
          _ ≤ ENNReal.ofReal (dist (φbar xbar) yy.1 + dist (φbar xbar) yy.2) ^ p :=
            ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal htri) hp0
          _ = (ENNReal.ofReal (dist (φbar xbar) yy.1) +
                ENNReal.ofReal (dist (φbar xbar) yy.2)) ^ p := by
            rw [ENNReal.ofReal_add dist_nonneg dist_nonneg]
          _ ≤ (2 : ℝ≥0∞) ^ (p - 1) *
                (ENNReal.ofReal (dist (φbar xbar) yy.1) ^ p +
                  ENNReal.ofReal (dist (φbar xbar) yy.2) ^ p) :=
            ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp
          _ = (2 : ℝ≥0∞) ^ (p - 1) *
                (ENNReal.ofReal (dist (φbar xbar) yy.1 ^ p) +
                  ENNReal.ofReal (dist (φbar xbar) yy.2 ^ p)) := by
            rw [ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp0,
              ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp0]
      have hm1 : Measurable fun yy : Y × Y ↦ ENNReal.ofReal (dist (φbar xbar) yy.1 ^ p) :=
        hm_y.comp measurable_fst
      have hm2 : Measurable fun yy : Y × Y ↦ ENNReal.ofReal (dist (φbar xbar) yy.2 ^ p) :=
        hm_y.comp measurable_snd
      have hm12 : Measurable fun yy : Y × Y ↦
          ENNReal.ofReal (dist (φbar xbar) yy.1 ^ p) +
            ENNReal.ofReal (dist (φbar xbar) yy.2 ^ p) := by fun_prop
      calc
        ∫⁻ yy : Y × Y, ENNReal.ofReal (dist yy.1 yy.2 ^ p) ∂((κ xbar).prod (κ xbar))
            ≤ ∫⁻ yy : Y × Y, (2 : ℝ≥0∞) ^ (p - 1) *
                (ENNReal.ofReal (dist (φbar xbar) yy.1 ^ p) +
                  ENNReal.ofReal (dist (φbar xbar) yy.2 ^ p)) ∂((κ xbar).prod (κ xbar)) :=
          lintegral_mono hpt
        _ = (2 : ℝ≥0∞) ^ (p - 1) *
              ((∫⁻ yy : Y × Y, ENNReal.ofReal (dist (φbar xbar) yy.1 ^ p)
                  ∂((κ xbar).prod (κ xbar))) +
                (∫⁻ yy : Y × Y, ENNReal.ofReal (dist (φbar xbar) yy.2 ^ p)
                  ∂((κ xbar).prod (κ xbar)))) := by
          rw [lintegral_const_mul _ hm12, lintegral_add_left hm1]
        _ = (2 : ℝ≥0∞) ^ p *
              ∫⁻ y : Y, ENNReal.ofReal (dist (φbar xbar) y ^ p) ∂(κ xbar) := by
          have hl1 : ∫⁻ yy : Y × Y, ENNReal.ofReal (dist (φbar xbar) yy.1 ^ p)
              ∂((κ xbar).prod (κ xbar)) =
                ∫⁻ y : Y, ENNReal.ofReal (dist (φbar xbar) y ^ p) ∂(κ xbar) := by
            rw [lintegral_prod _ hm1.aemeasurable]; simp [lintegral_const]
          have hl2 : ∫⁻ yy : Y × Y, ENNReal.ofReal (dist (φbar xbar) yy.2 ^ p)
              ∂((κ xbar).prod (κ xbar)) =
                ∫⁻ y : Y, ENNReal.ofReal (dist (φbar xbar) y ^ p) ∂(κ xbar) := by
            rw [lintegral_prod _ hm2.aemeasurable]; simp [lintegral_const]
          have h2pow : (2 : ℝ≥0∞) ^ (p - 1) * 2 = (2 : ℝ≥0∞) ^ p := by
            conv_lhs => rhs; rw [← ENNReal.rpow_one 2]
            rw [← ENNReal.rpow_add (p - 1) 1 two_ne_zero ENNReal.ofNat_ne_top]
            ring_nf
          rw [hl1, hl2, ← two_mul, ← mul_assoc, h2pow]
    calc
      ∫⁻ xbar, ∫⁻ yy : Y × Y, ENNReal.ofReal (dist yy.1 yy.2 ^ p) ∂((κ xbar).prod (κ xbar)) ∂μX
          ≤ ∫⁻ xbar, (2 : ℝ≥0∞) ^ p *
              (∫⁻ y : Y, ENNReal.ofReal (dist (φbar xbar) y ^ p) ∂(κ xbar)) ∂μX :=
        lintegral_mono hfiber
      _ = (2 : ℝ≥0∞) ^ p *
            ∫⁻ xbar, (∫⁻ y : Y, ENNReal.ofReal (dist (φbar xbar) y ^ p) ∂(κ xbar)) ∂μX :=
        lintegral_const_mul _ hmeas_single.lintegral_kernel_prod_right'
      _ = (2 : ℝ≥0∞) ^ p *
            ∫⁻ ω, ENNReal.ofReal (dist (φbar (quotientInputRV X_rv ω)) (Y_rv ω) ^ p) ∂P := by
        rw [← Measure.lintegral_compProd hmeas_single, hcomp,
          lintegral_map hmeas_single (hXbar.prodMk hY)]
  calc
    distKernelESizePow P X_rv Y_rv p ^ (1 / p)
        ≤ ((2 : ℝ≥0∞) ^ p *
            ∫⁻ ω, ENNReal.ofReal (dist (φbar (quotientInputRV X_rv ω)) (Y_rv ω) ^ p) ∂P) ^
          (1 / p) :=
      ENNReal.rpow_le_rpow hpow_le (by positivity)
    _ = 2 * genERisk P X_rv Y_rv φbar p := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one, genERisk_def]

/-- Population lower bound: if `1 ≤ p` and `genERisk P X_rv Y_rv φbar p < ⊤`, then
`distKernelESizePow P X_rv Y_rv p < ⊤` and
`\frac{1}{2} \mathrm{Kersize}(\mathcal{D}_\mu, p) \le
\mathcal{L}(\mathcal{D}_\mu, \overline{\phi}, p)`. -/
theorem half_distKernelSize_le_genRisk {Y : Type*} [MetricSpace Y]
    [MeasurableSpace Y] [StandardBorelSpace Y]
    {P : Measure Ω} [IsProbabilityMeasure P] {X_rv : Ω → M₂} {Y_rv : Ω → Y}
    {φbar : QuotientInput M₂ → Y} {p : ℝ}
    (hp : 1 ≤ p) (hdist_meas : Measurable fun q : Y × Y ↦ dist q.1 q.2 ^ p)
    (hX : Measurable X_rv) (hY : Measurable Y_rv) (hφbar : Measurable φbar)
    (hfin : genERisk P X_rv Y_rv φbar p < ⊤) :
    distKernelESizePow P X_rv Y_rv p < ⊤ ∧
      (1 / 2 : ℝ) * distKernelSize P X_rv Y_rv p ≤ genRisk P X_rv Y_rv φbar p := by
  have herisk := distKernelESizePow_rpow_le_two_mul_genERisk P hp hdist_meas hX hY hφbar
  have hrhs_lt : 2 * genERisk P X_rv Y_rv φbar p < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofNat_lt_top hfin
  have hpow_lt : distKernelESizePow P X_rv Y_rv p < ⊤ :=
    (ENNReal.rpow_lt_top_iff_of_pos (by positivity : 0 < 1 / p)).mp (herisk.trans_lt hrhs_lt)
  refine ⟨hpow_lt, ?_⟩
  have hto := ENNReal.toReal_mono hrhs_lt.ne herisk
  rw [← ENNReal.toReal_rpow, ← distKernelSize_def, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ← genRisk_def] at hto
  linarith

/-- **Regression generalization gap**: if `1 ≤ p`, `\epsilon < \frac{1}{2}
\mathrm{Kersize}(\mathcal{D}_\mu, p)`, and `\phi = \overline{\phi} \circ q` has finite population
risk and empirical training error at most `\epsilon`, then
`0 < \frac{1}{2} \mathrm{Kersize}(\mathcal{D}_\mu, p) - \epsilon \le
\mathcal{L}(\mathcal{D}_\mu, \overline{\phi}, p) - \mathcal{L}(\mathcal{D}_M, \phi, p)`. -/
theorem regression_generalization_gap {Y : Type*} [MetricSpace Y] {M₁ : Set Y}
    [MeasurableSpace Y] [StandardBorelSpace Y]
    {P : Measure Ω} [IsProbabilityMeasure P] {X_rv : Ω → M₂} {Y_rv : Ω → Y}
    (D_M : Multiset (M₁ × M₂)) {φbar : QuotientInput M₂ → Y} {φ : M₂ → Y} {p ε : ℝ}
    (hp : 1 ≤ p) (hdist_meas : Measurable fun q : Y × Y ↦ dist q.1 q.2 ^ p)
    (hX : Measurable X_rv) (hY : Measurable Y_rv) (hφbar : Measurable φbar)
    (hφ : φ = φbar ∘ quotientInputMap M₂)
    (hfin : genERisk P X_rv Y_rv φbar p < ⊤)
    (hε_lt : ε < (1 / 2 : ℝ) * distKernelSize P X_rv Y_rv p)
    (hemp : empiricalError D_M (singletonPred φ) p ≤ ε) :
    0 < (1 / 2 : ℝ) * distKernelSize P X_rv Y_rv p - ε ∧
      (1 / 2 : ℝ) * distKernelSize P X_rv Y_rv p - ε ≤
        genRisk P X_rv Y_rv φbar p - empiricalError D_M (singletonPred φ) p := by
  subst hφ
  have hpop := (half_distKernelSize_le_genRisk hp hdist_meas hX hY hφbar hfin).2
  exact ⟨by linarith, by linarith⟩

/-- Sharpened Euclidean `p = 2` population lower bound under only `genERisk P X_rv Y_rv φbar 2 < ⊤`
(without assuming `\mathbb{E}\|Y\|_2^2 < \infty`):
`\frac{1}{\sqrt{2}} \mathrm{Kersize}(\mathcal{D}_\mu, 2) \le
\mathcal{L}(\mathcal{D}_\mu, \overline{\phi}, 2)`. -/
theorem inv_sqrt_two_mul_distKernelSize_le_genRisk {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X_rv : Ω → M₂} {Y_rv : Ω → EuclideanSpace ℝ (Fin d)}
    {φbar : QuotientInput M₂ → EuclideanSpace ℝ (Fin d)}
    (hX : Measurable X_rv) (hY : Measurable Y_rv) (hφbar : Measurable φbar)
    (hfin : genERisk P X_rv Y_rv φbar 2 < ⊤) :
    distKernelESizePow P X_rv Y_rv 2 < ⊤ ∧
      (1 / Real.sqrt 2) * distKernelSize P X_rv Y_rv 2 ≤ genRisk P X_rv Y_rv φbar 2 := by
  have hXbar : Measurable (quotientInputRV X_rv) := measurable_quotientInputRV hX
  have hcomp := compProd_condTargetKernel_eq_map P hX hY
  have hint := (genERisk_two_lt_top_iff P hX hY hφbar).mp hfin
  rcases disintegrate_sq_sub hX hY hφbar hint with ⟨hfiber, _, _⟩
  have hpow_le :
      distKernelESizePow P X_rv Y_rv 2 ≤
        2 * ∫⁻ ω, ENNReal.ofReal (dist (φbar (quotientInputRV X_rv ω)) (Y_rv ω) ^ (2 : ℝ)) ∂P := by
    rw [distKernelESizePow_def]
    have hae : ∀ᵐ xbar ∂P.map (quotientInputRV X_rv),
        (∫⁻ yy, ENNReal.ofReal (dist yy.1 yy.2 ^ (2 : ℝ))
            ∂((condTargetKernel P X_rv Y_rv xbar).prod (condTargetKernel P X_rv Y_rv xbar))) ≤
          2 * ∫⁻ y, ENNReal.ofReal (dist (φbar xbar) y ^ (2 : ℝ))
            ∂condTargetKernel P X_rv Y_rv xbar := by
      filter_upwards [hfiber] with xbar hxbar
      rw [fiber_lintegral_prod_dist_sq (condTargetKernel P X_rv Y_rv xbar) (φbar xbar) hxbar]
      have hu_meas :
          AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin d) ↦ y - φbar xbar)
            (condTargetKernel P X_rv Y_rv xbar) :=
        (by fun_prop : Measurable fun y : EuclideanSpace ℝ (Fin d) ↦
          y - φbar xbar).aestronglyMeasurable
      have hpyth := fiber_pythagorean_sq (ν := condTargetKernel P X_rv Y_rv xbar) hu_meas hxbar 0
      simp only [sub_zero] at hpyth
      have hle_int :
          2 * ∫ y, ‖(y - φbar xbar) - ∫ z, (z - φbar xbar) ∂condTargetKernel P X_rv Y_rv xbar‖ ^ 2
              ∂condTargetKernel P X_rv Y_rv xbar ≤
            2 * ∫ y, ‖y - φbar xbar‖ ^ 2 ∂condTargetKernel P X_rv Y_rv xbar := by
        linarith [sq_nonneg ‖∫ z, (z - φbar xbar) ∂condTargetKernel P X_rv Y_rv xbar‖]
      have heq_y :
          (fun y : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (dist (φbar xbar) y ^ (2 : ℝ))) =
            fun y ↦ ENNReal.ofReal (‖y - φbar xbar‖ ^ 2) := by
        ext y; rw [Real.rpow_two, dist_comm, dist_eq_norm]
      rw [heq_y, ← ofReal_integral_eq_lintegral_ofReal hxbar
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
      have hmul2 : ∀ r : ℝ, ENNReal.ofReal (2 * r) = 2 * ENNReal.ofReal r := fun r ↦ by
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
      rw [← hmul2]
      exact ENNReal.ofReal_le_ofReal hle_int
    have hmeas_single :
        Measurable fun q : QuotientInput M₂ × EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal (dist (φbar q.1) q.2 ^ (2 : ℝ)) :=
      (((hφbar.comp measurable_fst).dist measurable_snd).pow_const (2 : ℝ)).ennreal_ofReal
    calc
      ∫⁻ xbar, ∫⁻ yy, ENNReal.ofReal (dist yy.1 yy.2 ^ (2 : ℝ))
          ∂((condTargetKernel P X_rv Y_rv xbar).prod (condTargetKernel P X_rv Y_rv xbar))
          ∂P.map (quotientInputRV X_rv)
          ≤ ∫⁻ xbar, 2 * ∫⁻ y, ENNReal.ofReal (dist (φbar xbar) y ^ (2 : ℝ))
              ∂condTargetKernel P X_rv Y_rv xbar ∂P.map (quotientInputRV X_rv) :=
        lintegral_mono_ae hae
      _ = 2 * ∫⁻ xbar, ∫⁻ y, ENNReal.ofReal (dist (φbar xbar) y ^ (2 : ℝ))
            ∂condTargetKernel P X_rv Y_rv xbar ∂P.map (quotientInputRV X_rv) :=
        lintegral_const_mul _ hmeas_single.lintegral_kernel_prod_right'
      _ = 2 * ∫⁻ ω,
            ENNReal.ofReal (dist (φbar (quotientInputRV X_rv ω)) (Y_rv ω) ^ (2 : ℝ)) ∂P := by
        rw [← Measure.lintegral_compProd hmeas_single, hcomp,
          lintegral_map hmeas_single (hXbar.prodMk hY)]
  have hrpow_le :
      distKernelESizePow P X_rv Y_rv 2 ^ (1 / (2 : ℝ)) ≤
        (2 : ℝ≥0∞) ^ (1 / (2 : ℝ)) * genERisk P X_rv Y_rv φbar 2 := by
    calc
      distKernelESizePow P X_rv Y_rv 2 ^ (1 / (2 : ℝ))
          ≤ (2 * ∫⁻ ω, ENNReal.ofReal
              (dist (φbar (quotientInputRV X_rv ω)) (Y_rv ω) ^ (2 : ℝ)) ∂P) ^ (1 / (2 : ℝ)) :=
        ENNReal.rpow_le_rpow hpow_le (by positivity)
      _ = (2 : ℝ≥0∞) ^ (1 / (2 : ℝ)) * genERisk P X_rv Y_rv φbar 2 := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), genERisk_def]
  have h2_lt : (2 : ℝ≥0∞) ^ (1 / (2 : ℝ)) < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofNat_ne_top
  have hrhs_lt : (2 : ℝ≥0∞) ^ (1 / (2 : ℝ)) * genERisk P X_rv Y_rv φbar 2 < ⊤ :=
    ENNReal.mul_lt_top h2_lt hfin
  have hpow_lt : distKernelESizePow P X_rv Y_rv 2 < ⊤ :=
    (ENNReal.rpow_lt_top_iff_of_pos (by positivity : (0 : ℝ) < 1 / 2)).mp
      (hrpow_le.trans_lt hrhs_lt)
  refine ⟨hpow_lt, ?_⟩
  have hto := ENNReal.toReal_mono hrhs_lt.ne hrpow_le
  rw [← ENNReal.toReal_rpow, ← distKernelSize_def, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow, ← genRisk_def] at hto
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  exact (div_le_iff₀' hsqrt_pos).mpr hto |>.trans_eq' (by ring)

/-- **Euclidean `p = 2` generalization gap**: for `Y = \mathbb{R}^d` with Euclidean loss (`p = 2`),
if `\mathrm{Kersize}(\mathcal{D}_\mu, 2) > \sqrt{2}\,\epsilon` and
`\mathcal{L}(\mathcal{D}_M, \phi, 2) \le \epsilon`, then
`0 < \frac{1}{\sqrt{2}} \mathrm{Kersize}(\mathcal{D}_\mu, 2) - \epsilon \le
\mathcal{L}(\mathcal{D}_\mu, \overline{\phi}, 2) - \mathcal{L}(\mathcal{D}_M, \phi, 2)`. -/
theorem euclidean_generalization_gap {d : ℕ} {M₁ : Set (EuclideanSpace ℝ (Fin d))}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X_rv : Ω → M₂} {Y_rv : Ω → EuclideanSpace ℝ (Fin d)}
    (D_M : Multiset (M₁ × M₂))
    {φbar : QuotientInput M₂ → EuclideanSpace ℝ (Fin d)}
    {φ : M₂ → EuclideanSpace ℝ (Fin d)} {ε : ℝ}
    (hX : Measurable X_rv) (hY : Measurable Y_rv) (hφbar : Measurable φbar)
    (hφ : φ = φbar ∘ quotientInputMap M₂)
    (hfin : genERisk P X_rv Y_rv φbar 2 < ⊤)
    (hε_lt : Real.sqrt 2 * ε < distKernelSize P X_rv Y_rv 2)
    (hemp : empiricalError D_M (singletonPred φ) 2 ≤ ε) :
    0 < (1 / Real.sqrt 2) * distKernelSize P X_rv Y_rv 2 - ε ∧
      (1 / Real.sqrt 2) * distKernelSize P X_rv Y_rv 2 - ε ≤
        genRisk P X_rv Y_rv φbar 2 - empiricalError D_M (singletonPred φ) 2 := by
  subst hφ
  have hpop := (inv_sqrt_two_mul_distKernelSize_le_genRisk hX hY hφbar hfin).2
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hgap_pos : ε < (1 / Real.sqrt 2) * distKernelSize P X_rv Y_rv 2 := by
    have := (lt_div_iff₀' hsqrt_pos).mpr hε_lt
    linarith [show distKernelSize P X_rv Y_rv 2 / Real.sqrt 2 =
      (1 / Real.sqrt 2) * distKernelSize P X_rv Y_rv 2 by ring]
  exact ⟨by linarith, by linarith⟩

/-- Generalized classification accuracy equals `1 - genRisk P X_rv Y_rv φbar 1`. -/
theorem genAccuracy_eq_one_sub_genRisk {C : ℕ} (P : Measure Ω)
    {X_rv : Ω → M₂} {Y_rv : Ω → OneHotTarget C}
    {φbar : QuotientInput M₂ → OneHotTarget C}
    (hX : Measurable X_rv) (hY : Measurable Y_rv) (hφbar : Measurable φbar) :
    genAccuracy P X_rv Y_rv φbar = 1 - genRisk P X_rv Y_rv φbar 1 := by
  have hdist_meas : Measurable fun q : OneHotTarget C × OneHotTarget C ↦ dist q.1 q.2 :=
    (continuous_of_discreteTopology :
      Continuous fun q : OneHotTarget C × OneHotTarget C ↦ dist q.1 q.2).measurable
  have hmeas : Measurable fun ω ↦ dist (φbar (quotientInputRV X_rv ω)) (Y_rv ω) :=
    hdist_meas.comp ((hφbar.comp (measurable_quotientInputRV hX)).prodMk hY)
  rw [genAccuracy_def, genRisk_def, genERisk_def, div_self one_ne_zero, ENNReal.rpow_one,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ dist_nonneg)
      hmeas.aestronglyMeasurable]
  simp_rw [Real.rpow_one]

/-- Population classification accuracy upper bound: for any measurable quotient classifier,
`\mathrm{Acc}(\mathcal{D}_\mu, \overline{\phi}) \le
1 - \frac{1}{2} \mathrm{Kersize}(\mathcal{D}_\mu, 1)`. -/
theorem genAccuracy_le_one_sub_half_distKernelSize {C : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P]
    {X_rv : Ω → M₂} {Y_rv : Ω → OneHotTarget C}
    {φbar : QuotientInput M₂ → OneHotTarget C}
    (hX : Measurable X_rv) (hY : Measurable Y_rv) (hφbar : Measurable φbar) :
    genAccuracy P X_rv Y_rv φbar ≤ 1 - (1 / 2 : ℝ) * distKernelSize P X_rv Y_rv 1 := by
  have hdist_meas :
      Measurable fun q : OneHotTarget C × OneHotTarget C ↦ dist q.1 q.2 ^ (1 : ℝ) :=
    (continuous_of_discreteTopology :
      Continuous fun q : OneHotTarget C × OneHotTarget C ↦ dist q.1 q.2 ^ (1 : ℝ)).measurable
  have hfin : genERisk P X_rv Y_rv φbar 1 < ⊤ :=
    (genERisk_oneHotTarget_le_one P X_rv Y_rv φbar).trans_lt ENNReal.one_lt_top
  have hpop := (half_distKernelSize_le_genRisk (P := P) le_rfl hdist_meas hX hY hφbar hfin).2
  rw [genAccuracy_eq_one_sub_genRisk P hX hY hφbar]
  linarith

/-- **Classification generalization gap**: on the finite one-hot target space `OneHotTarget C`,
if `\epsilon < \frac{1}{2} \mathrm{Kersize}(\mathcal{D}_\mu, 1)` and a measurable quotient
classifier `\phi = \overline{\phi} \circ q` achieves `\mathrm{Acc}(\mathcal{D}_M, \phi) \ge
1 - \epsilon`, then `0 < \frac{1}{2} \mathrm{Kersize}(\mathcal{D}_\mu, 1) - \epsilon \le
\mathrm{Acc}(\mathcal{D}_M, \phi) - \mathrm{Acc}(\mathcal{D}_\mu, \overline{\phi})`. -/
theorem classification_generalization_gap {C : ℕ} {M₁ : Set (OneHotTarget C)}
    (P : Measure Ω) [IsProbabilityMeasure P]
    {X_rv : Ω → M₂} {Y_rv : Ω → OneHotTarget C}
    (D_M : Multiset (M₁ × M₂))
    {φbar : QuotientInput M₂ → OneHotTarget C}
    {φ : M₂ → OneHotTarget C} {ε : ℝ}
    (hX : Measurable X_rv) (hY : Measurable Y_rv) (hφbar : Measurable φbar)
    (hφ : φ = φbar ∘ quotientInputMap M₂)
    (hε_lt : ε < (1 / 2 : ℝ) * distKernelSize P X_rv Y_rv 1)
    (hemp : 1 - ε ≤ empiricalAccuracy D_M (singletonPred φ)) :
    0 < (1 / 2 : ℝ) * distKernelSize P X_rv Y_rv 1 - ε ∧
      (1 / 2 : ℝ) * distKernelSize P X_rv Y_rv 1 - ε ≤
        empiricalAccuracy D_M (singletonPred φ) - genAccuracy P X_rv Y_rv φbar := by
  subst hφ
  have hpop := genAccuracy_le_one_sub_half_distKernelSize P hX hY hφbar
  exact ⟨by linarith, by linarith⟩

end GapSectionVars

end GeneralizationGaps

end Papers.arxiv_2610_22564

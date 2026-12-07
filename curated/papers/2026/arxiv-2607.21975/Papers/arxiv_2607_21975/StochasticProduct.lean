module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ru Wang, Chengchang Liu, John C. S. Lui,
   "On the Convergence of Stochastic Low-Rank Adaptation", arXiv:2607.21975 (v1),
   https://arxiv.org/abs/2607.21975v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Countably Infinite i.i.d. Stochastic Sequences and Step-Conditioning Lemmas

This module constructs the canonical countably infinite i.i.d. product probability measure
`iidProductMeasure μ₀` on sample trajectories `ω : ℕ → Ξ` and establishes the foundational
stochastic-process identities required for non-asymptotic and asymptotic convergence analysis of
stochastic gradient methods:

1. **Prefix projections**: `pastSamples t ω : Fin t → Ξ` extracting `(ω 0, …, ω (t - 1))`.
2. **One-step Fubini disintegration**: `integral_step_iidProduct`, `lintegral_step_iidProduct`,
   and `lintegral_eq_top_of_ae_lintegral_step_eq_top`, decomposing step-`t` expectations into an
   outer expectation over `pastSamples t ω` and an inner expectation over `ω t ~ μ₀`.
3. **Martingale-difference orthogonality**: `integral_inner_step_eq_zero`,
   `integral_norm_sum_sq_eq_sum_integral_norm_sq`, and `integral_norm_le_sqrt_integral_norm_sq`
   in real Hilbert spaces.
4. **Uniform iterate selection**: `uniformIterateMeasure` and `integral_uniformIterateMeasure`
   for random stopping/output indices drawn uniformly from `Fin T`.

All results are proved under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2607_21975

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace

section InfiniteIID

/-- The finite prefix `(ω 0, …, ω (t - 1))` of the first `t` samples in a trajectory `ω : ℕ → Ξ`. -/
def pastSamples {Ξ : Type*} (t : ℕ) (ω : ℕ → Ξ) : Fin t → Ξ :=
  fun s ↦ ω s.1

@[simp, grind =]
theorem pastSamples_apply {Ξ : Type*} (t : ℕ) (ω : ℕ → Ξ) (s : Fin t) :
    pastSamples t ω s = ω s.1 :=
  rfl

variable {Ξ : Type*} [MeasurableSpace Ξ]

/-- The countably infinite i.i.d. product probability measure on `ℕ → Ξ` with identical marginal
`μ₀`. -/
noncomputable def iidProductMeasure (μ₀ : Measure Ξ) : Measure (ℕ → Ξ) :=
  Measure.infinitePi (fun _ : ℕ ↦ μ₀)

theorem iidProductMeasure_def (μ₀ : Measure Ξ) :
    iidProductMeasure μ₀ = Measure.infinitePi (fun _ : ℕ ↦ μ₀) :=
  rfl

instance instIsProbabilityMeasureIidProductMeasure (μ₀ : Measure Ξ) [IsProbabilityMeasure μ₀] :
    IsProbabilityMeasure (iidProductMeasure μ₀) := by
  rw [iidProductMeasure_def]
  infer_instance

@[fun_prop]
theorem measurable_pastSamples (t : ℕ) :
    Measurable (pastSamples (Ξ := Ξ) t) :=
  measurable_pi_iff.mpr fun s ↦ measurable_pi_apply s.1

/-! ### One-Step Conditioning Fubini Identities -/

private def rangeEquivFin (t : ℕ) : Fin (t + 1) ≃ Finset.range (t + 1) where
  toFun k := ⟨k.1, Finset.mem_range.mpr k.2⟩
  invFun x := ⟨x.1, Finset.mem_range.mp x.2⟩
  left_inv k := by ext; rfl
  right_inv x := by ext; rfl

private noncomputable def stepEquiv (t : ℕ) :
    (Finset.range (t + 1) → Ξ) ≃ᵐ (Fin t → Ξ) × Ξ :=
  ((MeasurableEquiv.piCongrLeft (fun _ : Finset.range (t + 1) ↦ Ξ) (rangeEquivFin t)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t + 1) ↦ Ξ) (Fin.last t))).trans
    MeasurableEquiv.prodComm

private theorem stepEquiv_restrict_apply (t : ℕ) (ω : ℕ → Ξ) :
    stepEquiv t ((Finset.range (t + 1)).restrict ω) = (pastSamples t ω, ω t) := by
  ext s
  · simp [stepEquiv, rangeEquivFin]
    rfl
  · simp [stepEquiv, rangeEquivFin]
    rfl

private theorem measurePreserving_stepEquiv (μ₀ : Measure Ξ) [IsProbabilityMeasure μ₀] (t : ℕ) :
    MeasurePreserving (stepEquiv t)
      (Measure.pi fun _ : Finset.range (t + 1) ↦ μ₀)
      ((Measure.pi fun _ : Fin t ↦ μ₀).prod μ₀) := by
  have h1 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Finset.range (t + 1) ↦ Ξ) (rangeEquivFin t)).symm
      (Measure.pi fun _ : Finset.range (t + 1) ↦ μ₀)
      (Measure.pi fun _ : Fin (t + 1) ↦ μ₀) :=
    (measurePreserving_piCongrLeft (fun _ : Finset.range (t + 1) ↦ μ₀) (rangeEquivFin t)).symm
  have h2 : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t + 1) ↦ Ξ) (Fin.last t))
      (Measure.pi fun _ : Fin (t + 1) ↦ μ₀)
      (μ₀.prod (Measure.pi fun _ : Fin t ↦ μ₀)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (t + 1) ↦ μ₀) (Fin.last t)
  exact (h1.trans h2).trans Measure.measurePreserving_swap

/-- Projecting `iidProductMeasure μ₀` onto the first `t` coordinates preserves measure. -/
theorem measurePreserving_pastSamples (μ₀ : Measure Ξ) [IsProbabilityMeasure μ₀] (t : ℕ) :
    MeasurePreserving (pastSamples t) (iidProductMeasure μ₀) (Measure.pi fun _ : Fin t ↦ μ₀) where
  measurable := measurable_pastSamples t
  map_eq := by
    have hcomp : pastSamples (Ξ := Ξ) t =
        Prod.fst ∘ (stepEquiv t) ∘ (Finset.range (t + 1)).restrict := by
      ext ω s
      simp [stepEquiv, rangeEquivFin]
      rfl
    have hfst : Measure.map Prod.fst ((Measure.pi fun _ : Fin t ↦ μ₀).prod μ₀) =
        Measure.pi fun _ : Fin t ↦ μ₀ :=
      (measurePreserving_fst (μ := Measure.pi fun _ : Fin t ↦ μ₀) (ν := μ₀)).map_eq
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
      ← Measure.map_map (by fun_prop) (by fun_prop), iidProductMeasure_def,
      Measure.infinitePi_map_restrict, (measurePreserving_stepEquiv μ₀ t).map_eq, hfst]

/-- Almost-sure properties on `Fin t → Ξ` pull back to `pastSamples t ω` under
`iidProductMeasure μ₀`. -/
theorem ae_past_of_ae_pi (μ₀ : Measure Ξ) [IsProbabilityMeasure μ₀] (t : ℕ)
    {P : (Fin t → Ξ) → Prop} (hP : ∀ᵐ p ∂Measure.pi (fun _ : Fin t ↦ μ₀), P p) :
    ∀ᵐ ω ∂iidProductMeasure μ₀, P (pastSamples t ω) :=
  (measurePreserving_pastSamples μ₀ t).quasiMeasurePreserving.ae hP

/-- Pullback of integrability along `pastSamples t` from `Measure.pi (fun _ : Fin t ↦ μ₀)` to
`iidProductMeasure μ₀`. -/
theorem integrable_comp_pastSamples (μ₀ : Measure Ξ) [IsProbabilityMeasure μ₀] (t : ℕ)
    {E : Type*} [NormedAddCommGroup E] {f : (Fin t → Ξ) → E}
    (hf : Integrable f (Measure.pi fun _ : Fin t ↦ μ₀)) :
    Integrable (fun ω ↦ f (pastSamples t ω)) (iidProductMeasure μ₀) :=
  (measurePreserving_pastSamples μ₀ t).integrable_comp_of_integrable hf

/-- Pullback of step-`(t + 1)` product integrability to `iidProductMeasure μ₀`. -/
theorem integrable_step_iidProduct (μ₀ : Measure Ξ) [IsProbabilityMeasure μ₀] (t : ℕ)
    {E : Type*} [NormedAddCommGroup E] {Φ : (Fin t → Ξ) → Ξ → E}
    (hΦ : Integrable (Function.uncurry Φ) ((Measure.pi fun _ : Fin t ↦ μ₀).prod μ₀)) :
    Integrable (fun ω ↦ Φ (pastSamples t ω) (ω t)) (iidProductMeasure μ₀) := by
  have hcomp : Integrable ((Function.uncurry Φ) ∘ stepEquiv t)
      (Measure.pi fun _ : Finset.range (t + 1) ↦ μ₀) :=
    (measurePreserving_stepEquiv μ₀ t).integrable_comp_of_integrable hΦ
  have hmp_rest : MeasurePreserving ((Finset.range (t + 1)).restrict :
      (ℕ → Ξ) → (Finset.range (t + 1) → Ξ))
      (Measure.infinitePi fun _ : ℕ ↦ μ₀)
      (Measure.pi fun _ : Finset.range (t + 1) ↦ μ₀) :=
    ⟨Finset.measurable_restrict (X := fun _ : ℕ ↦ Ξ) (Finset.range (t + 1)),
      Measure.infinitePi_map_restrict _⟩
  have hrest : Integrable
      (((Function.uncurry Φ) ∘ stepEquiv t) ∘ (Finset.range (t + 1)).restrict)
      (Measure.infinitePi fun _ : ℕ ↦ μ₀) :=
    hmp_rest.integrable_comp_of_integrable hcomp
  have heq : (((Function.uncurry Φ) ∘ stepEquiv t) ∘ (Finset.range (t + 1)).restrict) =
      fun ω ↦ Φ (pastSamples t ω) (ω t) := by
    ext ω
    simp only [Function.comp_apply, stepEquiv_restrict_apply, Function.uncurry_apply_pair]
  rwa [iidProductMeasure_def, ← heq]

/-- One-step Fubini disintegration for Bochner integrals on `iidProductMeasure μ₀`: conditioning on
`pastSamples t ω` integrates out the independent sample `ω t` against `μ₀`. -/
theorem integral_step_iidProduct (μ₀ : Measure Ξ) [IsProbabilityMeasure μ₀] (t : ℕ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : (Fin t → Ξ) → Ξ → E}
    (hΦ : Integrable (Function.uncurry Φ) ((Measure.pi fun _ : Fin t ↦ μ₀).prod μ₀)) :
    ∫ ω, Φ (pastSamples t ω) (ω t) ∂iidProductMeasure μ₀ =
      ∫ p, (∫ ξ, Φ p ξ ∂μ₀) ∂Measure.pi (fun _ : Fin t ↦ μ₀) := by
  have hmp := measurePreserving_stepEquiv μ₀ t
  have hcomp : AEStronglyMeasurable ((Function.uncurry Φ) ∘ stepEquiv t)
      (Measure.pi fun _ : Finset.range (t + 1) ↦ μ₀) :=
    hΦ.aestronglyMeasurable.comp_measurePreserving hmp
  calc
    ∫ ω, Φ (pastSamples t ω) (ω t) ∂iidProductMeasure μ₀
      = ∫ ω, ((Function.uncurry Φ) ∘ stepEquiv t) ((Finset.range (t + 1)).restrict ω)
          ∂Measure.infinitePi (fun _ : ℕ ↦ μ₀) := by
        simp only [iidProductMeasure_def, Function.comp_apply, stepEquiv_restrict_apply,
          Function.uncurry_apply_pair]
    _ = ∫ y, ((Function.uncurry Φ) ∘ stepEquiv t) y
          ∂Measure.pi (fun _ : Finset.range (t + 1) ↦ μ₀) :=
        integral_restrict_infinitePi (fun _ : ℕ ↦ μ₀) hcomp
    _ = ∫ q, Function.uncurry Φ q ∂((Measure.pi fun _ : Fin t ↦ μ₀).prod μ₀) :=
        hmp.integral_comp' (Function.uncurry Φ)
    _ = ∫ p, (∫ ξ, Φ p ξ ∂μ₀) ∂Measure.pi (fun _ : Fin t ↦ μ₀) :=
        integral_prod (Function.uncurry Φ) hΦ

/-- One-step Tonelli disintegration for `ℝ≥0∞`-valued Lebesgue integrals on
`iidProductMeasure μ₀`. -/
theorem lintegral_step_iidProduct (μ₀ : Measure Ξ) [IsProbabilityMeasure μ₀] (t : ℕ)
    {Φ : (Fin t → Ξ) → Ξ → ℝ≥0∞} (hΦ : Measurable (Function.uncurry Φ)) :
    ∫⁻ ω, Φ (pastSamples t ω) (ω t) ∂iidProductMeasure μ₀ =
      ∫⁻ p, (∫⁻ ξ, Φ p ξ ∂μ₀) ∂Measure.pi (fun _ : Fin t ↦ μ₀) := by
  have hmp := measurePreserving_stepEquiv μ₀ t
  calc
    ∫⁻ ω, Φ (pastSamples t ω) (ω t) ∂iidProductMeasure μ₀
      = ∫⁻ ω, ((Function.uncurry Φ) ∘ stepEquiv t) ((Finset.range (t + 1)).restrict ω)
          ∂Measure.infinitePi (fun _ : ℕ ↦ μ₀) := by
        simp only [iidProductMeasure_def, Function.comp_apply, stepEquiv_restrict_apply,
          Function.uncurry_apply_pair]
    _ = ∫⁻ y, ((Function.uncurry Φ) ∘ stepEquiv t) y
          ∂Measure.pi (fun _ : Finset.range (t + 1) ↦ μ₀) :=
        lintegral_restrict_infinitePi (fun _ : ℕ ↦ μ₀) (hΦ.comp (stepEquiv t).measurable)
    _ = ∫⁻ q, Function.uncurry Φ q ∂((Measure.pi fun _ : Fin t ↦ μ₀).prod μ₀) :=
        hmp.lintegral_comp_emb (stepEquiv t).measurableEmbedding (Function.uncurry Φ)
    _ = ∫⁻ p, (∫⁻ ξ, Φ p ξ ∂μ₀) ∂Measure.pi (fun _ : Fin t ↦ μ₀) :=
        lintegral_prod (Function.uncurry Φ) hΦ.aemeasurable

/-- If the conditional `ℝ≥0∞`-integral over step `t` equals `⊤` for almost every prefix `p`, then
the full trajectory integral over `iidProductMeasure μ₀` equals `⊤`. -/
theorem lintegral_eq_top_of_ae_lintegral_step_eq_top (μ₀ : Measure Ξ) [IsProbabilityMeasure μ₀]
    (t : ℕ) {Φ : (Fin t → Ξ) → Ξ → ℝ≥0∞} (hΦ : Measurable (Function.uncurry Φ))
    (htop : ∀ᵐ p ∂Measure.pi (fun _ : Fin t ↦ μ₀), ∫⁻ ξ, Φ p ξ ∂μ₀ = ⊤) :
    ∫⁻ ω, Φ (pastSamples t ω) (ω t) ∂iidProductMeasure μ₀ = ⊤ := by
  rw [lintegral_step_iidProduct μ₀ t hΦ, lintegral_congr_ae htop, lintegral_const,
    measure_univ, mul_one]

/-! ### Martingale-Difference Inner-Product Orthogonality and Second-Moment Sums -/

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- On a probability space, square-integrability of norms implies Bochner integrability. -/
theorem integrable_of_integrable_norm_sq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : Ω → E}
    (hXm : AEStronglyMeasurable X μ) (hX2 : Integrable (fun ω ↦ ‖X ω‖ ^ 2) μ) :
    Integrable X μ := by
  refine ((integrable_const (1 : ℝ)).add hX2).mono' hXm (ae_of_all _ fun ω ↦ ?_)
  dsimp only [Pi.add_apply]
  have hsq : 0 ≤ (‖X ω‖ - 1) ^ 2 := sq_nonneg _
  nlinarith [norm_nonneg (X ω)]

omit [CompleteSpace E] in
private theorem integrable_inner_prod_step (μ₀ : Measure Ξ) [IsProbabilityMeasure μ₀] (t : ℕ)
    {Y : (Fin t → Ξ) → E} {Z : (Fin t → Ξ) → Ξ → E}
    (hYm : AEStronglyMeasurable Y (Measure.pi fun _ : Fin t ↦ μ₀))
    (hZm : AEStronglyMeasurable (Function.uncurry Z) ((Measure.pi fun _ : Fin t ↦ μ₀).prod μ₀))
    (hY2 : Integrable (fun p ↦ ‖Y p‖ ^ 2) (Measure.pi fun _ : Fin t ↦ μ₀))
    (hZ2 : Integrable (fun q : (Fin t → Ξ) × Ξ ↦ ‖Z q.1 q.2‖ ^ 2)
      ((Measure.pi fun _ : Fin t ↦ μ₀).prod μ₀)) :
    Integrable (fun q : (Fin t → Ξ) × Ξ ↦ ⟪Y q.1, Z q.1 q.2⟫_ℝ)
      ((Measure.pi fun _ : Fin t ↦ μ₀).prod μ₀) := by
  let ν := (Measure.pi fun _ : Fin t ↦ μ₀).prod μ₀
  have hY2' : Integrable (fun q : (Fin t → Ξ) × Ξ ↦ ‖Y q.1‖ ^ 2) ν :=
    measurePreserving_fst.integrable_comp_of_integrable hY2
  have hm : AEStronglyMeasurable (fun q : (Fin t → Ξ) × Ξ ↦ ⟪Y q.1, Z q.1 q.2⟫_ℝ) ν :=
    (hYm.comp_measurePreserving measurePreserving_fst).inner hZm
  refine (hY2'.add hZ2).mono' hm (ae_of_all _ fun q ↦ ?_)
  dsimp only [Pi.add_apply]
  have hcs : ‖⟪Y q.1, Z q.1 q.2⟫_ℝ‖ ≤ ‖Y q.1‖ * ‖Z q.1 q.2‖ := by
    rw [Real.norm_eq_abs]
    exact abs_real_inner_le_norm (Y q.1) (Z q.1 q.2)
  have hamgm : 0 ≤ (‖Y q.1‖ - ‖Z q.1 q.2‖) ^ 2 := sq_nonneg _
  nlinarith

omit [CompleteSpace E] in
/-- Integrability of the inner product `⟪Y (pastSamples t ω), Z (pastSamples t ω) (ω t)⟫_ℝ`
under square-integrability of `Y` and `Z`. -/
theorem integrable_inner_step (μ₀ : Measure Ξ) [IsProbabilityMeasure μ₀] (t : ℕ)
    {Y : (Fin t → Ξ) → E} {Z : (Fin t → Ξ) → Ξ → E}
    (hYm : AEStronglyMeasurable Y (Measure.pi fun _ : Fin t ↦ μ₀))
    (hZm : AEStronglyMeasurable (Function.uncurry Z) ((Measure.pi fun _ : Fin t ↦ μ₀).prod μ₀))
    (hY2 : Integrable (fun p ↦ ‖Y p‖ ^ 2) (Measure.pi fun _ : Fin t ↦ μ₀))
    (hZ2 : Integrable (fun q : (Fin t → Ξ) × Ξ ↦ ‖Z q.1 q.2‖ ^ 2)
      ((Measure.pi fun _ : Fin t ↦ μ₀).prod μ₀)) :
    Integrable (fun ω ↦ ⟪Y (pastSamples t ω), Z (pastSamples t ω) (ω t)⟫_ℝ)
      (iidProductMeasure μ₀) :=
  integrable_step_iidProduct μ₀ t (Φ := fun p ξ ↦ ⟪Y p, Z p ξ⟫_ℝ)
    (integrable_inner_prod_step μ₀ t hYm hZm hY2 hZ2)

/-- Martingale-difference orthogonality: if `Z p` has conditional mean zero under `μ₀`, then
`⟪Y (pastSamples t ω), Z (pastSamples t ω) (ω t)⟫_ℝ` has zero expectation under
`iidProductMeasure μ₀`. -/
theorem integral_inner_step_eq_zero (μ₀ : Measure Ξ) [IsProbabilityMeasure μ₀] (t : ℕ)
    {Y : (Fin t → Ξ) → E} {Z : (Fin t → Ξ) → Ξ → E}
    (hYm : AEStronglyMeasurable Y (Measure.pi fun _ : Fin t ↦ μ₀))
    (hZm : AEStronglyMeasurable (Function.uncurry Z) ((Measure.pi fun _ : Fin t ↦ μ₀).prod μ₀))
    (hY2 : Integrable (fun p ↦ ‖Y p‖ ^ 2) (Measure.pi fun _ : Fin t ↦ μ₀))
    (hZ2 : Integrable (fun q : (Fin t → Ξ) × Ξ ↦ ‖Z q.1 q.2‖ ^ 2)
      ((Measure.pi fun _ : Fin t ↦ μ₀).prod μ₀))
    (hZ0 : ∀ p, ∫ ξ, Z p ξ ∂μ₀ = 0) :
    ∫ ω, ⟪Y (pastSamples t ω), Z (pastSamples t ω) (ω t)⟫_ℝ ∂iidProductMeasure μ₀ = 0 := by
  let ν := (Measure.pi fun _ : Fin t ↦ μ₀).prod μ₀
  have hprod := integrable_inner_prod_step μ₀ t hYm hZm hY2 hZ2
  have hZint : Integrable (Function.uncurry Z) ν :=
    integrable_of_integrable_norm_sq ν hZm hZ2
  have hZae : ∀ᵐ p ∂Measure.pi (fun _ : Fin t ↦ μ₀), Integrable (Z p) μ₀ :=
    hZint.prod_right_ae
  rw [integral_step_iidProduct μ₀ t (Φ := fun p ξ ↦ ⟪Y p, Z p ξ⟫_ℝ) hprod]
  have hae0 : ∀ᵐ p ∂Measure.pi (fun _ : Fin t ↦ μ₀), ∫ ξ, ⟪Y p, Z p ξ⟫_ℝ ∂μ₀ = 0 := by
    filter_upwards [hZae] with p hp
    have hcomm : ∫ ξ, ⟪Y p, Z p ξ⟫_ℝ ∂μ₀ = innerSL ℝ (Y p) (∫ ξ, Z p ξ ∂μ₀) :=
      (innerSL ℝ (Y p)).integral_comp_comm hp
    rw [hcomm, hZ0 p, map_zero]
  rw [integral_congr_ae hae0, integral_zero]

private noncomputable def prefixSumModel (Z : (t : ℕ) → (Fin t → Ξ) → Ξ → E) (w : ℕ → ℝ)
    (t : ℕ) (p : Fin (t + 1) → Ξ) : E :=
  ∑ s : Fin (t + 1), w s.1 • Z s.1 (fun j : Fin s.1 ↦ p ⟨j.1, lt_trans j.2 s.2⟩) (p s)

omit [MeasurableSpace Ξ] [CompleteSpace E] in
private theorem prefixSumModel_pastSamples (Z : (t : ℕ) → (Fin t → Ξ) → Ξ → E) (w : ℕ → ℝ)
    (t : ℕ) (ω : ℕ → Ξ) :
    prefixSumModel Z w t (pastSamples (t + 1) ω) =
      ∑ s ∈ Finset.range (t + 1), w s • Z s (pastSamples s ω) (ω s) := by
  rw [prefixSumModel, ← Fin.sum_univ_eq_sum_range]
  rfl

private theorem measurePreserving_prefixCoord (μ₀ : Measure Ξ) [IsProbabilityMeasure μ₀]
    (t s : ℕ) (hs : s < t + 1) :
    MeasurePreserving
      (fun p : Fin (t + 1) → Ξ ↦ (fun j : Fin s ↦ p ⟨j.1, lt_trans j.2 hs⟩, p ⟨s, hs⟩))
      (Measure.pi fun _ : Fin (t + 1) ↦ μ₀)
      ((Measure.pi fun _ : Fin s ↦ μ₀).prod μ₀) := by
  let emb : Fin (s + 1) ↪ Fin (t + 1) :=
    ⟨fun k ↦ ⟨k.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp k.2) hs⟩,
      fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩
  let restrictEmb : (Fin (t + 1) → Ξ) → (Fin (s + 1) → Ξ) := fun p k ↦ p (emb k)
  have hmp1 : MeasurePreserving restrictEmb
      (Measure.pi fun _ : Fin (t + 1) ↦ μ₀) (Measure.pi fun _ : Fin (s + 1) ↦ μ₀) := by
    refine ⟨by fun_prop, (Measure.pi_eq fun T hT ↦ ?_).symm⟩
    classical
    rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hT)]
    have hpre : restrictEmb ⁻¹' (Set.univ.pi T) =
        Set.univ.pi (fun i : Fin (t + 1) ↦
          if h : ∃ k, emb k = i then T h.choose else Set.univ) := by
      ext p
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, restrictEmb]
      refine ⟨fun hp i ↦ ?_, fun hp k ↦ ?_⟩
      · split_ifs with h
        · obtain ⟨k, rfl⟩ := h
          simpa using hp k
        · trivial
      · have hpi := hp (emb k)
        have hex : ∃ k', emb k' = emb k := ⟨k, rfl⟩
        simp only [hex, ↓reduceDIte, emb.injective hex.choose_spec] at hpi
        exact hpi
    rw [hpre, Measure.pi_pi]
    have hsplit := Finset.prod_mul_prod_compl (Finset.univ.image emb)
      (f := fun i : Fin (t + 1) ↦
        μ₀ (if h : ∃ k, emb k = i then T h.choose else Set.univ))
    rw [← hsplit, Finset.prod_image (fun a _ b _ h ↦ emb.injective h)]
    have h1 : ∏ k : Fin (s + 1),
        μ₀ (if h : ∃ k', emb k' = emb k then T h.choose else Set.univ) =
        ∏ k : Fin (s + 1), μ₀ (T k) := by
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have hex : ∃ k', emb k' = emb k := ⟨k, rfl⟩
      simp only [hex, ↓reduceDIte, emb.injective hex.choose_spec]
    have h2 : ∏ i ∈ (Finset.univ.image emb)ᶜ,
        μ₀ (if h : ∃ k, emb k = i then T h.choose else Set.univ) = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have hno : ¬ ∃ k, emb k = i := by
        simpa [Finset.mem_compl, Finset.mem_image] using hi
      simp [hno]
    rw [h1, h2, mul_one]
  let toProd : (Fin (s + 1) → Ξ) ≃ᵐ (Fin s → Ξ) × Ξ :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (s + 1) ↦ Ξ) (Fin.last s)).trans
      MeasurableEquiv.prodComm
  have hmp2 : MeasurePreserving toProd
      (Measure.pi fun _ : Fin (s + 1) ↦ μ₀) ((Measure.pi fun _ : Fin s ↦ μ₀).prod μ₀) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (s + 1) ↦ μ₀) (Fin.last s)).trans
      Measure.measurePreserving_swap
  have hcomp :
      (fun p : Fin (t + 1) → Ξ ↦ (fun j : Fin s ↦ p ⟨j.1, lt_trans j.2 hs⟩, p ⟨s, hs⟩)) =
        (toProd : (Fin (s + 1) → Ξ) → (Fin s → Ξ) × Ξ) ∘ restrictEmb := by
    ext p j
    · simp [toProd, restrictEmb, emb]
      rfl
    · simp [toProd, restrictEmb, emb]
      rfl
  rw [hcomp]
  exact hmp2.comp hmp1

omit [CompleteSpace E] in
private theorem aestronglyMeasurable_prefixSumModel (μ₀ : Measure Ξ) [IsProbabilityMeasure μ₀]
    {Z : (t : ℕ) → (Fin t → Ξ) → Ξ → E} (w : ℕ → ℝ)
    (hZm : ∀ t, AEStronglyMeasurable (Function.uncurry (Z t))
      ((Measure.pi fun _ : Fin t ↦ μ₀).prod μ₀)) (t : ℕ) :
    AEStronglyMeasurable (prefixSumModel Z w t) (Measure.pi fun _ : Fin (t + 1) ↦ μ₀) := by
  unfold prefixSumModel
  refine Finset.aestronglyMeasurable_fun_sum _ fun s _ ↦ ?_
  have hmp := measurePreserving_prefixCoord μ₀ t s.1 s.2
  exact ((hZm s.1).comp_measurePreserving hmp).const_smul (w s.1)

private theorem sq_sum_le_card_mul_sum_sq_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one,
      Finset.sum_insert ha]
    have hcs : 2 * f a * ∑ i ∈ s, f i ≤ (s.card : ℝ) * f a ^ 2 + ∑ i ∈ s, f i ^ 2 := by
      have hterm : ∑ i ∈ s, (f a - f i) ^ 2 ≥ 0 :=
        Finset.sum_nonneg fun i _ ↦ sq_nonneg _
      have hexp : ∑ i ∈ s, (f a - f i) ^ 2 =
          (s.card : ℝ) * f a ^ 2 - 2 * f a * ∑ i ∈ s, f i + ∑ i ∈ s, f i ^ 2 := by
        simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          nsmul_eq_mul, Finset.mul_sum]
      linarith
    nlinarith

omit [CompleteSpace E] in
private theorem integrable_norm_sq_prefixSumModel (μ₀ : Measure Ξ) [IsProbabilityMeasure μ₀]
    {Z : (t : ℕ) → (Fin t → Ξ) → Ξ → E} (w : ℕ → ℝ)
    (hZm : ∀ t, AEStronglyMeasurable (Function.uncurry (Z t))
      ((Measure.pi fun _ : Fin t ↦ μ₀).prod μ₀))
    (hZ2 : ∀ t, Integrable (fun q : (Fin t → Ξ) × Ξ ↦ ‖Z t q.1 q.2‖ ^ 2)
      ((Measure.pi fun _ : Fin t ↦ μ₀).prod μ₀)) (t : ℕ) :
    Integrable (fun p ↦ ‖prefixSumModel Z w t p‖ ^ 2)
      (Measure.pi fun _ : Fin (t + 1) ↦ μ₀) := by
  let μ := Measure.pi fun _ : Fin (t + 1) ↦ μ₀
  have hterm : ∀ s ∈ (Finset.univ : Finset (Fin (t + 1))),
      Integrable (fun p : Fin (t + 1) → Ξ ↦
        ‖w s.1 • Z s.1 (fun j : Fin s.1 ↦ p ⟨j.1, lt_trans j.2 s.2⟩) (p s)‖ ^ 2) μ := by
    intro s _
    have hmp := measurePreserving_prefixCoord μ₀ t s.1 s.2
    have hbase := (hmp.integrable_comp_of_integrable (hZ2 s.1)).const_mul (w s.1 ^ 2)
    have heq : (fun p : Fin (t + 1) → Ξ ↦
        ‖w s.1 • Z s.1 (fun j : Fin s.1 ↦ p ⟨j.1, lt_trans j.2 s.2⟩) (p s)‖ ^ 2) =
        fun p : Fin (t + 1) → Ξ ↦
          w s.1 ^ 2 * ‖Z s.1 (fun j : Fin s.1 ↦ p ⟨j.1, lt_trans j.2 s.2⟩) (p s)‖ ^ 2 := by
      ext p
      simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [heq]
    exact hbase
  have hsum : Integrable (fun p : Fin (t + 1) → Ξ ↦
      ((t + 1 : ℝ) * ∑ s : Fin (t + 1),
        ‖w s.1 • Z s.1 (fun j : Fin s.1 ↦ p ⟨j.1, lt_trans j.2 s.2⟩) (p s)‖ ^ 2)) μ :=
    (integrable_finsetSum _ hterm).const_mul (t + 1 : ℝ)
  have hm : AEStronglyMeasurable (fun p ↦ ‖prefixSumModel Z w t p‖ ^ 2) μ :=
    ((aestronglyMeasurable_prefixSumModel μ₀ w hZm t).norm).pow 2
  refine hsum.mono' hm (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), prefixSumModel]
  have htri : ‖∑ s : Fin (t + 1),
      w s.1 • Z s.1 (fun j : Fin s.1 ↦ p ⟨j.1, lt_trans j.2 s.2⟩) (p s)‖ ≤
      ∑ s : Fin (t + 1),
        ‖w s.1 • Z s.1 (fun j : Fin s.1 ↦ p ⟨j.1, lt_trans j.2 s.2⟩) (p s)‖ :=
    norm_sum_le _ _
  have hsq1 : ‖∑ s : Fin (t + 1),
      w s.1 • Z s.1 (fun j : Fin s.1 ↦ p ⟨j.1, lt_trans j.2 s.2⟩) (p s)‖ ^ 2 ≤
      (∑ s : Fin (t + 1),
        ‖w s.1 • Z s.1 (fun j : Fin s.1 ↦ p ⟨j.1, lt_trans j.2 s.2⟩) (p s)‖) ^ 2 :=
    sq_le_sq.mpr (by
      rw [abs_of_nonneg (norm_nonneg _),
        abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
      exact htri)
  have hcs := sq_sum_le_card_mul_sum_sq_aux (Finset.univ : Finset (Fin (t + 1)))
    (fun s ↦ ‖w s.1 • Z s.1 (fun j : Fin s.1 ↦ p ⟨j.1, lt_trans j.2 s.2⟩) (p s)‖)
  simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one] at hcs
  exact hsq1.trans hcs

/-- Second-moment Pythagorean identity for weighted martingale-difference sums:
`𝔼‖∑_{s=0}^t w_s Z_s‖² = ∑_{s=0}^t w_s² 𝔼‖Z_s‖²`. -/
theorem integral_norm_sum_sq_eq_sum_integral_norm_sq (μ₀ : Measure Ξ) [IsProbabilityMeasure μ₀]
    {Z : (t : ℕ) → (Fin t → Ξ) → Ξ → E}
    (hZm : ∀ t, AEStronglyMeasurable (Function.uncurry (Z t))
      ((Measure.pi fun _ : Fin t ↦ μ₀).prod μ₀))
    (hZ2 : ∀ t, Integrable (fun q : (Fin t → Ξ) × Ξ ↦ ‖Z t q.1 q.2‖ ^ 2)
      ((Measure.pi fun _ : Fin t ↦ μ₀).prod μ₀))
    (hZ0 : ∀ t p, ∫ ξ, Z t p ξ ∂μ₀ = 0)
    (w : ℕ → ℝ) (t : ℕ) :
    ∫ ω, ‖∑ s ∈ Finset.range (t + 1), w s • Z s (pastSamples s ω) (ω s)‖ ^ 2
        ∂iidProductMeasure μ₀ =
      ∑ s ∈ Finset.range (t + 1),
        w s ^ 2 * ∫ ω, ‖Z s (pastSamples s ω) (ω s)‖ ^ 2 ∂iidProductMeasure μ₀ := by
  induction t with
  | zero =>
    simp [norm_smul, mul_pow, integral_const_mul]
  | succ t ih =>
    let f1 : (ℕ → Ξ) → ℝ := fun ω ↦ ‖prefixSumModel Z w t (pastSamples (t + 1) ω)‖ ^ 2
    let f2 : (ℕ → Ξ) → ℝ := fun ω ↦ (2 * w (t + 1)) *
      ⟪prefixSumModel Z w t (pastSamples (t + 1) ω),
        Z (t + 1) (pastSamples (t + 1) ω) (ω (t + 1))⟫_ℝ
    let f3 : (ℕ → Ξ) → ℝ := fun ω ↦
      w (t + 1) ^ 2 * ‖Z (t + 1) (pastSamples (t + 1) ω) (ω (t + 1))‖ ^ 2
    have hsplit : (fun ω : ℕ → Ξ ↦
        ‖∑ s ∈ Finset.range (t + 1 + 1), w s • Z s (pastSamples s ω) (ω s)‖ ^ 2) =
        fun ω ↦ (f1 ω + f2 ω) + f3 ω := by
      ext ω
      dsimp only [f1, f2, f3]
      rw [Finset.sum_range_succ, ← prefixSumModel_pastSamples, norm_add_sq_real]
      simp only [inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    have h1 : Integrable f1 (iidProductMeasure μ₀) :=
      integrable_comp_pastSamples μ₀ (t + 1)
        (integrable_norm_sq_prefixSumModel μ₀ w hZm hZ2 t)
    have h2 : Integrable f2 (iidProductMeasure μ₀) :=
      (integrable_inner_step μ₀ (t + 1)
        (aestronglyMeasurable_prefixSumModel μ₀ w hZm t)
        (hZm (t + 1))
        (integrable_norm_sq_prefixSumModel μ₀ w hZm hZ2 t)
        (hZ2 (t + 1))).const_mul (2 * w (t + 1))
    have h3 : Integrable f3 (iidProductMeasure μ₀) :=
      (integrable_step_iidProduct μ₀ (t + 1) (Φ := fun p ξ ↦ ‖Z (t + 1) p ξ‖ ^ 2)
        (hZ2 (t + 1))).const_mul (w (t + 1) ^ 2)
    rw [hsplit, integral_add (f := fun ω ↦ f1 ω + f2 ω) (g := f3) (h1.add h2) h3,
      integral_add (f := f1) (g := f2) h1 h2]
    have horth : ∫ ω, f2 ω ∂iidProductMeasure μ₀ = 0 := by
      dsimp only [f2]
      rw [integral_const_mul, integral_inner_step_eq_zero μ₀ (t + 1)
        (aestronglyMeasurable_prefixSumModel μ₀ w hZm t)
        (hZm (t + 1))
        (integrable_norm_sq_prefixSumModel μ₀ w hZm hZ2 t)
        (hZ2 (t + 1))
        (hZ0 (t + 1)), mul_zero]
    have hf1 : ∫ ω, f1 ω ∂iidProductMeasure μ₀ =
        ∫ ω, ‖∑ s ∈ Finset.range (t + 1), w s • Z s (pastSamples s ω) (ω s)‖ ^ 2
          ∂iidProductMeasure μ₀ := by
      congr 1 with ω
      dsimp only [f1]
      rw [prefixSumModel_pastSamples]
    have hf3 : ∫ ω, f3 ω ∂iidProductMeasure μ₀ =
        w (t + 1) ^ 2 *
          ∫ ω, ‖Z (t + 1) (pastSamples (t + 1) ω) (ω (t + 1))‖ ^ 2 ∂iidProductMeasure μ₀ := by
      dsimp only [f3]
      rw [integral_const_mul]
    rw [hf1, horth, add_zero, hf3, ih, ← Finset.sum_range_succ]

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- Integrability of `‖X ω‖` on `iidProductMeasure μ₀` from square-integrability of `‖X ω‖`. -/
theorem integrable_norm_of_integrable_norm_sq (μ₀ : Measure Ξ) [IsProbabilityMeasure μ₀]
    {X : (ℕ → Ξ) → E} (hXm : AEStronglyMeasurable X (iidProductMeasure μ₀))
    (hX2 : Integrable (fun ω ↦ ‖X ω‖ ^ 2) (iidProductMeasure μ₀)) :
    Integrable (fun ω ↦ ‖X ω‖) (iidProductMeasure μ₀) :=
  (integrable_of_integrable_norm_sq (iidProductMeasure μ₀) hXm hX2).norm

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- Cauchy–Schwarz / Jensen first-to-second moment bound on `iidProductMeasure μ₀`:
`𝔼‖X‖ ≤ √(𝔼‖X‖²)`. -/
theorem integral_norm_le_sqrt_integral_norm_sq (μ₀ : Measure Ξ) [IsProbabilityMeasure μ₀]
    {X : (ℕ → Ξ) → E} (hXm : AEStronglyMeasurable X (iidProductMeasure μ₀))
    (hX2 : Integrable (fun ω ↦ ‖X ω‖ ^ 2) (iidProductMeasure μ₀)) :
    ∫ ω, ‖X ω‖ ∂iidProductMeasure μ₀ ≤
      Real.sqrt (∫ ω, ‖X ω‖ ^ 2 ∂iidProductMeasure μ₀) := by
  let μ := iidProductMeasure μ₀
  let c : ℝ := ∫ ω, ‖X ω‖ ∂μ
  have hX1 : Integrable (fun ω ↦ ‖X ω‖) μ :=
    integrable_norm_of_integrable_norm_sq μ₀ hXm hX2
  have hnonneg : 0 ≤ ∫ ω, (‖X ω‖ ^ 2 - 2 * c * ‖X ω‖ + c ^ 2) ∂μ :=
    integral_nonneg fun ω ↦ by
      dsimp only [Pi.zero_apply]
      have hsq : 0 ≤ (‖X ω‖ - c) ^ 2 := sq_nonneg _
      linarith
  rw [integral_add (f := fun ω ↦ ‖X ω‖ ^ 2 - 2 * c * ‖X ω‖) (g := fun _ ↦ c ^ 2)
      (hX2.sub (hX1.const_mul (2 * c))) (integrable_const (c ^ 2)),
    integral_sub (f := fun ω ↦ ‖X ω‖ ^ 2) (g := fun ω ↦ 2 * c * ‖X ω‖)
      hX2 (hX1.const_mul (2 * c)),
    integral_const_mul, integral_const] at hnonneg
  simp only [probReal_univ, one_smul] at hnonneg
  have hsq_le : c ^ 2 ≤ ∫ ω, ‖X ω‖ ^ 2 ∂μ := by
    linarith
  exact Real.le_sqrt_of_sq_le hsq_le

end Hilbert

/-! ### Uniform Iterate Selection -/

/-- Joint probability measure over a uniformly chosen iterate index `i : Fin T` and an
independent infinite i.i.d. sample trajectory `ω : ℕ → Ξ`. -/
noncomputable def uniformIterateMeasure (μ₀ : Measure Ξ) (T : ℕ) :
    Measure (Fin T × (ℕ → Ξ)) :=
  (Measure.uniformOfFinset (Finset.univ : Finset (Fin T))).prod (iidProductMeasure μ₀)

theorem uniformIterateMeasure_def (μ₀ : Measure Ξ) (T : ℕ) :
    uniformIterateMeasure μ₀ T =
      (Measure.uniformOfFinset (Finset.univ : Finset (Fin T))).prod (iidProductMeasure μ₀) :=
  rfl

private theorem isProbabilityMeasure_uniformOfFinset_univ (T : ℕ) [NeZero T] :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin T))) where
  measure_univ := by
    rw [Measure.uniformOfFinset_apply]
    simp [ENNReal.div_self (Nat.cast_ne_zero.mpr (NeZero.ne T)) (ENNReal.natCast_ne_top T)]

instance instIsProbabilityMeasureUniformIterateMeasure (μ₀ : Measure Ξ) [IsProbabilityMeasure μ₀]
    (T : ℕ) [NeZero T] :
    IsProbabilityMeasure (uniformIterateMeasure μ₀ T) := by
  have := isProbabilityMeasure_uniformOfFinset_univ T
  rw [uniformIterateMeasure_def]
  infer_instance

/-- Expectation of `g i ω` when `i : Fin T` is sampled uniformly and independently of the i.i.d.
trajectory `ω ~ iidProductMeasure μ₀`. -/
theorem integral_uniformIterateMeasure (μ₀ : Measure Ξ) [IsProbabilityMeasure μ₀]
    (T : ℕ) [NeZero T] {g : Fin T → (ℕ → Ξ) → ℝ}
    (hg : ∀ i, Integrable (g i) (iidProductMeasure μ₀)) :
    ∫ p, g p.1 p.2 ∂uniformIterateMeasure μ₀ T =
      (1 / (T : ℝ)) * ∑ i : Fin T, ∫ ω, g i ω ∂iidProductMeasure μ₀ := by
  have := isProbabilityMeasure_uniformOfFinset_univ T
  let νT := Measure.uniformOfFinset (Finset.univ : Finset (Fin T))
  have hm : AEStronglyMeasurable (Function.uncurry g) (νT.prod (iidProductMeasure μ₀)) := by
    have heq : Function.uncurry g =
        fun q : Fin T × (ℕ → Ξ) ↦
          ∑ i : Fin T, Set.indicator ({i} : Set (Fin T)) (fun _ ↦ (1 : ℝ)) q.1 * g i q.2 := by
      ext ⟨j, ω⟩
      simp only [Function.uncurry_apply_pair, Set.indicator_apply, Set.mem_singleton_iff,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [heq]
    refine Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ ?_
    have hind : Measurable (fun q : Fin T × (ℕ → Ξ) ↦
        Set.indicator ({i} : Set (Fin T)) (fun _ ↦ (1 : ℝ)) q.1) :=
      (measurable_const.indicator (measurableSet_singleton i)).comp measurable_fst
    exact hind.aestronglyMeasurable.mul (hg i).aestronglyMeasurable.comp_snd
  have hint : Integrable (Function.uncurry g) (νT.prod (iidProductMeasure μ₀)) := by
    rw [integrable_prod_iff hm]
    exact ⟨ae_of_all _ hg, Integrable.of_finite⟩
  have hprod : ∫ p : Fin T × (ℕ → Ξ), g p.1 p.2 ∂(νT.prod (iidProductMeasure μ₀)) =
      ∫ p : Fin T × (ℕ → Ξ), Function.uncurry g p ∂(νT.prod (iidProductMeasure μ₀)) := rfl
  rw [uniformIterateMeasure_def, hprod, integral_prod (Function.uncurry g) hint]
  simp only [Function.uncurry_apply_pair]
  rw [integral_fintype Integrable.of_finite]
  have hmass : ∀ i : Fin T, νT.real {i} = 1 / (T : ℝ) := by
    intro i
    rw [measureReal_def, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ i)]
    simp [one_div]
  simp_rw [hmass, smul_eq_mul]
  rw [← Finset.mul_sum]

end InfiniteIID

end Papers.arxiv_2607_21975

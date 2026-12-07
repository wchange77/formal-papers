module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuntong Gu, Xiangming meng, Zhiyuan Lin,
   Sheng Wu, Linling Kuang, "Generative Spectrum Cartography: Unified Reconstruction and Active
   Sensing via Diffusion Models", arXiv:2512.20108 (v2), https://arxiv.org/abs/2512.20108v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.CondDistrib
public import Papers.arxiv_2512_20108.PosteriorReverse.Disintegration

/-!
# Conditional Independence Drop-Observation Identities

This module formalizes the Section III conditional-independence drop-$\mathbf{y}$ identities
from *Generative Spectrum Cartography: Unified Reconstruction and Active Sensing via Diffusion
Models* (`arXiv:2512.20108v2`, `IEEE_TAES_regular_template_latex.tex`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2512_20108.ddpmForwardPairKernel`,
  `Papers.arxiv_2512_20108.jointDiffusionObsMeasure`: Markov transition kernel generating
  $(\mathbf{x}_{t-1}, \mathbf{x}_t)$ from $\mathbf{x}_0$ and the joint generative law over
  $(\mathbf{x}_0, ((\mathbf{x}_{t-1}, \mathbf{x}_t), \mathbf{y}))$ under any Markov channel.
* `Papers.arxiv_2512_20108.ddpmProdObsReverseKernel`,
  `Papers.arxiv_2512_20108.ddpmObsReverseKernel`: $\mathbf{y}$-independent DDPM reverse kernels
  given $\mathbf{x}_0$.
* `Papers.arxiv_2512_20108.condDistrib_prod_obs_drop_obs`,
  `Papers.arxiv_2512_20108.map_jointDiffusionObsMeasure_eq_compProd_drop_obs`,
  `Papers.arxiv_2512_20108.condDistrib_jointDiffusionObsMeasure_drop_obs`,
  `Papers.arxiv_2512_20108.condDistrib_linearObs_drop_obs`,
  `Papers.arxiv_2512_20108.condDistrib_quantizedObs_drop_obs`: conditional-independence
  drop-$\mathbf{y}$ regular conditional distribution identities for general Markov channels and
  for the linear and quantized observation models.

## Source correspondence

* `IEEE_TAES_regular_template_latex.tex`, Section III (`lines 528–575`):
  `\label{eq:reverse_conditional_identity}`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace MatrixOrder NNReal ENNReal ProbabilityTheory

namespace Papers.arxiv_2512_20108

open scoped Papers.arxiv_2512_20108

/-! ### 2. Conditional independence drop-observation identity -/

section ConditionalIndependence

variable {ι Y : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Y]

/-- Markov transition kernel $\mathbf{x}_0 \mapsto q(\mathbf{x}_{t-1}, \mathbf{x}_t \mid
\mathbf{x}_0)$ generating the forward diffusion pair $(\mathbf{x}_{t-1}, \mathbf{x}_t)$ from clean
signal $\mathbf{x}_0$. -/
def ddpmForwardPairKernel (αBar_prev β_t : ℝ) :
    ProbabilityTheory.Kernel (EuclideanSpace ℝ ι)
      (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
  ddpmForwardMarginalKernel αBar_prev ⊗ₖ
    (ddpmForwardStepKernel β_t).comap Prod.snd measurable_snd

@[simp, grind =]
theorem ddpmForwardPairKernel_apply (αBar_prev β_t : ℝ) (x0 : EuclideanSpace ℝ ι) :
    ddpmForwardPairKernel αBar_prev β_t x0 =
      ddpmForwardMarginalMeasure αBar_prev x0 ⊗ₘ ddpmForwardStepKernel β_t := by
  ext s hs
  rw [ddpmForwardPairKernel, Kernel.compProd_apply_eq_compProd_sectR,
    ddpmForwardMarginalKernel_apply]
  rfl

scoped instance isMarkovKernel_ddpmForwardPairKernel (αBar_prev β_t : ℝ) :
    ProbabilityTheory.IsMarkovKernel (ddpmForwardPairKernel (ι := ι) αBar_prev β_t) := by
  unfold ddpmForwardPairKernel
  infer_instance

/-- Joint generative distribution over $(\mathbf{x}_0, ((\mathbf{x}_{t-1}, \mathbf{x}_t),
\mathbf{y}))$ where clean signal $\mathbf{x}_0 \sim \pi_0$ generates the forward diffusion pair
$(\mathbf{x}_{t-1}, \mathbf{x}_t)$ and the physical measurement $\mathbf{y} \sim
\kappa_{\mathrm{obs}}(\mathbf{x}_0)$ conditionally independently given $\mathbf{x}_0$. -/
def jointDiffusionObsMeasure (π₀ : Measure (EuclideanSpace ℝ ι)) (αBar_prev β_t : ℝ)
    (κ_obs : ProbabilityTheory.Kernel (EuclideanSpace ℝ ι) Y) :
    Measure (EuclideanSpace ℝ ι × ((EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) × Y)) :=
  π₀ ⊗ₘ (ddpmForwardPairKernel αBar_prev β_t ×ₖ κ_obs)

theorem jointDiffusionObsMeasure_def (π₀ : Measure (EuclideanSpace ℝ ι)) (αBar_prev β_t : ℝ)
    (κ_obs : ProbabilityTheory.Kernel (EuclideanSpace ℝ ι) Y) :
    jointDiffusionObsMeasure π₀ αBar_prev β_t κ_obs =
      π₀ ⊗ₘ (ddpmForwardPairKernel αBar_prev β_t ×ₖ κ_obs) := by
  rfl

scoped instance isProbabilityMeasure_jointDiffusionObsMeasure (π₀ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure π₀] (αBar_prev β_t : ℝ)
    (κ_obs : ProbabilityTheory.Kernel (EuclideanSpace ℝ ι) Y) [IsMarkovKernel κ_obs] :
    IsProbabilityMeasure (jointDiffusionObsMeasure π₀ αBar_prev β_t κ_obs) := by
  rw [jointDiffusionObsMeasure_def]; infer_instance

scoped instance isFiniteMeasure_jointDiffusionObsMeasure (π₀ : Measure (EuclideanSpace ℝ ι))
    [IsFiniteMeasure π₀] (αBar_prev β_t : ℝ)
    (κ_obs : ProbabilityTheory.Kernel (EuclideanSpace ℝ ι) Y) [IsMarkovKernel κ_obs] :
    IsFiniteMeasure (jointDiffusionObsMeasure π₀ αBar_prev β_t κ_obs) := by
  rw [jointDiffusionObsMeasure_def]; infer_instance

/-- Markov transition kernel $(\mathbf{x}_t, \mathbf{y}) \mapsto
q(\mathbf{x}_{t-1} \mid \mathbf{x}_t, \mathbf{x}_0)$ representing the $\mathbf{y}$-independent
one-step DDPM reverse transition for a fixed clean signal $\mathbf{x}_0$. -/
def ddpmProdObsReverseKernel (a_t b_t σTilde_t : ℝ) (x0 : EuclideanSpace ℝ ι) :
    ProbabilityTheory.Kernel (EuclideanSpace ℝ ι × Y) (EuclideanSpace ℝ ι) where
  toFun p := ddpmReverseMeasure a_t b_t σTilde_t p.1 x0
  measurable' := by
    have hfun : (fun p : EuclideanSpace ℝ ι × Y ↦ ddpmReverseMeasure a_t b_t σTilde_t p.1 x0) =
        (ddpmReverseTransitionKernel a_t b_t σTilde_t x0) ∘ Prod.fst :=
      funext fun p ↦ (ddpmReverseTransitionKernel_apply a_t b_t σTilde_t x0 p.1).symm
    rw [hfun]
    exact (Kernel.measurable (ddpmReverseTransitionKernel a_t b_t σTilde_t x0)).comp measurable_fst

@[simp, grind =]
theorem ddpmProdObsReverseKernel_apply (a_t b_t σTilde_t : ℝ) (x0 : EuclideanSpace ℝ ι)
    (p : EuclideanSpace ℝ ι × Y) :
    ddpmProdObsReverseKernel a_t b_t σTilde_t x0 p =
      ddpmReverseMeasure a_t b_t σTilde_t p.1 x0 := by
  rfl

scoped instance isMarkovKernel_ddpmProdObsReverseKernel (a_t b_t σTilde_t : ℝ)
    (x0 : EuclideanSpace ℝ ι) :
    ProbabilityTheory.IsMarkovKernel (ddpmProdObsReverseKernel (Y := Y) a_t b_t σTilde_t x0) :=
  ⟨fun p ↦ isProbabilityMeasure_ddpmReverseMeasure a_t b_t σTilde_t p.1 x0⟩

/-- Markov transition kernel $(\mathbf{x}_t, \mathbf{y}, \mathbf{x}_0) \mapsto
q(\mathbf{x}_{t-1} \mid \mathbf{x}_t, \mathbf{x}_0)$ representing the $\mathbf{y}$-independent
one-step DDPM reverse transition conditioned on $(\mathbf{x}_t, \mathbf{y}, \mathbf{x}_0)$. -/
def ddpmObsReverseKernel (a_t b_t σTilde_t : ℝ) :
    ProbabilityTheory.Kernel (EuclideanSpace ℝ ι × Y × EuclideanSpace ℝ ι)
      (EuclideanSpace ℝ ι) where
  toFun p := ddpmReverseMeasure a_t b_t σTilde_t p.1 p.2.2
  measurable' := by
    have hproj : Measurable
        (fun p : EuclideanSpace ℝ ι × Y × EuclideanSpace ℝ ι ↦ (p.1, p.2.2)) := by fun_prop
    have hfun : (fun p : EuclideanSpace ℝ ι × Y × EuclideanSpace ℝ ι ↦
        ddpmReverseMeasure a_t b_t σTilde_t p.1 p.2.2) =
        (ddpmReverseKernel a_t b_t σTilde_t) ∘ (fun p ↦ (p.1, p.2.2)) :=
      funext fun p ↦ (ddpmReverseKernel_apply a_t b_t σTilde_t (p.1, p.2.2)).symm
    rw [hfun]
    exact (Kernel.measurable (ddpmReverseKernel a_t b_t σTilde_t)).comp hproj

@[simp, grind =]
theorem ddpmObsReverseKernel_apply (a_t b_t σTilde_t : ℝ)
    (p : EuclideanSpace ℝ ι × Y × EuclideanSpace ℝ ι) :
    ddpmObsReverseKernel a_t b_t σTilde_t p =
      ddpmReverseMeasure a_t b_t σTilde_t p.1 p.2.2 := by
  rfl

scoped instance isMarkovKernel_ddpmObsReverseKernel (a_t b_t σTilde_t : ℝ) :
    ProbabilityTheory.IsMarkovKernel (ddpmObsReverseKernel (ι := ι) (Y := Y) a_t b_t σTilde_t) :=
  ⟨fun p ↦ isProbabilityMeasure_ddpmReverseMeasure a_t b_t σTilde_t p.1 p.2.2⟩

private lemma prod_obs_reverse_section {α_t αBar_prev αBar_t β_t : ℝ}
    (hα : α_t = 1 - β_t) (hαBar : αBar_t = α_t * αBar_prev)
    (hβ₀ : 0 < β_t) (hβ₁ : β_t < 1) (hαPrev₀ : 0 ≤ αBar_prev) (hαPrev₁ : αBar_prev ≤ 1)
    (κ_obs : ProbabilityTheory.Kernel (EuclideanSpace ℝ ι) Y) [IsMarkovKernel κ_obs]
    (x0 : EuclideanSpace ℝ ι)
    {s : Set ((EuclideanSpace ℝ ι × Y) × EuclideanSpace ℝ ι)} (hs : MeasurableSet s) :
    ((ddpmForwardMarginalMeasure αBar_prev x0 ⊗ₘ ddpmForwardStepKernel β_t).prod (κ_obs x0))
      ((fun p : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) × Y ↦
        ((p.1.2, p.2), p.1.1)) ⁻¹' s) =
    ∫⁻ q, (ddpmReverseMeasure (ddpmReverseCoeffA αBar_prev αBar_t β_t)
        (ddpmReverseCoeffB α_t αBar_prev αBar_t)
        (Real.sqrt (ddpmReverseVar α_t αBar_prev αBar_t)) q.1 x0) (Prod.mk q ⁻¹' s)
      ∂((ddpmForwardMarginalMeasure αBar_t x0).prod (κ_obs x0)) := by
  let a_t := ddpmReverseCoeffA αBar_prev αBar_t β_t
  let b_t := ddpmReverseCoeffB α_t αBar_prev αBar_t
  let σTilde_t := Real.sqrt (ddpmReverseVar α_t αBar_prev αBar_t)
  have hswap := compProd_ddpmReverseTransitionKernel_eq_map_swap hα hαBar hβ₀ hβ₁ hαPrev₀ hαPrev₁ x0
  have hmeas_pre : MeasurableSet
      ((fun p : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) × Y ↦
        ((p.1.2, p.2), p.1.1)) ⁻¹' s) := hs.preimage (by fun_prop)
  have hmeas_rhs : Measurable (fun q : EuclideanSpace ℝ ι × Y ↦
      ddpmReverseMeasure a_t b_t σTilde_t q.1 x0 (Prod.mk q ⁻¹' s)) :=
    Kernel.measurable_kernel_prodMk_left
      (κ := ddpmProdObsReverseKernel (Y := Y) a_t b_t σTilde_t x0) hs
  rw [Measure.prod_apply_symm hmeas_pre, lintegral_prod_symm _ hmeas_rhs.aemeasurable]
  refine lintegral_congr fun y ↦ ?_
  have hsec_meas : MeasurableSet
      {p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι | ((p.1, y), p.2) ∈ s} :=
    hs.preimage (by fun_prop)
  have hsec := congrArg (fun μ : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ↦
    μ {p | ((p.1, y), p.2) ∈ s}) hswap
  rw [Measure.compProd_apply hsec_meas, Measure.map_apply measurable_swap hsec_meas] at hsec
  have hpre_eq : ((fun x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ (x, y)) ⁻¹'
      ((fun p : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) × Y ↦ ((p.1.2, p.2), p.1.1)) ⁻¹' s)) =
      (Prod.swap ⁻¹' {p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι | ((p.1, y), p.2) ∈ s}) := rfl
  rw [hpre_eq, ← hsec]
  refine lintegral_congr fun x_t ↦ ?_
  rw [ddpmReverseTransitionKernel_apply]; rfl

/-- Fixed-$\mathbf{x}_0$ conditional-independence drop-observation identity: on the product law
$(q(\mathbf{x}_{t-1}, \mathbf{x}_t \mid \mathbf{x}_0)) \otimes \kappa_{\mathrm{obs}}(\mathbf{x}_0)$
for any Markov observation kernel $\kappa_{\mathrm{obs}}$, the regular conditional distribution of
$\mathbf{x}_{t-1}$ given $(\mathbf{x}_t, \mathbf{y})$ ignores $\mathbf{y}$ and equals
`ddpmProdObsReverseKernel` almost everywhere, with affine mean
$a_t \mathbf{x}_0 + b_t \mathbf{x}_t$. -/
theorem condDistrib_prod_obs_drop_obs {α_t αBar_prev αBar_t β_t : ℝ}
    (hα : α_t = 1 - β_t) (hαBar : αBar_t = α_t * αBar_prev)
    (hβ₀ : 0 < β_t) (hβ₁ : β_t < 1) (hαPrev₀ : 0 ≤ αBar_prev) (hαPrev₁ : αBar_prev ≤ 1)
    (κ_obs : ProbabilityTheory.Kernel (EuclideanSpace ℝ ι) Y) [IsMarkovKernel κ_obs]
    (x0 : EuclideanSpace ℝ ι) :
    let P_x0 := (ddpmForwardMarginalMeasure αBar_prev x0 ⊗ₘ ddpmForwardStepKernel β_t).prod
      (κ_obs x0)
    let a_t := ddpmReverseCoeffA αBar_prev αBar_t β_t
    let b_t := ddpmReverseCoeffB α_t αBar_prev αBar_t
    let σTilde_t := Real.sqrt (ddpmReverseVar α_t αBar_prev αBar_t)
    condDistrib (fun ω ↦ ω.1.1) (fun ω ↦ (ω.1.2, ω.2)) P_x0 =ᵐ[
      P_x0.map (fun ω ↦ (ω.1.2, ω.2))]
      ddpmProdObsReverseKernel (Y := Y) a_t b_t σTilde_t x0 ∧
    ∀ x_t : EuclideanSpace ℝ ι, ∫ x_prev, x_prev ∂(ddpmReverseMeasure a_t b_t σTilde_t x_t x0) =
      a_t • x0 + b_t • x_t := by
  refine ⟨?_, fun x_t ↦ by simp [ddpmReverseMean_def]⟩
  set P_x0 := (ddpmForwardMarginalMeasure αBar_prev x0 ⊗ₘ ddpmForwardStepKernel β_t).prod
    (κ_obs x0)
  refine condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (by fun_prop) (by fun_prop) ?_
  have hmarg : P_x0.map (fun ω ↦ (ω.1.2, ω.2)) =
      (ddpmForwardMarginalMeasure αBar_t x0).prod (κ_obs x0) := by
    have h1 : (ddpmForwardMarginalMeasure αBar_prev x0 ⊗ₘ ddpmForwardStepKernel β_t).map Prod.snd =
        ddpmForwardMarginalMeasure αBar_t x0 := by
      rw [← ddpmForwardStepKernel_comp_marginalMeasure hα hαBar hβ₀.le hβ₁.le hαPrev₀ hαPrev₁ x0,
        ← Measure.snd_compProd, Measure.snd]
    change Measure.map (Prod.map Prod.snd id) P_x0 = _
    rw [← Measure.map_prod_map _ _ measurable_snd measurable_id, h1, Measure.map_id]
  ext s hs
  rw [hmarg, Measure.compProd_apply hs, Measure.map_apply (by fun_prop) hs]
  simpa only [ddpmProdObsReverseKernel_apply] using
    prod_obs_reverse_section hα hαBar hβ₀ hβ₁ hαPrev₀ hαPrev₁ κ_obs x0 hs

/-- Exact joint conditional-product identity on `jointDiffusionObsMeasure`: the joint distribution
of $((\mathbf{x}_t, \mathbf{y}, \mathbf{x}_0), \mathbf{x}_{t-1})$ factors as the marginal of
$(\mathbf{x}_t, \mathbf{y}, \mathbf{x}_0)$ composed with `ddpmObsReverseKernel`. -/
theorem map_jointDiffusionObsMeasure_eq_compProd_drop_obs {α_t αBar_prev αBar_t β_t : ℝ}
    (hα : α_t = 1 - β_t) (hαBar : αBar_t = α_t * αBar_prev)
    (hβ₀ : 0 < β_t) (hβ₁ : β_t < 1) (hαPrev₀ : 0 ≤ αBar_prev) (hαPrev₁ : αBar_prev ≤ 1)
    (π₀ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure π₀]
    (κ_obs : ProbabilityTheory.Kernel (EuclideanSpace ℝ ι) Y) [IsMarkovKernel κ_obs] :
    (jointDiffusionObsMeasure π₀ αBar_prev β_t κ_obs).map
        (fun ω ↦ ((ω.2.1.2, ω.2.2, ω.1), ω.2.1.1)) =
      (jointDiffusionObsMeasure π₀ αBar_prev β_t κ_obs).map (fun ω ↦ (ω.2.1.2, ω.2.2, ω.1)) ⊗ₘ
        ddpmObsReverseKernel (ι := ι) (Y := Y)
          (ddpmReverseCoeffA αBar_prev αBar_t β_t)
          (ddpmReverseCoeffB α_t αBar_prev αBar_t)
          (Real.sqrt (ddpmReverseVar α_t αBar_prev αBar_t)) := by
  set P := jointDiffusionObsMeasure π₀ αBar_prev β_t κ_obs
  set a_t := ddpmReverseCoeffA αBar_prev αBar_t β_t
  set b_t := ddpmReverseCoeffB α_t αBar_prev αBar_t
  set σTilde_t := Real.sqrt (ddpmReverseVar α_t αBar_prev αBar_t)
  let η := ddpmObsReverseKernel (ι := ι) (Y := Y) a_t b_t σTilde_t
  have hproj1 : Measurable (fun ω :
      EuclideanSpace ℝ ι × ((EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) × Y) ↦
      ((ω.2.1.2, ω.2.2, ω.1), ω.2.1.1)) := by fun_prop
  have hproj0 : Measurable (fun ω :
      EuclideanSpace ℝ ι × ((EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) × Y) ↦
      (ω.2.1.2, ω.2.2, ω.1)) := by fun_prop
  ext s hs
  rw [Measure.compProd_apply hs, Measure.map_apply hproj1 hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hproj0]
  have hP_def : P = π₀ ⊗ₘ (ddpmForwardPairKernel αBar_prev β_t ×ₖ κ_obs) := rfl
  have hmeas_int : Measurable
      (fun a : EuclideanSpace ℝ ι × ((EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) × Y) ↦
        η (a.2.1.2, a.2.2, a.1) (Prod.mk (a.2.1.2, a.2.2, a.1) ⁻¹' s)) :=
    (Kernel.measurable_kernel_prodMk_left hs).comp hproj0
  rw [hP_def, Measure.compProd_apply (hproj1 hs), Measure.lintegral_compProd hmeas_int]
  refine lintegral_congr fun x0 ↦ ?_
  rw [Kernel.prod_apply, ddpmForwardPairKernel_apply]
  let sx0 : Set ((EuclideanSpace ℝ ι × Y) × EuclideanSpace ℝ ι) :=
    {q | ((q.1.1, q.1.2, x0), q.2) ∈ s}
  have hsx0 : MeasurableSet sx0 := hs.preimage (by fun_prop)
  have hsec := prod_obs_reverse_section hα hαBar hβ₀ hβ₁ hαPrev₀ hαPrev₁ κ_obs x0 hsx0
  have hlhs_eq : (Prod.mk x0 ⁻¹'
      ((fun ω : EuclideanSpace ℝ ι × ((EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) × Y) ↦
        ((ω.2.1.2, ω.2.2, ω.1), ω.2.1.1)) ⁻¹' s)) =
      ((fun p : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) × Y ↦ ((p.1.2, p.2), p.1.1)) ⁻¹' sx0) :=
    rfl
  rw [hlhs_eq, hsec]
  have h1 : (ddpmForwardMarginalMeasure αBar_prev x0 ⊗ₘ ddpmForwardStepKernel β_t).map Prod.snd =
      ddpmForwardMarginalMeasure αBar_t x0 := by
    rw [← ddpmForwardStepKernel_comp_marginalMeasure hα hαBar hβ₀.le hβ₁.le hαPrev₀ hαPrev₁ x0,
      ← Measure.snd_compProd, Measure.snd]
  have hmap_prod :
      ((ddpmForwardMarginalMeasure αBar_prev x0 ⊗ₘ ddpmForwardStepKernel β_t).prod (κ_obs x0)).map
        (fun p : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) × Y ↦ (p.1.2, p.2)) =
      (ddpmForwardMarginalMeasure αBar_t x0).prod (κ_obs x0) := by
    change Measure.map (Prod.map Prod.snd id) _ = _
    rw [← Measure.map_prod_map _ _ measurable_snd measurable_id, h1, Measure.map_id]
  rw [← hmap_prod]
  let g_rhs : EuclideanSpace ℝ ι × Y → ℝ≥0∞ := fun q ↦
    ddpmReverseMeasure a_t b_t σTilde_t q.1 x0 (Prod.mk q ⁻¹' sx0)
  have hg_rhs : Measurable g_rhs :=
    (Kernel.measurable_kernel_prodMk_left (κ := η) hs).comp
      (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  rw [lintegral_map hg_rhs (by fun_prop)]
  exact lintegral_congr fun _ ↦ rfl

/-- Four-variable conditional-independence drop-observation identity: under
`jointDiffusionObsMeasure π₀ αBar_prev β_t κ_obs` for any finite prior $\pi_0$ and any Markov
observation kernel $\kappa_{\mathrm{obs}}$, the regular conditional distribution of
$\mathbf{x}_{t-1}$ given $(\mathbf{x}_t, \mathbf{y}, \mathbf{x}_0)$ equals
$q(\mathbf{x}_{t-1} \mid \mathbf{x}_t, \mathbf{x}_0)$ almost everywhere, independent of
$\mathbf{y}$, with affine mean $a_t \mathbf{x}_0 + b_t \mathbf{x}_t$. -/
theorem condDistrib_jointDiffusionObsMeasure_drop_obs {α_t αBar_prev αBar_t β_t : ℝ}
    (hα : α_t = 1 - β_t) (hαBar : αBar_t = α_t * αBar_prev)
    (hβ₀ : 0 < β_t) (hβ₁ : β_t < 1) (hαPrev₀ : 0 ≤ αBar_prev) (hαPrev₁ : αBar_prev ≤ 1)
    (π₀ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure π₀]
    (κ_obs : ProbabilityTheory.Kernel (EuclideanSpace ℝ ι) Y) [IsMarkovKernel κ_obs] :
    let P := jointDiffusionObsMeasure π₀ αBar_prev β_t κ_obs
    let a_t := ddpmReverseCoeffA αBar_prev αBar_t β_t
    let b_t := ddpmReverseCoeffB α_t αBar_prev αBar_t
    let σTilde_t := Real.sqrt (ddpmReverseVar α_t αBar_prev αBar_t)
    condDistrib (fun ω ↦ ω.2.1.1) (fun ω ↦ (ω.2.1.2, ω.2.2, ω.1)) P =ᵐ[
      P.map (fun ω ↦ (ω.2.1.2, ω.2.2, ω.1))]
      ddpmObsReverseKernel (ι := ι) (Y := Y) a_t b_t σTilde_t ∧
    ∀ x_t x0 : EuclideanSpace ℝ ι, ∫ x_prev, x_prev ∂(ddpmReverseMeasure a_t b_t σTilde_t x_t x0) =
      ddpmReverseMean a_t b_t x_t x0 :=
  ⟨condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
      (X := fun ω : EuclideanSpace ℝ ι × ((EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) × Y) ↦
        (ω.2.1.2, ω.2.2, ω.1)) (Y := fun ω ↦ ω.2.1.1) (by fun_prop) (by fun_prop)
      (map_jointDiffusionObsMeasure_eq_compProd_drop_obs hα hαBar hβ₀ hβ₁ hαPrev₀ hαPrev₁ π₀ κ_obs),
    fun x_t x0 ↦ integral_id_ddpmReverseMeasure _ _ _ x_t x0⟩

/-- Explicit specialization of `condDistrib_jointDiffusionObsMeasure_drop_obs` to the linear
observation kernel `linearObsKernel H σ_y`. -/
theorem condDistrib_linearObs_drop_obs {κ : Type*} [Fintype κ] [DecidableEq κ]
    {α_t αBar_prev αBar_t β_t : ℝ} (hα : α_t = 1 - β_t) (hαBar : αBar_t = α_t * αBar_prev)
    (hβ₀ : 0 < β_t) (hβ₁ : β_t < 1) (hαPrev₀ : 0 ≤ αBar_prev) (hαPrev₁ : αBar_prev ≤ 1)
    (π₀ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure π₀] (H : Matrix κ ι ℝ) (σ_y : ℝ) :
    condDistrib (fun ω ↦ ω.2.1.1) (fun ω ↦ (ω.2.1.2, ω.2.2, ω.1))
        (jointDiffusionObsMeasure π₀ αBar_prev β_t (linearObsKernel H σ_y)) =ᵐ[
      (jointDiffusionObsMeasure π₀ αBar_prev β_t (linearObsKernel H σ_y)).map
        (fun ω ↦ (ω.2.1.2, ω.2.2, ω.1))]
      ddpmObsReverseKernel (ι := ι) (Y := EuclideanSpace ℝ κ)
        (ddpmReverseCoeffA αBar_prev αBar_t β_t)
        (ddpmReverseCoeffB α_t αBar_prev αBar_t)
        (Real.sqrt (ddpmReverseVar α_t αBar_prev αBar_t)) :=
  (condDistrib_jointDiffusionObsMeasure_drop_obs hα hαBar hβ₀ hβ₁ hαPrev₀ hαPrev₁
    π₀ (linearObsKernel H σ_y)).1

/-- Explicit specialization of `condDistrib_jointDiffusionObsMeasure_drop_obs` to the quantized
observation kernel `quantizedObsKernel thresholds levels H σ_e`. -/
theorem condDistrib_quantizedObs_drop_obs {κ : Type*} [Fintype κ] [DecidableEq κ]
    {B : ℕ} (thresholds : Fin (B + 1) → EReal) (levels : Fin B → ℝ)
    {α_t αBar_prev αBar_t β_t : ℝ} (hα : α_t = 1 - β_t) (hαBar : αBar_t = α_t * αBar_prev)
    (hβ₀ : 0 < β_t) (hβ₁ : β_t < 1) (hαPrev₀ : 0 ≤ αBar_prev) (hαPrev₁ : αBar_prev ≤ 1)
    (π₀ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure π₀] (H : Matrix κ ι ℝ) (σ_e : ℝ) :
    condDistrib (fun ω ↦ ω.2.1.1) (fun ω ↦ (ω.2.1.2, ω.2.2, ω.1))
        (jointDiffusionObsMeasure π₀ αBar_prev β_t
          (quantizedObsKernel thresholds levels H σ_e)) =ᵐ[
      (jointDiffusionObsMeasure π₀ αBar_prev β_t
        (quantizedObsKernel thresholds levels H σ_e)).map (fun ω ↦ (ω.2.1.2, ω.2.2, ω.1))]
      ddpmObsReverseKernel (ι := ι) (Y := EuclideanSpace ℝ κ)
        (ddpmReverseCoeffA αBar_prev αBar_t β_t)
        (ddpmReverseCoeffB α_t αBar_prev αBar_t)
        (Real.sqrt (ddpmReverseVar α_t αBar_prev αBar_t)) :=
  (condDistrib_jointDiffusionObsMeasure_drop_obs hα hαBar hβ₀ hβ₁ hαPrev₀ hαPrev₁
    π₀ (quantizedObsKernel thresholds levels H σ_e)).1

end ConditionalIndependence

end Papers.arxiv_2512_20108

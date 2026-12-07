module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Kullberg, Martin A. Skoglund,
   Isaac Skog, and Gustaf Hendeby, "Dynamically Iterated Filters: A unified framework for
   improved iterated filtering via smoothing", arXiv:2404.15359 (2024-04-17),
   https://arxiv.org/abs/2404.15359v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_15359.AffineKalmanSmoother
public import Papers.arxiv_2404_15359.StatisticalLinearizationKL
public import TauCeti.InformationTheory.KullbackLeibler.ChainRule

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.Composition.Prod
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Dynamically Iterated Filters: KL Derivation and Filter Algorithms

Formalization of Section III of Kullberg, Skoglund, Skog, and Hendeby, *Dynamically Iterated
Filters: A unified framework for improved iterated filtering via smoothing* (`arXiv:2404.15359`):

1. **Auxiliary-variable joint decomposition and KL loss (`§III-A`, )**:
   augmented transition/observation auxiliary kernels `difAuxProductKernel` and joint measure
   `difAuxProductJoint`, exact KL decomposition `klDiv_difAuxProductJoint_eq_add_lintegral` and
   `toReal_klDiv_difAuxProductJoint_eq`, plus weak/probability concentration
   `tendsto_difAux_prob_ge` as `α → 0⁺`.
2. **Iterative surrogate optimality (`§III-B`)**: marginal projections `gaussian_map_fst` and
   `gaussian_map_snd` of a joint two-step Gaussian law, surrogate objective `difSurrogateLoss`,
   and global KL optimality `difAuxSurrogateLoss_sl_optimal` of decoupled statistical linearization
   about the two marginal distributions.
3. **DIF algorithms and baseline relationships (`alg:dyniterfilter`, `alg:dif`,
   `alg:singlestepdif`, `fig:schematic`, `fig:illustrativeexample`, `§III-C`)**:
   single-step smoother/filter update `difSingleStep`, iterative loops `difInnerLoop` and
   `difFilter`, frozen-covariance variant `difFrozenCovFilter` (DIUKF), standard iterated
   measurement-only baseline `standardIteratedFilter` (IEKF/IPLF), exactness on affine models,
   iteration-0 equivalence to EKF/IPLF, and the 1D cubic separation witness
   `exists_cubic_diekf_ne_iekf`.

## Main declarations

* `Papers.arxiv_2404_15359.difAuxProductKernel`,
  `Papers.arxiv_2404_15359.difAuxProductJoint`,
  `Papers.arxiv_2404_15359.klDiv_difAuxProductJoint_eq_add_lintegral`,
  `Papers.arxiv_2404_15359.toReal_klDiv_difAuxProductJoint_eq`,
  `Papers.arxiv_2404_15359.tendsto_difAux_prob_ge`.
* `Papers.arxiv_2404_15359.gaussian_map_fst`, `Papers.arxiv_2404_15359.gaussian_map_snd`,
  `Papers.arxiv_2404_15359.difSurrogateLoss`, `Papers.arxiv_2404_15359.difAuxSurrogateLoss`,
  `Papers.arxiv_2404_15359.difAuxSurrogateLoss_sl_optimal`.
* `Papers.arxiv_2404_15359.analyticalAffine`, `Papers.arxiv_2404_15359.statisticalAffine`,
  `Papers.arxiv_2404_15359.difSingleStep`, `Papers.arxiv_2404_15359.difInit`,
  `Papers.arxiv_2404_15359.difInnerLoop`, `Papers.arxiv_2404_15359.difFilter`,
  `Papers.arxiv_2404_15359.difFrozenCovFilter`,
  `Papers.arxiv_2404_15359.standardIteratedFilter`,
  `Papers.arxiv_2404_15359.difFilter_filt_eq_standardIteratedFilter_of_const_dyn`,
  `Papers.arxiv_2404_15359.difFilter_fixedPoint_of_const_affine`,
  `Papers.arxiv_2404_15359.analytical_difFilter_fixedPoint_of_affine`,
  `Papers.arxiv_2404_15359.exists_cubic_diekf_ne_iekf`.

## Source correspondence

* `sections/dyniter.tex`:
  , , ,
  , lines 52–112, line 154 (`DIUKF`).
* `sections/base_algorithm.tex`:
  , , .
* `sections/schematic.tex`:
  .

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_15359

open MeasureTheory ProbabilityTheory InformationTheory Real Filter
open scoped Matrix MatrixOrder RealInnerProductSpace ENNReal Topology Papers.arxiv_2404_15359

/-! ### 1. Auxiliary Variables, Joint Decomposition, and Exact KL Loss -/

section AuxiliaryKL

variable {nx ny : Type*} [Fintype nx] [DecidableEq nx] [Fintype ny] [DecidableEq ny]

/-- Joint Markov kernel of the two independent auxiliary variables `(g_{k-1}, g_k)` given
`(x_{k-1}, x_k)`, modeling `g_{k-1} ~ N(f x_{k-1}, Qf)` and `g_k ~ N(h x_k, Rh)`. -/
noncomputable def difAuxProductKernel
    (f : EuclideanSpace ℝ nx → EuclideanSpace ℝ nx) (hf : Measurable f) (Qf : Matrix nx nx ℝ)
    (h : EuclideanSpace ℝ nx → EuclideanSpace ℝ ny) (hh : Measurable h) (Rh : Matrix ny ny ℝ) :
    Kernel (EuclideanSpace ℝ nx × EuclideanSpace ℝ nx)
      (EuclideanSpace ℝ nx × EuclideanSpace ℝ ny) :=
  (Kernel.comap (ssmTransitionKernel f hf Qf) Prod.fst measurable_fst) ×ₖ
    (Kernel.comap (ssmObservationKernel h hh Rh) Prod.snd measurable_snd)

/-- Definitional unfolding of `difAuxProductKernel`. -/
lemma difAuxProductKernel_def
    (f : EuclideanSpace ℝ nx → EuclideanSpace ℝ nx) (hf : Measurable f) (Qf : Matrix nx nx ℝ)
    (h : EuclideanSpace ℝ nx → EuclideanSpace ℝ ny) (hh : Measurable h) (Rh : Matrix ny ny ℝ) :
    difAuxProductKernel f hf Qf h hh Rh =
      (Kernel.comap (ssmTransitionKernel f hf Qf) Prod.fst measurable_fst) ×ₖ
        (Kernel.comap (ssmObservationKernel h hh Rh) Prod.snd measurable_snd) := rfl

/-- Evaluation of `difAuxProductKernel` at a state pair `(x_{k-1}, x_k)` produces the product
Gaussian measure `N(f x_{k-1}, Qf) × N(h x_k, Rh)`. -/
@[simp]
lemma difAuxProductKernel_apply
    (f : EuclideanSpace ℝ nx → EuclideanSpace ℝ nx) (hf : Measurable f) (Qf : Matrix nx nx ℝ)
    (h : EuclideanSpace ℝ nx → EuclideanSpace ℝ ny) (hh : Measurable h) (Rh : Matrix ny ny ℝ)
    (x : EuclideanSpace ℝ nx × EuclideanSpace ℝ nx) :
    difAuxProductKernel f hf Qf h hh Rh x =
      (multivariateGaussian (f x.1) Qf).prod (multivariateGaussian (h x.2) Rh) := by
  rw [difAuxProductKernel_def, Kernel.prod_apply, Kernel.comap_apply, Kernel.comap_apply,
    ssmTransitionKernel_apply, ssmObservationKernel_apply]

/-- Markov kernel instance for `difAuxProductKernel`. -/
scoped instance instIsMarkovKernelDifAuxProductKernel
    (f : EuclideanSpace ℝ nx → EuclideanSpace ℝ nx) (hf : Measurable f) (Qf : Matrix nx nx ℝ)
    (h : EuclideanSpace ℝ nx → EuclideanSpace ℝ ny) (hh : Measurable h) (Rh : Matrix ny ny ℝ) :
    IsMarkovKernel (difAuxProductKernel f hf Qf h hh Rh) := by
  rw [difAuxProductKernel_def]
  infer_instance

/-- Joint distribution over `((x_{k-1}, x_k), (g_{k-1}, g_k))` obtained by composing a joint
state law `pState` with the auxiliary kernel `difAuxProductKernel`. -/
noncomputable def difAuxProductJoint
    (pState : Measure (EuclideanSpace ℝ nx × EuclideanSpace ℝ nx))
    (f : EuclideanSpace ℝ nx → EuclideanSpace ℝ nx) (hf : Measurable f) (Qf : Matrix nx nx ℝ)
    (h : EuclideanSpace ℝ nx → EuclideanSpace ℝ ny) (hh : Measurable h) (Rh : Matrix ny ny ℝ) :
    Measure ((EuclideanSpace ℝ nx × EuclideanSpace ℝ nx) ×
      (EuclideanSpace ℝ nx × EuclideanSpace ℝ ny)) :=
  pState ⊗ₘ difAuxProductKernel f hf Qf h hh Rh

/-- Definitional unfolding of `difAuxProductJoint`. -/
lemma difAuxProductJoint_def
    (pState : Measure (EuclideanSpace ℝ nx × EuclideanSpace ℝ nx))
    (f : EuclideanSpace ℝ nx → EuclideanSpace ℝ nx) (hf : Measurable f) (Qf : Matrix nx nx ℝ)
    (h : EuclideanSpace ℝ nx → EuclideanSpace ℝ ny) (hh : Measurable h) (Rh : Matrix ny ny ℝ) :
    difAuxProductJoint pState f hf Qf h hh Rh =
      pState ⊗ₘ difAuxProductKernel f hf Qf h hh Rh := rfl

/-- **Exact KL decomposition of the DIF auxiliary joint objective** (,
`ENNReal` version): for any probability state distribution `pState` and finite approximation
`qState`, the KL divergence between the augmented joint laws decomposes into the state-pair KL
plus the two conditional auxiliary KL expectations. -/
theorem klDiv_difAuxProductJoint_eq_add_lintegral
    (pState qState : Measure (EuclideanSpace ℝ nx × EuclideanSpace ℝ nx))
    [IsProbabilityMeasure pState] [IsFiniteMeasure qState]
    (f f' : EuclideanSpace ℝ nx → EuclideanSpace ℝ nx)
    (hf : Measurable f) (hf' : Measurable f') (Qf Qf' : Matrix nx nx ℝ)
    (h h' : EuclideanSpace ℝ nx → EuclideanSpace ℝ ny)
    (hh : Measurable h) (hh' : Measurable h') (Rh Rh' : Matrix ny ny ℝ) :
    klDiv (difAuxProductJoint pState f hf Qf h hh Rh)
        (difAuxProductJoint qState f' hf' Qf' h' hh' Rh') =
      klDiv pState qState +
        ∫⁻ x, klDiv (multivariateGaussian (h x.2) Rh)
          (multivariateGaussian (h' x.2) Rh') ∂pState +
        ∫⁻ x, klDiv (multivariateGaussian (f x.1) Qf)
          (multivariateGaussian (f' x.1) Qf') ∂pState := by
  let κ₁ : Kernel (EuclideanSpace ℝ nx × EuclideanSpace ℝ nx) (EuclideanSpace ℝ nx) :=
    Kernel.comap (ssmTransitionKernel f hf Qf) Prod.fst measurable_fst
  let κ₁' : Kernel (EuclideanSpace ℝ nx × EuclideanSpace ℝ nx) (EuclideanSpace ℝ nx) :=
    Kernel.comap (ssmTransitionKernel f' hf' Qf') Prod.fst measurable_fst
  let κ₂ : Kernel (EuclideanSpace ℝ nx × EuclideanSpace ℝ nx) (EuclideanSpace ℝ ny) :=
    Kernel.comap (ssmObservationKernel h hh Rh) Prod.snd measurable_snd
  let κ₂' : Kernel (EuclideanSpace ℝ nx × EuclideanSpace ℝ nx) (EuclideanSpace ℝ ny) :=
    Kernel.comap (ssmObservationKernel h' hh' Rh') Prod.snd measurable_snd
  have hm₁ : Measurable (fun x ↦ klDiv (κ₁ x) (κ₁' x)) :=
    ProbabilityTheory.Kernel.measurable_klDiv κ₁ κ₁'
  have hm₂ : Measurable (fun x ↦ klDiv (κ₂ x) (κ₂' x)) :=
    ProbabilityTheory.Kernel.measurable_klDiv κ₂ κ₂'
  rw [difAuxProductJoint_def, difAuxProductJoint_def,
    TauCeti.klDiv_compProd_eq_add_lintegral]
  have hprod : (fun x : EuclideanSpace ℝ nx × EuclideanSpace ℝ nx ↦
        klDiv (difAuxProductKernel f hf Qf h hh Rh x)
          (difAuxProductKernel f' hf' Qf' h' hh' Rh' x)) =
      fun x ↦ klDiv (κ₂ x) (κ₂' x) + klDiv (κ₁ x) (κ₁' x) := by
    ext x
    rw [difAuxProductKernel_apply, difAuxProductKernel_apply, TauCeti.klDiv_prod_prod]
    simp only [κ₁, κ₁', κ₂, κ₂', Kernel.comap_apply, ssmTransitionKernel_apply,
      ssmObservationKernel_apply]
    exact add_comm _ _
  rw [hprod, lintegral_add_left hm₂, ← add_assoc]
  rfl

private lemma integrable_toReal_klDiv_multivariateGaussian {Ω nz : Type*} [MeasurableSpace Ω]
    [Fintype nz] [DecidableEq nz] {μ : Measure Ω} [IsFiniteMeasure μ]
    {g g' : Ω → EuclideanSpace ℝ nz} (hg : MemLp g 2 μ) (hg' : MemLp g' 2 μ)
    {S S' : Matrix nz nz ℝ} (hS : S.PosDef) (hS' : S'.PosDef) :
    Integrable (fun ω ↦
      (klDiv (multivariateGaussian (g ω) S) (multivariateGaussian (g' ω) S')).toReal) μ := by
  have hpt : (fun ω ↦ (klDiv (multivariateGaussian (g ω) S)
        (multivariateGaussian (g' ω) S')).toReal) =
      fun ω ↦ 2⁻¹ * (Real.log (S'.det / S.det) - (Fintype.card nz : ℝ) + (S'⁻¹ * S).trace +
        ⟪g' ω - g ω, S'⁻¹.toEuclideanLin (g' ω - g ω)⟫) := by
    ext ω
    exact toReal_klDiv_multivariateGaussian (g ω) (g' ω) hS hS'
  rw [hpt]
  have hdiff : MemLp (fun ω ↦ g' ω - g ω) 2 μ := hg'.sub hg
  have hquad : Integrable (fun ω ↦ ⟪g' ω - g ω, S'⁻¹.toEuclideanLin (g' ω - g ω)⟫) μ := by
    simpa only [real_inner_comm] using hdiff.integrable_inner_toEuclideanLin S'⁻¹
  exact ((integrable_const _).add hquad).const_mul 2⁻¹

private lemma lintegral_klDiv_multivariateGaussian_ne_top {Ω nz : Type*} [MeasurableSpace Ω]
    [Fintype nz] [DecidableEq nz] {μ : Measure Ω} [IsFiniteMeasure μ]
    {g g' : Ω → EuclideanSpace ℝ nz} (hg : MemLp g 2 μ) (hg' : MemLp g' 2 μ)
    {S S' : Matrix nz nz ℝ} (hS : S.PosDef) (hS' : S'.PosDef) :
    ∫⁻ ω, klDiv (multivariateGaussian (g ω) S) (multivariateGaussian (g' ω) S') ∂μ ≠ ∞ := by
  have hpt : (fun ω ↦ klDiv (multivariateGaussian (g ω) S)
        (multivariateGaussian (g' ω) S')) =
      fun ω ↦ ENNReal.ofReal
        ((klDiv (multivariateGaussian (g ω) S) (multivariateGaussian (g' ω) S')).toReal) := by
    ext ω
    exact (ENNReal.ofReal_toReal (klDiv_multivariateGaussian_ne_top hS hS')).symm
  rw [hpt]
  have hfi := (integrable_toReal_klDiv_multivariateGaussian hg hg' hS hS').hasFiniteIntegral
  have heq : (fun ω ↦ ‖(klDiv (multivariateGaussian (g ω) S)
        (multivariateGaussian (g' ω) S')).toReal‖ₑ) =
      fun ω ↦ ENNReal.ofReal
        ((klDiv (multivariateGaussian (g ω) S) (multivariateGaussian (g' ω) S')).toReal) := by
    ext ω
    exact Real.eNorm_of_nonneg ENNReal.toReal_nonneg
  rw [HasFiniteIntegral, heq] at hfi
  exact hfi.ne

/-- Real-valued exact KL decomposition for the auxiliary variables
`g_{k-1} = f(x_{k-1}) + ψ` (`ψ ~ N(0, αI)`) and `g_k = h(x_k) + φ` (`φ ~ N(0, βI)`) against an
affine Gaussian model with covariances `Ω_f + αI` and `Ω_h + βI`. -/
theorem toReal_klDiv_difAuxProductJoint_eq
    (pState qState : Measure (EuclideanSpace ℝ nx × EuclideanSpace ℝ nx))
    [IsProbabilityMeasure pState] [IsFiniteMeasure qState]
    (hState : klDiv pState qState ≠ ∞)
    (f : EuclideanSpace ℝ nx → EuclideanSpace ℝ nx)
    (hf : Measurable f) (hf_mem : MemLp (fun x ↦ f x.1) 2 pState)
    (h : EuclideanSpace ℝ nx → EuclideanSpace ℝ ny)
    (hh : Measurable h) (hh_mem : MemLp (fun x ↦ h x.2) 2 pState)
    (hp₁ : MemLp Prod.fst 2 pState) (hp₂ : MemLp Prod.snd 2 pState)
    (A_f : Matrix nx nx ℝ) (b_f : EuclideanSpace ℝ nx) {Ω_f : Matrix nx nx ℝ}
    (hΩ_f : Ω_f.PosSemidef)
    (A_h : Matrix ny nx ℝ) (b_h : EuclideanSpace ℝ ny) {Ω_h : Matrix ny ny ℝ}
    (hΩ_h : Ω_h.PosSemidef)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    let fAff : EuclideanSpace ℝ nx → EuclideanSpace ℝ nx := fun x ↦ A_f.toEuclideanLin x + b_f
    let hAff : EuclideanSpace ℝ nx → EuclideanSpace ℝ ny := fun x ↦ A_h.toEuclideanLin x + b_h
    have hfAff : Measurable fAff := (continuous_toEuclideanLin A_f).measurable.add_const b_f
    have hhAff : Measurable hAff := (continuous_toEuclideanLin A_h).measurable.add_const b_h
    (klDiv (difAuxProductJoint pState f hf (α • 1) h hh (β • 1))
        (difAuxProductJoint qState fAff hfAff (Ω_f + α • 1) hAff hhAff (Ω_h + β • 1))).toReal =
      (klDiv pState qState).toReal +
        ∫ x, (klDiv (multivariateGaussian (h x.2) (β • 1))
          (multivariateGaussian (hAff x.2) (Ω_h + β • 1))).toReal ∂pState +
        ∫ x, (klDiv (multivariateGaussian (f x.1) (α • 1))
          (multivariateGaussian (fAff x.1) (Ω_f + α • 1))).toReal ∂pState := by
  dsimp only
  let fAff : EuclideanSpace ℝ nx → EuclideanSpace ℝ nx := fun x ↦ A_f.toEuclideanLin x + b_f
  let hAff : EuclideanSpace ℝ nx → EuclideanSpace ℝ ny := fun x ↦ A_h.toEuclideanLin x + b_h
  have hfAff : Measurable fAff := (continuous_toEuclideanLin A_f).measurable.add_const b_f
  have hhAff : Measurable hAff := (continuous_toEuclideanLin A_h).measurable.add_const b_h
  have hαI : (α • (1 : Matrix nx nx ℝ)).PosDef := Matrix.PosDef.one.smul hα
  have hβI : (β • (1 : Matrix ny ny ℝ)).PosDef := Matrix.PosDef.one.smul hβ
  have hΩfα : (Ω_f + α • (1 : Matrix nx nx ℝ)).PosDef := hαI.posSemidef_add hΩ_f
  have hΩhβ : (Ω_h + β • (1 : Matrix ny ny ℝ)).PosDef := hβI.posSemidef_add hΩ_h
  have hfAff_mem : MemLp (fun x ↦ fAff x.1) 2 pState :=
    (hp₁.continuousLinearMap_comp (𝕜 := ℝ)
      (LinearMap.toContinuousLinearMap A_f.toEuclideanLin)).add (memLp_const b_f)
  have hhAff_mem : MemLp (fun x ↦ hAff x.2) 2 pState :=
    (hp₂.continuousLinearMap_comp (𝕜 := ℝ)
      (LinearMap.toContinuousLinearMap A_h.toEuclideanLin)).add (memLp_const b_h)
  have hlint_h : ∫⁻ x, klDiv (multivariateGaussian (h x.2) (β • 1))
        (multivariateGaussian (hAff x.2) (Ω_h + β • 1)) ∂pState ≠ ∞ :=
    lintegral_klDiv_multivariateGaussian_ne_top hh_mem hhAff_mem hβI hΩhβ
  have hlint_f : ∫⁻ x, klDiv (multivariateGaussian (f x.1) (α • 1))
        (multivariateGaussian (fAff x.1) (Ω_f + α • 1)) ∂pState ≠ ∞ :=
    lintegral_klDiv_multivariateGaussian_ne_top hf_mem hfAff_mem hαI hΩfα
  rw [klDiv_difAuxProductJoint_eq_add_lintegral pState qState f fAff hf hfAff (α • 1) (Ω_f + α • 1)
      h hAff hh hhAff (β • 1) (Ω_h + β • 1),
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hState, hlint_h⟩) hlint_f,
    ENNReal.toReal_add hState hlint_h]
  have hint_h : (∫⁻ x, klDiv (multivariateGaussian (h x.2) (β • 1))
        (multivariateGaussian (hAff x.2) (Ω_h + β • 1)) ∂pState).toReal =
      ∫ x, (klDiv (multivariateGaussian (h x.2) (β • 1))
        (multivariateGaussian (hAff x.2) (Ω_h + β • 1))).toReal ∂pState := by
    have hκ := integrable_toReal_klDiv_multivariateGaussian hh_mem hhAff_mem hβI hΩhβ
    have hm : AEMeasurable (fun x : EuclideanSpace ℝ nx × EuclideanSpace ℝ nx ↦
        klDiv (multivariateGaussian (h x.2) (β • 1))
          (multivariateGaussian (hAff x.2) (Ω_h + β • 1))) pState := by
      have heq : (fun x : EuclideanSpace ℝ nx × EuclideanSpace ℝ nx ↦
            klDiv (multivariateGaussian (h x.2) (β • 1))
              (multivariateGaussian (hAff x.2) (Ω_h + β • 1))) =
          fun x ↦ ENNReal.ofReal (klDiv (multivariateGaussian (h x.2) (β • 1))
            (multivariateGaussian (hAff x.2) (Ω_h + β • 1))).toReal := by
        ext x
        exact (ENNReal.ofReal_toReal (klDiv_multivariateGaussian_ne_top hβI hΩhβ)).symm
      rw [heq]
      exact hκ.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    exact (integral_toReal hm
      (ae_of_all _ fun x ↦ (klDiv_multivariateGaussian_ne_top hβI hΩhβ).lt_top)).symm
  have hint_f : (∫⁻ x, klDiv (multivariateGaussian (f x.1) (α • 1))
        (multivariateGaussian (fAff x.1) (Ω_f + α • 1)) ∂pState).toReal =
      ∫ x, (klDiv (multivariateGaussian (f x.1) (α • 1))
        (multivariateGaussian (fAff x.1) (Ω_f + α • 1))).toReal ∂pState := by
    have hκ := integrable_toReal_klDiv_multivariateGaussian hf_mem hfAff_mem hαI hΩfα
    have hm : AEMeasurable (fun x : EuclideanSpace ℝ nx × EuclideanSpace ℝ nx ↦
        klDiv (multivariateGaussian (f x.1) (α • 1))
          (multivariateGaussian (fAff x.1) (Ω_f + α • 1))) pState := by
      have heq : (fun x : EuclideanSpace ℝ nx × EuclideanSpace ℝ nx ↦
            klDiv (multivariateGaussian (f x.1) (α • 1))
              (multivariateGaussian (fAff x.1) (Ω_f + α • 1))) =
          fun x ↦ ENNReal.ofReal (klDiv (multivariateGaussian (f x.1) (α • 1))
            (multivariateGaussian (fAff x.1) (Ω_f + α • 1))).toReal := by
        ext x
        exact (ENNReal.ofReal_toReal (klDiv_multivariateGaussian_ne_top hαI hΩfα)).symm
      rw [heq]
      exact hκ.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    exact (integral_toReal hm
      (ae_of_all _ fun x ↦ (klDiv_multivariateGaussian_ne_top hαI hΩfα).lt_top)).symm
  rw [hint_h, hint_f]

/-- Concentration of the auxiliary noise perturbation as `α → 0⁺` (`dyniter.tex`, line 15):
for any `r > 0`, the probability that `‖z - g x‖ ≥ r` under `N(g x, α I)` vanishes as `α → 0⁺`. -/
theorem tendsto_difAux_prob_ge {nz : Type*} [Fintype nz] [DecidableEq nz]
    (g : EuclideanSpace ℝ nz → EuclideanSpace ℝ nz) (x : EuclideanSpace ℝ nz)
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun α : ℝ ↦
        (multivariateGaussian (g x) (α • (1 : Matrix nz nz ℝ))).real
          {z | r ≤ ‖z - g x‖})
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hbound : ∀ᶠ α in 𝓝[>] (0 : ℝ),
      0 ≤ (multivariateGaussian (g x) (α • (1 : Matrix nz nz ℝ))).real {z | r ≤ ‖z - g x‖} ∧
      (multivariateGaussian (g x) (α • (1 : Matrix nz nz ℝ))).real {z | r ≤ ‖z - g x‖} ≤
        α * (Fintype.card nz : ℝ) / r ^ 2 := by
    refine eventually_nhdsWithin_of_forall fun α (hα : 0 < α) ↦ ?_
    refine ⟨MeasureTheory.measureReal_nonneg, ?_⟩
    set μ := multivariateGaussian (g x) (α • (1 : Matrix nz nz ℝ))
    have hα_psd : (α • (1 : Matrix nz nz ℝ)).PosSemidef :=
      Matrix.PosSemidef.one.smul hα.le
    have hsub : {z : EuclideanSpace ℝ nz | r ≤ ‖z - g x‖} ⊆
        {z : EuclideanSpace ℝ nz | r ^ 2 ≤ ‖z - g x‖ ^ 2} := fun z hz ↦ by
      have hz' : r ≤ ‖z - g x‖ := hz
      exact pow_le_pow_left₀ hr.le hz' 2
    have hmono : μ.real {z | r ≤ ‖z - g x‖} ≤ μ.real {z | r ^ 2 ≤ ‖z - g x‖ ^ 2} :=
      MeasureTheory.measureReal_mono hsub
    have hint_norm : Integrable (fun z : EuclideanSpace ℝ nz ↦ ‖z - g x‖ ^ 2) μ := by
      have hsub_mem : MemLp (fun z : EuclideanSpace ℝ nz ↦ z - g x) 2 μ :=
        IsGaussian.memLp_two_id.sub (memLp_const (g x))
      exact hsub_mem.integrable_norm_pow two_ne_zero
    have hmarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
      (ae_of_all μ fun z ↦ sq_nonneg ‖z - g x‖) hint_norm (r ^ 2)
    have hquad : ∫ z, ‖z - g x‖ ^ 2 ∂μ = α * (Fintype.card nz : ℝ) := by
      have h1 := integral_inner_toEuclideanLin_sub_eq_trace_add
        (P := μ) IsGaussian.memLp_two_id Matrix.isHermitian_one (g x)
      dsimp only [μ] at h1
      rw [integral_id_multivariateGaussian, sub_self, Matrix.toLpLin_one, LinearMap.id_coe, id_eq,
        inner_zero_right, add_zero, Matrix.one_mul,
        TauCeti.Probability.covMatrix_multivariateGaussian (g x) hα_psd,
        Matrix.trace_smul, Matrix.trace_one, smul_eq_mul] at h1
      simpa only [Matrix.toLpLin_one, LinearMap.id_coe, id_eq, real_inner_self_eq_norm_sq] using h1
    rw [hquad] at hmarkov
    have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
    exact hmono.trans ((le_div_iff₀' hr2).mpr hmarkov)
  have hlim : Tendsto (fun α : ℝ ↦ α * (Fintype.card nz : ℝ) / r ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have ht : Tendsto (fun α : ℝ ↦ α * (Fintype.card nz : ℝ) / r ^ 2) (𝓝 0)
        (𝓝 (0 * (Fintype.card nz : ℝ) / r ^ 2)) :=
      ((continuous_id.mul continuous_const).div_const _).tendsto 0
    simpa only [zero_mul, zero_div] using ht.mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

end AuxiliaryKL

/-! ### 2. Surrogate KL Objective, Gaussian Marginals, and Decoupled SL Optimality -/

section SurrogateOptimality

variable {nx ny : Type*} [Fintype nx] [DecidableEq nx] [Fintype ny] [DecidableEq ny]

/-- First coordinate marginal of a joint multivariate Gaussian on `EuclideanSpace ℝ (nx ⊕ nx)`. -/
theorem gaussian_map_fst
    (mJoint : EuclideanSpace ℝ (nx ⊕ nx)) {SJoint : Matrix (nx ⊕ nx) (nx ⊕ nx) ℝ}
    (hS : SJoint.PosSemidef) :
    ((multivariateGaussian mJoint SJoint).map EuclideanSpace.sumEquivProd).map Prod.fst =
      multivariateGaussian (EuclideanSpace.sumEquivProd mJoint).1
        (SJoint.submatrix Sum.inl Sum.inl) := by
  let L : Matrix nx (nx ⊕ nx) ℝ := Matrix.fromCols 1 0
  have hfun : (Prod.fst ∘ (EuclideanSpace.sumEquivProd : EuclideanSpace ℝ (nx ⊕ nx) →
        EuclideanSpace ℝ nx × EuclideanSpace ℝ nx)) =
      fun z ↦ L.toEuclideanLin z + 0 := by
    ext z i
    dsimp only [L]
    rw [Function.comp_apply, add_zero, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
      Matrix.fromCols_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec, add_zero]
    rfl
  rw [Measure.map_map measurable_fst EuclideanSpace.sumEquivProd.continuous.measurable, hfun,
    TauCeti.Probability.map_affine_multivariateGaussian mJoint hS L 0]
  congr 1
  · ext i
    dsimp only [L]
    rw [add_zero, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.fromCols_mulVec,
      Matrix.one_mulVec, Matrix.zero_mulVec, add_zero]
    rfl
  · ext i j
    simp [L, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

/-- Second coordinate marginal of a joint multivariate Gaussian on `EuclideanSpace ℝ (nx ⊕ nx)`. -/
theorem gaussian_map_snd
    (mJoint : EuclideanSpace ℝ (nx ⊕ nx)) {SJoint : Matrix (nx ⊕ nx) (nx ⊕ nx) ℝ}
    (hS : SJoint.PosSemidef) :
    ((multivariateGaussian mJoint SJoint).map EuclideanSpace.sumEquivProd).map Prod.snd =
      multivariateGaussian (EuclideanSpace.sumEquivProd mJoint).2
        (SJoint.submatrix Sum.inr Sum.inr) := by
  let L : Matrix nx (nx ⊕ nx) ℝ := Matrix.fromCols 0 1
  have hfun : (Prod.snd ∘ (EuclideanSpace.sumEquivProd : EuclideanSpace ℝ (nx ⊕ nx) →
        EuclideanSpace ℝ nx × EuclideanSpace ℝ nx)) =
      fun z ↦ L.toEuclideanLin z + 0 := by
    ext z i
    dsimp only [L]
    rw [Function.comp_apply, add_zero, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
      Matrix.fromCols_mulVec, Matrix.zero_mulVec, Matrix.one_mulVec, zero_add]
    rfl
  rw [Measure.map_map measurable_snd EuclideanSpace.sumEquivProd.continuous.measurable, hfun,
    TauCeti.Probability.map_affine_multivariateGaussian mJoint hS L 0]
  congr 1
  · ext i
    dsimp only [L]
    rw [add_zero, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.fromCols_mulVec,
      Matrix.zero_mulVec, Matrix.one_mulVec, zero_add]
    rfl
  · ext i j
    simp [L, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

/-- Auxiliary-only iterative KL surrogate objective (`dyniter.tex`, lines 76–80) under the
`i`-th joint posterior approximation `qCurr`. -/
noncomputable def difAuxSurrogateLoss
    (qCurr : Measure (EuclideanSpace ℝ nx × EuclideanSpace ℝ nx))
    (f : EuclideanSpace ℝ nx → EuclideanSpace ℝ nx)
    (h : EuclideanSpace ℝ nx → EuclideanSpace ℝ ny)
    (α β : ℝ)
    (A_f : Matrix nx nx ℝ) (b_f : EuclideanSpace ℝ nx) (Ω_f : Matrix nx nx ℝ)
    (A_h : Matrix ny nx ℝ) (b_h : EuclideanSpace ℝ ny) (Ω_h : Matrix ny ny ℝ) : ℝ :=
  ∫ x, (klDiv (multivariateGaussian (h x.2) (β • 1))
      (multivariateGaussian (A_h.toEuclideanLin x.2 + b_h) (Ω_h + β • 1))).toReal ∂qCurr +
    ∫ x, (klDiv (multivariateGaussian (f x.1) (α • 1))
      (multivariateGaussian (A_f.toEuclideanLin x.1 + b_f) (Ω_f + α • 1))).toReal ∂qCurr

/-- Full iterative KL surrogate objective (`dyniter.tex`, lines 55–62) comparing `qCurr` and
`qNext` together with the expected auxiliary KL divergences. -/
noncomputable def difSurrogateLoss
    (qCurr qNext : Measure (EuclideanSpace ℝ nx × EuclideanSpace ℝ nx))
    (f : EuclideanSpace ℝ nx → EuclideanSpace ℝ nx)
    (h : EuclideanSpace ℝ nx → EuclideanSpace ℝ ny)
    (α β : ℝ)
    (A_f : Matrix nx nx ℝ) (b_f : EuclideanSpace ℝ nx) (Ω_f : Matrix nx nx ℝ)
    (A_h : Matrix ny nx ℝ) (b_h : EuclideanSpace ℝ ny) (Ω_h : Matrix ny ny ℝ) : ℝ :=
  (klDiv qCurr qNext).toReal +
    difAuxSurrogateLoss qCurr f h α β A_f b_f Ω_f A_h b_h Ω_h

/-- At a fixed point `qNext = qCurr`, the state-pair KL term vanishes and `difSurrogateLoss`
reduces to `difAuxSurrogateLoss`. -/
theorem difSurrogateLoss_self
    (qCurr : Measure (EuclideanSpace ℝ nx × EuclideanSpace ℝ nx)) [SigmaFinite qCurr]
    (f : EuclideanSpace ℝ nx → EuclideanSpace ℝ nx)
    (h : EuclideanSpace ℝ nx → EuclideanSpace ℝ ny)
    (α β : ℝ)
    (A_f : Matrix nx nx ℝ) (b_f : EuclideanSpace ℝ nx) (Ω_f : Matrix nx nx ℝ)
    (A_h : Matrix ny nx ℝ) (b_h : EuclideanSpace ℝ ny) (Ω_h : Matrix ny ny ℝ) :
    difSurrogateLoss qCurr qCurr f h α β A_f b_f Ω_f A_h b_h Ω_h =
      difAuxSurrogateLoss qCurr f h α β A_f b_f Ω_f A_h b_h Ω_h := by
  simp [difSurrogateLoss]

/-- **Decoupled statistical-linearization optimality for the DIF KL surrogate**
(`dyniter.tex`, lines 88–92): when `qCurr` is a joint multivariate Gaussian whose marginal
covariances `S₁₁` and `S₂₂` are positive definite, minimizing `difAuxSurrogateLoss` over all
affine parameters `(A'_f, b'_f, Ω'_f, A'_h, b'_h, Ω'_h)` decouples into the statistical
linearization of `f` against the smoothed marginal `N(m₁, S₁₁)` and of `h` against the
posterior marginal `N(m₂, S₂₂)`. -/
theorem difAuxSurrogateLoss_sl_optimal
    (mJoint : EuclideanSpace ℝ (nx ⊕ nx)) {SJoint : Matrix (nx ⊕ nx) (nx ⊕ nx) ℝ}
    (hS : SJoint.PosSemidef)
    (hS₁₁ : (SJoint.submatrix Sum.inl Sum.inl).PosDef)
    (hS₂₂ : (SJoint.submatrix Sum.inr Sum.inr).PosDef)
    (f : EuclideanSpace ℝ nx → EuclideanSpace ℝ nx)
    (h : EuclideanSpace ℝ nx → EuclideanSpace ℝ ny)
    (hf : MemLp f 2 (multivariateGaussian (EuclideanSpace.sumEquivProd mJoint).1
      (SJoint.submatrix Sum.inl Sum.inl)))
    (hh : MemLp h 2 (multivariateGaussian (EuclideanSpace.sumEquivProd mJoint).2
      (SJoint.submatrix Sum.inr Sum.inr)))
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (A'_f : Matrix nx nx ℝ) (b'_f : EuclideanSpace ℝ nx) {Ω'_f : Matrix nx nx ℝ}
    (hΩ'_f : Ω'_f.PosSemidef)
    (A'_h : Matrix ny nx ℝ) (b'_h : EuclideanSpace ℝ ny) {Ω'_h : Matrix ny ny ℝ}
    (hΩ'_h : Ω'_h.PosSemidef) :
    let qCurr := (multivariateGaussian mJoint SJoint).map EuclideanSpace.sumEquivProd
    let m₁ := (EuclideanSpace.sumEquivProd mJoint).1
    let S₁₁ := SJoint.submatrix Sum.inl Sum.inl
    let m₂ := (EuclideanSpace.sumEquivProd mJoint).2
    let S₂₂ := SJoint.submatrix Sum.inr Sum.inr
    difAuxSurrogateLoss qCurr f h α β
        (slMatrix f m₁ S₁₁) (slOffset f m₁ S₁₁) (slErrorCov f m₁ S₁₁)
        (slMatrix h m₂ S₂₂) (slOffset h m₂ S₂₂) (slErrorCov h m₂ S₂₂) ≤
      difAuxSurrogateLoss qCurr f h α β A'_f b'_f Ω'_f A'_h b'_h Ω'_h := by
  dsimp only
  set qCurr := (multivariateGaussian mJoint SJoint).map EuclideanSpace.sumEquivProd
  set m₁ := (EuclideanSpace.sumEquivProd mJoint).1
  set S₁₁ := SJoint.submatrix Sum.inl Sum.inl
  set m₂ := (EuclideanSpace.sumEquivProd mJoint).2
  set S₂₂ := SJoint.submatrix Sum.inr Sum.inr
  have hq₁ : qCurr.map Prod.fst = multivariateGaussian m₁ S₁₁ := gaussian_map_fst mJoint hS
  have hq₂ : qCurr.map Prod.snd = multivariateGaussian m₂ S₂₂ := gaussian_map_snd mJoint hS
  have hint_fst : ∀ (A : Matrix nx nx ℝ) (b : EuclideanSpace ℝ nx) {Ω : Matrix nx nx ℝ},
      Ω.PosSemidef →
      ∫ p, (klDiv (multivariateGaussian (f p.1) (α • 1))
        (multivariateGaussian (A.toEuclideanLin p.1 + b) (Ω + α • 1))).toReal ∂qCurr =
      ∫ x, (klDiv (multivariateGaussian (f x) (α • 1))
        (multivariateGaussian (A.toEuclideanLin x + b) (Ω + α • 1))).toReal
        ∂(multivariateGaussian m₁ S₁₁) := by
    intro A b Ω hΩ
    have hαI : (α • (1 : Matrix nx nx ℝ)).PosDef := Matrix.PosDef.one.smul hα
    have hΩα : (Ω + α • (1 : Matrix nx nx ℝ)).PosDef := hαI.posSemidef_add hΩ
    have haff : MemLp (fun x : EuclideanSpace ℝ nx ↦ A.toEuclideanLin x + b) 2
        (multivariateGaussian m₁ S₁₁) :=
      (IsGaussian.memLp_two_id.continuousLinearMap_comp (𝕜 := ℝ)
        (LinearMap.toContinuousLinearMap A.toEuclideanLin)).add (memLp_const b)
    have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ nx ↦
        (klDiv (multivariateGaussian (f x) (α • 1))
          (multivariateGaussian (A.toEuclideanLin x + b) (Ω + α • 1))).toReal)
        (qCurr.map Prod.fst) := by
      rw [hq₁]
      exact (integrable_toReal_klDiv_multivariateGaussian hf haff hαI hΩα).aestronglyMeasurable
    rw [← hq₁]
    exact (integral_map measurable_fst.aemeasurable hmeas).symm
  have hint_snd : ∀ (A : Matrix ny nx ℝ) (b : EuclideanSpace ℝ ny) {Ω : Matrix ny ny ℝ},
      Ω.PosSemidef →
      ∫ p, (klDiv (multivariateGaussian (h p.2) (β • 1))
        (multivariateGaussian (A.toEuclideanLin p.2 + b) (Ω + β • 1))).toReal ∂qCurr =
      ∫ x, (klDiv (multivariateGaussian (h x) (β • 1))
        (multivariateGaussian (A.toEuclideanLin x + b) (Ω + β • 1))).toReal
        ∂(multivariateGaussian m₂ S₂₂) := by
    intro A b Ω hΩ
    have hβI : (β • (1 : Matrix ny ny ℝ)).PosDef := Matrix.PosDef.one.smul hβ
    have hΩβ : (Ω + β • (1 : Matrix ny ny ℝ)).PosDef := hβI.posSemidef_add hΩ
    have haff : MemLp (fun x : EuclideanSpace ℝ nx ↦ A.toEuclideanLin x + b) 2
        (multivariateGaussian m₂ S₂₂) :=
      (IsGaussian.memLp_two_id.continuousLinearMap_comp (𝕜 := ℝ)
        (LinearMap.toContinuousLinearMap A.toEuclideanLin)).add (memLp_const b)
    have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ nx ↦
        (klDiv (multivariateGaussian (h x) (β • 1))
          (multivariateGaussian (A.toEuclideanLin x + b) (Ω + β • 1))).toReal)
        (qCurr.map Prod.snd) := by
      rw [hq₂]
      exact (integrable_toReal_klDiv_multivariateGaussian hh haff hβI hΩβ).aestronglyMeasurable
    rw [← hq₂]
    exact (integral_map measurable_snd.aemeasurable hmeas).symm
  rw [difAuxSurrogateLoss, difAuxSurrogateLoss,
    hint_snd (slMatrix h m₂ S₂₂) (slOffset h m₂ S₂₂) (posSemidef_slErrorCov hS₂₂ hh),
    hint_fst (slMatrix f m₁ S₁₁) (slOffset f m₁ S₁₁) (posSemidef_slErrorCov hS₁₁ hf),
    hint_snd A'_h b'_h hΩ'_h, hint_fst A'_f b'_f hΩ'_f]
  exact add_le_add (sl_kl_optimality hS₂₂ hh hβ A'_h b'_h hΩ'_h)
    (sl_kl_optimality hS₁₁ hf hα A'_f b'_f hΩ'_f)

end SurrogateOptimality

/-! ### 3. DIF Algorithms, Frozen-Covariance Variant, IEKF/IPLF Comparison, and 1D Cubic Witness -/

section DIFAlgorithms

section CoreDefinitions

variable {nx ny : Type*} [Fintype nx] [DecidableEq nx] [Fintype ny] [DecidableEq ny]

/-- Analytical linearization rule returning `(fderiv, offset, 0)`. -/
noncomputable def analyticalAffine {nz : Type*}
    (g : EuclideanSpace ℝ nx → EuclideanSpace ℝ nz)
    (xbar : EuclideanSpace ℝ nx) (_Pbar : Matrix nx nx ℝ) :
    Matrix nz nx ℝ × EuclideanSpace ℝ nz × Matrix nz nz ℝ :=
  (analyticalLinearizationMatrix g xbar, analyticalLinearizationOffset g xbar, 0)

/-- Definitional unfolding of `analyticalAffine`. -/
lemma analyticalAffine_def {nz : Type*}
    (g : EuclideanSpace ℝ nx → EuclideanSpace ℝ nz)
    (xbar : EuclideanSpace ℝ nx) (Pbar : Matrix nx nx ℝ) :
    analyticalAffine g xbar Pbar =
      (analyticalLinearizationMatrix g xbar, analyticalLinearizationOffset g xbar, 0) := rfl

/-- Statistical linearization rule returning `(slMatrix, slOffset, slErrorCov)`. -/
noncomputable def statisticalAffine {nz : Type*} [Fintype nz]
    (g : EuclideanSpace ℝ nx → EuclideanSpace ℝ nz)
    (xbar : EuclideanSpace ℝ nx) (Pbar : Matrix nx nx ℝ) :
    Matrix nz nx ℝ × EuclideanSpace ℝ nz × Matrix nz nz ℝ :=
  (slMatrix g xbar Pbar, slOffset g xbar Pbar, slErrorCov g xbar Pbar)

/-- Definitional unfolding of `statisticalAffine`. -/
lemma statisticalAffine_def {nz : Type*} [Fintype nz]
    (g : EuclideanSpace ℝ nx → EuclideanSpace ℝ nz)
    (xbar : EuclideanSpace ℝ nx) (Pbar : Matrix nx nx ℝ) :
    statisticalAffine g xbar Pbar =
      (slMatrix g xbar Pbar, slOffset g xbar Pbar, slErrorCov g xbar Pbar) := rfl

/-- **Single step of a dynamically iterated filter**: given
linearization rules `linF`, `linH`, noise covariances `Q`, `R`, prior `(x₀, P₀)`, observation `y`,
and current linearization moments `(xbarPrev, PbarPrev, xbarCurr, PbarCurr)`, executes:
1. Linearize `f` about `(xbarPrev, PbarPrev)`;
2. Compute time update `(xPred, PPred)`;
3. Linearize `h` about `(xbarCurr, PbarCurr)`;
4. Compute measurement update `(xFilt, PFilt)`;
5. Compute RTS smoothing step `(xSmooth, PSmooth)`. -/
noncomputable def difSingleStep
    (linF : EuclideanSpace ℝ nx → Matrix nx nx ℝ →
      Matrix nx nx ℝ × EuclideanSpace ℝ nx × Matrix nx nx ℝ)
    (linH : EuclideanSpace ℝ nx → Matrix nx nx ℝ →
      Matrix ny nx ℝ × EuclideanSpace ℝ ny × Matrix ny ny ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix ny ny ℝ)
    (x₀ : EuclideanSpace ℝ nx) (P₀ : Matrix nx nx ℝ) (y : EuclideanSpace ℝ ny)
    (xbarPrev : EuclideanSpace ℝ nx) (PbarPrev : Matrix nx nx ℝ)
    (xbarCurr : EuclideanSpace ℝ nx) (PbarCurr : Matrix nx nx ℝ) :
    EuclideanSpace ℝ nx × Matrix nx nx ℝ × EuclideanSpace ℝ nx × Matrix nx nx ℝ :=
  let (A_f, b_f, Ω_f) := linF xbarPrev PbarPrev
  let xPred := kfTimeUpdateMean A_f b_f x₀
  let PPred := kfTimeUpdateCov A_f (Q + Ω_f) P₀
  let (A_h, b_h, Ω_h) := linH xbarCurr PbarCurr
  let K := kalmanFilterGain A_h (R + Ω_h) PPred
  let xFilt := kfMeasUpdateMean A_h b_h y xPred K
  let PFilt := kalmanMeasUpdateCov A_h (R + Ω_h) PPred
  let G := rtsSmoothingGain A_f (Q + Ω_f) P₀
  let xSmooth := rtsSmoothMean x₀ xPred xFilt G
  let PSmooth := rtsSmoothCov P₀ PPred PFilt G
  (xSmooth, PSmooth, xFilt, PFilt)

/-- Definitional unfolding of `difSingleStep`. -/
lemma difSingleStep_def
    (linF : EuclideanSpace ℝ nx → Matrix nx nx ℝ →
      Matrix nx nx ℝ × EuclideanSpace ℝ nx × Matrix nx nx ℝ)
    (linH : EuclideanSpace ℝ nx → Matrix nx nx ℝ →
      Matrix ny nx ℝ × EuclideanSpace ℝ ny × Matrix ny ny ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix ny ny ℝ)
    (x₀ : EuclideanSpace ℝ nx) (P₀ : Matrix nx nx ℝ) (y : EuclideanSpace ℝ ny)
    (xbarPrev : EuclideanSpace ℝ nx) (PbarPrev : Matrix nx nx ℝ)
    (xbarCurr : EuclideanSpace ℝ nx) (PbarCurr : Matrix nx nx ℝ) :
    difSingleStep linF linH Q R x₀ P₀ y xbarPrev PbarPrev xbarCurr PbarCurr =
      let (A_f, b_f, Ω_f) := linF xbarPrev PbarPrev
      let xPred := kfTimeUpdateMean A_f b_f x₀
      let PPred := kfTimeUpdateCov A_f (Q + Ω_f) P₀
      let (A_h, b_h, Ω_h) := linH xbarCurr PbarCurr
      let K := kalmanFilterGain A_h (R + Ω_h) PPred
      let xFilt := kfMeasUpdateMean A_h b_h y xPred K
      let PFilt := kalmanMeasUpdateCov A_h (R + Ω_h) PPred
      let G := rtsSmoothingGain A_f (Q + Ω_f) P₀
      let xSmooth := rtsSmoothMean x₀ xPred xFilt G
      let PSmooth := rtsSmoothCov P₀ PPred PFilt G
      (xSmooth, PSmooth, xFilt, PFilt) := rfl

/-- Initializer of the dynamically iterated filter (, lines 1–5):
linearizes `f` at `(x₀, P₀)` and `h` at the resulting predictive distribution `(xPred⁰, PPred⁰)`
to produce `(xSmooth⁰, PSmooth⁰, xFilt⁰, PFilt⁰)`. -/
noncomputable def difInit
    (linF : EuclideanSpace ℝ nx → Matrix nx nx ℝ →
      Matrix nx nx ℝ × EuclideanSpace ℝ nx × Matrix nx nx ℝ)
    (linH : EuclideanSpace ℝ nx → Matrix nx nx ℝ →
      Matrix ny nx ℝ × EuclideanSpace ℝ ny × Matrix ny ny ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix ny ny ℝ)
    (x₀ : EuclideanSpace ℝ nx) (P₀ : Matrix nx nx ℝ) (y : EuclideanSpace ℝ ny) :
    EuclideanSpace ℝ nx × Matrix nx nx ℝ × EuclideanSpace ℝ nx × Matrix nx nx ℝ :=
  let (A_f, b_f, Ω_f) := linF x₀ P₀
  let xPred := kfTimeUpdateMean A_f b_f x₀
  let PPred := kfTimeUpdateCov A_f (Q + Ω_f) P₀
  difSingleStep linF linH Q R x₀ P₀ y x₀ P₀ xPred PPred

/-- Definitional unfolding of `difInit`. -/
lemma difInit_def
    (linF : EuclideanSpace ℝ nx → Matrix nx nx ℝ →
      Matrix nx nx ℝ × EuclideanSpace ℝ nx × Matrix nx nx ℝ)
    (linH : EuclideanSpace ℝ nx → Matrix nx nx ℝ →
      Matrix ny nx ℝ × EuclideanSpace ℝ ny × Matrix ny ny ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix ny ny ℝ)
    (x₀ : EuclideanSpace ℝ nx) (P₀ : Matrix nx nx ℝ) (y : EuclideanSpace ℝ ny) :
    difInit linF linH Q R x₀ P₀ y =
      let (A_f, b_f, Ω_f) := linF x₀ P₀
      let xPred := kfTimeUpdateMean A_f b_f x₀
      let PPred := kfTimeUpdateCov A_f (Q + Ω_f) P₀
      difSingleStep linF linH Q R x₀ P₀ y x₀ P₀ xPred PPred := rfl

/-- Inner loop of the dynamically iterated filter, performing `n` steps of
`difSingleStep` from `init`. -/
noncomputable def difInnerLoop
    (linF : EuclideanSpace ℝ nx → Matrix nx nx ℝ →
      Matrix nx nx ℝ × EuclideanSpace ℝ nx × Matrix nx nx ℝ)
    (linH : EuclideanSpace ℝ nx → Matrix nx nx ℝ →
      Matrix ny nx ℝ × EuclideanSpace ℝ ny × Matrix ny ny ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix ny ny ℝ)
    (x₀ : EuclideanSpace ℝ nx) (P₀ : Matrix nx nx ℝ) (y : EuclideanSpace ℝ ny)
    (n : ℕ)
    (init : EuclideanSpace ℝ nx × Matrix nx nx ℝ × EuclideanSpace ℝ nx × Matrix nx nx ℝ) :
    EuclideanSpace ℝ nx × Matrix nx nx ℝ × EuclideanSpace ℝ nx × Matrix nx nx ℝ :=
  (fun s ↦ difSingleStep linF linH Q R x₀ P₀ y s.1 s.2.1 s.2.2.1 s.2.2.2)^[n] init

/-- Definitional unfolding of `difInnerLoop`. -/
lemma difInnerLoop_def
    (linF : EuclideanSpace ℝ nx → Matrix nx nx ℝ →
      Matrix nx nx ℝ × EuclideanSpace ℝ nx × Matrix nx nx ℝ)
    (linH : EuclideanSpace ℝ nx → Matrix nx nx ℝ →
      Matrix ny nx ℝ × EuclideanSpace ℝ ny × Matrix ny ny ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix ny ny ℝ)
    (x₀ : EuclideanSpace ℝ nx) (P₀ : Matrix nx nx ℝ) (y : EuclideanSpace ℝ ny)
    (n : ℕ)
    (init : EuclideanSpace ℝ nx × Matrix nx nx ℝ × EuclideanSpace ℝ nx × Matrix nx nx ℝ) :
    difInnerLoop linF linH Q R x₀ P₀ y n init =
      (fun s ↦ difSingleStep linF linH Q R x₀ P₀ y s.1 s.2.1 s.2.2.1 s.2.2.2)^[n] init := rfl

/-- Complete dynamically iterated filter running `n` inner
iterations from `difInit`. -/
noncomputable def difFilter
    (linF : EuclideanSpace ℝ nx → Matrix nx nx ℝ →
      Matrix nx nx ℝ × EuclideanSpace ℝ nx × Matrix nx nx ℝ)
    (linH : EuclideanSpace ℝ nx → Matrix nx nx ℝ →
      Matrix ny nx ℝ × EuclideanSpace ℝ ny × Matrix ny ny ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix ny ny ℝ)
    (x₀ : EuclideanSpace ℝ nx) (P₀ : Matrix nx nx ℝ) (y : EuclideanSpace ℝ ny)
    (n : ℕ) :
    EuclideanSpace ℝ nx × Matrix nx nx ℝ × EuclideanSpace ℝ nx × Matrix nx nx ℝ :=
  difInnerLoop linF linH Q R x₀ P₀ y n (difInit linF linH Q R x₀ P₀ y)

/-- Definitional unfolding of `difFilter`. -/
lemma difFilter_def
    (linF : EuclideanSpace ℝ nx → Matrix nx nx ℝ →
      Matrix nx nx ℝ × EuclideanSpace ℝ nx × Matrix nx nx ℝ)
    (linH : EuclideanSpace ℝ nx → Matrix nx nx ℝ →
      Matrix ny nx ℝ × EuclideanSpace ℝ ny × Matrix ny ny ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix ny ny ℝ)
    (x₀ : EuclideanSpace ℝ nx) (P₀ : Matrix nx nx ℝ) (y : EuclideanSpace ℝ ny)
    (n : ℕ) :
    difFilter linF linH Q R x₀ P₀ y n =
      difInnerLoop linF linH Q R x₀ P₀ y n (difInit linF linH Q R x₀ P₀ y) := rfl

/-- Frozen-covariance DIF variant (`dyniter.tex`, line 154, modeling DIUKF): maintains
`PbarPrev = P₀` and `PbarCurr = PPredⁱ` during `n` mean updates and computes the updated
covariances on the final step. -/
noncomputable def difFrozenCovFilter
    (linF : EuclideanSpace ℝ nx → Matrix nx nx ℝ →
      Matrix nx nx ℝ × EuclideanSpace ℝ nx × Matrix nx nx ℝ)
    (linH : EuclideanSpace ℝ nx → Matrix nx nx ℝ →
      Matrix ny nx ℝ × EuclideanSpace ℝ ny × Matrix ny ny ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix ny ny ℝ)
    (x₀ : EuclideanSpace ℝ nx) (P₀ : Matrix nx nx ℝ) (y : EuclideanSpace ℝ ny)
    (n : ℕ) :
    EuclideanSpace ℝ nx × Matrix nx nx ℝ × EuclideanSpace ℝ nx × Matrix nx nx ℝ :=
  let init := difInit linF linH Q R x₀ P₀ y
  let stepMeans : EuclideanSpace ℝ nx × EuclideanSpace ℝ nx →
      EuclideanSpace ℝ nx × EuclideanSpace ℝ nx := fun s ↦
    let (A_f, _b_f, Ω_f) := linF s.1 P₀
    let PPred := kfTimeUpdateCov A_f (Q + Ω_f) P₀
    let out := difSingleStep linF linH Q R x₀ P₀ y s.1 P₀ s.2 PPred
    (out.1, out.2.2.1)
  let finalMeans := stepMeans^[n] (init.1, init.2.2.1)
  let (A_f, _b_f, Ω_f) := linF finalMeans.1 P₀
  let PPred := kfTimeUpdateCov A_f (Q + Ω_f) P₀
  difSingleStep linF linH Q R x₀ P₀ y finalMeans.1 P₀ finalMeans.2 PPred

/-- Standard iterated filter baseline (IEKF/IPLF; , dotted orange):
computes the time update `(xPred⁰, PPred⁰)` once from `(x₀, P₀)` and iterates only the
measurement update by re-linearizing `h` around the previous filtered state `(xFilt, PFilt)`. -/
noncomputable def standardIteratedFilter
    (linF : EuclideanSpace ℝ nx → Matrix nx nx ℝ →
      Matrix nx nx ℝ × EuclideanSpace ℝ nx × Matrix nx nx ℝ)
    (linH : EuclideanSpace ℝ nx → Matrix nx nx ℝ →
      Matrix ny nx ℝ × EuclideanSpace ℝ ny × Matrix ny ny ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix ny ny ℝ)
    (x₀ : EuclideanSpace ℝ nx) (P₀ : Matrix nx nx ℝ) (y : EuclideanSpace ℝ ny)
    (n : ℕ) :
    EuclideanSpace ℝ nx × Matrix nx nx ℝ :=
  let (A_f, b_f, Ω_f) := linF x₀ P₀
  let xPred := kfTimeUpdateMean A_f b_f x₀
  let PPred := kfTimeUpdateCov A_f (Q + Ω_f) P₀
  let muStep : EuclideanSpace ℝ nx × Matrix nx nx ℝ →
      EuclideanSpace ℝ nx × Matrix nx nx ℝ := fun s ↦
    let (A_h, b_h, Ω_h) := linH s.1 s.2
    let K := kalmanFilterGain A_h (R + Ω_h) PPred
    (kfMeasUpdateMean A_h b_h y xPred K, kalmanMeasUpdateCov A_h (R + Ω_h) PPred)
  muStep^[n + 1] (xPred, PPred)

/-- Definitional unfolding of `standardIteratedFilter`. -/
lemma standardIteratedFilter_def
    (linF : EuclideanSpace ℝ nx → Matrix nx nx ℝ →
      Matrix nx nx ℝ × EuclideanSpace ℝ nx × Matrix nx nx ℝ)
    (linH : EuclideanSpace ℝ nx → Matrix nx nx ℝ →
      Matrix ny nx ℝ × EuclideanSpace ℝ ny × Matrix ny ny ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix ny ny ℝ)
    (x₀ : EuclideanSpace ℝ nx) (P₀ : Matrix nx nx ℝ) (y : EuclideanSpace ℝ ny)
    (n : ℕ) :
    standardIteratedFilter linF linH Q R x₀ P₀ y n =
      let (A_f, b_f, Ω_f) := linF x₀ P₀
      let xPred := kfTimeUpdateMean A_f b_f x₀
      let PPred := kfTimeUpdateCov A_f (Q + Ω_f) P₀
      let muStep : EuclideanSpace ℝ nx × Matrix nx nx ℝ →
          EuclideanSpace ℝ nx × Matrix nx nx ℝ := fun s ↦
        let (A_h, b_h, Ω_h) := linH s.1 s.2
        let K := kalmanFilterGain A_h (R + Ω_h) PPred
        (kfMeasUpdateMean A_h b_h y xPred K, kalmanMeasUpdateCov A_h (R + Ω_h) PPred)
      muStep^[n + 1] (xPred, PPred) := rfl

end CoreDefinitions

section DIFProperties

variable {nx ny : Type*} [Fintype nx] [DecidableEq nx] [Fintype ny] [DecidableEq ny]

/-- Positive definiteness preservation across `difSingleStep`: if `P₀`, `Q + Ω_f`, and `R + Ω_h`
are positive definite, then both `PSmooth` and `PFilt` returned by `difSingleStep` are positive
definite. -/
theorem difSingleStep_cov_posDef
    (linF : EuclideanSpace ℝ nx → Matrix nx nx ℝ →
      Matrix nx nx ℝ × EuclideanSpace ℝ nx × Matrix nx nx ℝ)
    (linH : EuclideanSpace ℝ nx → Matrix nx nx ℝ →
      Matrix ny nx ℝ × EuclideanSpace ℝ ny × Matrix ny ny ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix ny ny ℝ)
    (x₀ : EuclideanSpace ℝ nx) {P₀ : Matrix nx nx ℝ} (y : EuclideanSpace ℝ ny)
    (xbarPrev : EuclideanSpace ℝ nx) (PbarPrev : Matrix nx nx ℝ)
    (xbarCurr : EuclideanSpace ℝ nx) (PbarCurr : Matrix nx nx ℝ)
    (hP₀ : P₀.PosDef)
    (hQ : (Q + (linF xbarPrev PbarPrev).2.2).PosDef)
    (hR : (R + (linH xbarCurr PbarCurr).2.2).PosDef) :
    let out := difSingleStep linF linH Q R x₀ P₀ y xbarPrev PbarPrev xbarCurr PbarCurr
    out.2.1.PosDef ∧ out.2.2.2.PosDef := by
  dsimp only [difSingleStep]
  set PPred := kfTimeUpdateCov (linF xbarPrev PbarPrev).1 (Q + (linF xbarPrev PbarPrev).2.2) P₀
  have hPPred : PPred.PosDef := posDef_kfTimeUpdateCov _ hP₀.posSemidef hQ
  have hPFilt : (kalmanMeasUpdateCov (linH xbarCurr PbarCurr).1
      (R + (linH xbarCurr PbarCurr).2.2) PPred).PosDef :=
    posDef_kalmanMeasUpdateCov_of_posDef _ hPPred hR
  refine ⟨?_, hPFilt⟩
  have hPPred_eq : PPred = (linF xbarPrev PbarPrev).1 * P₀ * (linF xbarPrev PbarPrev).1ᵀ +
      (Q + (linF xbarPrev PbarPrev).2.2) := kfTimeUpdateCov_def _ _ _
  rw [hPPred_eq]
  exact posDef_rtsSmoothCov _ hP₀ hQ hPFilt.posSemidef

/-- **Exact Bayesian interpretation of `difSingleStep`**: the output `(xSmooth, PSmooth, xFilt,
PFilt)` of `difSingleStep`
gives the conditional mean and block diagonal covariances of the exact two-step RTS conditional
Gaussian law `affine_twoStep_rts_condDistrib` under the linearized affine model. -/
theorem difSingleStep_exact_condDistrib
    (linF : EuclideanSpace ℝ nx → Matrix nx nx ℝ →
      Matrix nx nx ℝ × EuclideanSpace ℝ nx × Matrix nx nx ℝ)
    (linH : EuclideanSpace ℝ nx → Matrix nx nx ℝ →
      Matrix ny nx ℝ × EuclideanSpace ℝ ny × Matrix ny ny ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix ny ny ℝ)
    (x₀ : EuclideanSpace ℝ nx) {P₀ : Matrix nx nx ℝ}
    (xbarPrev : EuclideanSpace ℝ nx) (PbarPrev : Matrix nx nx ℝ)
    (xbarCurr : EuclideanSpace ℝ nx) (PbarCurr : Matrix nx nx ℝ)
    (hP₀ : P₀.PosDef)
    (hQ : (Q + (linF xbarPrev PbarPrev).2.2).PosDef)
    (hR : (R + (linH xbarCurr PbarCurr).2.2).PosDef) :
    let (A_f, b_f, Ω_f) := linF xbarPrev PbarPrev
    let (A_h, b_h, Ω_h) := linH xbarCurr PbarCurr
    let Qtilde := Q + Ω_f
    let Rtilde := R + Ω_h
    let μNoise := (multivariateGaussian 0 Qtilde).prod (multivariateGaussian 0 Rtilde)
    let μBase := (multivariateGaussian x₀ P₀).prod μNoise
    let Xpair : EuclideanSpace ℝ nx × (EuclideanSpace ℝ nx × EuclideanSpace ℝ ny) →
        EuclideanSpace ℝ (nx ⊕ nx) :=
      fun p ↦ EuclideanSpace.sumEquivProd.symm (p.1, A_f.toEuclideanLin p.1 + b_f + p.2.1)
    let Y : EuclideanSpace ℝ nx × (EuclideanSpace ℝ nx × EuclideanSpace ℝ ny) →
        EuclideanSpace ℝ ny :=
      fun p ↦ A_h.toEuclideanLin (A_f.toEuclideanLin p.1 + b_f + p.2.1) + b_h + p.2.2
    condDistrib Xpair Y μBase =ᵐ[μBase.map Y] fun y ↦
      let out := difSingleStep linF linH Q R x₀ P₀ y xbarPrev PbarPrev xbarCurr PbarCurr
      multivariateGaussian (EuclideanSpace.sumEquivProd.symm (out.1, out.2.2.1))
        (Matrix.fromBlocks out.2.1
          (rtsSmoothingGain A_f Qtilde P₀ * out.2.2.2)
          (out.2.2.2 * (rtsSmoothingGain A_f Qtilde P₀)ᵀ) out.2.2.2) := by
  dsimp only
  set A_f := (linF xbarPrev PbarPrev).1
  set b_f := (linF xbarPrev PbarPrev).2.1
  set Ω_f := (linF xbarPrev PbarPrev).2.2
  set A_h := (linH xbarCurr PbarCurr).1
  set b_h := (linH xbarCurr PbarCurr).2.1
  set Ω_h := (linH xbarCurr PbarCurr).2.2
  have hcond := affine_twoStep_rts_condDistrib A_f A_h x₀ b_f b_h hP₀ hQ hR
  filter_upwards [hcond] with y hy
  rw [hy, inv_jointTwoStepPrecision_eq_fromBlocks A_f A_h hP₀ hQ hR]
  have hout : difSingleStep linF linH Q R x₀ P₀ y xbarPrev PbarPrev xbarCurr PbarCurr =
      (rtsSmoothMean x₀ (A_f.toEuclideanLin x₀ + b_f)
          (kfMeasUpdateMean A_h b_h y (A_f.toEuclideanLin x₀ + b_f)
            (kalmanFilterGain A_h (R + Ω_h) (kalmanTimeUpdateCov A_f 1 (Q + Ω_f) P₀)))
          (rtsSmoothingGain A_f (Q + Ω_f) P₀),
        rtsSmoothCov P₀ (kalmanTimeUpdateCov A_f 1 (Q + Ω_f) P₀)
          (kalmanMeasUpdateCov A_h (R + Ω_h) (kalmanTimeUpdateCov A_f 1 (Q + Ω_f) P₀))
          (rtsSmoothingGain A_f (Q + Ω_f) P₀),
        kfMeasUpdateMean A_h b_h y (A_f.toEuclideanLin x₀ + b_f)
          (kalmanFilterGain A_h (R + Ω_h) (kalmanTimeUpdateCov A_f 1 (Q + Ω_f) P₀)),
        kalmanMeasUpdateCov A_h (R + Ω_h) (kalmanTimeUpdateCov A_f 1 (Q + Ω_f) P₀)) := by
    rw [difSingleStep_def]
    dsimp only
    rw [kfTimeUpdateMean_def, kfTimeUpdateCov_eq_kalmanTimeUpdateCov]
  rw [hout]

/-- At iteration `0`, `difFilter` returns `difInit`, and its filtered pair `(xFilt⁰, PFilt⁰)`
coincides with the non-iterated baseline `standardIteratedFilter ... 0` (EKF/IPLF;
). -/
theorem difFilter_zero_eq_difInit
    (linF : EuclideanSpace ℝ nx → Matrix nx nx ℝ →
      Matrix nx nx ℝ × EuclideanSpace ℝ nx × Matrix nx nx ℝ)
    (linH : EuclideanSpace ℝ nx → Matrix nx nx ℝ →
      Matrix ny nx ℝ × EuclideanSpace ℝ ny × Matrix ny ny ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix ny ny ℝ)
    (x₀ : EuclideanSpace ℝ nx) (P₀ : Matrix nx nx ℝ) (y : EuclideanSpace ℝ ny) :
    difFilter linF linH Q R x₀ P₀ y 0 = difInit linF linH Q R x₀ P₀ y ∧
      (difFilter linF linH Q R x₀ P₀ y 0).2.2 =
        standardIteratedFilter linF linH Q R x₀ P₀ y 0 := by
  refine ⟨rfl, ?_⟩
  simp [difFilter, difInnerLoop, difInit, difSingleStep, standardIteratedFilter]

/-- When the transition linearization rule `linF` is state/covariance-independent (in particular
when `f` is affine under either analytical or statistical linearization), the filtered estimate
of `difFilter` agrees with `standardIteratedFilter` at every iteration `n`. -/
theorem difFilter_filt_eq_standardIteratedFilter_of_const_dyn
    (linF : EuclideanSpace ℝ nx → Matrix nx nx ℝ →
      Matrix nx nx ℝ × EuclideanSpace ℝ nx × Matrix nx nx ℝ)
    (linH : EuclideanSpace ℝ nx → Matrix nx nx ℝ →
      Matrix ny nx ℝ × EuclideanSpace ℝ ny × Matrix ny ny ℝ)
    (A_f : Matrix nx nx ℝ) (b_f : EuclideanSpace ℝ nx) (Ω_f : Matrix nx nx ℝ)
    (hlinF : ∀ x P, linF x P = (A_f, b_f, Ω_f))
    (Q : Matrix nx nx ℝ) (R : Matrix ny ny ℝ)
    (x₀ : EuclideanSpace ℝ nx) (P₀ : Matrix nx nx ℝ) (y : EuclideanSpace ℝ ny)
    (n : ℕ) :
    (difFilter linF linH Q R x₀ P₀ y n).2.2 =
      standardIteratedFilter linF linH Q R x₀ P₀ y n := by
  induction n with
  | zero => exact (difFilter_zero_eq_difInit linF linH Q R x₀ P₀ y).2
  | succ k ih =>
    rw [difFilter, difInnerLoop, Function.iterate_succ_apply']
    change (difSingleStep linF linH Q R x₀ P₀ y
        (difFilter linF linH Q R x₀ P₀ y k).1
        (difFilter linF linH Q R x₀ P₀ y k).2.1
        (difFilter linF linH Q R x₀ P₀ y k).2.2.1
        (difFilter linF linH Q R x₀ P₀ y k).2.2.2).2.2 =
      standardIteratedFilter linF linH Q R x₀ P₀ y (k + 1)
    rw [ih]
    simp only [difSingleStep, standardIteratedFilter, hlinF, Function.iterate_succ_apply']

/-- Exactness and single-step fixed-point convergence on affine Gaussian models: when both
`linF` and `linH` return constant affine parameters `(A_f, b_f, Ω_f)` and `(A_h, b_h, Ω_h)`,
`difInit` is already a fixed point of `difSingleStep` and `difFilter` stays constant for all
`n : ℕ`. -/
theorem difFilter_fixedPoint_of_const_affine
    (linF : EuclideanSpace ℝ nx → Matrix nx nx ℝ →
      Matrix nx nx ℝ × EuclideanSpace ℝ nx × Matrix nx nx ℝ)
    (linH : EuclideanSpace ℝ nx → Matrix nx nx ℝ →
      Matrix ny nx ℝ × EuclideanSpace ℝ ny × Matrix ny ny ℝ)
    (A_f : Matrix nx nx ℝ) (b_f : EuclideanSpace ℝ nx) (Ω_f : Matrix nx nx ℝ)
    (A_h : Matrix ny nx ℝ) (b_h : EuclideanSpace ℝ ny) (Ω_h : Matrix ny ny ℝ)
    (hlinF : ∀ x P, linF x P = (A_f, b_f, Ω_f))
    (hlinH : ∀ x P, linH x P = (A_h, b_h, Ω_h))
    (Q : Matrix nx nx ℝ) (R : Matrix ny ny ℝ)
    (x₀ : EuclideanSpace ℝ nx) (P₀ : Matrix nx nx ℝ) (y : EuclideanSpace ℝ ny)
    (n : ℕ) :
    difFilter linF linH Q R x₀ P₀ y n = difInit linF linH Q R x₀ P₀ y := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [difFilter, difInnerLoop, Function.iterate_succ_apply']
    change difSingleStep linF linH Q R x₀ P₀ y
        (difFilter linF linH Q R x₀ P₀ y k).1
        (difFilter linF linH Q R x₀ P₀ y k).2.1
        (difFilter linF linH Q R x₀ P₀ y k).2.2.1
        (difFilter linF linH Q R x₀ P₀ y k).2.2.2 =
      difInit linF linH Q R x₀ P₀ y
    rw [ih]
    simp [difSingleStep, difInit, hlinF, hlinH]

/-- Specialization of `difFilter_fixedPoint_of_const_affine` to actual affine functions
`f x = A_f x + b_f` and `h x = A_h x + b_h` under analytical linearization. -/
theorem analytical_difFilter_fixedPoint_of_affine
    (A_f : Matrix nx nx ℝ) (b_f : EuclideanSpace ℝ nx)
    (A_h : Matrix ny nx ℝ) (b_h : EuclideanSpace ℝ ny)
    (f : EuclideanSpace ℝ nx → EuclideanSpace ℝ nx)
    (h : EuclideanSpace ℝ nx → EuclideanSpace ℝ ny)
    (hf : ∀ x, f x = A_f.toEuclideanLin x + b_f)
    (hh : ∀ x, h x = A_h.toEuclideanLin x + b_h)
    (Q : Matrix nx nx ℝ) (R : Matrix ny ny ℝ)
    (x₀ : EuclideanSpace ℝ nx) (P₀ : Matrix nx nx ℝ) (y : EuclideanSpace ℝ ny)
    (n : ℕ) :
    difFilter (analyticalAffine f) (analyticalAffine h) Q R x₀ P₀ y n =
      difInit (analyticalAffine f) (analyticalAffine h) Q R x₀ P₀ y := by
  refine difFilter_fixedPoint_of_const_affine (analyticalAffine f) (analyticalAffine h)
    A_f b_f 0 A_h b_h 0 ?_ ?_ Q R x₀ P₀ y n
  · intro x P
    have hax := analyticalLinearization_eq_of_affine A_f b_f hf x
    simp [analyticalAffine, hax.1, hax.2]
  · intro x P
    have hax := analyticalLinearization_eq_of_affine A_h b_h hh x
    simp [analyticalAffine, hax.1, hax.2]

end DIFProperties

/-! ### 4. Section III-C 1D Cubic Illustration and `fig:schematic` Separation Witness -/

section CubicIllustration

/-- One-dimensional cubic transition model `f(x) = 0.01 * x^3` from Section III-C
(`dyniter.tex`, line 104). -/
noncomputable def cubicIllustrationF (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ (1 / 100 : ℝ) * x 0 ^ 3

/-- Coordinate evaluation of `cubicIllustrationF`. -/
@[simp]
lemma cubicIllustrationF_apply (x : EuclideanSpace ℝ (Fin 1)) (i : Fin 1) :
    cubicIllustrationF x i = (1 / 100 : ℝ) * x 0 ^ 3 := rfl

/-- Exact Fréchet derivative of `cubicIllustrationF` at any `xbar : EuclideanSpace ℝ (Fin 1)`. -/
theorem hasFDerivAt_cubicIllustrationF (xbar : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt cubicIllustrationF
      ((Matrix.of fun _ _ : Fin 1 ↦
        (3 / 100 : ℝ) * xbar 0 ^ 2).toEuclideanLin.toContinuousLinearMap)
      xbar := by
  let d : ℝ := (3 / 100 : ℝ) * xbar 0 ^ 2
  have hp : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ (1 / 100 : ℝ) * x 0 ^ 3)
      (d • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) :
        EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) xbar := by
    have h0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0)
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) xbar :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
    have hpow := (h0.pow 3).const_mul (1 / 100 : ℝ)
    refine hpow.congr_fderiv ?_
    ext v
    simp only [smul_apply, EuclideanSpace.coe_proj, smul_eq_mul, d]
    ring
  have hvec := hp.smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have hfun : cubicIllustrationF = fun x ↦
      ((1 / 100 : ℝ) * x 0 ^ 3) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    ext x i
    fin_cases i
    simp [cubicIllustrationF]
  rw [hfun]
  refine hvec.congr_fderiv ?_
  ext v i
  fin_cases i
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, d]

/-- Exact analytical Jacobian matrix of `cubicIllustrationF`. -/
@[simp]
theorem analyticalLinearizationMatrix_cubicIllustrationF (xbar : EuclideanSpace ℝ (Fin 1)) :
    analyticalLinearizationMatrix cubicIllustrationF xbar =
      Matrix.of fun _ _ : Fin 1 ↦ (3 / 100 : ℝ) * xbar 0 ^ 2 := by
  ext i j
  fin_cases i; fin_cases j
  rw [analyticalLinearizationMatrix_apply, (hasFDerivAt_cubicIllustrationF xbar).fderiv]
  simp [Matrix.toLpLin_apply]

/-- Exact analytical affine offset of `cubicIllustrationF`: `-0.02 * xbar^3`. -/
@[simp]
theorem analyticalLinearizationOffset_cubicIllustrationF (xbar : EuclideanSpace ℝ (Fin 1)) :
    analyticalLinearizationOffset cubicIllustrationF xbar =
      WithLp.toLp 2 fun _ ↦ -(1 / 50 : ℝ) * xbar 0 ^ 3 := by
  ext i
  fin_cases i
  rw [analyticalLinearizationOffset_apply, analyticalLinearizationMatrix_cubicIllustrationF,
    toEuclideanLin_eval_eq_sum]
  simp [cubicIllustrationF]
  ring

private lemma inv_fin_one (M : Matrix (Fin 1) (Fin 1) ℝ) :
    M⁻¹ = Matrix.of fun _ _ ↦ (M 0 0)⁻¹ := by
  by_cases h : M 0 0 = 0
  · have h0 : M = 0 := by ext i j; fin_cases i; fin_cases j; exact h
    subst h0
    ext i j
    simp
  · apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply, h]

private lemma scalar_difSingleStep_coord
    (u : ℝ) (PbarPrev : Matrix (Fin 1) (Fin 1) ℝ)
    (xbarCurr : EuclideanSpace ℝ (Fin 1)) (PbarCurr : Matrix (Fin 1) (Fin 1) ℝ) :
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (3 : ℝ)
    let P₀ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (4 : ℝ)
    let Q : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 / 10 : ℝ)
    let R : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 / 10 : ℝ)
    let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (0 : ℝ)
    let xbarPrev : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ u
    let out := difSingleStep (analyticalAffine cubicIllustrationF) (analyticalAffine id)
      Q R x₀ P₀ y xbarPrev PbarPrev xbarCurr PbarCurr
    let a := (3 / 100 : ℝ) * u ^ 2
    let xPred := (9 / 100 : ℝ) * u ^ 2 - (1 / 50 : ℝ) * u ^ 3
    let pPred := 4 * a ^ 2 + (1 / 10 : ℝ)
    let k := pPred / (pPred + 1 / 10)
    let xFilt := (1 - k) * xPred
    let g := (4 * a) / pPred
    out.1 0 = 3 + g * (xFilt - xPred) ∧ out.2.2.1 0 = xFilt := by
  dsimp only
  have hid : ∀ x P, analyticalAffine
      (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) x P = (1, 0, 0) :=
    fun x P ↦ by
      have hax := analyticalLinearization_eq_of_affine (1 : Matrix (Fin 1) (Fin 1) ℝ) 0
        (g := id) (fun z ↦ by simp) x
      simp [analyticalAffine, hax.1, hax.2]
  rw [difSingleStep_def]
  dsimp only
  rw [hid]
  simp only [analyticalAffine, analyticalLinearizationMatrix_cubicIllustrationF,
    analyticalLinearizationOffset_cubicIllustrationF, kfTimeUpdateMean_def, kfTimeUpdateCov_def,
    kalmanFilterGain_def, kfMeasUpdateMean_def, rtsSmoothingGain_def, rtsSmoothMean_def, add_zero]
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_add, WithLp.ofLp_sub,
    Matrix.one_mulVec, Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Matrix.of_apply, Matrix.transpose_one, Matrix.transpose_apply,
    Matrix.add_apply, Pi.add_apply, Pi.sub_apply, PiLp.add_apply, sub_zero, inv_fin_one,
    Matrix.mul_apply, mul_one, one_mul]
  have hp₁ : (0 : ℝ) < 3 / 100 * u ^ 2 * 4 * (3 / 100 * u ^ 2) + 1 / 10 := by positivity
  have hp₂ : (0 : ℝ) < 3 / 100 * u ^ 2 * 4 * (3 / 100 * u ^ 2) + 1 / 10 + 1 / 10 := by positivity
  have hp₃ : (0 : ℝ) < 1 / 10 + u ^ 4 * (9 / 2500) := by positivity
  have hp₄ : (0 : ℝ) < 1 / 10 + u ^ 4 * (9 / 2500) + 1 / 10 := by positivity
  constructor <;> · field_simp [hp₁.ne', hp₂.ne', hp₃.ne', hp₄.ne']; ring

/-- **`fig:schematic` and Section III-C separation theorem**: on the 1D cubic transition model
`f(x) = 0.01 x^3` with linear observation `h(x) = x`, `Q = 0.1`, `R = 0.1`, prior `x₀ = 3`,
`P₀ = 4`, and observation `y = 0`, the standard iterated extended Kalman filter (IEKF) makes zero
progress after iteration `0` (`standardIteratedFilter 1 = standardIteratedFilter 0`), whereas the
dynamically iterated extended Kalman filter (`DIEKF = difFilter (analyticalAffine
cubicIllustrationF) (analyticalAffine id) ... 1`) strictly changes the state estimate because it
re-linearizes `f` around the non-prior smoothed state `xSmooth⁰ ≠ x₀`. -/
theorem exists_cubic_diekf_ne_iekf :
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (3 : ℝ)
    let P₀ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (4 : ℝ)
    let Q : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 / 10 : ℝ)
    let R : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 / 10 : ℝ)
    let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (0 : ℝ)
    let diekf := difFilter (analyticalAffine cubicIllustrationF) (analyticalAffine id)
      Q R x₀ P₀ y 1
    let iekf0 := standardIteratedFilter (analyticalAffine cubicIllustrationF) (analyticalAffine id)
      Q R x₀ P₀ y 0
    let iekf1 := standardIteratedFilter (analyticalAffine cubicIllustrationF) (analyticalAffine id)
      Q R x₀ P₀ y 1
    iekf1 = iekf0 ∧ diekf.2.2.1 0 ≠ iekf1.1 0 := by
  dsimp only
  set x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (3 : ℝ)
  set P₀ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (4 : ℝ)
  set Q : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 / 10 : ℝ)
  set R : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 / 10 : ℝ)
  set y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (0 : ℝ)
  have hidAll : ∀ x P, analyticalAffine
      (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) x P = (1, 0, 0) :=
    fun x P ↦ by
      have hax := analyticalLinearization_eq_of_affine (1 : Matrix (Fin 1) (Fin 1) ℝ) 0
        (g := id) (fun z ↦ by simp) x
      simp [analyticalAffine, hax.1, hax.2]
  have hiekf : standardIteratedFilter (analyticalAffine cubicIllustrationF) (analyticalAffine id)
      Q R x₀ P₀ y 1 =
    standardIteratedFilter (analyticalAffine cubicIllustrationF) (analyticalAffine id)
      Q R x₀ P₀ y 0 := by
    simp only [standardIteratedFilter, Function.iterate_succ_apply', hidAll]
  refine ⟨hiekf, ?_⟩
  have hiekf0_eq : (standardIteratedFilter (analyticalAffine cubicIllustrationF)
      (analyticalAffine id) Q R x₀ P₀ y 0).1 0 = (135 / 2458 : ℝ) := by
    have h0 := (difFilter_zero_eq_difInit (analyticalAffine cubicIllustrationF)
      (analyticalAffine id) Q R x₀ P₀ y).2
    have hinit := (scalar_difSingleStep_coord 3 P₀
      (kfTimeUpdateMean (analyticalAffine cubicIllustrationF x₀ P₀).1
        (analyticalAffine cubicIllustrationF x₀ P₀).2.1 x₀)
      (kfTimeUpdateCov (analyticalAffine cubicIllustrationF x₀ P₀).1
        (Q + (analyticalAffine cubicIllustrationF x₀ P₀).2.2) P₀)).2
    have hinit_eq : (difInit (analyticalAffine cubicIllustrationF) (analyticalAffine id)
        Q R x₀ P₀ y).2.2.1 0 = (135 / 2458 : ℝ) := by
      rw [difInit]
      dsimp only at hinit ⊢
      rw [hinit]
      norm_num
    rw [← h0]
    simpa [difFilter, difInnerLoop] using hinit_eq
  have hsmooth0_eq : (difInit (analyticalAffine cubicIllustrationF) (analyticalAffine id)
      Q R x₀ P₀ y).1 0 = (2958 / 1229 : ℝ) := by
    have hinit := (scalar_difSingleStep_coord 3 P₀
      (kfTimeUpdateMean (analyticalAffine cubicIllustrationF x₀ P₀).1
        (analyticalAffine cubicIllustrationF x₀ P₀).2.1 x₀)
      (kfTimeUpdateCov (analyticalAffine cubicIllustrationF x₀ P₀).1
        (Q + (analyticalAffine cubicIllustrationF x₀ P₀).2.2) P₀)).1
    rw [difInit]
    dsimp only at hinit ⊢
    rw [hinit]
    norm_num
  set init := difInit (analyticalAffine cubicIllustrationF) (analyticalAffine id) Q R x₀ P₀ y
  have hinit_fst : init.1 = WithLp.toLp 2 fun _ ↦ (2958 / 1229 : ℝ) := by
    ext i
    fin_cases i
    exact hsmooth0_eq
  have hstep1 := (scalar_difSingleStep_coord (2958 / 1229 : ℝ) init.2.1 init.2.2.1 init.2.2.2).2
  have hdiekf_eq : (difFilter (analyticalAffine cubicIllustrationF) (analyticalAffine id)
      Q R x₀ P₀ y 1).2.2.1 0 =
      (1 - (4 * ((3 / 100 : ℝ) * (2958 / 1229 : ℝ) ^ 2) ^ 2 + (1 / 10 : ℝ)) /
        (4 * ((3 / 100 : ℝ) * (2958 / 1229 : ℝ) ^ 2) ^ 2 + (1 / 10 : ℝ) + 1 / 10)) *
        ((9 / 100 : ℝ) * (2958 / 1229 : ℝ) ^ 2 - (1 / 50 : ℝ) * (2958 / 1229 : ℝ) ^ 3) := by
    rw [difFilter, difInnerLoop, Function.iterate_one]
    change (difSingleStep (analyticalAffine cubicIllustrationF) (analyticalAffine id) Q R x₀ P₀ y
      init.1 init.2.1 init.2.2.1 init.2.2.2).2.2.1 0 = _
    rw [hinit_fst]
    exact hstep1
  rw [hiekf, hiekf0_eq, hdiekf_eq]
  norm_num

end CubicIllustration

end DIFAlgorithms

end Papers.arxiv_2404_15359

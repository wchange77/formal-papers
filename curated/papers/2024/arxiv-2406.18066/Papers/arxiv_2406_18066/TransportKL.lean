module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eviatar Bach, Ricardo Baptista, Enoch Luk,
   Andrew Stuart, "Learning Optimal Filters Using Variational Inference", arXiv:2406.18066 (v1),
   https://arxiv.org/abs/2406.18066. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Papers.arxiv_2406_18066.GaussianFilteringAndTransport

/-!
# Online Transport KL Simplification and Jacobian Sign Analysis

Formalizes under standard Lean axioms the multivariable change-of-variables pushforward density
(`map_withDensity_eq_withDensity_div_absJacDet`) and Kullback–Leibler transport identity
(`toReal_klDiv_map_withDensity_eq_repairedTransportKL`), the repaired online transport variational
objective (`repairedOnlineTransportObj`,
`toReal_klDiv_sub_integral_log_eq_repairedOnlineTransportObj`,
`toReal_klDiv_sub_integral_log_map_eq_repairedOnlineTransportObj`,
`repairedOnlineTransportObj_empiricalMeasure`), the 1D scaling counterexample and universal
refutation (`printedTransportKL_scaling_half_neg`, `not_forall_printedTransportKL_eq_klDiv`) of
the printed Remark 2.5 Jacobian log-determinant sign, and unconditional 2D non-degenerate
joint-hypothesis witness theorems
(`exists_witness_toReal_klDiv_map_withDensity_eq_repairedTransportKL`,
`exists_witness_toReal_klDiv_sub_integral_log_eq_repairedOnlineTransportObj`,
`exists_witness_repairedOnlineTransportObj_empiricalMeasure`).

## Source correspondence

* Section 2.3, Remark 2.5 (`\label{rem:to}`, Eqs. (2.8a)–(2.8b), lines 325–346) in
  `ex_article.tex`:
  - `klDiv_pushforward_eq_pullback`, `map_withDensity_eq_withDensity_div_absJacDet`,
    `toReal_klDiv_map_withDensity_eq_repairedTransportKL`: KL invariance under invertible
    transformations and repaired change-of-variables KL identity (lines 331–334).
  - `printedTransportKL`, `printedTransportKL_scaling_half_neg`,
    `not_forall_printedTransportKL_eq_klDiv`: printed Jacobian sign in Remark 2.5 (lines 333, 338,
    340) and its counterexample and universal refutation.
  - `repairedOnlineTransportObj`,
    `toReal_klDiv_sub_integral_log_eq_repairedOnlineTransportObj`,
    `toReal_klDiv_sub_integral_log_map_eq_repairedOnlineTransportObj`: online transport objective
    decomposition (Eq. (2.8a), lines 338–339).
  - `repairedOnlineTransportObj_empiricalMeasure`: empirical ensemble approximation (Eq. (2.8b),
    lines 340–341).
-/

public section

open Matrix MeasureTheory ProbabilityTheory InformationTheory Set TauCeti.Probability
open scoped ENNReal NNReal BigOperators MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2406_18066

local notation "Euc" => EuclideanSpace ℝ

/-! ### Transport KL Simplification and Jacobian Sign Analysis -/

section TransportKL

/-- Absolute Jacobian determinant $|\det \nabla_v T(v)|$ defined via `fderiv ℝ T v`. -/
noncomputable def absJacDet {ι : Type*} (T : Euc ι → Euc ι) (v : Euc ι) : ℝ :=
  |(fderiv ℝ T v).det|
/-- Definitional unfolding of `absJacDet`. -/
theorem absJacDet_def {ι : Type*} (T : Euc ι → Euc ι) :
    absJacDet T = fun v ↦ |(fderiv ℝ T v).det| := by rfl
/-- Pointwise evaluation of `absJacDet T v`. -/
@[simp, grind =] theorem absJacDet_apply {ι : Type*} (T : Euc ι → Euc ι) (v : Euc ι) :
    absJacDet T v = |(fderiv ℝ T v).det| := by rfl
/-- Non-negativity of `absJacDet T v`. -/
theorem absJacDet_nonneg {ι : Type*} (T : Euc ι → Euc ι) (v : Euc ι) : 0 ≤ absJacDet T v :=
  abs_nonneg _
/-- Borel measurability of `absJacDet T`. -/
theorem measurable_absJacDet {ι : Type*} [Finite ι] (T : Euc ι → Euc ι) :
    Measurable (absJacDet T) := by
  have := Fintype.ofFinite ι
  exact continuous_abs.measurable.comp
    (ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ T))

/-- Repaired online transport Kullback–Leibler expression
$\mathbb{E}^{v \sim \mu}[\log \rho(v)] -
\mathbb{E}^{v \sim \mu}[\log \rho(T(v)) + \log|\det \nabla_v T(v)|]$. -/
noncomputable def repairedTransportKL {ι : Type*} (ρ : Euc ι → ℝ) (T : Euc ι → Euc ι)
    (μ_forecast : Measure (Euc ι)) : ℝ :=
  (∫ v, Real.log (ρ v) ∂μ_forecast) -
    ∫ v, (Real.log (ρ (T v)) + Real.log (absJacDet T v)) ∂μ_forecast
/-- Definitional unfolding of `repairedTransportKL`. -/
theorem repairedTransportKL_def {ι : Type*} (ρ : Euc ι → ℝ) (T : Euc ι → Euc ι)
    (μ_forecast : Measure (Euc ι)) :
    repairedTransportKL ρ T μ_forecast =
      (∫ v, Real.log (ρ v) ∂μ_forecast) -
        ∫ v, (Real.log (ρ (T v)) + Real.log (absJacDet T v)) ∂μ_forecast := by rfl

/-- Online transport Kullback–Leibler expression with the negated Jacobian sign
$\mathbb{E}^{v \sim \mu}[\log \rho(v)] -
\mathbb{E}^{v \sim \mu}[\log \rho(T(v)) - \log|\det \nabla_v T(v)|]$. -/
noncomputable def printedTransportKL {ι : Type*} (ρ : Euc ι → ℝ) (T : Euc ι → Euc ι)
    (μ_forecast : Measure (Euc ι)) : ℝ :=
  (∫ v, Real.log (ρ v) ∂μ_forecast) -
    ∫ v, (Real.log (ρ (T v)) - Real.log (absJacDet T v)) ∂μ_forecast
/-- Definitional unfolding of `printedTransportKL`. -/
theorem printedTransportKL_def {ι : Type*} (ρ : Euc ι → ℝ) (T : Euc ι → Euc ι)
    (μ_forecast : Measure (Euc ι)) :
    printedTransportKL ρ T μ_forecast =
      (∫ v, Real.log (ρ v) ∂μ_forecast) -
        ∫ v, (Real.log (ρ (T v)) - Real.log (absJacDet T v)) ∂μ_forecast := by rfl

/-- Repaired online transport variational objective (omitting the $\theta$-independent term). -/
noncomputable def repairedOnlineTransportObj {ι : Type*} (ρ L : Euc ι → ℝ) (T : Euc ι → Euc ι)
    (μ_forecast : Measure (Euc ι)) : ℝ :=
  -(∫ v, (Real.log (ρ (T v)) + Real.log (absJacDet T v)) ∂μ_forecast) -
    ∫ v, Real.log (L (T v)) ∂μ_forecast
/-- Definitional unfolding of `repairedOnlineTransportObj`. -/
theorem repairedOnlineTransportObj_def {ι : Type*} (ρ L : Euc ι → ℝ) (T : Euc ι → Euc ι)
    (μ_forecast : Measure (Euc ι)) :
    repairedOnlineTransportObj ρ L T μ_forecast =
      -(∫ v, (Real.log (ρ (T v)) + Real.log (absJacDet T v)) ∂μ_forecast) -
        ∫ v, Real.log (L (T v)) ∂μ_forecast := by rfl

/-- Pushforward-pullback symmetry of KL divergence under a measurable equivalence $e$:
$\mathsf{D}_{\mathrm{KL}}(e_\# \mu \| \mu) = \mathsf{D}_{\mathrm{KL}}(\mu \| (e^{-1})_\# \mu)$. -/
theorem klDiv_pushforward_eq_pullback {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (e : α ≃ᵐ α) :
    InformationTheory.klDiv (μ.map e) μ = InformationTheory.klDiv μ (μ.map e.symm) := by
  have : IsFiniteMeasure (μ.map e) := Measure.isFiniteMeasure_map μ e
  have : IsFiniteMeasure (μ.map e.symm) := Measure.isFiniteMeasure_map μ e.symm
  have h1 : (μ.map e).map e.symm = μ := by
    rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]
  have h2 : (μ.map e.symm).map e = μ := by
    rw [Measure.map_map e.measurable e.symm.measurable, e.self_comp_symm, Measure.map_id]
  refine le_antisymm ?_ ?_
  · have h := InformationTheory.klDiv_map_le μ (μ.map e.symm) e.measurable
    rwa [h2] at h
  · have h := InformationTheory.klDiv_map_le (μ.map e) μ e.symm.measurable
    rwa [h1] at h

/-- **Multivariable $C^1$-Diffeomorphism Pushforward Density**: pushing a Lebesgue density $\rho$
forward through a differentiable measurable equivalence $e$ with everywhere nonsingular Jacobian
yields $w \mapsto \rho(e^{-1}(w)) / |\det \nabla e(e^{-1}(w))|$. -/
theorem map_withDensity_eq_withDensity_div_absJacDet {ι : Type*} [Fintype ι]
    (e : Euc ι ≃ᵐ Euc ι) (e' : Euc ι → Euc ι →L[ℝ] Euc ι)
    (he' : ∀ v, HasFDerivAt e (e' v) v) (hdet : ∀ v, (e' v).det ≠ 0) (ρ : Euc ι → ℝ) :
    (volume.withDensity fun v ↦ ENNReal.ofReal (ρ v)).map e =
      volume.withDensity fun w ↦ ENNReal.ofReal (ρ (e.symm w) / absJacDet e (e.symm w)) := by
  ext s hs
  rw [Measure.map_apply e.measurable hs,
    withDensity_apply _ (e.measurable hs), withDensity_apply _ hs]
  have hcov := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (μ := (volume : Measure (Euc ι))) (e.measurable hs)
    (fun v _ ↦ (he' v).hasFDerivWithinAt) e.injective.injOn
    (fun w ↦ ENNReal.ofReal (ρ (e.symm w) / absJacDet e (e.symm w)))
  rw [Set.image_preimage_eq s e.surjective] at hcov; rw [hcov]
  refine setLIntegral_congr_fun (e.measurable hs) fun v _ ↦ ?_
  have hpos : 0 < |(e' v).det| := abs_pos.mpr (hdet v)
  rw [e.symm_apply_apply, absJacDet_apply, (he' v).fderiv, ← ENNReal.ofReal_mul hpos.le,
    mul_div_cancel₀ (ρ v) hpos.ne']

/-- **Multivariable Transport KL Identity**: for a positive probability density
$\mu = \rho \, d\mathrm{vol}$ and differentiable measurable equivalence $e$ with nonsingular
Jacobian, `(InformationTheory.klDiv (μ.map e) μ).toReal = repairedTransportKL ρ e μ`. -/
theorem toReal_klDiv_map_withDensity_eq_repairedTransportKL {ι : Type*} [Fintype ι]
    (e : Euc ι ≃ᵐ Euc ι) (e' : Euc ι → Euc ι →L[ℝ] Euc ι)
    (he' : ∀ v, HasFDerivAt e (e' v) v) (hdet : ∀ v, (e' v).det ≠ 0)
    {ρ : Euc ι → ℝ} (hρ_meas : Measurable ρ) (hρ_pos : ∀ v, 0 < ρ v)
    [IsProbabilityMeasure (volume.withDensity fun v ↦ ENNReal.ofReal (ρ v))]
    (hint₁ : Integrable (fun v ↦ Real.log (ρ v))
      (volume.withDensity fun v ↦ ENNReal.ofReal (ρ v)))
    (hint₂ : Integrable (fun v ↦ Real.log (ρ (e v)) + Real.log (absJacDet e v))
      (volume.withDensity fun v ↦ ENNReal.ofReal (ρ v))) :
    (InformationTheory.klDiv
        ((volume.withDensity fun v ↦ ENNReal.ofReal (ρ v)).map e)
        (volume.withDensity fun v ↦ ENNReal.ofReal (ρ v))).toReal =
      repairedTransportKL ρ e (volume.withDensity fun v ↦ ENNReal.ofReal (ρ v)) := by
  set μ : Measure (Euc ι) := volume.withDensity fun v ↦ ENNReal.ofReal (ρ v)
  set q : Euc ι → ℝ := fun w ↦ ρ (e.symm w) / absJacDet e (e.symm w)
  have hmap : μ.map e = volume.withDensity fun w ↦ ENNReal.ofReal (q w) :=
    map_withDensity_eq_withDensity_div_absJacDet e e' he' hdet ρ
  have : IsProbabilityMeasure (volume.withDensity fun w ↦ ENNReal.ofReal (q w)) := by
    rw [← hmap]; infer_instance
  have hjac_pos : ∀ v, 0 < absJacDet e v := fun v ↦ by
    rw [absJacDet_apply, (he' v).fderiv]; exact abs_pos.mpr (hdet v)
  have hq_meas : Measurable q :=
    (hρ_meas.comp e.symm.measurable).div ((measurable_absJacDet e).comp e.symm.measurable)
  have hq_nonneg : ∀ w, 0 ≤ q w := fun w ↦ div_nonneg (hρ_pos _).le (hjac_pos _).le
  have hlog_comp : (fun v ↦ Real.log (q (e v) / ρ (e v))) =
      fun v ↦ Real.log (ρ v) - (Real.log (ρ (e v)) + Real.log (absJacDet e v)) := funext fun v ↦ by
    dsimp only [q]
    rw [e.symm_apply_apply,
      Real.log_div (div_ne_zero (hρ_pos v).ne' (hjac_pos v).ne') (hρ_pos (e v)).ne',
      Real.log_div (hρ_pos v).ne' (hjac_pos v).ne']; ring
  have hf_meas : AEStronglyMeasurable (fun w ↦ Real.log (q w / ρ w)) (μ.map e) :=
    (Real.measurable_log.comp (hq_meas.div hρ_meas)).aestronglyMeasurable
  have hint_map : Integrable (fun w ↦ Real.log (q w / ρ w)) (μ.map e) :=
    (integrable_map_measure hf_meas e.measurable.aemeasurable).mpr (by
      change Integrable (fun v ↦ Real.log (q (e v) / ρ (e v))) μ
      rw [hlog_comp]; exact hint₁.sub hint₂)
  have hint_kl : Integrable (fun w ↦ Real.log (q w / ρ w) * q w) volume := by
    rw [hmap, integrable_withDensity_iff hq_meas.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hint_map
    exact hint_map.congr (.of_forall fun w ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal (hq_nonneg w)])
  rw [hmap, toReal_klDiv_withDensity_eq_klDivDensity hq_meas hρ_meas hq_nonneg hρ_pos hint_kl,
    klDivDensity_def]
  have hint_eq : ∫ w, Real.log (q w / ρ w) * q w = ∫ w, Real.log (q w / ρ w) ∂(μ.map e) := by
    rw [hmap, integral_withDensity_eq_integral_toReal_smul hq_meas.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (.of_forall fun w ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal (hq_nonneg w), smul_eq_mul, mul_comm])
  rw [hint_eq, integral_map e.measurable.aemeasurable hf_meas, hlog_comp,
    integral_sub hint₁ hint₂, repairedTransportKL_def]

/-- **Online Transport Variational Objective Decomposition**: under the hypotheses of
`toReal_klDiv_map_withDensity_eq_repairedTransportKL`, subtracting
$\mathbb{E}^{v \sim \mu}[\log L(e(v))]$ from $\mathsf{D}_{\mathrm{KL}}(e_\# \mu \| \mu)$
separates into the transport-independent forecast entropy term
$\mathbb{E}^{v \sim \mu}[\log \rho(v)]$ plus `repairedOnlineTransportObj ρ L e μ`. -/
theorem toReal_klDiv_sub_integral_log_eq_repairedOnlineTransportObj {ι : Type*} [Fintype ι]
    (e : Euc ι ≃ᵐ Euc ι) (e' : Euc ι → Euc ι →L[ℝ] Euc ι)
    (he' : ∀ v, HasFDerivAt e (e' v) v) (hdet : ∀ v, (e' v).det ≠ 0)
    {ρ : Euc ι → ℝ} (hρ_meas : Measurable ρ) (hρ_pos : ∀ v, 0 < ρ v)
    [IsProbabilityMeasure (volume.withDensity fun v ↦ ENNReal.ofReal (ρ v))]
    (hint₁ : Integrable (fun v ↦ Real.log (ρ v))
      (volume.withDensity fun v ↦ ENNReal.ofReal (ρ v)))
    (hint₂ : Integrable (fun v ↦ Real.log (ρ (e v)) + Real.log (absJacDet e v))
      (volume.withDensity fun v ↦ ENNReal.ofReal (ρ v)))
    (L : Euc ι → ℝ) :
    (InformationTheory.klDiv
        ((volume.withDensity fun v ↦ ENNReal.ofReal (ρ v)).map e)
        (volume.withDensity fun v ↦ ENNReal.ofReal (ρ v))).toReal -
      ∫ v, Real.log (L (e v)) ∂(volume.withDensity fun v ↦ ENNReal.ofReal (ρ v)) =
      (∫ v, Real.log (ρ v) ∂(volume.withDensity fun v ↦ ENNReal.ofReal (ρ v))) +
        repairedOnlineTransportObj ρ L e (volume.withDensity fun v ↦ ENNReal.ofReal (ρ v)) := by
  rw [toReal_klDiv_map_withDensity_eq_repairedTransportKL e e' he' hdet hρ_meas hρ_pos hint₁ hint₂,
    repairedTransportKL_def, repairedOnlineTransportObj_def]
  ring

/-- **Pushforward Online Transport Variational Objective Decomposition**: when
$w \mapsto \log L(w)$ is integrable against the pushforward measure $e_\# \mu$, change of
variables rewrites $\mathbb{E}^{w \sim e_\# \mu}[\log L(w)] =
\mathbb{E}^{v \sim \mu}[\log L(e(v))]$ and separates
$\mathsf{D}_{\mathrm{KL}}(e_\# \mu \| \mu) - \mathbb{E}^{w \sim e_\# \mu}[\log L(w)]$ into
$\mathbb{E}^{v \sim \mu}[\log \rho(v)]$ plus `repairedOnlineTransportObj ρ L e μ`. -/
theorem toReal_klDiv_sub_integral_log_map_eq_repairedOnlineTransportObj {ι : Type*} [Fintype ι]
    (e : Euc ι ≃ᵐ Euc ι) (e' : Euc ι → Euc ι →L[ℝ] Euc ι)
    (he' : ∀ v, HasFDerivAt e (e' v) v) (hdet : ∀ v, (e' v).det ≠ 0)
    {ρ : Euc ι → ℝ} (hρ_meas : Measurable ρ) (hρ_pos : ∀ v, 0 < ρ v)
    [IsProbabilityMeasure (volume.withDensity fun v ↦ ENNReal.ofReal (ρ v))]
    (hint₁ : Integrable (fun v ↦ Real.log (ρ v))
      (volume.withDensity fun v ↦ ENNReal.ofReal (ρ v)))
    (hint₂ : Integrable (fun v ↦ Real.log (ρ (e v)) + Real.log (absJacDet e v))
      (volume.withDensity fun v ↦ ENNReal.ofReal (ρ v)))
    {L : Euc ι → ℝ}
    (hintL : Integrable (fun w ↦ Real.log (L w))
      ((volume.withDensity fun v ↦ ENNReal.ofReal (ρ v)).map e)) :
    (InformationTheory.klDiv
        ((volume.withDensity fun v ↦ ENNReal.ofReal (ρ v)).map e)
        (volume.withDensity fun v ↦ ENNReal.ofReal (ρ v))).toReal -
      ∫ w, Real.log (L w) ∂((volume.withDensity fun v ↦ ENNReal.ofReal (ρ v)).map e) =
      (∫ v, Real.log (ρ v) ∂(volume.withDensity fun v ↦ ENNReal.ofReal (ρ v))) +
        repairedOnlineTransportObj ρ L e (volume.withDensity fun v ↦ ENNReal.ofReal (ρ v)) := by
  rw [integral_map e.measurable.aemeasurable hintL.aestronglyMeasurable]
  exact toReal_klDiv_sub_integral_log_eq_repairedOnlineTransportObj e e' he' hdet hρ_meas hρ_pos
    hint₁ hint₂ L

/-- **Empirical Ensemble Evaluation of the Repaired Online Transport Objective**: for an
$N$-particle forecast ensemble `vHat` and measurable `T`, `ρ`, `L`,
`repairedOnlineTransportObj ρ L T (empiricalMeasure vHat)` equals the finite-sample average with
the repaired `+` Jacobian log-determinant sign. -/
theorem repairedOnlineTransportObj_empiricalMeasure {ι : Type*} [Finite ι] {N : ℕ}
    {T : Euc ι → Euc ι} (hT : Measurable T) {ρ : Euc ι → ℝ} (hρ : Measurable ρ)
    {L : Euc ι → ℝ} (hL : Measurable L) (vHat : Fin N → Euc ι) :
    repairedOnlineTransportObj ρ L T (empiricalMeasure vHat) =
      -((N : ℝ)⁻¹ * ∑ n : Fin N,
          (Real.log (ρ (T (vHat n))) + Real.log (absJacDet T (vHat n)))) -
        (N : ℝ)⁻¹ * ∑ n : Fin N, Real.log (L (T (vHat n))) := by
  rw [repairedOnlineTransportObj_def]
  have hm₁ : StronglyMeasurable (fun v ↦ Real.log (ρ (T v)) + Real.log (absJacDet T v)) :=
    ((Real.measurable_log.comp (hρ.comp hT)).add
      (Real.measurable_log.comp (measurable_absJacDet T))).stronglyMeasurable
  have hm₂ : StronglyMeasurable (fun v ↦ Real.log (L (T v))) :=
    (Real.measurable_log.comp (hL.comp hT)).stronglyMeasurable
  rw [integral_empiricalMeasure vHat hm₁, integral_empiricalMeasure vHat hm₂]

/-- Absolute Jacobian determinant of 1D linear scaling $T_\theta(v) = \theta v$ equals $|\theta|$.
-/
theorem absJacDet_smul_oneDim (θ : ℝ) (v : Euc (Fin 1)) :
    absJacDet (fun x : Euc (Fin 1) ↦ θ • x) v = |θ| := by
  let L : Euc (Fin 1) →L[ℝ] Euc (Fin 1) := θ • ContinuousLinearMap.id ℝ (Euc (Fin 1))
  have hderiv : HasFDerivAt (fun x : Euc (Fin 1) ↦ θ • x) L v :=
    (show (⇑L : Euc (Fin 1) → Euc (Fin 1)) = fun x ↦ θ • x from funext fun _ ↦ rfl) ▸
      L.hasFDerivAt (x := v)
  have hdet : L.det = θ := by
    change LinearMap.det (θ • (LinearMap.id : Euc (Fin 1) →ₗ[ℝ] Euc (Fin 1))) = θ
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin, pow_one]
  rw [absJacDet_apply, hderiv.fderiv, hdet]

private lemma log_stdGaussianPDF_oneDim_smul (θ : ℝ) (v : Euc (Fin 1)) :
    Real.log (multivariateGaussianPDFReal (vec1 0) (mat1 1) (θ • v)) =
      -(2⁻¹ * Real.log (2 * Real.pi)) -
        (2⁻¹ * θ ^ 2) * ⟪v - vec1 0, (mat1 1)⁻¹.toEuclideanLin (v - vec1 0)⟫ := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hsmul : ⟪θ • v - vec1 0, (mat1 1)⁻¹.toEuclideanLin (θ • v - vec1 0)⟫ =
      θ ^ 2 * ⟪v - vec1 0, (mat1 1)⁻¹.toEuclideanLin (v - vec1 0)⟫ := by
    rw [vec1_zero, sub_zero, sub_zero, ← covNormSq_apply, covNormSq_smul, covNormSq_apply]
  rw [multivariateGaussianPDFReal_def]; dsimp only
  rw [Fintype.card_fin, Nat.cast_one, det_mat1, Real.one_rpow, mul_one,
    Real.log_mul (Real.rpow_pos_of_pos h2pi _).ne' (Real.exp_pos _).ne',
    Real.log_rpow h2pi, Real.log_exp, hsmul]; ring

private lemma integrable_log_stdGaussianPDF_oneDim_smul (θ : ℝ) :
    Integrable (fun v ↦ Real.log (multivariateGaussianPDFReal (vec1 0) (mat1 1) (θ • v)))
      (multivariateGaussian (vec1 0) (mat1 1)) := by
  rw [funext (log_stdGaussianPDF_oneDim_smul θ)]
  exact (integrable_const _).sub
    ((InformationTheory.integrable_inner_toEuclideanLin_sub_of_memLp_two
      (P := multivariateGaussian (vec1 0) (mat1 1)) IsGaussian.memLp_two_id
      (mat1 1)⁻¹ (vec1 0)).const_mul _)

private lemma integral_log_stdGaussianPDF_oneDim_smul (θ : ℝ) :
    ∫ v, Real.log (multivariateGaussianPDFReal (vec1 0) (mat1 1) (θ • v))
        ∂(multivariateGaussian (vec1 0) (mat1 1)) =
      -(2⁻¹ * Real.log (2 * Real.pi)) - 2⁻¹ * θ ^ 2 := by
  have hpd1 := posDef_mat1 zero_lt_one
  have hquad := InformationTheory.integrable_inner_toEuclideanLin_sub_of_memLp_two
    (P := multivariateGaussian (vec1 0) (mat1 1)) IsGaussian.memLp_two_id (mat1 1)⁻¹ (vec1 0)
  rw [funext (log_stdGaussianPDF_oneDim_smul θ), integral_sub (integrable_const _)
      (hquad.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    InformationTheory.integral_inner_toEuclideanLin_sub_eq_trace_add
      IsGaussian.memLp_two_id hpd1.inv.isHermitian (vec1 0),
    integral_id_multivariateGaussian, covMatrix_multivariateGaussian (vec1 0) hpd1.posSemidef,
    inv_mat1, inv_one, mat1_mul, one_mul, trace_mat1, sub_self, map_zero, inner_zero_right,
    add_zero, mul_one]

/-- Exact 1D Gaussian KL divergence for scaling transport $T_\theta(v) = \theta v$ ($\theta > 0$):
$\mathsf{D}_{\mathrm{KL}}(\mathcal{N}(0, \theta^2) \| \mathcal{N}(0, 1)) =
-\log \theta - \frac{1}{2} + \frac{1}{2}\theta^2$. -/
theorem gaussianKLDiv_scaling_oneDim {θ : ℝ} (hθ : 0 < θ) :
    gaussianKLDiv (vec1 0) (mat1 (θ ^ 2)) (vec1 0) (mat1 1) =
      -Real.log θ - 2⁻¹ + 2⁻¹ * θ ^ 2 := by
  rw [gaussianKLDiv_mat1, sub_self, zero_pow two_ne_zero, mul_zero, add_zero, inv_one, one_mul,
    Real.log_div one_ne_zero (sq_pos_of_pos hθ).ne', Real.log_one, zero_sub, Real.log_pow,
    Nat.cast_ofNat]; ring

/-- Closed-form evaluation of `repairedTransportKL` on $\mathcal{N}(0, 1)$ under 1D scaling. -/
theorem repairedTransportKL_scaling_oneDim {θ : ℝ} (hθ : 0 < θ) :
    repairedTransportKL (multivariateGaussianPDFReal (vec1 0) (mat1 1))
        (fun v ↦ θ • v) (multivariateGaussian (vec1 0) (mat1 1)) =
      -Real.log θ - 2⁻¹ + 2⁻¹ * θ ^ 2 := by
  have hval1 : ∫ v, Real.log (multivariateGaussianPDFReal (vec1 0) (mat1 1) v)
      ∂(multivariateGaussian (vec1 0) (mat1 1)) = -(2⁻¹ * Real.log (2 * Real.pi)) - 2⁻¹ := by
    simpa only [one_smul, one_pow, mul_one] using integral_log_stdGaussianPDF_oneDim_smul 1
  rw [repairedTransportKL_def]; simp_rw [absJacDet_smul_oneDim, abs_of_pos hθ]
  rw [integral_add (integrable_log_stdGaussianPDF_oneDim_smul θ) (integrable_const (Real.log θ)),
    integral_const, probReal_univ, one_smul, hval1, integral_log_stdGaussianPDF_oneDim_smul θ]; ring

/-- Exact agreement between `repairedTransportKL`, the pushforward KL divergence
`(InformationTheory.klDiv (μ.map (fun v ↦ θ • v)) μ).toReal`, and `gaussianKLDiv` on 1D scaling
$T_\theta(v) = \theta v$ ($\theta > 0$). -/
theorem repairedTransportKL_scaling_eq_klDiv {θ : ℝ} (hθ : 0 < θ) :
    repairedTransportKL (multivariateGaussianPDFReal (vec1 0) (mat1 1))
        (fun v ↦ θ • v) (multivariateGaussian (vec1 0) (mat1 1)) =
      (InformationTheory.klDiv
          ((multivariateGaussian (vec1 0) (mat1 1)).map (fun v ↦ θ • v))
          (multivariateGaussian (vec1 0) (mat1 1))).toReal ∧
    repairedTransportKL (multivariateGaussianPDFReal (vec1 0) (mat1 1))
        (fun v ↦ θ • v) (multivariateGaussian (vec1 0) (mat1 1)) =
      gaussianKLDiv (vec1 0) (mat1 (θ ^ 2)) (vec1 0) (mat1 1) := by
  have hpd1 := posDef_mat1 zero_lt_one
  have hμ : multivariateGaussian (vec1 0) (mat1 1) =
      volume.withDensity fun v ↦
        ENNReal.ofReal (multivariateGaussianPDFReal (vec1 0) (mat1 1) v) := by
    rw [multivariateGaussian_eq_withDensity hpd1 (vec1 0), multivariateGaussianPDF_def]
  let e : Euc (Fin 1) ≃ᵐ Euc (Fin 1) :=
    { toFun := fun v ↦ θ • v, invFun := fun v ↦ θ⁻¹ • v,
      left_inv := fun v ↦ by dsimp only; rw [smul_smul, inv_mul_cancel₀ hθ.ne', one_smul],
      right_inv := fun v ↦ by dsimp only; rw [smul_smul, mul_inv_cancel₀ hθ.ne', one_smul],
      measurable_toFun := measurable_const.smul measurable_id,
      measurable_invFun := measurable_const.smul measurable_id }
  let L : Euc (Fin 1) →L[ℝ] Euc (Fin 1) := θ • ContinuousLinearMap.id ℝ (Euc (Fin 1))
  have he' : ∀ v, HasFDerivAt e L v := fun v ↦
    (show (⇑L : Euc (Fin 1) → Euc (Fin 1)) = fun x ↦ θ • x from funext fun _ ↦ rfl) ▸
      L.hasFDerivAt (x := v)
  have hLdet : L.det ≠ 0 := by
    have hdet : L.det = θ := by
      change LinearMap.det (θ • (LinearMap.id : Euc (Fin 1) →ₗ[ℝ] Euc (Fin 1))) = θ
      rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin, pow_one]
    rw [hdet]; exact hθ.ne'
  have hint₁ : Integrable (fun v ↦ Real.log (multivariateGaussianPDFReal (vec1 0) (mat1 1) v))
      (multivariateGaussian (vec1 0) (mat1 1)) := by
    simpa only [one_smul] using integrable_log_stdGaussianPDF_oneDim_smul 1
  have hint₂ : Integrable
      (fun v ↦ Real.log (multivariateGaussianPDFReal (vec1 0) (mat1 1) (e v)) +
        Real.log (absJacDet e v)) (multivariateGaussian (vec1 0) (mat1 1)) := by
    change Integrable (fun v ↦ Real.log (multivariateGaussianPDFReal (vec1 0) (mat1 1) (θ • v)) +
      Real.log (absJacDet (fun x ↦ θ • x) v)) (multivariateGaussian (vec1 0) (mat1 1))
    simp_rw [absJacDet_smul_oneDim, abs_of_pos hθ]
    exact (integrable_log_stdGaussianPDF_oneDim_smul θ).add (integrable_const _)
  have : IsProbabilityMeasure (volume.withDensity fun v ↦
      ENNReal.ofReal (multivariateGaussianPDFReal (vec1 0) (mat1 1) v)) := by
    rw [← hμ]; infer_instance
  refine ⟨?_, by rw [repairedTransportKL_scaling_oneDim hθ, gaussianKLDiv_scaling_oneDim hθ]⟩
  have hkl := toReal_klDiv_map_withDensity_eq_repairedTransportKL e (fun _ ↦ L) he'
    (fun _ ↦ hLdet) (measurable_multivariateGaussianPDFReal (vec1 0) (mat1 1))
    (multivariateGaussianPDFReal_pos hpd1.det_pos (vec1 0)) (by rwa [← hμ]) (by rwa [← hμ])
  rw [← hμ] at hkl; exact hkl.symm

/-- Closed-form evaluation of `printedTransportKL` on $\mathcal{N}(0, 1)$ under 1D scaling
$T_\theta(v) = \theta v$ ($\theta > 0$): $\log \theta - \frac{1}{2} + \frac{1}{2}\theta^2$. -/
theorem printedTransportKL_scaling_oneDim {θ : ℝ} (hθ : 0 < θ) :
    printedTransportKL (multivariateGaussianPDFReal (vec1 0) (mat1 1))
        (fun v ↦ θ • v) (multivariateGaussian (vec1 0) (mat1 1)) =
      Real.log θ - 2⁻¹ + 2⁻¹ * θ ^ 2 := by
  have hval1 : ∫ v, Real.log (multivariateGaussianPDFReal (vec1 0) (mat1 1) v)
      ∂(multivariateGaussian (vec1 0) (mat1 1)) = -(2⁻¹ * Real.log (2 * Real.pi)) - 2⁻¹ := by
    simpa only [one_smul, one_pow, mul_one] using integral_log_stdGaussianPDF_oneDim_smul 1
  rw [printedTransportKL_def]; simp_rw [absJacDet_smul_oneDim, abs_of_pos hθ]
  rw [integral_sub (integrable_log_stdGaussianPDF_oneDim_smul θ) (integrable_const (Real.log θ)),
    integral_const, probReal_univ, one_smul, hval1, integral_log_stdGaussianPDF_oneDim_smul θ]; ring

/-- **Counterexample to the Negated Jacobian Sign**: at $\theta = 1 / 2$ on
$\mu = \mathcal{N}(0, 1)$, `printedTransportKL` equals $-\log 2 - 3 / 8 < 0$, strictly negative
and strictly unequal to `(InformationTheory.klDiv (μ.map (fun v ↦ (1/2) • v)) μ).toReal`. -/
theorem printedTransportKL_scaling_half_neg :
    printedTransportKL (multivariateGaussianPDFReal (vec1 0) (mat1 1))
        (fun v ↦ (1 / 2 : ℝ) • v) (multivariateGaussian (vec1 0) (mat1 1)) =
      -Real.log 2 - 3 / 8 ∧
    printedTransportKL (multivariateGaussianPDFReal (vec1 0) (mat1 1))
        (fun v ↦ (1 / 2 : ℝ) • v) (multivariateGaussian (vec1 0) (mat1 1)) < 0 ∧
    printedTransportKL (multivariateGaussianPDFReal (vec1 0) (mat1 1))
        (fun v ↦ (1 / 2 : ℝ) • v) (multivariateGaussian (vec1 0) (mat1 1)) ≠
      (InformationTheory.klDiv
        ((multivariateGaussian (vec1 0) (mat1 1)).map (fun v ↦ (1 / 2 : ℝ) • v))
        (multivariateGaussian (vec1 0) (mat1 1))).toReal := by
  have hval : printedTransportKL (multivariateGaussianPDFReal (vec1 0) (mat1 1))
      (fun v ↦ (1 / 2 : ℝ) • v) (multivariateGaussian (vec1 0) (mat1 1)) =
      -Real.log 2 - 3 / 8 := by
    rw [printedTransportKL_scaling_oneDim (by norm_num : (0 : ℝ) < 1 / 2), one_div, Real.log_inv]
    ring
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hneg : printedTransportKL (multivariateGaussianPDFReal (vec1 0) (mat1 1))
      (fun v ↦ (1 / 2 : ℝ) • v) (multivariateGaussian (vec1 0) (mat1 1)) < 0 := by linarith
  exact ⟨hval, hneg, ne_of_lt (lt_of_lt_of_le hneg ENNReal.toReal_nonneg)⟩

/-- **Universal Refutation of the Negated Jacobian Sign Identity**: under the $C^1$ measurable
equivalence, positive probability density, and full integrability hypotheses (including
integrability of the negated-sign integrand so Bochner-integral totalization is ruled out),
`printedTransportKL` need not equal `(InformationTheory.klDiv (μ.map e) μ).toReal`. -/
theorem not_forall_printedTransportKL_eq_klDiv :
    ¬ ∀ (ι : Type) [Fintype ι]
      (e : Euc ι ≃ᵐ Euc ι) (e' : Euc ι → Euc ι →L[ℝ] Euc ι),
      (∀ v, HasFDerivAt e (e' v) v) →
      (∀ v, (e' v).det ≠ 0) →
      ∀ (ρ : Euc ι → ℝ),
      Measurable ρ →
      (∀ v, 0 < ρ v) →
      ∀ [IsProbabilityMeasure (volume.withDensity fun v ↦ ENNReal.ofReal (ρ v))],
      Integrable (fun v ↦ Real.log (ρ v))
        (volume.withDensity fun v ↦ ENNReal.ofReal (ρ v)) →
      Integrable (fun v ↦ Real.log (ρ (e v)) + Real.log (absJacDet e v))
        (volume.withDensity fun v ↦ ENNReal.ofReal (ρ v)) →
      Integrable (fun v ↦ Real.log (ρ (e v)) - Real.log (absJacDet e v))
        (volume.withDensity fun v ↦ ENNReal.ofReal (ρ v)) →
      printedTransportKL ρ e (volume.withDensity fun v ↦ ENNReal.ofReal (ρ v)) =
        (InformationTheory.klDiv
          ((volume.withDensity fun v ↦ ENNReal.ofReal (ρ v)).map e)
          (volume.withDensity fun v ↦ ENNReal.ofReal (ρ v))).toReal := by
  intro hAll
  have hθ : (0 : ℝ) < 1 / 2 := by norm_num
  have hpd1 := posDef_mat1 zero_lt_one
  have hμ : multivariateGaussian (vec1 0) (mat1 1) =
      volume.withDensity fun v ↦
        ENNReal.ofReal (multivariateGaussianPDFReal (vec1 0) (mat1 1) v) := by
    rw [multivariateGaussian_eq_withDensity hpd1 (vec1 0), multivariateGaussianPDF_def]
  let e : Euc (Fin 1) ≃ᵐ Euc (Fin 1) :=
    { toFun := fun v ↦ (1 / 2 : ℝ) • v, invFun := fun v ↦ (1 / 2 : ℝ)⁻¹ • v,
      left_inv := fun v ↦ by dsimp only; rw [smul_smul, inv_mul_cancel₀ hθ.ne', one_smul],
      right_inv := fun v ↦ by dsimp only; rw [smul_smul, mul_inv_cancel₀ hθ.ne', one_smul],
      measurable_toFun := measurable_const.smul measurable_id,
      measurable_invFun := measurable_const.smul measurable_id }
  let L : Euc (Fin 1) →L[ℝ] Euc (Fin 1) := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (Euc (Fin 1))
  have he' : ∀ v, HasFDerivAt e L v := fun v ↦
    (show (⇑L : Euc (Fin 1) → Euc (Fin 1)) = fun x ↦ (1 / 2 : ℝ) • x from
      funext fun _ ↦ rfl) ▸ L.hasFDerivAt (x := v)
  have hLdet : L.det ≠ 0 := by
    have hdet : L.det = (1 / 2 : ℝ) := by
      change LinearMap.det ((1 / 2 : ℝ) • (LinearMap.id : Euc (Fin 1) →ₗ[ℝ] Euc (Fin 1))) = 1 / 2
      rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin, pow_one]
    rw [hdet]; exact hθ.ne'
  have hint₁ : Integrable (fun v ↦ Real.log (multivariateGaussianPDFReal (vec1 0) (mat1 1) v))
      (multivariateGaussian (vec1 0) (mat1 1)) := by
    simpa only [one_smul] using integrable_log_stdGaussianPDF_oneDim_smul 1
  have hint₂ : Integrable
      (fun v ↦ Real.log (multivariateGaussianPDFReal (vec1 0) (mat1 1) (e v)) +
        Real.log (absJacDet e v)) (multivariateGaussian (vec1 0) (mat1 1)) := by
    change Integrable (fun v ↦ Real.log (multivariateGaussianPDFReal (vec1 0) (mat1 1)
      ((1 / 2 : ℝ) • v)) + Real.log (absJacDet (fun x ↦ (1 / 2 : ℝ) • x) v))
      (multivariateGaussian (vec1 0) (mat1 1))
    simp_rw [absJacDet_smul_oneDim, abs_of_pos hθ]
    exact (integrable_log_stdGaussianPDF_oneDim_smul (1 / 2)).add (integrable_const _)
  have hint₂' : Integrable
      (fun v ↦ Real.log (multivariateGaussianPDFReal (vec1 0) (mat1 1) (e v)) -
        Real.log (absJacDet e v)) (multivariateGaussian (vec1 0) (mat1 1)) := by
    change Integrable (fun v ↦ Real.log (multivariateGaussianPDFReal (vec1 0) (mat1 1)
      ((1 / 2 : ℝ) • v)) - Real.log (absJacDet (fun x ↦ (1 / 2 : ℝ) • x) v))
      (multivariateGaussian (vec1 0) (mat1 1))
    simp_rw [absJacDet_smul_oneDim, abs_of_pos hθ]
    exact (integrable_log_stdGaussianPDF_oneDim_smul (1 / 2)).sub (integrable_const _)
  have : IsProbabilityMeasure (volume.withDensity fun v ↦
      ENNReal.ofReal (multivariateGaussianPDFReal (vec1 0) (mat1 1) v)) := by
    rw [← hμ]; infer_instance
  have hEq := hAll (Fin 1) e (fun _ ↦ L) he' (fun _ ↦ hLdet)
    (multivariateGaussianPDFReal (vec1 0) (mat1 1))
    (measurable_multivariateGaussianPDFReal (vec1 0) (mat1 1))
    (multivariateGaussianPDFReal_pos hpd1.det_pos (vec1 0))
    (by rwa [← hμ]) (by rwa [← hμ]) (by rwa [← hμ])
  rw [← hμ] at hEq
  exact printedTransportKL_scaling_half_neg.2.2 hEq

/-! ### Unconditional 2D Non-Degenerate Joint-Hypothesis Witnesses -/

private noncomputable def affineTransport2D (b : Euc (Fin 2)) : Euc (Fin 2) ≃ᵐ Euc (Fin 2) where
  toFun v := (2 : ℝ) • v + b
  invFun w := (2 : ℝ)⁻¹ • (w - b)
  left_inv v := by
    dsimp only
    rw [add_sub_cancel_right, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul]
  right_inv w := by
    dsimp only
    rw [smul_smul, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul, sub_add_cancel]
  measurable_toFun := by
    change Measurable (fun v : Euc (Fin 2) ↦ (2 : ℝ) • v + b)
    fun_prop
  measurable_invFun := by
    change Measurable (fun w : Euc (Fin 2) ↦ (2 : ℝ)⁻¹ • (w - b))
    fun_prop

private lemma affineTransport2D_apply (b v : Euc (Fin 2)) :
    affineTransport2D b v = (2 : ℝ) • v + b := rfl

private lemma hasFDerivAt_affineTransport2D (b v : Euc (Fin 2)) :
    HasFDerivAt (affineTransport2D b)
      ((2 : ℝ) • ContinuousLinearMap.id ℝ (Euc (Fin 2))) v := by
  let L : Euc (Fin 2) →L[ℝ] Euc (Fin 2) := (2 : ℝ) • ContinuousLinearMap.id ℝ (Euc (Fin 2))
  have hfun : (⇑(affineTransport2D b) : Euc (Fin 2) → Euc (Fin 2)) = fun x ↦ L x + b :=
    funext fun _ ↦ rfl
  rw [hfun]
  exact (L.hasFDerivAt (x := v)).add_const b

private lemma det_smul_two_id_twoDim :
    ((2 : ℝ) • ContinuousLinearMap.id ℝ (Euc (Fin 2))).det = 4 := by
  change LinearMap.det ((2 : ℝ) • (LinearMap.id : Euc (Fin 2) →ₗ[ℝ] Euc (Fin 2))) = 4
  rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
  norm_num

private lemma absJacDet_affineTransport2D (b v : Euc (Fin 2)) :
    absJacDet (affineTransport2D b) v = 4 := by
  rw [absJacDet_apply, (hasFDerivAt_affineTransport2D b v).fderiv, det_smul_two_id_twoDim]
  norm_num

private lemma integrable_log_gaussianPDF_affine {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m c d : Euc ι) {a : ℝ} (ha : a ≠ 0) :
    Integrable (fun v ↦ Real.log (multivariateGaussianPDFReal c (1 : Matrix ι ι ℝ) (a • v + d)))
      (multivariateGaussian m (1 : Matrix ι ι ℝ)) := by
  set u₀ : Euc ι := a⁻¹ • (c - d)
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hlin : ∀ v : Euc ι, a • v + d - c = a • (v - u₀) := fun v ↦ by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ ha, one_smul]; abel
  have hlog :
      (fun v ↦ Real.log (multivariateGaussianPDFReal c (1 : Matrix ι ι ℝ) (a • v + d))) =
        fun v ↦ (-(Fintype.card ι : ℝ) / 2) * Real.log (2 * Real.pi) -
          (2⁻¹ * a ^ 2) * ⟪v - u₀, (1 : Matrix ι ι ℝ)⁻¹.toEuclideanLin (v - u₀)⟫ :=
            funext fun v ↦ by
    rw [multivariateGaussianPDFReal_def]; dsimp only
    rw [Matrix.det_one, Real.one_rpow, mul_one,
      Real.log_mul (Real.rpow_pos_of_pos h2pi _).ne' (Real.exp_pos _).ne',
      Real.log_rpow h2pi, Real.log_exp, hlin v, map_smul, real_inner_smul_left,
      real_inner_smul_right]
    ring
  rw [hlog]
  exact (integrable_const _).sub
    ((InformationTheory.integrable_inner_toEuclideanLin_sub_of_memLp_two
      (P := multivariateGaussian m (1 : Matrix ι ι ℝ)) IsGaussian.memLp_two_id
      (1 : Matrix ι ι ℝ)⁻¹ u₀).const_mul _)

/-- Unconditional 2D non-degenerate joint-hypothesis witness for
`toReal_klDiv_map_withDensity_eq_repairedTransportKL`: uses the non-identity, non-volume-preserving
affine diffeomorphism $v \mapsto 2 v + (1, -1)$ on $\mathbb{R}^2$ and the nonzero-mean 2D Gaussian
density $\mathcal{N}((1, 2), I_2)$. -/
theorem exists_witness_toReal_klDiv_map_withDensity_eq_repairedTransportKL :
    ∃ (e : Euc (Fin 2) ≃ᵐ Euc (Fin 2)) (e' : Euc (Fin 2) → Euc (Fin 2) →L[ℝ] Euc (Fin 2))
      (ρ : Euc (Fin 2) → ℝ),
      e 0 ≠ 0 ∧
      (∀ v, absJacDet e v = 4) ∧
      (∀ v, HasFDerivAt e (e' v) v) ∧
      (∀ v, (e' v).det ≠ 0) ∧
      Measurable ρ ∧
      (∀ v, 0 < ρ v) ∧
      IsProbabilityMeasure (volume.withDensity fun v ↦ ENNReal.ofReal (ρ v)) ∧
      Integrable (fun v ↦ Real.log (ρ v))
        (volume.withDensity fun v ↦ ENNReal.ofReal (ρ v)) ∧
      Integrable (fun v ↦ Real.log (ρ (e v)) + Real.log (absJacDet e v))
        (volume.withDensity fun v ↦ ENNReal.ofReal (ρ v)) ∧
      (InformationTheory.klDiv
          ((volume.withDensity fun v ↦ ENNReal.ofReal (ρ v)).map e)
          (volume.withDensity fun v ↦ ENNReal.ofReal (ρ v))).toReal =
        repairedTransportKL ρ e (volume.withDensity fun v ↦ ENNReal.ofReal (ρ v)) := by
  let b : Euc (Fin 2) := WithLp.toLp 2 ![1, -1]
  let m : Euc (Fin 2) := WithLp.toLp 2 ![1, 2]
  let e : Euc (Fin 2) ≃ᵐ Euc (Fin 2) := affineTransport2D b
  let A : Euc (Fin 2) →L[ℝ] Euc (Fin 2) := (2 : ℝ) • ContinuousLinearMap.id ℝ (Euc (Fin 2))
  let ρ : Euc (Fin 2) → ℝ := multivariateGaussianPDFReal m (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := Matrix.PosDef.one
  have hμ : multivariateGaussian m (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      volume.withDensity fun v ↦ ENNReal.ofReal (ρ v) := by
    rw [multivariateGaussian_eq_withDensity h1 m, multivariateGaussianPDF_def]
  have he0 : e 0 ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : Euc (Fin 2) ↦ x.ofLp 0) h
    simp [e, affineTransport2D_apply, b] at h0
  have habs : ∀ v, absJacDet e v = 4 := absJacDet_affineTransport2D b
  have he' : ∀ v, HasFDerivAt e A v := hasFDerivAt_affineTransport2D b
  have hdet : ∀ _ : Euc (Fin 2), A.det ≠ 0 := fun _ ↦ by
    rw [det_smul_two_id_twoDim]; norm_num
  have hρ_meas : Measurable ρ := measurable_multivariateGaussianPDFReal m 1
  have hρ_pos : ∀ v, 0 < ρ v := multivariateGaussianPDFReal_pos h1.det_pos m
  have hprob : IsProbabilityMeasure (volume.withDensity fun v ↦ ENNReal.ofReal (ρ v)) := by
    rw [← hμ]; infer_instance
  have hint₁ : Integrable (fun v ↦ Real.log (ρ v))
      (volume.withDensity fun v ↦ ENNReal.ofReal (ρ v)) := by
    rw [← hμ]
    simpa only [one_smul, add_zero] using integrable_log_gaussianPDF_affine m m 0 one_ne_zero
  have hint₂ : Integrable (fun v ↦ Real.log (ρ (e v)) + Real.log (absJacDet e v))
      (volume.withDensity fun v ↦ ENNReal.ofReal (ρ v)) := by
    rw [← hμ]
    simp_rw [habs]
    dsimp only [e, ρ]
    simp_rw [affineTransport2D_apply]
    exact (integrable_log_gaussianPDF_affine m m b two_ne_zero).add
      (integrable_const (Real.log 4))
  exact ⟨e, fun _ ↦ A, ρ, he0, habs, he', hdet, hρ_meas, hρ_pos, hprob, hint₁, hint₂,
    toReal_klDiv_map_withDensity_eq_repairedTransportKL e (fun _ ↦ A) he' hdet hρ_meas hρ_pos
      hint₁ hint₂⟩

/-- Unconditional 2D non-degenerate joint-hypothesis witness for
`toReal_klDiv_sub_integral_log_eq_repairedOnlineTransportObj` and
`toReal_klDiv_sub_integral_log_map_eq_repairedOnlineTransportObj`: uses the affine diffeomorphism
$v \mapsto 2 v + (1, -1)$ on $\mathbb{R}^2$, the 2D Gaussian forecast density
$\mathcal{N}((1, 2), I_2)$, and the positive 2D Gaussian likelihood $\mathcal{N}((-1, 3), I_2)$. -/
theorem exists_witness_toReal_klDiv_sub_integral_log_eq_repairedOnlineTransportObj :
    ∃ (e : Euc (Fin 2) ≃ᵐ Euc (Fin 2)) (e' : Euc (Fin 2) → Euc (Fin 2) →L[ℝ] Euc (Fin 2))
      (ρ L : Euc (Fin 2) → ℝ),
      e 0 ≠ 0 ∧
      (∀ v, absJacDet e v = 4) ∧
      (∀ v, HasFDerivAt e (e' v) v) ∧
      (∀ v, (e' v).det ≠ 0) ∧
      Measurable ρ ∧
      (∀ v, 0 < ρ v) ∧
      Measurable L ∧
      (∀ v, 0 < L v) ∧
      IsProbabilityMeasure (volume.withDensity fun v ↦ ENNReal.ofReal (ρ v)) ∧
      Integrable (fun v ↦ Real.log (ρ v))
        (volume.withDensity fun v ↦ ENNReal.ofReal (ρ v)) ∧
      Integrable (fun v ↦ Real.log (ρ (e v)) + Real.log (absJacDet e v))
        (volume.withDensity fun v ↦ ENNReal.ofReal (ρ v)) ∧
      Integrable (fun w ↦ Real.log (L w))
        ((volume.withDensity fun v ↦ ENNReal.ofReal (ρ v)).map e) ∧
      (InformationTheory.klDiv
          ((volume.withDensity fun v ↦ ENNReal.ofReal (ρ v)).map e)
          (volume.withDensity fun v ↦ ENNReal.ofReal (ρ v))).toReal -
        ∫ w, Real.log (L w) ∂((volume.withDensity fun v ↦ ENNReal.ofReal (ρ v)).map e) =
        (∫ v, Real.log (ρ v) ∂(volume.withDensity fun v ↦ ENNReal.ofReal (ρ v))) +
          repairedOnlineTransportObj ρ L e
            (volume.withDensity fun v ↦ ENNReal.ofReal (ρ v)) ∧
      (InformationTheory.klDiv
          ((volume.withDensity fun v ↦ ENNReal.ofReal (ρ v)).map e)
          (volume.withDensity fun v ↦ ENNReal.ofReal (ρ v))).toReal -
        ∫ v, Real.log (L (e v)) ∂(volume.withDensity fun v ↦ ENNReal.ofReal (ρ v)) =
        (∫ v, Real.log (ρ v) ∂(volume.withDensity fun v ↦ ENNReal.ofReal (ρ v))) +
          repairedOnlineTransportObj ρ L e
            (volume.withDensity fun v ↦ ENNReal.ofReal (ρ v)) := by
  let b : Euc (Fin 2) := WithLp.toLp 2 ![1, -1]
  let m : Euc (Fin 2) := WithLp.toLp 2 ![1, 2]
  let y : Euc (Fin 2) := WithLp.toLp 2 ![-1, 3]
  let e : Euc (Fin 2) ≃ᵐ Euc (Fin 2) := affineTransport2D b
  let A : Euc (Fin 2) →L[ℝ] Euc (Fin 2) := (2 : ℝ) • ContinuousLinearMap.id ℝ (Euc (Fin 2))
  let ρ : Euc (Fin 2) → ℝ := multivariateGaussianPDFReal m (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let L : Euc (Fin 2) → ℝ := multivariateGaussianPDFReal y (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := Matrix.PosDef.one
  have hμ : multivariateGaussian m (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      volume.withDensity fun v ↦ ENNReal.ofReal (ρ v) := by
    rw [multivariateGaussian_eq_withDensity h1 m, multivariateGaussianPDF_def]
  have he0 : e 0 ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : Euc (Fin 2) ↦ x.ofLp 0) h
    simp [e, affineTransport2D_apply, b] at h0
  have habs : ∀ v, absJacDet e v = 4 := absJacDet_affineTransport2D b
  have he' : ∀ v, HasFDerivAt e A v := hasFDerivAt_affineTransport2D b
  have hdet : ∀ _ : Euc (Fin 2), A.det ≠ 0 := fun _ ↦ by
    rw [det_smul_two_id_twoDim]; norm_num
  have hρ_meas : Measurable ρ := measurable_multivariateGaussianPDFReal m 1
  have hρ_pos : ∀ v, 0 < ρ v := multivariateGaussianPDFReal_pos h1.det_pos m
  have hL_meas : Measurable L := measurable_multivariateGaussianPDFReal y 1
  have hL_pos : ∀ v, 0 < L v := multivariateGaussianPDFReal_pos h1.det_pos y
  have hprob : IsProbabilityMeasure (volume.withDensity fun v ↦ ENNReal.ofReal (ρ v)) := by
    rw [← hμ]; infer_instance
  have hint₁ : Integrable (fun v ↦ Real.log (ρ v))
      (volume.withDensity fun v ↦ ENNReal.ofReal (ρ v)) := by
    rw [← hμ]
    simpa only [one_smul, add_zero] using integrable_log_gaussianPDF_affine m m 0 one_ne_zero
  have hint₂ : Integrable (fun v ↦ Real.log (ρ (e v)) + Real.log (absJacDet e v))
      (volume.withDensity fun v ↦ ENNReal.ofReal (ρ v)) := by
    rw [← hμ]
    simp_rw [habs]
    dsimp only [e, ρ]
    simp_rw [affineTransport2D_apply]
    exact (integrable_log_gaussianPDF_affine m m b two_ne_zero).add
      (integrable_const (Real.log 4))
  have hintL : Integrable (fun w ↦ Real.log (L w))
      ((volume.withDensity fun v ↦ ENNReal.ofReal (ρ v)).map e) := by
    refine (integrable_map_measure
      (Real.measurable_log.comp hL_meas).aestronglyMeasurable e.measurable.aemeasurable).mpr ?_
    rw [← hμ]
    change Integrable (fun v ↦ Real.log (L (e v))) (multivariateGaussian m 1)
    dsimp only [e, L]
    simp_rw [affineTransport2D_apply]
    exact integrable_log_gaussianPDF_affine m y b two_ne_zero
  exact ⟨e, fun _ ↦ A, ρ, L, he0, habs, he', hdet, hρ_meas, hρ_pos, hL_meas, hL_pos, hprob,
    hint₁, hint₂, hintL,
    toReal_klDiv_sub_integral_log_map_eq_repairedOnlineTransportObj e (fun _ ↦ A) he' hdet
      hρ_meas hρ_pos hint₁ hint₂ hintL,
    toReal_klDiv_sub_integral_log_eq_repairedOnlineTransportObj e (fun _ ↦ A) he' hdet
      hρ_meas hρ_pos hint₁ hint₂ L⟩

/-- Unconditional 2D non-degenerate joint-hypothesis witness for
`repairedOnlineTransportObj_empiricalMeasure`: uses the affine map $v \mapsto 2 v + (1, -1)$ on
$\mathbb{R}^2$, positive 2D Gaussian densities $\rho, L$, and two distinct nonzero ensemble
particles in $\mathbb{R}^2$. -/
theorem exists_witness_repairedOnlineTransportObj_empiricalMeasure :
    ∃ (T : Euc (Fin 2) → Euc (Fin 2)) (ρ L : Euc (Fin 2) → ℝ)
      (vHat : Fin 2 → Euc (Fin 2)),
      Measurable T ∧ Measurable ρ ∧ Measurable L ∧
      (∀ v, 0 < ρ v) ∧ (∀ v, 0 < L v) ∧
      (∀ v, absJacDet T v = 4) ∧
      vHat 0 ≠ 0 ∧ vHat 1 ≠ 0 ∧ vHat 0 ≠ vHat 1 ∧
      repairedOnlineTransportObj ρ L T (empiricalMeasure vHat) =
        -((2 : ℝ)⁻¹ * ∑ n : Fin 2,
            (Real.log (ρ (T (vHat n))) + Real.log (absJacDet T (vHat n)))) -
          (2 : ℝ)⁻¹ * ∑ n : Fin 2, Real.log (L (T (vHat n))) := by
  let b : Euc (Fin 2) := WithLp.toLp 2 ![1, -1]
  let m : Euc (Fin 2) := WithLp.toLp 2 ![1, 2]
  let y : Euc (Fin 2) := WithLp.toLp 2 ![-1, 3]
  let T : Euc (Fin 2) → Euc (Fin 2) := affineTransport2D b
  let ρ : Euc (Fin 2) → ℝ := multivariateGaussianPDFReal m (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let L : Euc (Fin 2) → ℝ := multivariateGaussianPDFReal y (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let vHat : Fin 2 → Euc (Fin 2) := ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := Matrix.PosDef.one
  have hT : Measurable T := (affineTransport2D b).measurable
  have hρ : Measurable ρ := measurable_multivariateGaussianPDFReal m 1
  have hL : Measurable L := measurable_multivariateGaussianPDFReal y 1
  have hv0 : vHat 0 ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : Euc (Fin 2) ↦ x.ofLp 0) h
    simp [vHat] at h0
  have hv1 : vHat 1 ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : Euc (Fin 2) ↦ x.ofLp 1) h
    simp [vHat] at h0
  have hv01 : vHat 0 ≠ vHat 1 := by
    intro h
    have h0 := congrArg (fun x : Euc (Fin 2) ↦ x.ofLp 0) h
    simp [vHat] at h0
  refine ⟨T, ρ, L, vHat, hT, hρ, hL, multivariateGaussianPDFReal_pos h1.det_pos m,
    multivariateGaussianPDFReal_pos h1.det_pos y, absJacDet_affineTransport2D b,
    hv0, hv1, hv01, ?_⟩
  simpa only [Nat.cast_ofNat] using repairedOnlineTransportObj_empiricalMeasure hT hρ hL vHat

end TransportKL

end Papers.arxiv_2406_18066

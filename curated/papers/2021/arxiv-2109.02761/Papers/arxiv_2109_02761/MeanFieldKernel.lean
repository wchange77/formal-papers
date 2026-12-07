module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sahani Pathiraja, Wilhelm Stannat,
   "Analysis of the feedback particle filter with diffusion map based approximation of the
   gain", arXiv:2109.02761, https://arxiv.org/abs/2109.02761, DOI:
   https://doi.org/10.3934/fods.2021023. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_02761.Defs
public import Papers.arxiv_2109_02761.AnalyticEstimates
public import PaperLib.MeasureTheory.Integral.StrongLogConcave.BrascampLiebExt

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Diffusion Map Transition Kernel under Strong Log-Concavity

This module formalizes the strong log-concavity analysis of the mean-field diffusion map
transition kernel, including the generalized and uniformly convex Brascamp--Lieb covariance
bounds, the `C²` regularity and Hessian lower bound for the transition potential `transPotential`,
moment and Gaussian decay estimates for `nuEps`, and normalization and invariance of the
stationary density `piEps` on `EuclideanSpace ℝ (Fin d)`.

All results in this file are proved under standard Lean axioms.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators NNReal ENNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2109_02761

public section
noncomputable section

variable {d : ℕ}

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Part 1: Strong Log-Concavity Assumption and Brascamp--Lieb Paper Entrypoints -/

/-- Strong log-concavity hypothesis on a `C²` potential `V : ℝᵈ → ℝ` with uniform Hessian lower
bound `∇²V(x) ≽ c_v I` (`c_v > 0`). -/
def IsStronglyLogConcavePotential (V : EuclideanSpace ℝ (Fin d) → ℝ) (c_v : ℝ) : Prop :=
  ContDiff ℝ 2 V ∧ 0 < c_v ∧ ∀ x v, c_v * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ V) x v v

theorem isStronglyLogConcavePotential_def (V : EuclideanSpace ℝ (Fin d) → ℝ) (c_v : ℝ) :
    IsStronglyLogConcavePotential V c_v =
      (ContDiff ℝ 2 V ∧ 0 < c_v ∧ ∀ x v, c_v * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ V) x v v) := by rfl
@[simp] theorem isStronglyLogConcavePotential_iff (V : EuclideanSpace ℝ (Fin d) → ℝ) (c_v : ℝ) :
    IsStronglyLogConcavePotential V c_v ↔
      ContDiff ℝ 2 V ∧ 0 < c_v ∧ ∀ x v, c_v * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ V) x v v := by rfl

/-- A potential satisfying `IsStronglyLogConcavePotential V c_v` is `c_v`-strongly convex on all
of `EuclideanSpace ℝ (Fin d)`. -/
theorem IsStronglyLogConcavePotential.strongConvexOn {V : EuclideanSpace ℝ (Fin d) → ℝ} {c_v : ℝ}
    (hV : IsStronglyLogConcavePotential V c_v) : StrongConvexOn Set.univ c_v V :=
  Measure.strongConvexOn_univ_of_fderiv2_ge hV.1 hV.2.2

/-- Generalized Hessian-weighted Brascamp--Lieb covariance inequality on `EuclideanSpace ℝ (Fin d)`
for strongly log-concave potentials. -/
theorem generalized_brascampLieb_covariance {V : EuclideanSpace ℝ (Fin d) → ℝ} {c_v : ℝ}
    (hV : IsStronglyLogConcavePotential V c_v) {g h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ 1 g) (hh : ContDiff ℝ 1 h)
    (hgL : MemLp g 2 (logConcaveMeasure V)) (hhL : MemLp h 2 (logConcaveMeasure V))
    (hQg : Integrable (fun x ↦ hessianInvQuad V x (gradient g x)) (logConcaveMeasure V))
    (hQh : Integrable (fun x ↦ hessianInvQuad V x (gradient h x)) (logConcaveMeasure V)) :
    |ProbabilityTheory.covariance g h (logConcaveMeasure V)| ≤
      Real.sqrt (∫ x, hessianInvQuad V x (gradient g x) ∂logConcaveMeasure V) *
        Real.sqrt (∫ x, hessianInvQuad V x (gradient h x) ∂logConcaveMeasure V) :=
  MeasureTheory.abs_covariance_le_invHessian_of_fderiv2_ge hV.1 hV.2.1 hV.2.2 hg hh hgL hhL hQg hQh

/-- Uniformly convex Brascamp--Lieb covariance inequality on `EuclideanSpace ℝ (Fin d)` for
strongly log-concave potentials. -/
theorem uniform_convex_brascampLieb_covariance {V : EuclideanSpace ℝ (Fin d) → ℝ} {c_v : ℝ}
    (hV : IsStronglyLogConcavePotential V c_v) {g h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ 1 g) (hh : ContDiff ℝ 1 h)
    (hgL : MemLp g 2 (logConcaveMeasure V)) (hhL : MemLp h 2 (logConcaveMeasure V))
    (hdg : MemLp (fun x ↦ ‖fderiv ℝ g x‖) 2 (logConcaveMeasure V))
    (hdh : MemLp (fun x ↦ ‖fderiv ℝ h x‖) 2 (logConcaveMeasure V)) :
    |ProbabilityTheory.covariance g h (logConcaveMeasure V)| ≤
      (1 / c_v) * Real.sqrt (∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂logConcaveMeasure V) *
        Real.sqrt (∫ x, ‖fderiv ℝ h x‖ ^ 2 ∂logConcaveMeasure V) :=
  hV.strongConvexOn.abs_covariance_le_logConcaveMeasure hV.2.1 hg hh hgL hhL hdg hdh

/-! ### Part 2: Strong Log-Concavity of the Diffusion Map Transition Kernel -/

/-- Spectral gap constant `c_g = 1 / (4ε) + c_v` of the diffusion map transition kernel. -/
def cgConst (ε c_v : ℝ) : ℝ := 1 / (4 * ε) + c_v

theorem cgConst_def : cgConst = fun ε c_v ↦ 1 / (4 * ε) + c_v := by rfl
@[simp] theorem cgConst_apply (ε c_v : ℝ) : cgConst ε c_v = 1 / (4 * ε) + c_v := by rfl
theorem cgConst_pos {ε c_v : ℝ} (hε : 0 < ε) (hc : 0 < c_v) : 0 < cgConst ε c_v := by
  rw [cgConst_apply]; positivity

/-- Transition potential `𝒢(x, y) = (1 / (4ε)) ‖x - y‖² + V(y) + (1 / 2) log (g_ε * ρ)(y)`. -/
def transPotential (ε : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / (4 * ε)) * ‖x - y‖ ^ 2 + V y + (1 / 2) * Real.log (gaussConv ε (logConcaveDensity V) y)

theorem transPotential_def (ε : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    transPotential ε V = fun x y ↦
      (1 / (4 * ε)) * ‖x - y‖ ^ 2 + V y +
        (1 / 2) * Real.log (gaussConv ε (logConcaveDensity V) y) := by rfl
@[simp] theorem transPotential_apply (ε : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    transPotential ε V x y =
      (1 / (4 * ε)) * ‖x - y‖ ^ 2 + V y +
        (1 / 2) * Real.log (gaussConv ε (logConcaveDensity V) y) := by rfl

/-- Integration against `logConcaveMeasure V` expressed as a weighted Lebesgue integral against
`logConcaveDensity V`. -/
theorem integral_logConcaveMeasure_eq {κ : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ} (hκ : 0 < κ)
    (hV : StrongConvexOn Set.univ κ V) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : EuclideanSpace ℝ (Fin d) → F) :
    ∫ y, f y ∂(logConcaveMeasure V) = ∫ y, logConcaveDensity V y • f y := by
  have hm : Measurable (fun y ↦ (logConcaveDensity V y).toNNReal) :=
    measurable_real_toNNReal.comp hV.continuous_logConcaveDensity.measurable
  rw [logConcaveMeasure_def, show (fun y ↦ ENNReal.ofReal (logConcaveDensity V y)) =
    fun y ↦ ((logConcaveDensity V y).toNNReal : ℝ≥0∞) from rfl,
    integral_withDensity_eq_integral_smul (μ := volume) hm f]
  exact integral_congr_ae (.of_forall fun y ↦ by
    change ((logConcaveDensity V y).toNNReal : ℝ) • f y = _
    rw [Real.coe_toNNReal _ (hV.logConcaveDensity_pos hκ y).le])

/-- Integrability with respect to `logConcaveMeasure V` is equivalent to Lebesgue integrability
after scaling by `logConcaveDensity V`. -/
theorem integrable_logConcaveMeasure_iff {κ : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ} (hκ : 0 < κ)
    (hV : StrongConvexOn Set.univ κ V) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : EuclideanSpace ℝ (Fin d) → F) :
    Integrable f (logConcaveMeasure V) ↔
      Integrable (fun y ↦ logConcaveDensity V y • f y) volume := by
  have hm : Measurable (fun y ↦ (logConcaveDensity V y).toNNReal) :=
    measurable_real_toNNReal.comp hV.continuous_logConcaveDensity.measurable
  rw [logConcaveMeasure_def, show (fun y ↦ ENNReal.ofReal (logConcaveDensity V y)) =
    fun y ↦ ((logConcaveDensity V y).toNNReal : ℝ≥0∞) from rfl,
    integrable_withDensity_iff_integrable_smul hm]
  exact integrable_congr (.of_forall fun y ↦ by
    change ((logConcaveDensity V y).toNNReal : ℝ) • f y = _
    rw [Real.coe_toNNReal _ (hV.logConcaveDensity_pos hκ y).le])

/-- Strict positivity of `gaussConv ε (logConcaveDensity V)` everywhere for `ε > 0`. -/
theorem gaussConv_logConcaveDensity_pos {ε c_v : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hε : 0 < ε) (hV : IsStronglyLogConcavePotential V c_v) (y : EuclideanSpace ℝ (Fin d)) :
    0 < gaussConv ε (logConcaveDensity V) y := by
  have hsc := hV.strongConvexOn
  have _ := hsc.isProbabilityMeasure_logConcaveMeasure hV.2.1
  have _ := hsc.isOpenPosMeasure_logConcaveMeasure hV.2.1
  have hball_pos : 0 < logConcaveMeasure V (Metric.closedBall 0 1) :=
    lt_of_lt_of_le (Metric.isOpen_ball.measure_pos (logConcaveMeasure V)
      ⟨0, Metric.mem_ball_self zero_lt_one⟩) (measure_mono Metric.ball_subset_closedBall)
  rw [← gaussConvMeas_withDensity ε hsc.continuous_logConcaveDensity.aemeasurable
    (fun z ↦ (hsc.logConcaveDensity_pos hV.2.1 z).le), ← logConcaveMeasure_def]
  exact gaussConvMeas_pos (logConcaveMeasure V) hε zero_le_one
    (ENNReal.toReal_pos hball_pos.ne' (measure_ne_top _ _)) le_rfl y

private lemma norm_sub_sq_fderiv {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (x y : F) : HasFDerivAt (fun z : F ↦ ‖z - y‖ ^ 2) (2 • innerSL ℝ (x - y)) x := by
  simpa only [Function.comp_def, Pi.sub_apply, id_eq, sub_zero, ContinuousLinearMap.comp_id] using
    ((hasStrictFDerivAt_norm_sq (x - y)).hasFDerivAt).comp x
      ((hasFDerivAt_id x).sub (hasFDerivAt_const y x))
private lemma hasFDerivAt_gaussKernel_left (ε : ℝ) (x z : E d) :
    HasFDerivAt (fun u ↦ gaussKernel ε u z)
      ((-(1 / (2 * ε)) * gaussKernel ε x z) • innerSL ℝ (x - z)) x := by
  rw [show (fun u ↦ gaussKernel ε u z) = fun u ↦ Real.exp (-(1 / (4 * ε)) * ‖u - z‖ ^ 2) from
    funext fun u ↦ gaussKernel_apply ε u z]
  have h1 := ((norm_sub_sq_fderiv x z).const_mul (-(1 / (4 * ε)))).exp
  rw [← gaussKernel_apply ε x z] at h1
  exact h1.congr_fderiv (by
    ext v; simp only [smul_apply, innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul, one_div, mul_inv]
    ring)

/-- Fréchet derivative of the affine inner-product functional `u ↦ ⟪u - z, v⟫`. -/
theorem hasFDerivAt_int_inner_sub {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (x z v : F) : HasFDerivAt (fun u : F ↦ ⟪u - z, v⟫) (innerSL ℝ v) x := by
  have h1 : HasFDerivAt (fun u : F ↦ ⟪v, u - z⟫) (innerSL ℝ v) x := by
    simpa only [Function.comp_def, Pi.sub_apply, id_eq, sub_zero, ContinuousLinearMap.comp_id,
      innerSL_apply_apply] using
      (innerSL ℝ v).hasFDerivAt.comp x ((hasFDerivAt_id x).sub (hasFDerivAt_const z x))
  simpa only [real_inner_comm v] using h1

private lemma hasFDerivAt_gaussKernel_left_dir (ε : ℝ) (x z v : E d) :
    HasFDerivAt (fun u : E d ↦ (-(1 / (2 * ε)) * gaussKernel ε u z) * ⟪u - z, v⟫)
      ((-(1 / (2 * ε)) * gaussKernel ε x z) • innerSL ℝ v +
        ((1 / (4 * ε ^ 2)) * gaussKernel ε x z * ⟪x - z, v⟫) • innerSL ℝ (x - z)) x :=
  (((hasFDerivAt_gaussKernel_left ε x z).const_mul (-(1 / (2 * ε)))).mul
    (hasFDerivAt_int_inner_sub x z v)).congr_fderiv (by
      ext w; simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, one_div, mul_inv]
      ring)
private lemma norm_le_add_one_of_mem_ball {F : Type*} [NormedAddCommGroup F] {y₀ y : F}
    (hy : y ∈ Metric.ball y₀ 1) : ‖y‖ ≤ ‖y₀‖ + 1 := by
  have h1 : ‖y - y₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
  linarith [norm_sub_norm_le y y₀]

/-- The identity map belongs to `L^p(logConcaveMeasure V)` for every finite exponent `p < ∞`. -/
theorem memLp_id_logConcaveMeasure {κ : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ} (hκ : 0 < κ)
    (hV : StrongConvexOn Set.univ κ V) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) p (logConcaveMeasure V) :=
  have _ := hV.isProbabilityMeasure_logConcaveMeasure hκ
  (hV.hasFiniteMoment_logConcaveMeasure hκ hp).memLp_id

/-- All polynomial norm moments `z ↦ ‖z‖^k` are integrable under `logConcaveMeasure V`. -/
theorem integrable_pow_norm_logConcaveMeasure {κ : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hκ : 0 < κ) (hV : StrongConvexOn Set.univ κ V) (k : ℕ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ k) (logConcaveMeasure V) := by
  rcases eq_or_ne k 0 with rfl | hk
  · have _ := hV.isProbabilityMeasure_logConcaveMeasure hκ; simp
  · exact (memLp_id_logConcaveMeasure hκ hV (ENNReal.natCast_ne_top k)).integrable_norm_pow hk

private lemma integrable_pow_norm_mul_logConcaveDensity {κ : ℝ} {V : E d → ℝ} (hκ : 0 < κ)
    (hV : StrongConvexOn Set.univ κ V) (k : ℕ) :
    Integrable (fun z ↦ ‖z‖ ^ k * logConcaveDensity V z) volume := by
  simpa only [smul_eq_mul, mul_comm] using (integrable_logConcaveMeasure_iff hκ hV
    (fun z ↦ ‖z‖ ^ k)).mp (integrable_pow_norm_logConcaveMeasure hκ hV k)

/-- Differentiation under the integral sign and continuity of the Fréchet derivative for
Gaussian-kernel convolutions against dominated continuous weights `ψ`. -/
theorem hasFDerivAt_weighted_gaussConv_and_cont {ε : ℝ} (hε : 0 < ε)
    {ψ φ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ_cont : Continuous ψ) (hφ_nonneg : ∀ z, 0 ≤ φ z)
    (hψ_le : ∀ z, |ψ z| ≤ φ z) (hφ_int0 : Integrable φ volume)
    (hφ_int1 : Integrable (fun z ↦ ‖z‖ * φ z) volume) :
    (∀ y₀ : EuclideanSpace ℝ (Fin d), HasFDerivAt (fun y ↦ ∫ z, gaussKernel ε y z * ψ z)
        (∫ z, ((-(1 / (2 * ε)) * gaussKernel ε y₀ z * ψ z) • innerSL ℝ (y₀ - z))) y₀) ∧
      (∀ y₀ v : EuclideanSpace ℝ (Fin d),
        fderiv ℝ (fun y ↦ ∫ z, gaussKernel ε y z * ψ z) y₀ v =
          ∫ z, (-(1 / (2 * ε)) * gaussKernel ε y₀ z * ψ z) * ⟪y₀ - z, v⟫) ∧
      Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦
        ∫ z, ((-(1 / (2 * ε)) * gaussKernel ε y z * ψ z) • innerSL ℝ (y - z))) := by
  set F' : E d → E d → (E d →L[ℝ] ℝ) :=
    fun y z ↦ (-(1 / (2 * ε)) * gaussKernel ε y z * ψ z) • innerSL ℝ (y - z)
  have hF'_cont : ∀ y, Continuous (F' y) := fun y ↦
    ((continuous_const.mul (continuous_gaussKernel_right ε y)).mul hψ_cont).smul
      ((innerSL ℝ).continuous.comp (continuous_const.sub continuous_id))
  have hF'_norm : ∀ {y z : E d} {R : ℝ}, ‖y‖ ≤ R →
      ‖F' y z‖ ≤ (1 / (2 * ε)) * (R * φ z + ‖z‖ * φ z) := fun {y z R} hyR ↦ by
    dsimp only [F']
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
      abs_of_pos (by positivity : 0 < 1 / (2 * ε)),
      abs_of_nonneg (gaussKernel_nonneg ε y z), innerSL_apply_norm]
    have hsub : ‖y - z‖ ≤ R + ‖z‖ := (norm_sub_le y z).trans (by linarith)
    exact (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (gaussKernel_le_one hε.le y z)
      (by positivity)) (hψ_le z) (abs_nonneg _) (by positivity)) hsub (norm_nonneg _)
      (by positivity [hφ_nonneg z])).trans_eq (by ring)
  have hderiv : ∀ y₀, HasFDerivAt (fun y ↦ ∫ z, gaussKernel ε y z * ψ z) (∫ z, F' y₀ z) y₀ :=
    fun y₀ ↦ hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds y₀ zero_lt_one)
      (.of_forall fun y ↦ ((continuous_gaussKernel_right ε y).mul hψ_cont).aestronglyMeasurable)
      (hφ_int0.mono' ((continuous_gaussKernel_right ε y₀).mul hψ_cont).aestronglyMeasurable
        (.of_forall fun z ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussKernel_nonneg ε y₀ z)]
          exact (mul_le_mul (gaussKernel_le_one hε.le y₀ z) (hψ_le z) (abs_nonneg _)
            zero_le_one).trans_eq (one_mul _)))
      (hF'_cont y₀).aestronglyMeasurable
      (.of_forall fun z y hy ↦ hF'_norm (norm_le_add_one_of_mem_ball hy))
      (((hφ_int0.const_mul (‖y₀‖ + 1)).add hφ_int1).const_mul _)
      (.of_forall fun z y _ ↦ ((hasFDerivAt_gaussKernel_left ε y z).mul_const (ψ z)).congr_fderiv
        (by ext v; dsimp only [F']; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]; ring))
  refine ⟨hderiv, fun y₀ v ↦ ?_, continuous_iff_continuousAt.mpr fun y₀ ↦ ?_⟩
  · rw [(hderiv y₀).fderiv]
    have hint : Integrable (F' y₀) volume := (((hφ_int0.const_mul ‖y₀‖).add hφ_int1).const_mul _)
      |>.mono' (hF'_cont y₀).aestronglyMeasurable (.of_forall fun z ↦ hF'_norm le_rfl)
    simpa only [F', Function.comp_def, ContinuousLinearMap.apply_apply, smul_apply,
      innerSL_apply_apply, smul_eq_mul] using
      ((ContinuousLinearMap.apply ℝ ℝ v).integral_comp_comm hint).symm
  · refine continuousAt_of_dominated (.of_forall fun y ↦ (hF'_cont y).aestronglyMeasurable)
      (by filter_upwards [Metric.ball_mem_nhds y₀ zero_lt_one] with y hy
          exact .of_forall fun z ↦ hF'_norm (norm_le_add_one_of_mem_ball hy))
      (((hφ_int0.const_mul (‖y₀‖ + 1)).add hφ_int1).const_mul _) (.of_forall fun z ↦ by
        have _ := continuous_gaussKernel_left ε z; fun_prop)

private lemma gaussConv_logConcave_fderiv {ε c_v : ℝ} {V : E d → ℝ} (hε : 0 < ε)
    (hV : IsStronglyLogConcavePotential V c_v) :
    (∀ y₀, HasFDerivAt (gaussConv ε (logConcaveDensity V))
        (∫ z, ((-(1 / (2 * ε)) * gaussKernel ε y₀ z * logConcaveDensity V z) •
          innerSL ℝ (y₀ - z))) y₀) ∧
      (∀ y v, fderiv ℝ (gaussConv ε (logConcaveDensity V)) y v =
        ∫ z, (-(1 / (2 * ε)) * gaussKernel ε y z * logConcaveDensity V z) * ⟪y - z, v⟫) := by
  have hsc := hV.strongConvexOn; rw [gaussConv_def]
  have h := hasFDerivAt_weighted_gaussConv_and_cont hε hsc.continuous_logConcaveDensity
    (fun z ↦ (hsc.logConcaveDensity_pos hV.2.1 z).le)
    (fun z ↦ le_of_eq (abs_of_pos (hsc.logConcaveDensity_pos hV.2.1 z)))
    (hsc.integrable_logConcaveDensity hV.2.1)
    (by simpa only [pow_one] using integrable_pow_norm_mul_logConcaveDensity hV.2.1 hsc 1)
  exact ⟨h.1, h.2.1⟩
private lemma norm_gaussKernel_second_clm_le {ε R : ℝ} (hε : 0 < ε) {y z v : E d}
    (hyR : ‖y‖ ≤ R) :
    ‖(-(1 / (2 * ε)) * gaussKernel ε y z) • innerSL ℝ v +
        ((1 / (4 * ε ^ 2)) * gaussKernel ε y z * ⟪y - z, v⟫) • innerSL ℝ (y - z)‖ ≤
      (1 / (2 * ε)) * ‖v‖ + (1 / (4 * ε ^ 2)) * ‖v‖ * (2 * R ^ 2 + 2 * ‖z‖ ^ 2) := by
  have hsub_sq : ‖y - z‖ ^ 2 ≤ 2 * R ^ 2 + 2 * ‖z‖ ^ 2 := by
    have h1 : ‖y - z‖ ≤ R + ‖z‖ := (norm_sub_le y z).trans (by linarith)
    nlinarith [norm_nonneg (y - z), sq_nonneg (R - ‖z‖)]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / (2 * ε)),
      abs_of_nonneg (gaussKernel_nonneg ε y z), innerSL_apply_norm]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (gaussKernel_le_one hε.le y z)
      (by positivity)) (norm_nonneg v)).trans_eq (by ring)
  · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (by positivity : 0 < 1 / (4 * ε ^ 2)),
      abs_of_nonneg (gaussKernel_nonneg ε y z), innerSL_apply_norm]
    exact ((mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left
      (gaussKernel_le_one hε.le y z) (by positivity)) (abs_real_inner_le_norm (y - z) v)
      (abs_nonneg _) (by positivity)) (norm_nonneg _)).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left hsub_sq (by positivity))
private lemma fderiv_gaussConv_apply_deriv_and_cont {ε c_v : ℝ} {V : E d → ℝ} (hε : 0 < ε)
    (hV : IsStronglyLogConcavePotential V c_v) (v : E d) :
    let G' : E d → E d → (E d →L[ℝ] ℝ) := fun y z ↦ logConcaveDensity V z •
      (((-(1 / (2 * ε)) * gaussKernel ε y z) • innerSL ℝ v +
        ((1 / (4 * ε ^ 2)) * gaussKernel ε y z * ⟪y - z, v⟫) • innerSL ℝ (y - z)))
    (∀ y₀, HasFDerivAt (fun y ↦ fderiv ℝ (gaussConv ε (logConcaveDensity V)) y v)
        (∫ z, G' y₀ z) y₀) ∧ Continuous (fun y ↦ ∫ z, G' y z) ∧ ∀ y, Integrable (G' y) volume := by
  have hsc := hV.strongConvexOn; have hρ_cont := hsc.continuous_logConcaveDensity
  have hρ_pos := fun z ↦ (hsc.logConcaveDensity_pos hV.2.1 z).le
  set G : E d → E d → ℝ :=
    fun y z ↦ (-(1 / (2 * ε)) * gaussKernel ε y z * logConcaveDensity V z) * ⟪y - z, v⟫
  set G' : E d → E d → (E d →L[ℝ] ℝ) := fun y z ↦ logConcaveDensity V z •
    (((-(1 / (2 * ε)) * gaussKernel ε y z) • innerSL ℝ v +
      ((1 / (4 * ε ^ 2)) * gaussKernel ε y z * ⟪y - z, v⟫) • innerSL ℝ (y - z)))
  have hG'_cont : ∀ y, Continuous (G' y) := fun y ↦ by
    have _ := continuous_gaussKernel_right ε y; dsimp only [G']; fun_prop
  have hG'_bd : ∀ {y z : E d} {R : ℝ}, ‖y‖ ≤ R → ‖G' y z‖ ≤
      ((1 / (2 * ε)) * ‖v‖ + (1 / (2 * ε ^ 2)) * ‖v‖ * R ^ 2) * logConcaveDensity V z +
        ((1 / (2 * ε ^ 2)) * ‖v‖) * (‖z‖ ^ 2 * logConcaveDensity V z) := fun {y z R} hyR ↦ by
    dsimp only [G']; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hρ_pos z)]
    exact (mul_le_mul_of_nonneg_left (norm_gaussKernel_second_clm_le hε hyR)
      (hρ_pos z)).trans_eq (by ring)
  have hdom_int : ∀ R : ℝ, Integrable (fun z ↦
      ((1 / (2 * ε)) * ‖v‖ + (1 / (2 * ε ^ 2)) * ‖v‖ * R ^ 2) * logConcaveDensity V z +
        ((1 / (2 * ε ^ 2)) * ‖v‖) * (‖z‖ ^ 2 * logConcaveDensity V z)) volume := fun R ↦
    ((hsc.integrable_logConcaveDensity hV.2.1).const_mul _).add
      ((integrable_pow_norm_mul_logConcaveDensity hV.2.1 hsc 2).const_mul _)
  refine ⟨fun y₀ ↦ ?_, continuous_iff_continuousAt.mpr fun y₀ ↦ ?_, fun y ↦
    (hdom_int ‖y‖).mono' (hG'_cont y).aestronglyMeasurable (.of_forall fun z ↦ hG'_bd le_rfl)⟩
  · have hG_cont : ∀ y, Continuous (G y) := fun y ↦ by
      have _ := continuous_gaussKernel_right ε y; dsimp only [G]; fun_prop
    have hG_int : Integrable (G y₀) volume :=
      ((((hsc.integrable_logConcaveDensity hV.2.1).const_mul ‖y₀‖).add
        (by simpa only [pow_one] using integrable_pow_norm_mul_logConcaveDensity hV.2.1 hsc 1))
        |>.const_mul ((1 / (2 * ε)) * ‖v‖)).mono' (hG_cont y₀).aestronglyMeasurable
        (.of_forall fun z ↦ by
          dsimp only [G, Pi.add_apply]; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg,
            abs_of_pos (by positivity : 0 < 1 / (2 * ε)),
            abs_of_nonneg (gaussKernel_nonneg ε y₀ z), abs_of_nonneg (hρ_pos z)]
          exact (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (gaussKernel_le_one hε.le y₀ z) (by positivity)) (hρ_pos z))
            ((abs_real_inner_le_norm (y₀ - z) v).trans
              (mul_le_mul_of_nonneg_right (norm_sub_le y₀ z) (norm_nonneg v)))
            (abs_nonneg _) (by positivity [hρ_pos z])).trans_eq (by ring))
    rw [show (fun y ↦ fderiv ℝ (gaussConv ε (logConcaveDensity V)) y v) = fun y ↦ ∫ z, G y z
      from funext fun y ↦ (gaussConv_logConcave_fderiv hε hV).2 y v]
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds y₀ zero_lt_one)
      (.of_forall fun y ↦ (hG_cont y).aestronglyMeasurable) hG_int
      (hG'_cont y₀).aestronglyMeasurable
      (.of_forall fun z y hy ↦ hG'_bd (norm_le_add_one_of_mem_ball hy)) (hdom_int (‖y₀‖ + 1))
      (.of_forall fun z y _ ↦ by
        rw [show (G · z) = fun u ↦ ((-(1 / (2 * ε)) * gaussKernel ε u z) * ⟪u - z, v⟫) *
          logConcaveDensity V z from funext fun u ↦ by dsimp only [G]; ring]
        exact (hasFDerivAt_gaussKernel_left_dir ε y z v).mul_const (logConcaveDensity V z))
  · refine continuousAt_of_dominated (.of_forall fun y ↦ (hG'_cont y).aestronglyMeasurable)
      (by filter_upwards [Metric.ball_mem_nhds y₀ zero_lt_one] with y hy
          exact .of_forall fun z ↦ hG'_bd (norm_le_add_one_of_mem_ball hy))
      (hdom_int (‖y₀‖ + 1)) (.of_forall fun z ↦ by
        have _ := continuous_gaussKernel_left ε z; fun_prop)

/-- `gaussConv ε (logConcaveDensity V)` is of class `C²` on `EuclideanSpace ℝ (Fin d)`. -/
theorem contDiff_two_gaussConv {ε c_v : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hε : 0 < ε) (hV : IsStronglyLogConcavePotential V c_v) :
    ContDiff ℝ 2 (gaussConv ε (logConcaveDensity V)) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_fderiv_apply]
  refine ⟨fun y ↦ ((gaussConv_logConcave_fderiv hε hV).1 y).differentiableAt,
    fun h ↦ by simp at h, fun v ↦ ?_⟩
  obtain ⟨hd, hcont, _⟩ := fderiv_gaussConv_apply_deriv_and_cont hε hV v
  exact contDiff_one_iff_hasFDerivAt.mpr ⟨_, hcont, hd⟩

/-- `y ↦ Real.log (gaussConv ε (logConcaveDensity V) y)` is of class `C²`. -/
theorem contDiff_two_log_gaussConv {ε c_v : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hε : 0 < ε) (hV : IsStronglyLogConcavePotential V c_v) :
    ContDiff ℝ 2 (fun y ↦ Real.log (gaussConv ε (logConcaveDensity V) y)) :=
  (contDiff_two_gaussConv hε hV).log fun y ↦ (gaussConv_logConcaveDensity_pos hε hV y).ne'

private lemma secondFDeriv_apply_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → ℝ} (hf : Differentiable ℝ (fderiv ℝ f)) (y v w : F) :
    fderiv ℝ (fderiv ℝ f) y w v = fderiv ℝ (fun u ↦ fderiv ℝ f u v) y w :=
  (congrArg (· w) ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp y
    (hf y).hasFDerivAt).fderiv).symm
private lemma fderiv2_add_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : F → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (y v : F) :
    fderiv ℝ (fderiv ℝ (fun s ↦ f s + g s)) y v v =
      fderiv ℝ (fderiv ℝ f) y v v + fderiv ℝ (fderiv ℝ g) y v v := by
  have h1 : fderiv ℝ (fun s ↦ f s + g s) = fderiv ℝ f + fderiv ℝ g := by
    ext u ξ; exact congrArg (· ξ) (fderiv_add (hf.differentiable (by norm_num) u)
      (hg.differentiable (by norm_num) u))
  rw [h1, fderiv_add ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero y)
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero y)]; rfl
private lemma fderiv2_quadratic_sub (a : ℝ) (c : E d) :
    ContDiff ℝ 2 (fun s ↦ a * ‖c - s‖ ^ 2) ∧
      ∀ y v, fderiv ℝ (fderiv ℝ (fun s ↦ a * ‖c - s‖ ^ 2)) y v v = (2 * a) * ‖v‖ ^ 2 := by
  have hq : ContDiff ℝ 2 (fun s : E d ↦ a * ‖c - s‖ ^ 2) :=
    contDiff_const.mul ((contDiff_const.sub contDiff_id).norm_sq ℝ)
  refine ⟨hq, fun y v ↦ ?_⟩
  rw [secondFDeriv_apply_eq ((hq.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero),
    show (fun u ↦ fderiv ℝ (fun s ↦ a * ‖c - s‖ ^ 2) u v) = fun u ↦ (2 * a) * ⟪u - c, v⟫ from by
      ext u; rw [show (fun s ↦ a * ‖c - s‖ ^ 2) = fun s ↦ a * ‖s - c‖ ^ 2 from
        funext fun s ↦ by rw [norm_sub_rev], ((norm_sub_sq_fderiv u c).const_mul a).fderiv]
      simp only [smul_apply, innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul]; ring,
    ((hasFDerivAt_int_inner_sub y c v).const_mul (2 * a)).fderiv]; simp [smul_eq_mul]
private lemma strongConvexOn_tiltedPotential {ε c_v : ℝ} {V : E d → ℝ}
    (hV : IsStronglyLogConcavePotential V c_v) (y : E d) :
    StrongConvexOn Set.univ (1 / (2 * ε) + c_v) (fun z ↦ (1 / (4 * ε)) * ‖y - z‖ ^ 2 + V z) := by
  obtain ⟨hq, hq2⟩ := fderiv2_quadratic_sub (1 / (4 * ε)) y
  refine Measure.strongConvexOn_univ_of_fderiv2_ge (hq.add hV.1) fun z w ↦ ?_
  rw [fderiv2_add_apply hq hV.1 z w, hq2 z w]
  have : (2 * (1 / (4 * ε))) * ‖w‖ ^ 2 = (1 / (2 * ε)) * ‖w‖ ^ 2 := by ring
  linarith [hV.2.2 z w]

/-- Every linear functional `z ↦ ⟪z, v⟫` belongs to `L²(logConcaveMeasure V)`. -/
theorem memLp_two_inner_logConcaveMeasure {κ : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ} (hκ : 0 < κ)
    (hV : StrongConvexOn Set.univ κ V) (v : EuclideanSpace ℝ (Fin d)) :
    MemLp (fun z ↦ ⟪z, v⟫) 2 (logConcaveMeasure V) :=
  have _ := hV.isProbabilityMeasure_logConcaveMeasure hκ
  ((hV.memLp_id_two_logConcaveMeasure hκ).norm.const_mul ‖v‖).mono'
    (continuous_id.inner continuous_const).aestronglyMeasurable (.of_forall fun z ↦ by
      rw [Real.norm_eq_abs]; dsimp only [id_eq]
      simpa only [mul_comm ‖v‖ ‖z‖] using abs_real_inner_le_norm z v)

/-- Exact Hessian quadratic form of `y ↦ Real.log (gaussConv ε (logConcaveDensity V) y)` in terms
of the directional variance under the tilted measure with potential
`z ↦ (1 / (4ε)) ‖y - z‖² + V(z)`. -/
theorem fderiv2_log_gaussConv_eq {ε c_v : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hε : 0 < ε) (hV : IsStronglyLogConcavePotential V c_v) (y v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fderiv ℝ (fun u ↦ Real.log (gaussConv ε (logConcaveDensity V) u))) y v v =
      (1 / (4 * ε ^ 2)) *
          ProbabilityTheory.variance (fun z ↦ ⟪z, v⟫)
            (logConcaveMeasure (fun z ↦ (1 / (4 * ε)) * ‖y - z‖ ^ 2 + V z)) -
        (1 / (2 * ε)) * ‖v‖ ^ 2 := by
  set S := gaussConv ε (logConcaveDensity V)
  have hS_c2 : ContDiff ℝ 2 S := contDiff_two_gaussConv hε hV
  have hS_pos : ∀ u, 0 < S u := gaussConv_logConcaveDensity_pos hε hV
  obtain ⟨hd2, _, hint_clm⟩ := fderiv_gaussConv_apply_deriv_and_cont hε hV v
  have hinv : HasFDerivAt (fun u ↦ (S u)⁻¹) ((-(S y ^ 2)⁻¹) • fderiv ℝ S y) y :=
    (((hasDerivAt_inv (hS_pos y).ne').hasFDerivAt).comp y
      ((hS_c2.differentiable (by norm_num) y).hasFDerivAt)).congr_fderiv
      (by ext w; simp [mul_comm])
  rw [secondFDeriv_apply_eq (((contDiff_two_log_gaussConv hε hV).fderiv_right (m := 1)
      (by norm_num)).differentiable one_ne_zero),
    show (fun u ↦ fderiv ℝ (fun w ↦ Real.log (S w)) u v) =
      (fun u ↦ (S u)⁻¹) * fun u ↦ fderiv ℝ S u v from by
      ext u; rw [(((hS_c2.differentiable (by norm_num) u).hasFDerivAt).log (hS_pos u).ne').fderiv,
        smul_apply, smul_eq_mul, Pi.mul_apply],
    (hinv.mul (hd2 y)).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  have heval' : (∫ z, logConcaveDensity V z •
      (((-(1 / (2 * ε)) * gaussKernel ε y z) • innerSL ℝ v +
        ((1 / (4 * ε ^ 2)) * gaussKernel ε y z * ⟪y - z, v⟫) • innerSL ℝ (y - z)))) v =
      ∫ z, logConcaveDensity V z * ((-(1 / (2 * ε)) * gaussKernel ε y z) * ‖v‖ ^ 2 +
        (1 / (4 * ε ^ 2)) * gaussKernel ε y z * ⟪y - z, v⟫ ^ 2) := by
    change (ContinuousLinearMap.apply ℝ ℝ v) _ = _
    rw [← (ContinuousLinearMap.apply ℝ ℝ v).integral_comp_comm (hint_clm y)]
    exact integral_congr_ae (.of_forall fun z ↦ by
      simp only [ContinuousLinearMap.apply_apply, smul_apply, add_apply, innerSL_apply_apply,
        smul_eq_mul, real_inner_self_eq_norm_sq]; ring)
  set Fy : E d → ℝ := fun z ↦ (1 / (4 * ε)) * ‖y - z‖ ^ 2 + V z
  have hFy_sc := strongConvexOn_tiltedPotential (ε := ε) hV y
  have hFy_pos : 0 < 1 / (2 * ε) + c_v := by positivity [hV.2.1]
  have _ := hFy_sc.isProbabilityMeasure_logConcaveMeasure hFy_pos
  set Z_V := logConcavePartition V
  have hZ_V_pos : 0 < Z_V := hV.strongConvexOn.logConcavePartition_pos hV.2.1
  have hker_mul : ∀ z, gaussKernel ε y z * logConcaveDensity V z = Z_V⁻¹ * Real.exp (-Fy z) :=
    fun z ↦ by
      rw [gaussKernel_apply, logConcaveDensity_apply]; dsimp only [Fy, Z_V]
      rw [← mul_assoc, mul_comm (Real.exp _) Z_V⁻¹, mul_assoc, ← Real.exp_add]; congr 2; ring
  have hZ_Fy : logConcavePartition Fy = Z_V * S y := by
    rw [logConcavePartition_def]; dsimp only [S]; rw [gaussConv_apply, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun z ↦ by
      dsimp only; rw [hker_mul z, ← mul_assoc, mul_inv_cancel₀ hZ_V_pos.ne', one_mul])
  have h_expect : ∀ g : E d → ℝ, ∫ z, g z ∂(logConcaveMeasure Fy) =
      (S y)⁻¹ * ∫ z, (gaussKernel ε y z * logConcaveDensity V z) * g z := fun g ↦ by
    rw [integral_logConcaveMeasure_eq hFy_pos hFy_sc, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun z ↦ by
      dsimp only; rw [smul_eq_mul, logConcaveDensity_apply, hZ_Fy, mul_inv, hker_mul z]; ring)
  have hzv_mem := memLp_two_inner_logConcaveMeasure hFy_pos hFy_sc v
  have hyzv_mem : MemLp (fun z ↦ ⟪y - z, v⟫) 2 (logConcaveMeasure Fy) := by
    rw [show (fun z ↦ ⟪y - z, v⟫) = fun z ↦ ⟪y, v⟫ - ⟪z, v⟫ from
      funext fun z ↦ inner_sub_left y z v]; exact (memLp_const ⟪y, v⟫).sub hzv_mem
  have hS_deriv_eq : fderiv ℝ S y v =
      -(1 / (2 * ε)) * S y * ∫ z, ⟪y - z, v⟫ ∂(logConcaveMeasure Fy) := by
    rw [h_expect (fun z ↦ ⟪y - z, v⟫), (gaussConv_logConcave_fderiv hε hV).2 y v,
      show ∫ z, (-(1 / (2 * ε)) * gaussKernel ε y z * logConcaveDensity V z) * ⟪y - z, v⟫ =
        -(1 / (2 * ε)) * ∫ z, (gaussKernel ε y z * logConcaveDensity V z) * ⟪y - z, v⟫ from by
        rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun z ↦ by dsimp only; ring)]
    field_simp [(hS_pos y).ne']
  have h_int2_eq : (S y)⁻¹ * ∫ z, logConcaveDensity V z *
      ((-(1 / (2 * ε)) * gaussKernel ε y z) * ‖v‖ ^ 2 +
        (1 / (4 * ε ^ 2)) * gaussKernel ε y z * ⟪y - z, v⟫ ^ 2) =
      -(1 / (2 * ε)) * ‖v‖ ^ 2 +
        (1 / (4 * ε ^ 2)) * ∫ z, ⟪y - z, v⟫ ^ 2 ∂(logConcaveMeasure Fy) := by
    rw [show (S y)⁻¹ * ∫ z, logConcaveDensity V z *
        ((-(1 / (2 * ε)) * gaussKernel ε y z) * ‖v‖ ^ 2 +
          (1 / (4 * ε ^ 2)) * gaussKernel ε y z * ⟪y - z, v⟫ ^ 2) =
        ∫ z, ((1 / (4 * ε ^ 2)) * ⟪y - z, v⟫ ^ 2 - (1 / (2 * ε)) * ‖v‖ ^ 2)
          ∂(logConcaveMeasure Fy) from by
        rw [h_expect]; congr 1; exact integral_congr_ae (.of_forall fun z ↦ by dsimp only; ring),
      integral_sub (hyzv_mem.integrable_sq.const_mul _) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, one_smul]; ring
  have hvar_eq : ProbabilityTheory.variance (fun z ↦ ⟪z, v⟫) (logConcaveMeasure Fy) =
      (∫ z, ⟪y - z, v⟫ ^ 2 ∂(logConcaveMeasure Fy)) -
        (∫ z, ⟪y - z, v⟫ ∂(logConcaveMeasure Fy)) ^ 2 := by
    have hmean_sub : ∫ z, ⟪y - z, v⟫ ∂(logConcaveMeasure Fy) =
        ⟪y, v⟫ - ∫ z, ⟪z, v⟫ ∂(logConcaveMeasure Fy) := by
      rw [show (fun z ↦ ⟪y - z, v⟫) = fun z ↦ ⟪y, v⟫ - ⟪z, v⟫ from
        funext fun z ↦ inner_sub_left y z v,
        integral_sub (integrable_const _) (hzv_mem.integrable one_le_two),
        integral_const, probReal_univ, one_smul]
    have hvar_hyzv : ∫ z, (⟪z, v⟫ - ∫ w, ⟪w, v⟫ ∂(logConcaveMeasure Fy)) ^ 2
        ∂(logConcaveMeasure Fy) = ∫ z, (⟪y - z, v⟫ - ∫ w, ⟪y - w, v⟫
          ∂(logConcaveMeasure Fy)) ^ 2 ∂(logConcaveMeasure Fy) :=
      integral_congr_ae (.of_forall fun z ↦ by dsimp only; rw [hmean_sub, inner_sub_left]; ring)
    rw [ProbabilityTheory.variance_eq_integral hzv_mem.aemeasurable, hvar_hyzv,
      ← ProbabilityTheory.variance_eq_integral hyzv_mem.aemeasurable,
      ProbabilityTheory.variance_eq_sub hyzv_mem]; rfl
  rw [heval', h_int2_eq,
    show fderiv ℝ (gaussConv ε (logConcaveDensity V)) y = fderiv ℝ S y from rfl,
    hS_deriv_eq, hvar_eq]; field_simp [(hS_pos y).ne']; ring

/-- **Lemma (`lem:logconc`, Hessian form)**: for every `x`, `transPotential ε V x` is `C²` and its
Hessian satisfies `∇²_y 𝒢(x, y) ≽ cgConst ε c_v · I`. -/
theorem lemma_logconc_hessian {ε c_v : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hε : 0 < ε) (hV : IsStronglyLogConcavePotential V c_v) (x : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ 2 (transPotential ε V x) ∧
      ∀ y v : EuclideanSpace ℝ (Fin d),
        cgConst ε c_v * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (transPotential ε V x)) y v v := by
  obtain ⟨hq, hq2⟩ := fderiv2_quadratic_sub (1 / (4 * ε)) x
  have hlog_c2 := contDiff_two_log_gaussConv hε hV
  have hfun : transPotential ε V x = fun y ↦ ((1 / (4 * ε)) * ‖x - y‖ ^ 2 + V y) +
      (1 / 2) * Real.log (gaussConv ε (logConcaveDensity V) y) :=
    funext fun y ↦ transPotential_apply ε V x y
  refine ⟨by rw [hfun]; exact (hq.add hV.1).add (contDiff_const.mul hlog_c2), fun y v ↦ ?_⟩
  have hlog2 : fderiv ℝ (fderiv ℝ
      (fun s ↦ (1 / 2) * Real.log (gaussConv ε (logConcaveDensity V) s))) y v v =
      (1 / 2) * fderiv ℝ (fderiv ℝ
        (fun s ↦ Real.log (gaussConv ε (logConcaveDensity V) s))) y v v := by
    rw [show fderiv ℝ (fun s ↦ (1 / 2) * Real.log (gaussConv ε (logConcaveDensity V) s)) =
        (1 / 2 : ℝ) • fderiv ℝ (fun s ↦ Real.log (gaussConv ε (logConcaveDensity V) s)) from by
        ext u ξ; rw [fderiv_const_mul (hlog_c2.differentiable (by norm_num) u)]; rfl,
      fderiv_const_smul
        ((hlog_c2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero y)]; simp
  rw [hfun, fderiv2_add_apply (hq.add hV.1) (contDiff_const.mul hlog_c2) y v,
    fderiv2_add_apply hq hV.1 y v, hq2 y v, hlog2, fderiv2_log_gaussConv_eq hε hV y v,
    cgConst_apply]
  have hvar_nn := ProbabilityTheory.variance_nonneg (fun z ↦ ⟪z, v⟫)
    (logConcaveMeasure (fun z ↦ (1 / (4 * ε)) * ‖y - z‖ ^ 2 + V z))
  have : (2 * (1 / (4 * ε))) * ‖v‖ ^ 2 - (1 / 2) * ((1 / (2 * ε)) * ‖v‖ ^ 2) =
      (1 / (4 * ε)) * ‖v‖ ^ 2 := by ring
  linarith [hV.2.2 y v, mul_nonneg (by positivity : 0 ≤ 1 / (4 * ε ^ 2)) hvar_nn,
    add_mul (1 / (4 * ε)) c_v (‖v‖ ^ 2)]

/-- **Lemma (`lem:logconc`, strong convexity form)**: `transPotential ε V x` is
`cgConst ε c_v`-strongly convex on `EuclideanSpace ℝ (Fin d)`. -/
theorem lemma_logconc_strongConvexOn {ε c_v : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hε : 0 < ε) (hV : IsStronglyLogConcavePotential V c_v) (x : EuclideanSpace ℝ (Fin d)) :
    StrongConvexOn Set.univ (cgConst ε c_v) (transPotential ε V x) :=
  let ⟨hc2, hhess⟩ := lemma_logconc_hessian hε hV x
  Measure.strongConvexOn_univ_of_fderiv2_ge hc2 hhess

private lemma gaussConv_nuEps_eq_partition {ε c_v : ℝ} {V : E d → ℝ} (hε : 0 < ε)
    (hV : IsStronglyLogConcavePotential V c_v) (x : E d) :
    (∀ z, gaussKernel ε x z * nuEps ε (logConcaveDensity V) z =
        (logConcavePartition V)⁻¹ * Real.exp (-transPotential ε V x z)) ∧
      gaussConv ε (nuEps ε (logConcaveDensity V)) x =
        (logConcavePartition V)⁻¹ * logConcavePartition (transPotential ε V x) := by
  have hunnorm : ∀ z, gaussKernel ε x z * nuEps ε (logConcaveDensity V) z =
      (logConcavePartition V)⁻¹ * Real.exp (-transPotential ε V x z) := fun z ↦ by
    rw [gaussKernel_apply, nuEps_apply, logConcaveDensity_apply, Real.sqrt_eq_rpow,
      Real.rpow_def_of_pos (gaussConv_logConcaveDensity_pos hε hV z), transPotential_apply,
      mul_div_assoc', ← mul_assoc, mul_comm (Real.exp _) (logConcavePartition V)⁻¹, mul_assoc,
      mul_div_assoc, ← Real.exp_add, ← Real.exp_sub]; congr 2; ring
  exact ⟨hunnorm, by
    rw [gaussConv_apply, logConcavePartition_def (transPotential ε V x), ← integral_const_mul]
    exact integral_congr_ae (.of_forall hunnorm)⟩

/-- Pointwise identification of the diffusion map transition density `transDensity` with the
normalized log-concave density `logConcaveDensity (transPotential ε V x)`. -/
theorem transDensity_eq_logConcaveDensity {ε c_v : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hε : 0 < ε) (hV : IsStronglyLogConcavePotential V c_v) (x y : EuclideanSpace ℝ (Fin d)) :
    transDensity ε (logConcaveDensity V) x y = logConcaveDensity (transPotential ε V x) y := by
  obtain ⟨hunnorm, hpart⟩ := gaussConv_nuEps_eq_partition hε hV x
  rw [transDensity_apply, hunnorm y, hpart, logConcaveDensity_apply,
    mul_div_mul_left _ _ (inv_ne_zero (hV.strongConvexOn.logConcavePartition_pos hV.2.1).ne'),
    div_eq_inv_mul]

/-! ### Part 3: Moment Bounds, `nuEps` Decay, and Invariance of `piEps` -/

/-- Linear growth bound `|f z| ≤ |f 0| + L ‖z‖` from a uniform Fréchet derivative bound. -/
theorem growth_of_norm_fderiv_le {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}
    (hf : Differentiable ℝ f) (hbd : ∀ z, ‖fderiv ℝ f z‖ ≤ L) (z : EuclideanSpace ℝ (Fin d)) :
    |f z| ≤ |f 0| + L * ‖z‖ := by
  have hmvt := convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun w _ ↦ hf w) (fun w _ ↦ hbd w)
    (mem_univ (0 : E d)) (mem_univ z)
  rw [Real.norm_eq_abs, sub_zero] at hmvt; linarith [abs_sub_abs_le_abs_sub (f z) (f 0)]

/-- Any globally Lipschitz differentiable function lies in `L²(logConcaveMeasure W)`. -/
theorem memLp_two_of_norm_fderiv_le {κ : ℝ} {W : EuclideanSpace ℝ (Fin d) → ℝ} (hκ : 0 < κ)
    (hW : StrongConvexOn Set.univ κ W) {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}
    (hf : Differentiable ℝ f) (hbd : ∀ z, ‖fderiv ℝ f z‖ ≤ L) :
    MemLp f 2 (logConcaveMeasure W) :=
  have _ := hW.isProbabilityMeasure_logConcaveMeasure hκ
  ((memLp_const |f 0|).add ((hW.memLp_id_two_logConcaveMeasure hκ).norm.const_mul L)).mono'
    hf.continuous.aestronglyMeasurable (.of_forall fun z ↦ by
      rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply, id_eq]
      exact growth_of_norm_fderiv_le hf hbd z)

/-- Any continuous function with polynomial growth is integrable under `logConcaveMeasure W`. -/
theorem integrable_of_poly_bound {κ C : ℝ} {W g : EuclideanSpace ℝ (Fin d) → ℝ} {k : ℕ}
    (hκ : 0 < κ) (hW : StrongConvexOn Set.univ κ W) (hg : Continuous g)
    (hbd : ∀ z, |g z| ≤ C * (1 + ‖z‖ ^ k)) :
    Integrable g (logConcaveMeasure W) :=
  have _ := hW.isProbabilityMeasure_logConcaveMeasure hκ
  (((integrable_const (1 : ℝ)).add (integrable_pow_norm_logConcaveMeasure hκ hW k)).const_mul
    C).mono' hg.aestronglyMeasurable (.of_forall fun z ↦ by rw [Real.norm_eq_abs]; exact hbd z)

/-- Expectation representation of the diffusion map operator `diffMapOp` with respect to
`logConcaveMeasure (transPotential ε V x)`. -/
theorem diffMapOp_eq_integral_transPotential {ε c_v : ℝ} {V f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hε : 0 < ε) (hV : IsStronglyLogConcavePotential V c_v) (x : EuclideanSpace ℝ (Fin d)) :
    diffMapOp ε (logConcaveDensity V) f x =
      ∫ z, f z ∂(logConcaveMeasure (transPotential ε V x)) := by
  rw [diffMapOp_apply,
    integral_logConcaveMeasure_eq (cgConst_pos hε hV.2.1) (lemma_logconc_strongConvexOn hε hV x)]
  exact integral_congr_ae (.of_forall fun z ↦ by
    dsimp only; rw [smul_eq_mul, transDensity_eq_logConcaveDensity hε hV x z])

/-- Strict positivity and continuity of `nuEps ε (logConcaveDensity V)`, together with strict
positivity of its Gaussian convolution. -/
theorem nuEps_pos_and_cont {ε c_v : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ} (hε : 0 < ε)
    (hV : IsStronglyLogConcavePotential V c_v) :
    (∀ z, 0 < nuEps ε (logConcaveDensity V) z) ∧ Continuous (nuEps ε (logConcaveDensity V)) ∧
      (∀ x, 0 < gaussConv ε (nuEps ε (logConcaveDensity V)) x) := by
  have hsc := hV.strongConvexOn
  refine ⟨fun z ↦ ?_, ?_, fun x ↦ ?_⟩
  · rw [nuEps_apply]; exact div_pos (hsc.logConcaveDensity_pos hV.2.1 z)
      (Real.sqrt_pos.mpr (gaussConv_logConcaveDensity_pos hε hV z))
  · rw [nuEps_def]; exact hsc.continuous_logConcaveDensity.div
      (contDiff_two_gaussConv hε hV).continuous.sqrt
      fun y ↦ (Real.sqrt_pos.mpr (gaussConv_logConcaveDensity_pos hε hV y)).ne'
  · have _ := hsc.logConcavePartition_pos hV.2.1
    have _ := (lemma_logconc_strongConvexOn hε hV x).logConcavePartition_pos (cgConst_pos hε hV.2.1)
    rw [(gaussConv_nuEps_eq_partition hε hV x).2]; positivity

private lemma volume_closedBall_pos_and_ne_top {r : ℝ} (hr : 0 < r) :
    0 < (volume : Measure (E d)) (Metric.closedBall 0 r) ∧
      (volume : Measure (E d)) (Metric.closedBall 0 r) ≠ ∞ :=
  ⟨lt_of_lt_of_le (Metric.measure_ball_pos volume 0 hr)
      (measure_mono Metric.ball_subset_closedBall),
    (ProperSpace.isCompact_closedBall (0 : E d) r).measure_lt_top.ne⟩
private lemma exists_nuEps_gaussian_bound {ε c_v : ℝ} {V : E d → ℝ} (hε : 0 < ε)
    (hV : IsStronglyLogConcavePotential V c_v) :
    ∃ C_ν β : ℝ, 0 < C_ν ∧ 0 < β ∧
      ∀ y : E d, nuEps ε (logConcaveDensity V) y ≤ C_ν * Real.exp (-β * ‖y‖ ^ 2) := by
  have hsc := hV.strongConvexOn
  have hconv_V := hsc.convexOn (fun t ↦ mul_nonneg (div_nonneg hV.2.1.le zero_le_two) (sq_nonneg t))
  obtain ⟨K₀, hK₀⟩ := (isCompact_closedBall (0 : E d) 1).exists_bound_of_continuousOn
    hsc.continuous_of_univ.continuousOn
  set Z_V := logConcavePartition V; have hZ_pos : 0 < Z_V := hsc.logConcavePartition_pos hV.2.1
  set r : ℝ := min (1 / 2) (Real.sqrt (ε * c_v) / 2)
  have hr_pos : 0 < r := lt_min (by norm_num) (half_pos (Real.sqrt_pos.mpr (mul_pos hε hV.2.1)))
  have hr_le_half : r ≤ 1 / 2 := min_le_left _ _
  have hr_div : r ^ 2 / (4 * ε) ≤ c_v / 16 := by
    have h2 : r ^ 2 ≤ (Real.sqrt (ε * c_v) / 2) ^ 2 := by
      nlinarith [min_le_right (1 / 2) (Real.sqrt (ε * c_v) / 2)]
    rw [div_pow, Real.sq_sqrt (mul_pos hε hV.2.1).le] at h2
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  obtain ⟨hvol_pos, hvol_ne_top⟩ := volume_closedBall_pos_and_ne_top (d := d) hr_pos
  set m_r : ℝ := (volume : Measure (E d)).real (Metric.closedBall 0 r)
  have hm_r_pos : 0 < m_r := ENNReal.toReal_pos hvol_pos.ne' hvol_ne_top
  obtain ⟨x₀, hx₀, _⟩ := hsc.existsUnique_isMinOn_univ hV.2.1
  set c₁ : ℝ := m_r * Z_V⁻¹ * Real.exp (-(r * K₀ + r ^ 2 / (2 * ε)))
  have hc₁_pos : 0 < c₁ := by positivity
  refine ⟨Z_V⁻¹ / Real.sqrt c₁ *
      Real.exp (-((1 + r) / 2) * V x₀ + ((1 + r) * c_v / 4) * ‖x₀‖ ^ 2),
    c_v / 16, by positivity, by positivity [hV.2.1], fun y ↦ ?_⟩
  have hconv_ge : c₁ * Real.exp (-((1 - r) * V y + (r ^ 2 / (2 * ε)) * ‖y‖ ^ 2)) ≤
      gaussConv ε (logConcaveDensity V) y := by
    set S_y : Set (E d) := Metric.closedBall ((1 - r) • y) r
    have hS_vol : (volume : Measure (E d)).real S_y = m_r := by
      change ((volume : Measure (E d)) S_y).toReal = _
      rw [show S_y = (fun w ↦ w + -((1 - r) • y)) ⁻¹' Metric.closedBall 0 r by
        ext w; simp [S_y, Metric.mem_closedBall, dist_eq_norm, sub_eq_add_neg],
        measure_preimage_add_right]; rfl
    have hint_g : Integrable (fun w ↦ gaussKernel ε y w * logConcaveDensity V w) volume :=
      (hsc.integrable_logConcaveDensity hV.2.1).mono' ((continuous_gaussKernel_right ε y).mul
        hsc.continuous_logConcaveDensity).aestronglyMeasurable (.of_forall fun w ↦ by
          have hp := (hsc.logConcaveDensity_pos hV.2.1 w).le
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (gaussKernel_nonneg ε y w) hp)]
          exact mul_le_of_le_one_left hp (gaussKernel_le_one hε.le y w))
    rw [gaussConv_apply]
    set c₀ := c₁ * Real.exp (-((1 - r) * V y + (r ^ 2 / (2 * ε)) * ‖y‖ ^ 2)) / m_r
    have hc₀ : c₁ * Real.exp (-((1 - r) * V y + (r ^ 2 / (2 * ε)) * ‖y‖ ^ 2)) =
        ∫ _w in S_y, c₀ := by
      rw [setIntegral_const, smul_eq_mul, hS_vol]; dsimp only [c₀]; field_simp [hm_r_pos.ne']
    refine hc₀.le.trans ((setIntegral_mono_on (integrableOn_const
        (ProperSpace.isCompact_closedBall ((1 - r) • y) r).measure_lt_top.ne) hint_g.integrableOn
      measurableSet_closedBall fun w hw ↦ ?_).trans (setIntegral_le_integral hint_g
        (.of_forall fun w ↦ mul_nonneg (gaussKernel_nonneg ε y w)
          (hsc.logConcaveDensity_pos hV.2.1 w).le)))
    dsimp only [c₀]; set z : E d := r⁻¹ • (w - (1 - r) • y)
    have hz_norm : ‖z‖ ≤ 1 := by
      have hw_sub : ‖w - (1 - r) • y‖ ≤ r := by
        simpa [S_y, Metric.mem_closedBall, dist_eq_norm] using hw
      dsimp only [z]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos)]
      exact (inv_mul_le_iff₀ hr_pos).mpr (by linarith)
    have hVz : V z ≤ K₀ := (le_abs_self (V z)).trans (by
      simpa [Real.norm_eq_abs] using hK₀ z (by simpa [Metric.mem_closedBall, dist_zero_right]
        using hz_norm))
    have hw_eq : w = (1 - r) • y + r • z := by
      dsimp only [z]; rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul, add_sub_cancel]
    have hVw : V w ≤ (1 - r) * V y + r * K₀ := by
      rw [hw_eq]
      have hc := hconv_V.2 (mem_univ y) (mem_univ z) (by linarith : 0 ≤ 1 - r) hr_pos.le (by ring)
      simp only [smul_eq_mul] at hc; linarith [mul_le_mul_of_nonneg_left hVz hr_pos.le]
    have hyw_norm : ‖y - w‖ ^ 2 ≤ 2 * r ^ 2 * ‖y‖ ^ 2 + 2 * r ^ 2 := by
      rw [show y - w = r • (y - z) from by rw [hw_eq]; module, norm_smul, Real.norm_eq_abs,
        abs_of_pos hr_pos, mul_pow]
      have h1 : ‖y - z‖ ≤ ‖y‖ + 1 := (norm_sub_le y z).trans (by linarith)
      have h2 : ‖y - z‖ ^ 2 ≤ 2 * ‖y‖ ^ 2 + 2 := by
        nlinarith [norm_nonneg (y - z), sq_nonneg (‖y‖ - 1)]
      nlinarith [sq_nonneg r]
    rw [show c₁ * Real.exp (-((1 - r) * V y + (r ^ 2 / (2 * ε)) * ‖y‖ ^ 2)) / m_r =
        Z_V⁻¹ * Real.exp (-(r * K₀ + r ^ 2 / (2 * ε) + (1 - r) * V y +
          (r ^ 2 / (2 * ε)) * ‖y‖ ^ 2)) from by
        dsimp only [c₁]; rw [mul_assoc, mul_assoc, mul_div_cancel_left₀ _ hm_r_pos.ne',
          ← Real.exp_add]; congr 2; ring,
      gaussKernel_apply, logConcaveDensity_apply]; dsimp only [Z_V]
    rw [← mul_assoc, mul_comm (Real.exp _) Z_V⁻¹, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (inv_nonneg.mpr hZ_pos.le)
    have hdiv := (mul_le_mul_of_nonneg_left hyw_norm (by positivity : 0 ≤ 1 / (4 * ε))).trans_eq
      (by field_simp [hε.ne']; ring :
        (1 / (4 * ε)) * (2 * r ^ 2 * ‖y‖ ^ 2 + 2 * r ^ 2) =
          (r ^ 2 / (2 * ε)) * ‖y‖ ^ 2 + r ^ 2 / (2 * ε))
    linarith
  have hsqrt_ge : Real.sqrt c₁ *
      Real.exp (-(((1 - r) / 2) * V y + (r ^ 2 / (4 * ε)) * ‖y‖ ^ 2)) ≤
      Real.sqrt (gaussConv ε (logConcaveDensity V) y) := by
    rw [← Real.sqrt_sq (Real.exp_pos _).le, ← Real.sqrt_mul hc₁_pos.le]
    refine Real.sqrt_le_sqrt (hconv_ge.trans_eq' ?_); congr 1
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hVy_lb : V x₀ + (c_v / 4) * ‖y‖ ^ 2 - (c_v / 2) * ‖x₀‖ ^ 2 ≤ V y := by
    have h1 := hsc.le_of_isMinOn_univ hx₀ y
    have htri : ‖y‖ ≤ ‖y - x₀‖ + ‖x₀‖ := by simpa [sub_add_cancel] using norm_add_le (y - x₀) x₀
    have hsq : ‖y‖ ^ 2 ≤ 2 * ‖y - x₀‖ ^ 2 + 2 * ‖x₀‖ ^ 2 := by
      nlinarith [norm_nonneg y, sq_nonneg (‖y - x₀‖ - ‖x₀‖)]
    nlinarith [hV.2.1]
  rw [nuEps_apply, logConcaveDensity_apply]; dsimp only [Z_V]
  have hdiv_le := div_le_div_of_nonneg_left (by positivity : 0 ≤ Z_V⁻¹ * Real.exp (-V y))
    (by positivity) hsqrt_ge
  have hdiv_eq : Z_V⁻¹ * Real.exp (-V y) /
      (Real.sqrt c₁ * Real.exp (-(((1 - r) / 2) * V y + (r ^ 2 / (4 * ε)) * ‖y‖ ^ 2))) =
      (Z_V⁻¹ / Real.sqrt c₁) *
        Real.exp (-((1 + r) / 2) * V y + (r ^ 2 / (4 * ε)) * ‖y‖ ^ 2) := by
    rw [div_mul_eq_div_div, mul_div_right_comm, mul_div_assoc, ← Real.exp_sub]
    congr 2; ring
  refine (hdiv_le.trans_eq hdiv_eq).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hcoeff : (c_v / 8) * ‖y‖ ^ 2 ≤ ((1 + r) / 2) * ((c_v / 4) * ‖y‖ ^ 2) := by
    nlinarith [mul_nonneg hV.2.1.le (sq_nonneg ‖y‖), hr_pos]
  linarith [mul_le_mul_of_nonneg_right hr_div (sq_nonneg ‖y‖),
    mul_le_mul_of_nonneg_left hVy_lb (by positivity : 0 ≤ (1 + r) / 2)]

/-- Polynomial norm moments `y ↦ ‖y‖^k * nuEps ε (logConcaveDensity V) y` are Lebesgue integrable
for every `k : ℕ`. -/
theorem integrable_pow_norm_mul_nuEps {ε c_v : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ} (hε : 0 < ε)
    (hV : IsStronglyLogConcavePotential V c_v) (k : ℕ) :
    Integrable (fun y ↦ ‖y‖ ^ k * nuEps ε (logConcaveDensity V) y) volume := by
  obtain ⟨C_ν, β, hC, hβ, hbd⟩ := exists_nuEps_gaussian_bound hε hV
  obtain ⟨hν_pos, hν_cont, _⟩ := nuEps_pos_and_cont hε hV
  set W : E d → ℝ := fun y ↦ β * ‖y‖ ^ 2
  have hW_sc : StrongConvexOn Set.univ (2 * β) W := by
    obtain ⟨hW_c2, hq2⟩ := fderiv2_quadratic_sub β (0 : E d)
    rw [show W = fun y ↦ β * ‖(0 : E d) - y‖ ^ 2 from
      funext fun y ↦ by dsimp only [W]; rw [zero_sub, norm_neg]]
    exact Measure.strongConvexOn_univ_of_fderiv2_ge hW_c2 fun y v ↦ by rw [hq2 y v]
  have h2β : 0 < 2 * β := by positivity
  have hZW_pos : 0 < logConcavePartition W := hW_sc.logConcavePartition_pos h2β
  refine ((integrable_pow_norm_mul_logConcaveDensity h2β hW_sc k).const_mul
      (C_ν * logConcavePartition W)).mono'
    ((continuous_id.norm.pow k).mul hν_cont).aestronglyMeasurable (.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg y) k) (hν_pos y).le)]
  exact (mul_le_mul_of_nonneg_left (hbd y) (pow_nonneg (norm_nonneg y) k)).trans_eq (by
    rw [logConcaveDensity_apply,
      show Real.exp (-β * ‖y‖ ^ 2) = Real.exp (-W y) from by dsimp only [W]; congr 1; ring]
    field_simp [hZW_pos.ne'])

/-- Normalization, first-moment integrability, and `T_ε`-invariance of the stationary density
`piEps ε (logConcaveDensity V)`. -/
theorem piEps_isProbability_and_invariant {ε c_v : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hε : 0 < ε) (hV : IsStronglyLogConcavePotential V c_v) :
    (∀ x, 0 < piEps ε (logConcaveDensity V) x) ∧
      Integrable (piEps ε (logConcaveDensity V)) volume ∧
      (∫ x, piEps ε (logConcaveDensity V) x = 1) ∧
      Integrable (fun x ↦ ‖x‖ * piEps ε (logConcaveDensity V) x) volume ∧
      ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}, Differentiable ℝ f →
        (∀ z, ‖fderiv ℝ f z‖ ≤ L) →
        Integrable (fun y ↦ f y * piEps ε (logConcaveDensity V) y) volume ∧
          ∫ y, diffMapOp ε (logConcaveDensity V) f y * piEps ε (logConcaveDensity V) y =
            ∫ y, f y * piEps ε (logConcaveDensity V) y := by
  set ρ := logConcaveDensity V; set ν := nuEps ε ρ
  obtain ⟨hν_pos, hν_cont, hconv_ν_pos⟩ := nuEps_pos_and_cont hε hV
  have hν_int : Integrable ν volume := by
    simpa only [pow_zero, one_mul] using integrable_pow_norm_mul_nuEps hε hV 0
  have hν_int1 : Integrable (fun x ↦ ‖x‖ * ν x) volume := by
    simpa only [pow_one] using integrable_pow_norm_mul_nuEps hε hV 1
  have hker_le : ∀ x y, ‖gaussKernel ε x y * ν y‖ ≤ ν y := fun x y ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (gaussKernel_nonneg ε x y) (hν_pos y).le)]
    exact mul_le_of_le_one_left (hν_pos y).le (gaussKernel_le_one hε.le x y)
  have hconv_ν_le : ∀ x, gaussConv ε ν x ≤ ∫ y, ν y := fun x ↦ by
    rw [gaussConv_apply]
    exact integral_mono (hν_int.mono' ((continuous_gaussKernel_right ε x).mul
      hν_cont).aestronglyMeasurable (.of_forall (hker_le x))) hν_int
      fun y ↦ mul_le_of_le_one_left (hν_pos y).le (gaussKernel_le_one hε.le x y)
  have hconv_ν_cont : Continuous (gaussConv ε ν) := by
    rw [gaussConv_def]
    exact MeasureTheory.continuous_of_dominated
      (fun x ↦ ((continuous_gaussKernel_right ε x).mul hν_cont).aestronglyMeasurable)
      (fun x ↦ .of_forall (hker_le x)) hν_int
      (.of_forall fun y ↦ (continuous_gaussKernel_left ε y).mul continuous_const)
  set w : E d → ℝ := fun x ↦ ν x * gaussConv ε ν x
  have hw_pos : ∀ x, 0 < w x := fun x ↦ mul_pos (hν_pos x) (hconv_ν_pos x)
  have hw_cont : Continuous w := hν_cont.mul hconv_ν_cont
  have hw_int : Integrable w volume := (hν_int.mul_const (∫ y, ν y)).mono'
    hw_cont.aestronglyMeasurable (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hw_pos x).le]
      exact mul_le_mul_of_nonneg_left (hconv_ν_le x) (hν_pos x).le)
  have hw_int1 : Integrable (fun x ↦ ‖x‖ * w x) volume := (hν_int1.mul_const (∫ y, ν y)).mono'
    (continuous_id.norm.mul hw_cont).aestronglyMeasurable (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg x) (hw_pos x).le)]
      exact (mul_assoc _ _ _).symm.le.trans (mul_le_mul_of_nonneg_left (hconv_ν_le x)
        (mul_nonneg (norm_nonneg x) (hν_pos x).le)))
  set Z_π : ℝ := ∫ z, w z
  have hZ_π_pos : 0 < Z_π := by
    obtain ⟨hball_pos, hball_ne_top⟩ := volume_closedBall_pos_and_ne_top (d := d) zero_lt_one
    obtain ⟨x_min, _, hx_lb⟩ := (isCompact_closedBall (0 : E d) 1).exists_isMinOn
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩ hw_cont.continuousOn
    exact (mul_pos (ENNReal.toReal_pos hball_pos.ne' hball_ne_top) (hw_pos x_min)).trans_le
      (((show (volume : Measure (E d)).real (Metric.closedBall 0 1) * w x_min =
          ∫ _z : E d in Metric.closedBall 0 1, w x_min by
            rw [setIntegral_const, smul_eq_mul]).le.trans
        (setIntegral_mono_on (integrableOn_const hball_ne_top) hw_int.integrableOn
          measurableSet_closedBall fun z hz ↦ hx_lb hz)).trans
        (setIntegral_le_integral hw_int (.of_forall fun z ↦ (hw_pos z).le)))
  have hpi_fn : piEps ε ρ = fun x ↦ w x / Z_π := funext fun x ↦ piEps_apply ε ρ x
  have hpi_cont : Continuous (piEps ε ρ) := by rw [hpi_fn]; exact hw_cont.div_const Z_π
  have hpi_pos : ∀ x, 0 < piEps ε ρ x := fun x ↦ by
    rw [congrFun hpi_fn x]; exact div_pos (hw_pos x) hZ_π_pos
  have hpi_int : Integrable (piEps ε ρ) volume := by rw [hpi_fn]; exact hw_int.div_const Z_π
  have hpi_one : ∫ x, piEps ε ρ x = 1 := by rw [hpi_fn, integral_div, div_self hZ_π_pos.ne']
  have hpi_int1 : Integrable (fun x ↦ ‖x‖ * piEps ε ρ x) volume := by
    rw [show (fun x ↦ ‖x‖ * piEps ε ρ x) = fun x ↦ (‖x‖ * w x) / Z_π from
      funext fun x ↦ by rw [congrFun hpi_fn x]; ring]; exact hw_int1.div_const Z_π
  refine ⟨hpi_pos, hpi_int, hpi_one, hpi_int1, fun {f L} hf hbd ↦ ?_⟩
  have hf_int : Integrable (fun y ↦ f y * piEps ε ρ y) volume :=
    ((hpi_int.const_mul |f 0|).add (hpi_int1.const_mul L)).mono'
      (hf.continuous.mul hpi_cont).aestronglyMeasurable (.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hpi_pos y)]; dsimp only [Pi.add_apply]
        exact (mul_le_mul_of_nonneg_right (growth_of_norm_fderiv_le hf hbd y)
          (hpi_pos y).le).trans_eq (by ring))
  refine ⟨hf_int, ?_⟩
  set K : E d × E d → ℝ := fun p ↦ piEps ε ρ p.1 * transDensity ε ρ p.1 p.2 * f p.2
  have hsymm : ∀ y z, piEps ε ρ y * transDensity ε ρ y z = piEps ε ρ z * transDensity ε ρ z y :=
    fun y z ↦ piEps_mul_transDensity_symm ε ρ y z (hconv_ν_pos y).ne' (hconv_ν_pos z).ne'
  have hp_pos : ∀ y z, 0 < transDensity ε ρ y z := fun y z ↦ by
    rw [transDensity_eq_logConcaveDensity hε hV y z]
    exact (lemma_logconc_strongConvexOn hε hV y).logConcaveDensity_pos (cgConst_pos hε hV.2.1) z
  have hp_int1 : ∀ z, ∫ y, transDensity ε ρ z y = 1 := fun z ↦ by
    rw [show (fun y ↦ transDensity ε ρ z y) = logConcaveDensity (transPotential ε V z) from
      funext fun y ↦ transDensity_eq_logConcaveDensity hε hV z y]
    exact (lemma_logconc_strongConvexOn hε hV z).integral_logConcaveDensity (cgConst_pos hε hV.2.1)
  have hK_cont : Continuous K :=
    ((hpi_cont.comp continuous_fst).mul (by
      rw [show (fun p : E d × E d ↦ transDensity ε ρ p.1 p.2) =
          fun p ↦ gaussKernel ε p.1 p.2 * ν p.2 / gaussConv ε ν p.1 from
        funext fun p ↦ transDensity_apply ε ρ p.1 p.2]
      exact ((continuous_gaussKernel ε).mul (hν_cont.comp continuous_snd)).div
        (hconv_ν_cont.comp continuous_fst) fun p ↦ (hconv_ν_pos p.1).ne')).mul
      (hf.continuous.comp continuous_snd)
  have hK_int : Integrable K (volume.prod volume) := by
    rw [integrable_prod_iff' hK_cont.aestronglyMeasurable]
    refine ⟨.of_forall fun z ↦ ?_, ?_⟩
    · rw [show (fun y ↦ K (y, z)) = fun y ↦
        (piEps ε ρ z * f z) * logConcaveDensity (transPotential ε V z) y from funext fun y ↦ by
          dsimp only [K]; rw [hsymm y z, transDensity_eq_logConcaveDensity hε hV]; ring]
      exact ((lemma_logconc_strongConvexOn hε hV z).integrable_logConcaveDensity
        (cgConst_pos hε hV.2.1)).const_mul _
    · rw [show (fun z ↦ ∫ y, ‖K (y, z)‖) = fun z ↦ |f z| * piEps ε ρ z from funext fun z ↦ by
        rw [show (fun y ↦ ‖K (y, z)‖) = fun y ↦ (|f z| * piEps ε ρ z) * transDensity ε ρ z y from
          funext fun y ↦ by
            dsimp only [K]; rw [hsymm y z, Real.norm_eq_abs, abs_mul, abs_mul,
              abs_of_pos (hpi_pos z), abs_of_pos (hp_pos z y)]; ring,
          integral_const_mul, hp_int1 z, mul_one]]
      exact hf_int.norm.congr (.of_forall fun z ↦ by
        dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hpi_pos z)])
  rw [show ∫ y, diffMapOp ε ρ f y * piEps ε ρ y = ∫ y, ∫ z, K (y, z) from
      integral_congr_ae (.of_forall fun y ↦ by
        dsimp only [K]; rw [mul_comm (diffMapOp _ _ _ _) _, diffMapOp_apply, ← integral_const_mul]
        exact integral_congr_ae (.of_forall fun z ↦ by dsimp only; ring)),
    integral_integral_swap (μ := volume) (ν := volume) (f := fun y z ↦ K (y, z)) hK_int]
  exact integral_congr_ae (.of_forall fun z ↦ by
    dsimp only; rw [show (fun y ↦ K (y, z)) = fun y ↦ (f z * piEps ε ρ z) * transDensity ε ρ z y
      from funext fun y ↦ by dsimp only [K]; rw [hsymm y z]; ring,
      integral_const_mul, hp_int1 z, mul_one])

end
end

end Papers.arxiv_2109_02761

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shintaro Shiba, Yoshimitsu Aoki, Guillermo
   Gallego, "A Fast Geometric Regularizer to Mitigate Event Collapse in the Contrast
   Maximization Framework", arXiv:2212.07350 (v1), https://arxiv.org/abs/2212.07350, DOI:
   https://doi.org/10.1002/aisy.202200251. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.Monotone.Defs
public import Papers.arxiv_2212_07350.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Order.Field
import TauCeti.Topology.Algebra.Module.Determinant

/-!
# Regularized Contrast Maximization Basics and 1/2/4-DOF Warps (`arXiv:2212.07350v1`)

This module formalizes the analytical properties of the regularized Contrast Maximization (CMax)
framework and the proposed differential area-deformation regularizer for 1-DOF axial zoom,
2-DOF constant-velocity translation, and 4-DOF margin-thresholded planar similarity warps
from Shintaro Shiba, Yoshimitsu Aoki, and Guillermo Gallego, *"A Fast Geometric Regularizer to
Mitigate Event Collapse in the Contrast Maximization Framework"* (`arXiv:2212.07350v1`), proved
under standard Lean axioms:

* **Regularized CMax, IWE variance, FWL, and prior sensor regularizers**: positivity and symmetry
  of `gaussianKernel2D`, nonnegativity of `iweVariance`, baseline normalization and sharpness
  threshold characterization of `fwlScore`, objective-landscape preservation when the regularizer
  vanishes, and the flow, divergence, and timestamp-dependent relative area deformation
  $(1 - t h_z)^2$ of the 1-DOF warp motivating trajectory-differential aggregation.
* **1-DOF collapse-enabled axial zoom warp**: trajectory inversion and incremental transition,
  exact incremental Jacobian determinant $|\det J_{t, t+\Delta t}| = ((1 - t h_z) /
  (1 - (t + \Delta t) h_z))^2$, first-order Taylor expansion at $\Delta t = 0$, instantaneous
  differential amplification factor $2 h_z / (1 - t h_z)$, closed-form observation-window integral
  $\mathcal{R}(h_z) = -2 \log |1 - h_z|$ for $h_z < 1$ (together with interior pole location when
  $1 < h_z$), sign regimes, strict monotonicity on $(-\infty, 1)$, and log-barrier divergence as
  $h_z \to 1^-$.
* **2-DOF translational feature-flow warp**: unit incremental Jacobian determinant, zero
  instantaneous deformation rate, and vanishing trajectory regularizer.
* **4-DOF margin regularizer**: nonnegativity, zero-penalty sublevel characterization
  $\mathcal{R}(h_z) \le \alpha$, identity-warp vanishing for $\alpha \ge 0$, and barrier divergence
  as $h_z \to 1^-$.

## Main declarations

* `Papers.arxiv_2212_07350.gaussianKernel2D_pos`,
  `Papers.arxiv_2212_07350.gaussianKernel2D_symm`,
  `Papers.arxiv_2212_07350.iweVariance_nonneg`,
  `Papers.arxiv_2212_07350.fwlScore_self`,
  `Papers.arxiv_2212_07350.fwlScore_gt_one_iff`,
  `Papers.arxiv_2212_07350.compositeObjective_eq_neg_data_of_regularizer_zero`.
* `Papers.arxiv_2212_07350.warpFlow_warpOneDOF`,
  `Papers.arxiv_2212_07350.warpDivergence_warpOneDOF`,
  `Papers.arxiv_2212_07350.warpAreaDeformation_warpOneDOF`.
* `Papers.arxiv_2212_07350.warpOneDOF_trajOneDOF`,
  `Papers.arxiv_2212_07350.trajOneDOF_zero`,
  `Papers.arxiv_2212_07350.incrMapOneDOF_trajOneDOF`,
  `Papers.arxiv_2212_07350.det_fderiv_incrMapOneDOF`,
  `Papers.arxiv_2212_07350.incrAreaDeformation_oneDOF`,
  `Papers.arxiv_2212_07350.incrAreaDeformation_oneDOF_zero`,
  `Papers.arxiv_2212_07350.hasDerivAt_incrAreaDeformation_oneDOF_zero`,
  `Papers.arxiv_2212_07350.taylor_incrAreaDeformation_oneDOF`,
  `Papers.arxiv_2212_07350.areaDeformationRate_oneDOF`,
  `Papers.arxiv_2212_07350.trajRegularizer_oneDOF`,
  `Papers.arxiv_2212_07350.exists_mem_Ioo_one_sub_mul_eq_zero_of_one_lt`.
* `Papers.arxiv_2212_07350.closedRegularizerOneDOF_zero`,
  `Papers.arxiv_2212_07350.closedRegularizerOneDOF_pos_of_mem_Ioo`,
  `Papers.arxiv_2212_07350.closedRegularizerOneDOF_neg_of_neg`,
  `Papers.arxiv_2212_07350.strictMonoOn_closedRegularizerOneDOF`,
  `Papers.arxiv_2212_07350.tendsto_closedRegularizerOneDOF_nhdsWithin_one`.
* `Papers.arxiv_2212_07350.warpTwoDOF_trajTwoDOF`,
  `Papers.arxiv_2212_07350.incrMapTwoDOF_trajTwoDOF`,
  `Papers.arxiv_2212_07350.det_fderiv_incrMapTwoDOF`,
  `Papers.arxiv_2212_07350.incrAreaDeformation_twoDOF`,
  `Papers.arxiv_2212_07350.areaDeformationRate_twoDOF`,
  `Papers.arxiv_2212_07350.trajRegularizer_twoDOF`.
* `Papers.arxiv_2212_07350.marginRegularizerFourDOF_nonneg`,
  `Papers.arxiv_2212_07350.marginRegularizerFourDOF_eq_zero_iff`,
  `Papers.arxiv_2212_07350.marginRegularizerFourDOF_zero_of_nonneg_margin`,
  `Papers.arxiv_2212_07350.tendsto_marginRegularizerFourDOF_nhdsWithin_one`.

## Source correspondence

From `main.tex` (`arXiv:2212.07350v1`):
* `\label{sec:method:cmaxreg}`, `\label{eq:compositeObjective}`–`\label{eq:regSensors}`,
  `\label{sec:experim:metrics}` (`main.tex:290-364, 528-540`): regularized CMax, IWE variance,
  FWL sharpness ratio, and timestamp scaling of relative area deformation.
* `\label{sec:method:oneDOF}`, `\label{eq:warp:hz}`–`\label{eq:regularizer:oneDOF}`
  (`main.tex:372-420`): 1-DOF collapse-enabled warp, incremental deformation, Taylor expansion,
  differential rate of change, closed-form logarithmic regularizer, and barrier behavior.
* `\label{sec:method:2dof}` (`main.tex:421-429`): 2-DOF well-posed translational warp.
* `\label{sec:method:4dof}` (`main.tex:487-497`): 4-DOF margin-thresholded regularizer.
-/

public section

open Asymptotics Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2212_07350

/-! ### 1. Regularized CMax, IWE Variance, FWL, and Relative Deformation Scaling -/

/-- The isotropic 2D Gaussian smoothing kernel is strictly positive for any nonzero bandwidth
`ε ≠ 0`. -/
theorem gaussianKernel2D_pos {ε : ℝ} (hε : ε ≠ 0) (x μ : EuclideanSpace ℝ (Fin 2)) :
    0 < gaussianKernel2D ε x μ := by
  rw [gaussianKernel2D_def]
  refine mul_pos (inv_pos.mpr ?_) (Real.exp_pos _)
  exact mul_pos (mul_pos zero_lt_two Real.pi_pos) (sq_pos_of_ne_zero hε)

/-- The isotropic 2D Gaussian smoothing kernel is symmetric in its spatial arguments. -/
theorem gaussianKernel2D_symm (ε : ℝ) (x μ : EuclideanSpace ℝ (Fin 2)) :
    gaussianKernel2D ε x μ = gaussianKernel2D ε μ x := by
  rw [gaussianKernel2D_def, gaussianKernel2D_def, norm_sub_rev]

/-- Spatial variance of any image `I` over `Ω` with respect to `μ` is nonnegative. -/
theorem iweVariance_nonneg (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (I : EuclideanSpace ℝ (Fin 2) → ℝ) :
    0 ≤ iweVariance μ Ω I := by
  rw [iweVariance_def]
  refine mul_nonneg (inv_nonneg.mpr measureReal_nonneg) ?_
  exact integral_nonneg fun _ => sq_nonneg _

/-- Evaluating the Focus-Within-Limits (FWL) metric on the baseline identity-warp IWE `I₀` with
nonzero contrast yields `1`. -/
theorem fwlScore_self {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {I₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hvar : iweVariance μ Ω I₀ ≠ 0) :
    fwlScore μ Ω I₀ I₀ = 1 := by
  rw [fwlScore_def]
  exact div_self hvar

/-- When the baseline identity-warp IWE has positive variance, `fwlScore μ Ω I I₀ > 1` holds if
and only if `I` has strictly larger spatial variance (sharpness) than `I₀`. -/
theorem fwlScore_gt_one_iff {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {I I₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hvar : 0 < iweVariance μ Ω I₀) :
    1 < fwlScore μ Ω I I₀ ↔ iweVariance μ Ω I₀ < iweVariance μ Ω I := by
  rw [fwlScore_def, one_lt_div hvar]

/-- If the regularizer `R` vanishes identically, the composite regularized CMax objective reduces
pointwise to the unregularized negative data-fidelity term `-G`. -/
theorem compositeObjective_eq_neg_data_of_regularizer_zero {Θ : Type*}
    (G R : Θ → ℝ) (lam : ℝ) (hR : ∀ θ, R θ = 0) (θ : Θ) :
    compositeObjective G R lam θ = -G θ := by
  rw [compositeObjective_def, hR θ, mul_zero, add_zero]

private theorem fderiv_const_smul_euclidean (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) => c • y) x =
      c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  have h : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => c • y)
      (c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) x :=
    (hasFDerivAt_id x).const_smul c
  exact h.fderiv

private theorem det_const_smul_id_fin2 (c : ℝ) :
    (c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).det = c ^ 2 := by
  rw [ContinuousLinearMap.det_smul, finrank_euclideanSpace_fin, ContinuousLinearMap.det_id, mul_one]

/-- Temporal warp flow $\partial W / \partial t$ of the 1-DOF zoom warp `W(x, t; hz) = (1 - t hz) x`
equals `-hz • x`. -/
theorem warpFlow_warpOneDOF (x : EuclideanSpace ℝ (Fin 2)) (t hz : ℝ) :
    warpFlow (fun y s h => warpOneDOF h y s) x t hz = (-hz) • x := by
  rw [warpFlow_def]
  have hw : (fun s : ℝ => warpOneDOF hz x s) = fun s : ℝ => (1 - s * hz) • x := by
    ext s i
    rw [warpOneDOF_apply]
  rw [hw]
  have hsc : HasDerivAt (fun s : ℝ => 1 - s * hz) (-hz) t := by
    simpa only [id_eq, one_mul] using ((hasDerivAt_id t).mul_const hz).const_sub (1 : ℝ)
  exact (hsc.smul_const x).deriv

/-- Spatial divergence $\nabla \cdot f$ of the 1-DOF zoom warp flow equals `-2 * hz`. -/
theorem warpDivergence_warpOneDOF (x : EuclideanSpace ℝ (Fin 2)) (t hz : ℝ) :
    warpDivergence (fun y s h => warpOneDOF h y s) x t hz = -2 * hz := by
  rw [warpDivergence_def]
  have hflow : (fun y => warpFlow (fun z s h => warpOneDOF h z s) y t hz) =
      fun y : EuclideanSpace ℝ (Fin 2) => (-hz) • y := by
    ext y i
    rw [warpFlow_warpOneDOF]
  rw [hflow, fderiv_const_smul_euclidean]
  have hs0 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 1 := PiLp.single_eq_same 2 0 1
  have hs1 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = 1 := PiLp.single_eq_same 2 1 1
  simp only [smul_apply, ContinuousLinearMap.id_apply, PiLp.smul_apply, hs0, hs1, smul_eq_mul,
    mul_one]
  ring

/-- Relative event-wise area deformation $|\det(\partial W / \partial x)|$ of the 1-DOF warp at
timestamp `t` equals `(1 - t * hz) ^ 2`, explicitly exhibiting the dependence on event timestamp `t`
relative to `tRef = 0`. -/
theorem warpAreaDeformation_warpOneDOF (x : EuclideanSpace ℝ (Fin 2)) (t hz : ℝ) :
    warpAreaDeformation (fun y s h => warpOneDOF h y s) x t hz = (1 - t * hz) ^ 2 := by
  rw [warpAreaDeformation_def]
  have hw : (fun y => warpOneDOF hz y t) =
      fun y : EuclideanSpace ℝ (Fin 2) => (1 - t * hz) • y := by
    ext y i
    rw [warpOneDOF_apply]
  rw [hw, fderiv_const_smul_euclidean, det_const_smul_id_fin2, abs_sq]

/-! ### 2. 1-DOF Collapse-Enabled Axial Zoom Warp -/

/-- Warping a point on the forward 1-DOF trajectory `trajOneDOF hz x₀ t` back to `tRef = 0`
recovers the initial reference point `x₀` whenever `1 - t * hz ≠ 0`. -/
theorem warpOneDOF_trajOneDOF {hz t : ℝ} (h : 1 - t * hz ≠ 0)
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    warpOneDOF hz (trajOneDOF hz x₀ t) t = x₀ := by
  rw [warpOneDOF_def, trajOneDOF_def, smul_smul, mul_inv_cancel₀ h, one_smul]

/-- At initial time `t = 0`, the 1-DOF trajectory starts at `x₀`. -/
@[simp]
theorem trajOneDOF_zero (hz : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    trajOneDOF hz x₀ 0 = x₀ := by
  rw [trajOneDOF_def, zero_mul, sub_zero, inv_one, one_smul]

/-- Applying the incremental 1-DOF transition map `incrMapOneDOF hz t dt` to `trajOneDOF hz x₀ t`
produces `trajOneDOF hz x₀ (t + dt)` whenever `1 - t * hz ≠ 0`. -/
theorem incrMapOneDOF_trajOneDOF {hz t dt : ℝ} (ht : 1 - t * hz ≠ 0)
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    incrMapOneDOF hz t dt (trajOneDOF hz x₀ t) = trajOneDOF hz x₀ (t + dt) := by
  rw [incrMapOneDOF_def, trajOneDOF_def, trajOneDOF_def, smul_smul]
  congr 1
  rw [div_mul_eq_mul_div, mul_inv_cancel₀ ht, one_div]

/-- Jacobian determinant of the incremental 1-DOF map `incrMapOneDOF hz t dt` at any point `x`:
$\det(d\Phi_{t, t+\Delta t}(x)) = \bigl((1 - t h_z) / (1 - (t + \Delta t) h_z)\bigr)^2$. -/
theorem det_fderiv_incrMapOneDOF (hz t dt : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (fderiv ℝ (incrMapOneDOF hz t dt) x).det =
      ((1 - t * hz) / (1 - (t + dt) * hz)) ^ 2 := by
  have hfn : incrMapOneDOF hz t dt =
      fun y : EuclideanSpace ℝ (Fin 2) => ((1 - t * hz) / (1 - (t + dt) * hz)) • y := by
    ext y i
    rw [incrMapOneDOF_def]
  rw [hfn, fderiv_const_smul_euclidean, det_const_smul_id_fin2]

/-- Incremental area deformation factor $|\det J_{t, t+\Delta t}|$ for the 1-DOF warp equals
`((1 - t * hz) / (1 - (t + dt) * hz)) ^ 2`. -/
theorem incrAreaDeformation_oneDOF (hz t dt : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    incrAreaDeformation (incrMapOneDOF hz) t dt x =
      ((1 - t * hz) / (1 - (t + dt) * hz)) ^ 2 := by
  rw [incrAreaDeformation_def, det_fderiv_incrMapOneDOF, abs_sq]

/-- At `dt = 0`, the 1-DOF incremental area deformation equals `1` whenever `1 - t * hz ≠ 0`. -/
theorem incrAreaDeformation_oneDOF_zero {hz t : ℝ} (ht : 1 - t * hz ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    incrAreaDeformation (incrMapOneDOF hz) t 0 x = 1 := by
  rw [incrAreaDeformation_oneDOF, add_zero, div_self ht, one_pow]

/-- Exact derivative at `dt = 0` of the 1-DOF incremental area deformation:
$\left.\frac{d |J_{t, t+\Delta t}|}{d\Delta t}\right|_{\Delta t = 0} = \frac{2 h_z}{1 - t h_z}$
whenever `1 - t * hz ≠ 0`. -/
theorem hasDerivAt_incrAreaDeformation_oneDOF_zero {hz t : ℝ} (ht : 1 - t * hz ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun dt => incrAreaDeformation (incrMapOneDOF hz) t dt x)
      (2 * hz / (1 - t * hz)) 0 := by
  have hfn : (fun dt => incrAreaDeformation (incrMapOneDOF hz) t dt x) =
      fun dt => ((1 - t * hz) * (1 - (t + dt) * hz)⁻¹) ^ 2 := by
    ext dt
    rw [incrAreaDeformation_oneDOF, div_eq_mul_inv]
  rw [hfn]
  have hlin : HasDerivAt (fun dt : ℝ => 1 - (t + dt) * hz) (-hz) 0 := by
    have h1 : HasDerivAt (fun dt : ℝ => (t + dt) * hz) (1 * hz) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add t).mul_const hz
    simpa only [one_mul] using h1.const_sub (1 : ℝ)
  have hden0 : 1 - (t + 0) * hz ≠ 0 := by simpa using ht
  have hinv : HasDerivAt (fun dt : ℝ => (1 - (t + dt) * hz)⁻¹)
      (-(-hz) / (1 - (t + 0) * hz) ^ 2) 0 :=
    hlin.inv hden0
  have hmul : HasDerivAt (fun dt : ℝ => (1 - t * hz) * (1 - (t + dt) * hz)⁻¹)
      ((1 - t * hz) * (-(-hz) / (1 - (t + 0) * hz) ^ 2)) 0 :=
    hinv.const_mul (1 - t * hz)
  have hpow : HasDerivAt (fun dt : ℝ => ((1 - t * hz) * (1 - (t + dt) * hz)⁻¹) ^ 2)
      ((2 : ℕ) * ((1 - t * hz) * (1 - (t + 0) * hz)⁻¹) ^ (2 - 1) *
        ((1 - t * hz) * (-(-hz) / (1 - (t + 0) * hz) ^ 2))) 0 :=
    hmul.pow 2
  refine hpow.congr_deriv ?_
  simp only [add_zero, Nat.cast_ofNat]
  field_simp [ht]
  norm_num

/-- Instantaneous rate of change (differential amplification factor) of the 1-DOF warp equals
`2 * hz / (1 - t * hz)` whenever `1 - t * hz ≠ 0`. -/
theorem areaDeformationRate_oneDOF {hz t : ℝ} (ht : 1 - t * hz ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    areaDeformationRate (incrMapOneDOF hz) t x = 2 * hz / (1 - t * hz) := by
  rw [areaDeformationRate_def]
  exact (hasDerivAt_incrAreaDeformation_oneDOF_zero ht x).deriv

/-- First-order Taylor expansion of the 1-DOF incremental area deformation at `dt = 0`:
$|J_{t, t+\Delta t}| - \bigl(1 + \left.\frac{d|J|}{d\Delta t}\right|_{\Delta t=0} \Delta t\bigr)
= o(\Delta t)$ as $\Delta t \to 0$. -/
theorem taylor_incrAreaDeformation_oneDOF {hz t : ℝ} (ht : 1 - t * hz ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (fun dt => incrAreaDeformation (incrMapOneDOF hz) t dt x -
      (1 + areaDeformationRate (incrMapOneDOF hz) t x * dt)) =o[𝓝 0] id := by
  have hd := hasDerivAt_incrAreaDeformation_oneDOF_zero ht x
  rw [areaDeformationRate_oneDOF ht x]
  have ho := hasDerivAt_iff_isLittleO.mp hd
  rw [incrAreaDeformation_oneDOF_zero ht x] at ho
  refine ho.congr' (Eventually.of_forall fun dt => ?_) (Eventually.of_forall fun dt => ?_)
  · simp only [sub_zero, smul_eq_mul]
    ring
  · simp [id]

private theorem one_sub_mul_pos_of_lt_one {hz t : ℝ} (hhz : hz < 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < 1 - t * hz := by
  rcases ht with ⟨ht0, ht1⟩
  rcases le_or_gt hz 0 with hle | hpos
  · have hmul : t * hz ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 hle
    linarith
  · have hmul : t * hz ≤ 1 * hz := mul_le_mul_of_nonneg_right ht1 hpos.le
    linarith

/-- Closed-form observation-window integral for the 1-DOF regularizer when `hz < 1`:
$\int_0^1 \left.\frac{d|J_{t,t+\Delta t}|}{d\Delta t}\right|_{\Delta t=0} dt = -2 \log |1 - h_z|$
along any trajectory `γ`. -/
theorem trajRegularizer_oneDOF {hz : ℝ} (hhz : hz < 1)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    trajRegularizer (incrMapOneDOF hz) γ = closedRegularizerOneDOF hz := by
  rw [trajRegularizer_def, closedRegularizerOneDOF_def]
  have huIcc : uIcc (0 : ℝ) 1 = Icc (0 : ℝ) 1 := uIcc_of_le zero_le_one
  have hcongr : EqOn (fun t => areaDeformationRate (incrMapOneDOF hz) t (γ t))
      (fun t => 2 * hz / (1 - t * hz)) (uIcc 0 1) := by
    intro t ht
    rw [huIcc] at ht
    exact areaDeformationRate_oneDOF (one_sub_mul_pos_of_lt_one hhz ht).ne' (γ t)
  rw [intervalIntegral.integral_congr hcongr]
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => -2 * Real.log (1 - s * hz)) (2 * hz / (1 - t * hz)) t := by
    intro t ht
    rw [huIcc] at ht
    have hpos : 0 < 1 - t * hz := one_sub_mul_pos_of_lt_one hhz ht
    have hlin : HasDerivAt (fun s : ℝ => 1 - s * hz) (-hz) t := by
      simpa only [id_eq, one_mul] using ((hasDerivAt_id t).mul_const hz).const_sub (1 : ℝ)
    have hlog : HasDerivAt (fun s : ℝ => Real.log (1 - s * hz)) ((-hz) / (1 - t * hz)) t :=
      hlin.log hpos.ne'
    refine (hlog.const_mul (-2)).congr_deriv ?_
    ring
  have hcont : ContinuousOn (fun t : ℝ => 2 * hz / (1 - t * hz)) (uIcc 0 1) := by
    rw [huIcc]
    refine continuousOn_const.div (continuousOn_const.sub (continuousOn_id.mul continuousOn_const))
      fun t ht => ?_
    exact (one_sub_mul_pos_of_lt_one hhz ht).ne'
  have hint : IntervalIntegrable (fun t : ℝ => 2 * hz / (1 - t * hz)) volume 0 1 :=
    hcont.intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have h1 : 0 < 1 - hz := sub_pos.mpr hhz
  rw [one_mul, zero_mul, sub_zero, Real.log_one, mul_zero, sub_zero, abs_of_pos h1]

/-- For `1 < hz`, the denominator `1 - t * hz` vanishes at an interior timestamp
`t = hz⁻¹ ∈ (0, 1)`, exhibiting why the contraction barrier lies at `hz = 1` before trajectories
flip across the image center. -/
theorem exists_mem_Ioo_one_sub_mul_eq_zero_of_one_lt {hz : ℝ} (hhz : 1 < hz) :
    ∃ t ∈ Ioo (0 : ℝ) 1, 1 - t * hz = 0 := by
  refine ⟨hz⁻¹, ⟨inv_pos.mpr (zero_lt_one.trans hhz), inv_lt_one_of_one_lt₀ hhz⟩, ?_⟩
  rw [inv_mul_cancel₀ (zero_lt_one.trans hhz).ne', sub_self]

/-! ### 3. Interpretability and Log-Barrier Properties of the 1-DOF Regularizer -/

/-- At `hz = 0` (the identity warp), the 1-DOF closed-form regularizer vanishes. -/
@[simp]
theorem closedRegularizerOneDOF_zero : closedRegularizerOneDOF 0 = 0 := by
  rw [closedRegularizerOneDOF_def, sub_zero, abs_one, Real.log_one, mul_zero]

/-- For contracting warps `hz ∈ (0, 1)`, the 1-DOF regularizer is strictly positive. -/
theorem closedRegularizerOneDOF_pos_of_mem_Ioo {hz : ℝ} (h : hz ∈ Ioo (0 : ℝ) 1) :
    0 < closedRegularizerOneDOF hz := by
  rcases h with ⟨hhz0, hhz1⟩
  rw [closedRegularizerOneDOF_def, abs_of_pos (sub_pos.mpr hhz1)]
  have hlog : Real.log (1 - hz) < 0 := Real.log_neg (sub_pos.mpr hhz1) (by linarith)
  linarith

/-- For expanding warps `hz < 0`, the 1-DOF regularizer is strictly negative. -/
theorem closedRegularizerOneDOF_neg_of_neg {hz : ℝ} (h : hz < 0) :
    closedRegularizerOneDOF hz < 0 := by
  rw [closedRegularizerOneDOF_def, abs_of_pos (by linarith : 0 < 1 - hz)]
  have hlog : 0 < Real.log (1 - hz) := Real.log_pos (by linarith)
  linarith

/-- The 1-DOF regularizer `closedRegularizerOneDOF` is strictly increasing on `(-∞, 1)`. -/
theorem strictMonoOn_closedRegularizerOneDOF :
    StrictMonoOn closedRegularizerOneDOF (Iio 1) := by
  intro a ha b hb hab
  rw [mem_Iio] at ha hb
  rw [closedRegularizerOneDOF_def, closedRegularizerOneDOF_def,
    abs_of_pos (sub_pos.mpr ha), abs_of_pos (sub_pos.mpr hb)]
  have hlt : 1 - b < 1 - a := sub_lt_sub_left hab 1
  have hlog : Real.log (1 - b) < Real.log (1 - a) :=
    Real.strictMonoOn_log (sub_pos.mpr hb) (sub_pos.mpr ha) hlt
  linarith

/-- Log-barrier divergence: `closedRegularizerOneDOF hz → +∞` as `hz → 1⁻`. -/
theorem tendsto_closedRegularizerOneDOF_nhdsWithin_one :
    Tendsto closedRegularizerOneDOF (𝓝[<] (1 : ℝ)) atTop := by
  have hsub : Tendsto (fun hz : ℝ => 1 - hz) (𝓝[<] (1 : ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun hz : ℝ => 1 - hz) := continuous_const.sub continuous_id
      have hcw : ContinuousWithinAt (fun hz : ℝ => 1 - hz) (Iio 1) 1 := hc.continuousWithinAt
      simpa [sub_self] using hcw.tendsto
    · filter_upwards [self_mem_nhdsWithin] with hz hhz
      exact sub_pos.mpr hhz
  have hlog : Tendsto (fun hz : ℝ => Real.log (1 - hz)) (𝓝[<] (1 : ℝ)) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp hsub
  have hmul : Tendsto (fun hz : ℝ => Real.log (1 - hz) * (-2 : ℝ)) (𝓝[<] (1 : ℝ)) atTop :=
    Tendsto.atBot_mul_const_of_neg (by norm_num : (-2 : ℝ) < 0) hlog
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with hz hhz
  rw [closedRegularizerOneDOF_def, abs_of_pos (sub_pos.mpr hhz)]
  ring

/-! ### 4. 2-DOF Well-Posed Translational Warp -/

/-- Warping a point on the 2-DOF trajectory `trajTwoDOF v x₀ t` back to `tRef = 0` recovers `x₀`. -/
theorem warpTwoDOF_trajTwoDOF (v : EuclideanSpace ℝ (Fin 2))
    (x₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    warpTwoDOF 0 v (trajTwoDOF v x₀ t) t = x₀ := by
  rw [warpTwoDOF_def, trajTwoDOF_def, sub_zero, sub_add_cancel]

/-- Incremental 2-DOF translation maps `trajTwoDOF v x₀ t` to `trajTwoDOF v x₀ (t + dt)`. -/
theorem incrMapTwoDOF_trajTwoDOF (v : EuclideanSpace ℝ (Fin 2))
    (x₀ : EuclideanSpace ℝ (Fin 2)) (t dt : ℝ) :
    incrMapTwoDOF v t dt (trajTwoDOF v x₀ t) = trajTwoDOF v x₀ (t + dt) := by
  rw [incrMapTwoDOF_def, trajTwoDOF_def, trajTwoDOF_def, add_smul, sub_sub]

/-- Translations preserve area: the Jacobian determinant of `incrMapTwoDOF v t dt` is `1`. -/
theorem det_fderiv_incrMapTwoDOF (v : EuclideanSpace ℝ (Fin 2)) (t dt : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (fderiv ℝ (incrMapTwoDOF v t dt) x).det = 1 := by
  have hd : HasFDerivAt (incrMapTwoDOF v t dt)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) x := by
    have hfn : incrMapTwoDOF v t dt = fun y : EuclideanSpace ℝ (Fin 2) => y - dt • v := by
      ext y i
      rw [incrMapTwoDOF_def]
    rw [hfn]
    simpa using (hasFDerivAt_id x).sub_const (dt • v)
  rw [hd.fderiv, ContinuousLinearMap.det_id]

/-- Incremental area deformation factor of the 2-DOF translational warp is identically `1`. -/
@[simp]
theorem incrAreaDeformation_twoDOF (v : EuclideanSpace ℝ (Fin 2)) (t dt : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    incrAreaDeformation (incrMapTwoDOF v) t dt x = 1 := by
  rw [incrAreaDeformation_def, det_fderiv_incrMapTwoDOF, abs_one]

/-- Instantaneous rate of change of area deformation for the 2-DOF translational warp vanishes. -/
@[simp]
theorem areaDeformationRate_twoDOF (v : EuclideanSpace ℝ (Fin 2)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    areaDeformationRate (incrMapTwoDOF v) t x = 0 := by
  rw [areaDeformationRate_def]
  simp only [incrAreaDeformation_twoDOF, deriv_const]

/-- Trajectory-integrated regularizer vanishes identically for the 2-DOF translational warp. -/
@[simp]
theorem trajRegularizer_twoDOF (v : EuclideanSpace ℝ (Fin 2))
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    trajRegularizer (incrMapTwoDOF v) γ = 0 := by
  rw [trajRegularizer_def]
  simp only [areaDeformationRate_twoDOF, intervalIntegral.integral_zero]

/-! ### 5. 4-DOF Margin-Thresholded Collapse Regularizer -/

/-- The 4-DOF margin regularizer $\max(\alpha, \mathcal{R}(h_z)) - \alpha$ is always nonnegative. -/
theorem marginRegularizerFourDOF_nonneg (α hz : ℝ) :
    0 ≤ marginRegularizerFourDOF α hz := by
  rw [marginRegularizerFourDOF_def, sub_nonneg]
  exact le_max_left α _

/-- The 4-DOF margin regularizer vanishes if and only if the 1-DOF contraction regularizer does not
exceed the allowed margin `α`. -/
theorem marginRegularizerFourDOF_eq_zero_iff {α hz : ℝ} :
    marginRegularizerFourDOF α hz = 0 ↔ closedRegularizerOneDOF hz ≤ α := by
  rw [marginRegularizerFourDOF_def, sub_eq_zero, max_eq_left_iff]

/-- For any nonnegative margin `α ≥ 0` (such as `α = 1` in the paper), the 4-DOF margin regularizer
vanishes at the identity warp `hz = 0`. -/
theorem marginRegularizerFourDOF_zero_of_nonneg_margin {α : ℝ} (hα : 0 ≤ α) :
    marginRegularizerFourDOF α 0 = 0 := by
  rw [marginRegularizerFourDOF_eq_zero_iff, closedRegularizerOneDOF_zero]
  exact hα

/-- Like the 1-DOF regularizer, the 4-DOF margin regularizer diverges to `+∞` as `hz → 1⁻`. -/
theorem tendsto_marginRegularizerFourDOF_nhdsWithin_one (α : ℝ) :
    Tendsto (marginRegularizerFourDOF α) (𝓝[<] (1 : ℝ)) atTop := by
  have h1 := tendsto_closedRegularizerOneDOF_nhdsWithin_one
  have hsub : Tendsto (fun hz : ℝ => closedRegularizerOneDOF hz + (-α)) (𝓝[<] (1 : ℝ)) atTop :=
    tendsto_atTop_add_const_right (𝓝[<] (1 : ℝ)) (-α) h1
  refine tendsto_atTop_mono (fun hz => ?_) hsub
  rw [marginRegularizerFourDOF_def, ← sub_eq_add_neg]
  exact sub_le_sub_right (le_max_right α _) α

end Papers.arxiv_2212_07350

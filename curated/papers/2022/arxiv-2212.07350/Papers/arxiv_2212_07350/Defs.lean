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

public import PaperLib.Geometry.Euclidean.PlanarHomography
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.LinearAlgebra.Matrix.CrossProduct

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Definitions for Geometric Regularization in Contrast Maximization (`arXiv:2212.07350v1`)

This module formalizes the core mathematical carriers, warps, deformation functionals, and
regularizers introduced in Shintaro Shiba, Yoshimitsu Aoki, and Guillermo Gallego,
*"A Fast Geometric Regularizer to Mitigate Event Collapse in the Contrast Maximization Framework"*
(`arXiv:2212.07350v1`):

* Event streams, warped events, Gaussian-smoothed Images of Warped Events (IWE), IWE mean and
  spatial variance, the Focus-Within-Limits (FWL) sharpness ratio, and the composite regularized
  Contrast Maximization (CMax) objective (`Event`, `warpEvent`, `gaussianKernel2D`, `iwe`,
  `iweMean`, `iweVariance`, `fwlScore`, `compositeObjective`, `warpFlow`, `warpDivergence`,
  `warpAreaDeformation`).
* General differential area deformation along space-time point trajectories, instantaneous rate of
  change (differential amplification factor), and observation-window integral regularizer
  (`incrAreaDeformation`, `areaDeformationRate`, `trajRegularizer`).
* Specific low-DOF warps and regularizers: 1-DOF axial zoom (`warpOneDOF`, `trajOneDOF`,
  `incrMapOneDOF`, `closedRegularizerOneDOF`), 2-DOF translational feature flow (`warpTwoDOF`,
  `trajTwoDOF`, `incrMapTwoDOF`), 3-DOF rotational camera motion (`rotMatrix`, `trajRot`,
  `incrHomographyRot`, `incrMapRot`, `regularizerThreeDOFMap`, `thresholdedMeanRegularizer`),
  4-DOF margin regularizer (`marginRegularizerFourDOF`), 8-DOF homographic warps
  (`homographicWarp`, `homographicTraj`, `incrHomography`), planar similarity $\mathrm{Sim}(2)$
  (`rot2D`, `sim2Homography`), planar affine $\mathrm{Aff}(2)$ (`aff2Homography`), and the
  $2 \times 6$ feature sensitivity / optical flow matrices for time-to-contact (`apparentVelocity`,
  `printedApparentVelocity`, `flowWarp`, `ttcParam`).

## Main declarations

* `Papers.arxiv_2212_07350.Event`, `Papers.arxiv_2212_07350.warpEvent`,
  `Papers.arxiv_2212_07350.gaussianKernel2D`, `Papers.arxiv_2212_07350.iwe`,
  `Papers.arxiv_2212_07350.iweMean`, `Papers.arxiv_2212_07350.iweVariance`,
  `Papers.arxiv_2212_07350.fwlScore`, `Papers.arxiv_2212_07350.compositeObjective`,
  `Papers.arxiv_2212_07350.warpFlow`, `Papers.arxiv_2212_07350.warpDivergence`,
  `Papers.arxiv_2212_07350.warpAreaDeformation`.
* `Papers.arxiv_2212_07350.incrAreaDeformation`,
  `Papers.arxiv_2212_07350.areaDeformationRate`,
  `Papers.arxiv_2212_07350.trajRegularizer`.
* `Papers.arxiv_2212_07350.warpOneDOF`, `Papers.arxiv_2212_07350.trajOneDOF`,
  `Papers.arxiv_2212_07350.incrMapOneDOF`, `Papers.arxiv_2212_07350.closedRegularizerOneDOF`,
  `Papers.arxiv_2212_07350.warpTwoDOF`, `Papers.arxiv_2212_07350.trajTwoDOF`,
  `Papers.arxiv_2212_07350.incrMapTwoDOF`, `Papers.arxiv_2212_07350.marginRegularizerFourDOF`.
* `Papers.arxiv_2212_07350.rotMatrix`, `Papers.arxiv_2212_07350.trajRot`,
  `Papers.arxiv_2212_07350.incrHomographyRot`, `Papers.arxiv_2212_07350.incrMapRot`,
  `Papers.arxiv_2212_07350.regularizerThreeDOFMap`,
  `Papers.arxiv_2212_07350.thresholdedMeanRegularizer`,
  `Papers.arxiv_2212_07350.homographicWarp`, `Papers.arxiv_2212_07350.homographicTraj`,
  `Papers.arxiv_2212_07350.incrHomography`, `Papers.arxiv_2212_07350.rot2D`,
  `Papers.arxiv_2212_07350.sim2Homography`, `Papers.arxiv_2212_07350.aff2Homography`.
* `Papers.arxiv_2212_07350.featureSensitivityMatrix`,
  `Papers.arxiv_2212_07350.apparentVelocity`,
  `Papers.arxiv_2212_07350.printedFeatureSensitivityMatrix`,
  `Papers.arxiv_2212_07350.printedApparentVelocity`,
  `Papers.arxiv_2212_07350.flowWarp`, `Papers.arxiv_2212_07350.ttcParam`.

## Source correspondence

From `main.tex` (`arXiv:2212.07350v1`):
* Section III-A–B, Eqs. (1)–(5) (`main.tex:280-351`):
  `Event`, `warpEvent`, `gaussianKernel2D`, `iwe`, `iweMean`, `iweVariance`,
  `compositeObjective`, `warpFlow`, `warpDivergence`, `warpAreaDeformation`.
* Section III-C-1, Eqs. (6)–(10) (`main.tex:353-420`):
  `incrAreaDeformation`, `areaDeformationRate`, `trajRegularizer`, `warpOneDOF`, `trajOneDOF`,
  `incrMapOneDOF`, `closedRegularizerOneDOF`.
* Section III-C-2–4, Eqs. (11)–(15) (`main.tex:421-497`):
  `warpTwoDOF`, `trajTwoDOF`, `incrMapTwoDOF`, `rotMatrix`, `trajRot`, `incrHomographyRot`,
  `incrMapRot`, `regularizerThreeDOFMap`, `thresholdedMeanRegularizer`,
  `marginRegularizerFourDOF`.
* Section IV-A2 and Section IV-E, Eqs. (16)–(18) (`main.tex:528-647`):
  `fwlScore`, `featureSensitivityMatrix`, `apparentVelocity`, `printedFeatureSensitivityMatrix`,
  `printedApparentVelocity`, `flowWarp`, `ttcParam`.
* Appendix A (A.1–A.3), Eqs. (19)–(29) (`main.tex:681-803`):
  `homographicWarp`, `homographicTraj`, `incrHomography`, `rot2D`, `sim2Homography`,
  `aff2Homography`.

## Formalization notes

See `README.md#formalization-notes` and `TimeToContactAndErrata.lean` for statement notes on
the sign convention in Eqs. (14)–(15) (`main.tex:463-471, 729-737`), the `(2, 6)` sign entry in
Eq. (16) (`main.tex:612`), and the omitted factor `x_k` in Section IV-E (`main.tex:631`).
-/

public section

open EuclideanGeometry PaperLib.EuclideanGeometry MeasureTheory Matrix
open scoped Matrix

namespace Papers.arxiv_2212_07350

/-! ### 1. Event Camera & Regularized Contrast Maximization -/

/-- Asynchronous brightness-change event `e_k = (x_k, t_k, p_k)` on the image plane
`EuclideanSpace ℝ (Fin 2)` with timestamp `time : ℝ` and polarity `polarity : ℝ`. -/
@[ext]
structure Event where
  /-- Spatial pixel location `x_k ∈ ℝ²`. -/
  pos : EuclideanSpace ℝ (Fin 2)
  /-- Event timestamp `t_k ∈ ℝ`. -/
  time : ℝ
  /-- Brightness-change polarity `p_k ∈ ℝ` (typically `+1` or `-1`). -/
  polarity : ℝ

/-- Warps an event `e` along a parameterized space-time warp `W` to the reference timestamp
`tRef`, preserving its polarity. -/
def warpEvent {Θ : Type*} (W : EuclideanSpace ℝ (Fin 2) → ℝ → Θ → EuclideanSpace ℝ (Fin 2))
    (tRef : ℝ) (θ : Θ) (e : Event) : Event where
  pos := W e.pos e.time θ
  time := tRef
  polarity := e.polarity

theorem warpEvent_def {Θ : Type*}
    (W : EuclideanSpace ℝ (Fin 2) → ℝ → Θ → EuclideanSpace ℝ (Fin 2))
    (tRef : ℝ) (θ : Θ) (e : Event) :
    warpEvent W tRef θ e = ⟨W e.pos e.time θ, tRef, e.polarity⟩ := by rfl

@[simp, grind =]
theorem warpEvent_pos {Θ : Type*}
    (W : EuclideanSpace ℝ (Fin 2) → ℝ → Θ → EuclideanSpace ℝ (Fin 2))
    (tRef : ℝ) (θ : Θ) (e : Event) :
    (warpEvent W tRef θ e).pos = W e.pos e.time θ := by rfl

@[simp, grind =]
theorem warpEvent_time {Θ : Type*}
    (W : EuclideanSpace ℝ (Fin 2) → ℝ → Θ → EuclideanSpace ℝ (Fin 2))
    (tRef : ℝ) (θ : Θ) (e : Event) :
    (warpEvent W tRef θ e).time = tRef := by rfl

@[simp, grind =]
theorem warpEvent_polarity {Θ : Type*}
    (W : EuclideanSpace ℝ (Fin 2) → ℝ → Θ → EuclideanSpace ℝ (Fin 2))
    (tRef : ℝ) (θ : Θ) (e : Event) :
    (warpEvent W tRef θ e).polarity = e.polarity := by rfl

/-- Isotropic two-dimensional Gaussian smoothing kernel
$\mathcal{N}(x; \mu, \epsilon^2) = (2\pi \epsilon^2)^{-1} \exp(-\|x - \mu\|^2 / (2\epsilon^2))$
approximating the Dirac delta on the image plane. -/
noncomputable def gaussianKernel2D (ε : ℝ) (x μ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (2 * Real.pi * ε ^ 2)⁻¹ * Real.exp (-‖x - μ‖ ^ 2 / (2 * ε ^ 2))

theorem gaussianKernel2D_def (ε : ℝ) (x μ : EuclideanSpace ℝ (Fin 2)) :
    gaussianKernel2D ε x μ =
      (2 * Real.pi * ε ^ 2)⁻¹ * Real.exp (-‖x - μ‖ ^ 2 / (2 * ε ^ 2)) := by rfl

/-- Image of Warped Events (IWE) $I(x; \theta) = \sum_k b_k K(x - W(x_k, t_k; \theta))$ built
from a finite family of events `e`, weights `b`, smoothing kernel `K`, and warp `W`. -/
noncomputable def iwe {ι Θ : Type*} [Fintype ι]
    (K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (W : EuclideanSpace ℝ (Fin 2) → ℝ → Θ → EuclideanSpace ℝ (Fin 2))
    (e : ι → Event) (b : ι → ℝ) (θ : Θ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ k, b k * K x (W (e k).pos (e k).time θ)

theorem iwe_def {ι Θ : Type*} [Fintype ι]
    (K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (W : EuclideanSpace ℝ (Fin 2) → ℝ → Θ → EuclideanSpace ℝ (Fin 2))
    (e : ι → Event) (b : ι → ℝ) (θ : Θ) (x : EuclideanSpace ℝ (Fin 2)) :
    iwe K W e b θ x = ∑ k, b k * K x (W (e k).pos (e k).time θ) := by rfl

/-- Spatial mean $\mu_I = |\Omega|^{-1} \int_\Omega I(x)\,dx$ of an image `I` over a measurable
domain `Ω ⊆ ℝ²` with respect to reference measure `μ`. -/
noncomputable def iweMean (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (I : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  (μ.real Ω)⁻¹ * ∫ x in Ω, I x ∂μ

theorem iweMean_def (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (I : EuclideanSpace ℝ (Fin 2) → ℝ) :
    iweMean μ Ω I = (μ.real Ω)⁻¹ * ∫ x in Ω, I x ∂μ := by rfl

/-- Spatial contrast (variance) $\mathrm{Var}(I) = |\Omega|^{-1} \int_\Omega (I(x) - \mu_I)^2\,dx$
of an image `I` over `Ω ⊆ ℝ²`. -/
noncomputable def iweVariance (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (I : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  (μ.real Ω)⁻¹ * ∫ x in Ω, (I x - iweMean μ Ω I) ^ 2 ∂μ

theorem iweVariance_def (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (I : EuclideanSpace ℝ (Fin 2) → ℝ) :
    iweVariance μ Ω I = (μ.real Ω)⁻¹ * ∫ x in Ω, (I x - iweMean μ Ω I) ^ 2 ∂μ := by rfl

/-- Focus-Within-Limits (FWL) metric, defined as the ratio of the warped-event IWE variance to
the baseline identity-warp IWE variance. -/
noncomputable def fwlScore (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (I I₀ : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  iweVariance μ Ω I / iweVariance μ Ω I₀

theorem fwlScore_def (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (I I₀ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    fwlScore μ Ω I I₀ = iweVariance μ Ω I / iweVariance μ Ω I₀ := by rfl

/-- Composite regularized Contrast Maximization objective $-G(\theta) + \lambda \mathcal{R}(\theta)$
combining data fidelity `G`, weight `λ > 0`, and regularizer `R`. -/
def compositeObjective {Θ : Type*} (G R : Θ → ℝ) (lam : ℝ) (θ : Θ) : ℝ :=
  -G θ + lam * R θ

theorem compositeObjective_def {Θ : Type*} (G R : Θ → ℝ) (lam : ℝ) (θ : Θ) :
    compositeObjective G R lam θ = -G θ + lam * R θ := by rfl

@[simp, grind =]
theorem compositeObjective_apply {Θ : Type*} (G R : Θ → ℝ) (lam : ℝ) (θ : Θ) :
    compositeObjective G R lam θ = -G θ + lam * R θ := by rfl

/-- Temporal warp flow $f(x, t; \theta) = \partial W(x, t; \theta) / \partial t$. -/
noncomputable def warpFlow {Θ : Type*}
    (W : EuclideanSpace ℝ (Fin 2) → ℝ → Θ → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (θ : Θ) : EuclideanSpace ℝ (Fin 2) :=
  deriv (fun s => W x s θ) t

theorem warpFlow_def {Θ : Type*}
    (W : EuclideanSpace ℝ (Fin 2) → ℝ → Θ → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (θ : Θ) :
    warpFlow W x t θ = deriv (fun s => W x s θ) t := by rfl

/-- Spatial divergence $\nabla \cdot f(x, t; \theta)$ of the warp flow `warpFlow W`. -/
noncomputable def warpDivergence {Θ : Type*}
    (W : EuclideanSpace ℝ (Fin 2) → ℝ → Θ → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (θ : Θ) : ℝ :=
  let Df := fderiv ℝ (fun y => warpFlow W y t θ) x
  Df (EuclideanSpace.single 0 1) 0 + Df (EuclideanSpace.single 1 1) 1

theorem warpDivergence_def {Θ : Type*}
    (W : EuclideanSpace ℝ (Fin 2) → ℝ → Θ → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (θ : Θ) :
    warpDivergence W x t θ =
      let Df := fderiv ℝ (fun y => warpFlow W y t θ) x
      Df (EuclideanSpace.single 0 1) 0 + Df (EuclideanSpace.single 1 1) 1 := by rfl

/-- Event-wise relative area deformation $|\det(\partial W(x, t; \theta) / \partial x)|$. -/
noncomputable def warpAreaDeformation {Θ : Type*}
    (W : EuclideanSpace ℝ (Fin 2) → ℝ → Θ → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (θ : Θ) : ℝ :=
  |(fderiv ℝ (fun y => W y t θ) x).det|

theorem warpAreaDeformation_def {Θ : Type*}
    (W : EuclideanSpace ℝ (Fin 2) → ℝ → Θ → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (θ : Θ) :
    warpAreaDeformation W x t θ = |(fderiv ℝ (fun y => W y t θ) x).det| := by rfl

/-! ### 2. Differential Area Deformation & Motion-Based Regularizer -/

/-- Incremental area deformation factor $|\det(d\Phi_{t, t+\Delta t}(x))|$ of an incremental
transition family `Φ t Δt : ℝ² → ℝ²` at point `x`. -/
noncomputable def incrAreaDeformation
    (Φ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (t dt : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  |(fderiv ℝ (Φ t dt) x).det|

theorem incrAreaDeformation_def
    (Φ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (t dt : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    incrAreaDeformation Φ t dt x = |(fderiv ℝ (Φ t dt) x).det| := by rfl

/-- Instantaneous rate of change (differential amplification factor)
$\left.\frac{d |J_{t, t+\Delta t}|}{d\Delta t}\right|_{\Delta t = 0}$ of the area element at
`x` at time `t`. -/
noncomputable def areaDeformationRate
    (Φ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  deriv (fun dt => incrAreaDeformation Φ t dt x) 0

theorem areaDeformationRate_def
    (Φ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    areaDeformationRate Φ t x = deriv (fun dt => incrAreaDeformation Φ t dt x) 0 := by rfl

/-- Trajectory-integrated differential area-deformation regularizer
$\mathcal{R}_{x(0)} = \int_0^1 \left.\frac{d|J_{t,t+\Delta t}|}{d\Delta t}\right|_{\Delta t=0} dt$
along a point trajectory `γ : ℝ → ℝ²`. -/
noncomputable def trajRegularizer
    (Φ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ t in (0 : ℝ)..1, areaDeformationRate Φ t (γ t)

theorem trajRegularizer_def
    (Φ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    trajRegularizer Φ γ = ∫ t in (0 : ℝ)..1, areaDeformationRate Φ t (γ t) := by rfl

/-! ### 3. Low-DOF Warps: 1-DOF Zoom, 2-DOF Translation, and 4-DOF Margin -/

/-- 1-DOF axial zoom warp $W(x, t; h_z) = (1 - t h_z) x$ towards `tRef = 0`. -/
noncomputable def warpOneDOF (hz : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  (1 - t * hz) • x

theorem warpOneDOF_def (hz : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    warpOneDOF hz x t = (1 - t * hz) • x := by rfl

@[simp, grind =]
theorem warpOneDOF_apply (hz : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    warpOneDOF hz x t = (1 - t * hz) • x := by rfl

/-- Forward point trajectory $x(t) = (1 - t h_z)^{-1} x_0$ associated with the 1-DOF warp. -/
noncomputable def trajOneDOF (hz : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  (1 - t * hz)⁻¹ • x₀

theorem trajOneDOF_def (hz : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    trajOneDOF hz x₀ t = (1 - t * hz)⁻¹ • x₀ := by rfl

/-- Incremental transition map $x(t) \mapsto \frac{1 - t h_z}{1 - (t + \Delta t) h_z} x(t)$
from time `t` to `t + dt` under the 1-DOF warp. -/
noncomputable def incrMapOneDOF (hz : ℝ) (t dt : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ((1 - t * hz) / (1 - (t + dt) * hz)) • x

theorem incrMapOneDOF_def (hz : ℝ) (t dt : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    incrMapOneDOF hz t dt x = ((1 - t * hz) / (1 - (t + dt) * hz)) • x := by rfl

/-- Closed-form 1-DOF regularizer $\mathcal{R}(h_z) = -2 \log |1 - h_z|$. -/
noncomputable def closedRegularizerOneDOF (hz : ℝ) : ℝ :=
  -2 * Real.log |1 - hz|

theorem closedRegularizerOneDOF_def (hz : ℝ) :
    closedRegularizerOneDOF hz = -2 * Real.log |1 - hz| := by rfl

/-- Margin-thresholded 4-DOF collapse regularizer
$\mathcal{R}_\alpha(h_z) = \max(\alpha, -2 \log |1 - h_z|) - \alpha$ (used with $\alpha = 1$). -/
noncomputable def marginRegularizerFourDOF (α hz : ℝ) : ℝ :=
  max α (closedRegularizerOneDOF hz) - α

theorem marginRegularizerFourDOF_def (α hz : ℝ) :
    marginRegularizerFourDOF α hz = max α (closedRegularizerOneDOF hz) - α := by rfl

/-- 2-DOF constant-velocity translational warp $W(x, t; v) = x + (t - t_{\mathrm{ref}}) v$. -/
def warpTwoDOF (tRef : ℝ) (v : EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  x + (t - tRef) • v

theorem warpTwoDOF_def (tRef : ℝ) (v : EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    warpTwoDOF tRef v x t = x + (t - tRef) • v := by rfl

@[simp, grind =]
theorem warpTwoDOF_apply (tRef : ℝ) (v : EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    warpTwoDOF tRef v x t = x + (t - tRef) • v := by rfl

/-- Forward point trajectory $x(t) = x_0 - t v$ of the 2-DOF translational warp (`tRef = 0`). -/
def trajTwoDOF (v : EuclideanSpace ℝ (Fin 2))
    (x₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  x₀ - t • v

theorem trajTwoDOF_def (v : EuclideanSpace ℝ (Fin 2))
    (x₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    trajTwoDOF v x₀ t = x₀ - t • v := by rfl

/-- Incremental transition map $x(t) \mapsto x(t) - \Delta t\, v$ for 2-DOF translation. -/
def incrMapTwoDOF (v : EuclideanSpace ℝ (Fin 2)) (_t dt : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  x - dt • v

theorem incrMapTwoDOF_def (v : EuclideanSpace ℝ (Fin 2)) (t dt : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    incrMapTwoDOF v t dt x = x - dt • v := by rfl

/-! ### 4. Homographic, Rotational (`SO(3)`), Similarity (`Sim(2)`), and Affine (`Aff(2)`) Warps -/

/-- General 8-DOF homographic warp $x'_k \sim H^{-1}(t_k; \theta) x^h_k$ in Euclidean image
coordinates. -/
noncomputable def homographicWarp (H : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  homographyAction (H t)⁻¹ x

theorem homographicWarp_def (H : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    homographicWarp H x t = homographyAction (H t)⁻¹ x := by rfl

/-- Point trajectory $x^h(t) \sim H(t; \theta) x^h(0)$ induced by a time-varying homography `H`. -/
noncomputable def homographicTraj (H : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  homographyAction (H t) x₀

theorem homographicTraj_def (H : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    homographicTraj H x₀ t = homographyAction (H t) x₀ := by rfl

/-- Incremental homography matrix $H_{t, t+\Delta t} = H(t + \Delta t) H(t)^{-1}$. -/
noncomputable def incrHomography (H : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (t dt : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  H (t + dt) * (H t)⁻¹

theorem incrHomography_def (H : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (t dt : ℝ) :
    incrHomography H t dt = H (t + dt) * (H t)⁻¹ := by rfl

/-- Incremental Euclidean map $\phi_{H_{t, t+\Delta t}}$ of a time-varying homography `H`. -/
noncomputable def incrMapHomography (H : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (t dt : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  homographyAction (incrHomography H t dt) x

theorem incrMapHomography_def (H : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (t dt : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    incrMapHomography H t dt x = homographyAction (incrHomography H t dt) x := by rfl

/-- Exponential rotation matrix $\mathtt{R}(\phi) = \exp(\phi^\wedge) \in \mathrm{SO}(3)$ built
from exponential coordinates `φ : Fin 3 → ℝ` via `TauCeti.crossProductMatrix`. -/
noncomputable def rotMatrix (φ : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  NormedSpace.exp (TauCeti.crossProductMatrix ℝ φ)

theorem rotMatrix_def (φ : Fin 3 → ℝ) :
    rotMatrix φ = NormedSpace.exp (TauCeti.crossProductMatrix ℝ φ) := by rfl

/-- Standard third basis vector $e_3 = (0, 0, 1)^\top \in \mathbb{R}^3$. -/
def stdBasisThree : Fin 3 → ℝ := ![0, 0, 1]

theorem stdBasisThree_def : stdBasisThree = ![0, 0, 1] := by rfl

@[simp, grind =] theorem stdBasisThree_zero : stdBasisThree 0 = 0 := by rfl
@[simp, grind =] theorem stdBasisThree_one : stdBasisThree 1 = 0 := by rfl
@[simp, grind =] theorem stdBasisThree_two : stdBasisThree 2 = 1 := by rfl

/-- Point trajectory $x^h(t) \sim \mathtt{R}(t \omega) x^h(0)$ of a purely rotating camera with
angular velocity `ω : Fin 3 → ℝ`. -/
noncomputable def trajRot (ω : Fin 3 → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  homographicTraj (fun s => rotMatrix (s • ω)) x₀ t

theorem trajRot_def (ω : Fin 3 → ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    trajRot ω x₀ t = homographicTraj (fun s => rotMatrix (s • ω)) x₀ t := by rfl

/-- Incremental homography $H_{t, t+\Delta t}$ for constant angular velocity `ω`. -/
noncomputable def incrHomographyRot (ω : Fin 3 → ℝ) (t dt : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  incrHomography (fun s => rotMatrix (s • ω)) t dt

theorem incrHomographyRot_def (ω : Fin 3 → ℝ) (t dt : ℝ) :
    incrHomographyRot ω t dt = incrHomography (fun s => rotMatrix (s • ω)) t dt := by rfl

/-- Incremental Euclidean transition map of a purely rotating camera. -/
noncomputable def incrMapRot (ω : Fin 3 → ℝ) (t dt : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  incrMapHomography (fun s => rotMatrix (s • ω)) t dt x

theorem incrMapRot_def (ω : Fin 3 → ℝ) (t dt : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    incrMapRot ω t dt x = incrMapHomography (fun s => rotMatrix (s • ω)) t dt x := by rfl

/-- Spatially varying 3-DOF trajectory regularizer map $\mathcal{R}_{x(0)}(\omega)$. -/
noncomputable def regularizerThreeDOFMap (ω : Fin 3 → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  trajRegularizer (incrMapRot ω) (trajRot ω x₀)

theorem regularizerThreeDOFMap_def (ω : Fin 3 → ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    regularizerThreeDOFMap ω x₀ = trajRegularizer (incrMapRot ω) (trajRot ω x₀) := by rfl

/-- Pixel-averaged thresholded 3-DOF regularizer over a finite pixel set `P` with threshold `τ`
(set to `τ = -0.2` in the paper). -/
noncomputable def thresholdedMeanRegularizer {ι : Type*} [Fintype ι]
    (P : ι → EuclideanSpace ℝ (Fin 2)) (τ : ℝ) (Rmap : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i, max τ (Rmap (P i))

theorem thresholdedMeanRegularizer_def {ι : Type*} [Fintype ι]
    (P : ι → EuclideanSpace ℝ (Fin 2)) (τ : ℝ) (Rmap : EuclideanSpace ℝ (Fin 2) → ℝ) :
    thresholdedMeanRegularizer P τ Rmap =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i, max τ (Rmap (P i)) := by rfl

/-- Planar $2 \times 2$ rotation matrix $\mathtt{R}(\theta) \in \mathrm{SO}(2)$. -/
noncomputable def rot2D (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]]

theorem rot2D_def (θ : ℝ) :
    rot2D θ = Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]] := by rfl

/-- Planar similarity homography matrix
$H^S(t; v, \omega_z, \beta) =
\begin{pmatrix} \beta(t) \mathtt{R}(t \omega_z) & t v \\ 0 & 1 \end{pmatrix}$. -/
noncomputable def sim2Homography (β : ℝ → ℝ) (ωz : ℝ) (v : Fin 2 → ℝ) (t : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  affHomographyMatrix (β t • rot2D (t * ωz)) (t • v)

theorem sim2Homography_def (β : ℝ → ℝ) (ωz : ℝ) (v : Fin 2 → ℝ) (t : ℝ) :
    sim2Homography β ωz v t = affHomographyMatrix (β t • rot2D (t * ωz)) (t • v) := by rfl

/-- Planar affine homography matrix
$H^A(t) = \begin{pmatrix} A(t) & t b \\ 0 & 1 \end{pmatrix}$. -/
def aff2Homography (A : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ) (t : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  affHomographyMatrix (A t) (t • b)

theorem aff2Homography_def (A : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ) (t : ℝ) :
    aff2Homography A b t = affHomographyMatrix (A t) (t • b) := by rfl

/-! ### 5. Feature Sensitivity Matrix (Image Jacobian) & Time-to-Contact -/

/-- Exact $2 \times 6$ pinhole feature sensitivity (image interaction) matrix at pixel `x` and
depth `Z` for a moving camera with body-frame linear velocity `V` and angular velocity `ω`:
\[
  L(x, Z) = \begin{pmatrix}
    -1/Z & 0 & x/Z & x y & -(1 + x^2) & y \\
    0 & -1/Z & y/Z & 1 + y^2 & -x y & -x
  \end{pmatrix}.
\] -/
noncomputable def featureSensitivityMatrix (x : EuclideanSpace ℝ (Fin 2)) (Z : ℝ) :
    Matrix (Fin 2) (Fin 6) ℝ :=
  Matrix.of
    ![![-1 / Z, 0, x 0 / Z, x 0 * x 1, -(1 + x 0 ^ 2), x 1],
      ![0, -1 / Z, x 1 / Z, 1 + x 1 ^ 2, -(x 0 * x 1), -x 0]]

theorem featureSensitivityMatrix_def (x : EuclideanSpace ℝ (Fin 2)) (Z : ℝ) :
    featureSensitivityMatrix x Z =
      Matrix.of
        ![![-1 / Z, 0, x 0 / Z, x 0 * x 1, -(1 + x 0 ^ 2), x 1],
          ![0, -1 / Z, x 1 / Z, 1 + x 1 ^ 2, -(x 0 * x 1), -x 0]] := by rfl

/-- Apparent image-plane optical flow velocity
$v(x) = L(x, Z) \begin{pmatrix} V \\ \omega \end{pmatrix}$ induced by linear camera velocity
`V : Fin 3 → ℝ` and angular velocity `ω : Fin 3 → ℝ`. -/
noncomputable def apparentVelocity (x : EuclideanSpace ℝ (Fin 2)) (Z : ℝ)
    (V ω : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (featureSensitivityMatrix x Z *ᵥ Fin.append V ω)

theorem apparentVelocity_def (x : EuclideanSpace ℝ (Fin 2)) (Z : ℝ)
    (V ω : Fin 3 → ℝ) :
    apparentVelocity x Z V ω =
      WithLp.toLp 2 (featureSensitivityMatrix x Z *ᵥ Fin.append V ω) := by rfl

/-- The $2 \times 6$ matrix as printed in Eq. (16) of `arXiv:2212.07350v1` (`+x` instead of `-x`
in entry `(1, 5)`), retained solely to verify agreement when $\omega_z = 0$ and to exhibit the
pure-$\omega_z$ sign discrepancy in `TimeToContactAndErrata.lean`. -/
noncomputable def printedFeatureSensitivityMatrix (x : EuclideanSpace ℝ (Fin 2)) (Z : ℝ) :
    Matrix (Fin 2) (Fin 6) ℝ :=
  Matrix.of
    ![![-1 / Z, 0, x 0 / Z, x 0 * x 1, -(1 + x 0 ^ 2), x 1],
      ![0, -1 / Z, x 1 / Z, 1 + x 1 ^ 2, -(x 0 * x 1), x 0]]

theorem printedFeatureSensitivityMatrix_def (x : EuclideanSpace ℝ (Fin 2)) (Z : ℝ) :
    printedFeatureSensitivityMatrix x Z =
      Matrix.of
        ![![-1 / Z, 0, x 0 / Z, x 0 * x 1, -(1 + x 0 ^ 2), x 1],
          ![0, -1 / Z, x 1 / Z, 1 + x 1 ^ 2, -(x 0 * x 1), x 0]] := by rfl

/-- Apparent image velocity using `printedFeatureSensitivityMatrix`. -/
noncomputable def printedApparentVelocity (x : EuclideanSpace ℝ (Fin 2)) (Z : ℝ)
    (V ω : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (printedFeatureSensitivityMatrix x Z *ᵥ Fin.append V ω)

theorem printedApparentVelocity_def (x : EuclideanSpace ℝ (Fin 2)) (Z : ℝ)
    (V ω : Fin 3 → ℝ) :
    printedApparentVelocity x Z V ω =
      WithLp.toLp 2 (printedFeatureSensitivityMatrix x Z *ᵥ Fin.append V ω) := by rfl

/-- Linearized optical-flow event warp $x'_k = x_k - v(x_k) t_k$ (Eq. (17)). -/
def flowWarp (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  x - t • v x

theorem flowWarp_def (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    flowWarp v x t = x - t • v x := by rfl

@[simp, grind =]
theorem flowWarp_apply (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    flowWarp v x t = x - t • v x := by rfl

/-- Inverse time-to-contact parameter $h_z = v_z / Z$ (Eq. (18)) and time-to-contact
$\mathrm{TTC} = Z / v_z = h_z⁻¹$. -/
noncomputable def ttcParam (vz Z : ℝ) : ℝ := vz / Z

theorem ttcParam_def (vz Z : ℝ) : ttcParam vz Z = vz / Z := by rfl

@[simp, grind =]
theorem ttcParam_apply (vz Z : ℝ) : ttcParam vz Z = vz / Z := by rfl

/-- Time-to-contact (time-to-collision) $\mathrm{TTC} = Z / v_z$. -/
noncomputable def timeToContact (vz Z : ℝ) : ℝ := Z / vz

theorem timeToContact_def (vz Z : ℝ) : timeToContact vz Z = Z / vz := by rfl

@[simp, grind =]
theorem timeToContact_apply (vz Z : ℝ) : timeToContact vz Z = Z / vz := by rfl

end Papers.arxiv_2212_07350

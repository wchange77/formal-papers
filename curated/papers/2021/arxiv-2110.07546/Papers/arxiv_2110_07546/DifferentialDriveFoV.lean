module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shumon Koga, Arash Asgharivaskasi, Nikolay
   Atanasov, "Active SLAM over Continuous Trajectory and Control: A Covariance-Feedback
   Approach", arXiv:2110.07546 (v1), https://arxiv.org/abs/2110.07546. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_07546.ProblemSetup
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.RCLike.Basic

/-!
# Differential-Drive Kinematics, Differentiable Field of View, and Active SLAM

Formalization of the active SLAM model in Section 4 (``, Subsections 4.1–4.6) of
Shumon Koga, Arash Asgharivaskasi, and Nikolay Atanasov, *Active SLAM over Continuous Trajectory
and Control: A Covariance-Feedback Approach*, `arXiv:2110.07546v1`, proved under standard Lean
axioms.

## Main declarations

- Section 4.1 (differential-drive motion model and exact Jacobians):
  `diffDriveStep`, `hasDerivAt_sinc`, `differentiable_sinc`, `diffDriveJacX`, `diffDriveJacU`,
  `diffDriveJacW`, `hasFDerivAt_diffDriveStep_state`, `hasFDerivAt_diffDriveStep_control`,
  `hasFDerivAt_diffDriveStep_noise`.
- Section 4.2 (planar rotation $R(\theta) \in SO(2)$, body-frame landmark coordinates, and FoV
  landmark index set):
  `rot2D`, `rot2DDeriv`, `rot2D_mem_specialOrthogonalGroup`, `hasDerivAt_rot2D`,
  `bodyFrameCoord`, `bodyFrameStateJac`, `hasFDerivAt_bodyFrameCoord_landmark`,
  `hasFDerivAt_bodyFrameCoord_state`, `fovLandmarkSet`.
- Section 4.3 (signed distance function, Gaussian CDF $\Phi_\kappa$, differentiable field of view,
  and block-diagonal Riccati decoupling):
  `toEuclid2`, `signedDist`, `abs_signedDist`, `signedDist_nonpos_of_mem`,
  `signedDist_nonneg_of_notMem`, `signedDist_eq_zero_iff_mem_frontier`,
  `signedDist_neg_of_mem_interior`, `signedDist_pos_of_notMem_closure`,
  `gaussianCdf`, `strictMono_gaussianCdf`, `strictAnti_one_sub_gaussianCdf`,
  `hasDerivAt_gaussianCdf`, `tendsto_one_sub_gaussianCdf_atBot`,
  `tendsto_one_sub_gaussianCdf_atTop`, `blockDiag2`, `fovBlockCov`, `fovCovMatrix`,
  `fovBlockObs`, `fovObsMatrix`, `fovBlockInfo`, `fovInfoMatrix`, `fovInfoMatrix_eq_sensorInfo`,
  `inv_add_fovInfoMatrix_blockDiag2`, `covRiccatiStep_blockDiag2`,
  `posDef_covRiccatiStep_blockDiag2`.
- Sections 4.4–4.6 (block vectorization `vecbl`, trace cost gradient, and EKF-SLAM innovation
  zeroing outside the field of view):
  `vec2Symm`, `unvec2Symm`, `vecbl`, `unvecbl`, `unvecbl_vecbl`, `vecbl_unvecbl`,
  `traceCostGradBlock`, `traceCostGrad`, `trace_blockDiag2_eq_dotProduct_vecbl`,
  `hasFDerivAt_trace_unvecbl`, `slamPredMeas`, `reconstructedSlamMeas`,
  `reconstructedSlamInnovation_eq_zero_of_notMem`.

## Source correspondence

Compiled source `root.tex` (`arXiv:2110.07546v1`), Section 4
(``, lines 434–778) and Appendix Jacobian formula (line 994):
- `\eqref{eq:SE2-motion}` (lines 444–454): `diffDriveStep`, `hasDerivAt_sinc`,
  `diffDriveJacX`, `diffDriveJacU`, `diffDriveJacW`, `hasFDerivAt_diffDriveStep_state`,
  `hasFDerivAt_diffDriveStep_control`, `hasFDerivAt_diffDriveStep_noise`.
- `\eqref{eq:mapping-static}`–`\eqref{eq:hbar-def}` and line 500: `rot2D`,
  `rot2D_mem_specialOrthogonalGroup`, `bodyFrameCoord`, `hasFDerivAt_bodyFrameCoord_landmark`,
  `hasFDerivAt_bodyFrameCoord_state`, `fovLandmarkSet`.
- Definition 1 and `\eqref{eq:h-def-fov}`–`\eqref{eq:Riccati-diag}` (lines 534–609):
  `signedDist`, `gaussianCdf`, `blockDiag2`, `fovBlockCov`, `fovBlockObs`, `fovBlockInfo`,
  `fovInfoMatrix`, `covRiccatiStep_blockDiag2`, `posDef_covRiccatiStep_blockDiag2`.
- Subsections 4.4–4.5 (`vecbl` and trace cost gradient, lines 633–643): `vec2Symm`, `unvec2Symm`,
  `vecbl`, `unvecbl`, `traceCostGrad`, `trace_blockDiag2_eq_dotProduct_vecbl`,
  `hasFDerivAt_trace_unvecbl`.
- Subsection 4.6 (`\eqref{eq:sensor-recon}`, lines 711–718): `slamPredMeas`,
  `reconstructedSlamMeas`, `reconstructedSlamInnovation_eq_zero_of_notMem`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix Set Topology
open scoped Matrix

namespace Papers.arxiv_2110_07546

/-! ### Section 4.1: Differential-drive motion model and its analytic Jacobians -/

section DifferentialDriveKinematics

/-- Differential-drive discrete-time kinematic step $\mathbf{f}(\mathbf{x}, \mathbf{u},
\mathbf{w})$ with sampling period $\tau$, robot pose $\mathbf{x} = [p_x, p_y, \theta]^\top$,
control $\mathbf{u} = [v, \omega]^\top$, process noise $\mathbf{w}$, and
$a = \omega \tau / 2$. -/
noncomputable def diffDriveStep (τ : ℝ) (x : Fin 3 → ℝ) (u : Fin 2 → ℝ)
    (w : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let a := u 1 * τ / 2
  ![x 0 + τ * (u 0 * Real.sinc a * Real.cos (x 2 + a)) + w 0,
    x 1 + τ * (u 0 * Real.sinc a * Real.sin (x 2 + a)) + w 1,
    x 2 + τ * u 1 + w 2]

/-- Definitional equation for `diffDriveStep`. -/
theorem diffDriveStep_def (τ : ℝ) (x : Fin 3 → ℝ) (u : Fin 2 → ℝ) (w : Fin 3 → ℝ) :
    diffDriveStep τ x u w =
      let a := u 1 * τ / 2
      ![x 0 + τ * (u 0 * Real.sinc a * Real.cos (x 2 + a)) + w 0,
        x 1 + τ * (u 0 * Real.sinc a * Real.sin (x 2 + a)) + w 1,
        x 2 + τ * u 1 + w 2] := rfl

/-- First position coordinate update of `diffDriveStep`. -/
@[simp, grind =]
lemma diffDriveStep_apply_zero (τ : ℝ) (x : Fin 3 → ℝ) (u : Fin 2 → ℝ) (w : Fin 3 → ℝ) :
    diffDriveStep τ x u w 0 =
      x 0 + τ * (u 0 * Real.sinc (u 1 * τ / 2) * Real.cos (x 2 + u 1 * τ / 2)) + w 0 := rfl

/-- Second position coordinate update of `diffDriveStep`. -/
@[simp, grind =]
lemma diffDriveStep_apply_one (τ : ℝ) (x : Fin 3 → ℝ) (u : Fin 2 → ℝ) (w : Fin 3 → ℝ) :
    diffDriveStep τ x u w 1 =
      x 1 + τ * (u 0 * Real.sinc (u 1 * τ / 2) * Real.sin (x 2 + u 1 * τ / 2)) + w 1 := rfl

/-- Heading angle coordinate update of `diffDriveStep`. -/
@[simp, grind =]
lemma diffDriveStep_apply_two (τ : ℝ) (x : Fin 3 → ℝ) (u : Fin 2 → ℝ) (w : Fin 3 → ℝ) :
    diffDriveStep τ x u w 2 = x 2 + τ * u 1 + w 2 := rfl

/-- Analytic derivative of `Real.sinc` at every real point $a \in \mathbb{R}$, equal to $0$ at
$a = 0$ and $(\cos a - \mathrm{sinc}(a)) / a$ for $a \neq 0$. -/
theorem hasDerivAt_sinc (a : ℝ) :
    HasDerivAt Real.sinc (if a = 0 then 0 else (Real.cos a - Real.sinc a) / a) a := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]
    have hd : DifferentiableAt ℝ Real.sinc 0 := by
      rw [Real.sinc_eq_dslope]
      exact (Real.analyticAt_sin.dslope 0).differentiableAt
    have h0eq : (-0 : ℝ) = 0 := neg_zero
    have hd0 : HasDerivAt Real.sinc (deriv Real.sinc (-0)) (-0) :=
      h0eq.symm ▸ hd.hasDerivAt
    have hneg : HasDerivAt (fun t : ℝ ↦ Real.sinc (-t)) (deriv Real.sinc (-0) * (-1)) 0 :=
      hd0.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    simp only [neg_zero, mul_neg, mul_one] at hneg
    have hev : Real.sinc =ᶠ[𝓝 (0 : ℝ)] fun t : ℝ ↦ Real.sinc (-t) :=
      Eventually.of_forall fun t ↦ (Real.sinc_neg t).symm
    have hderiv_eq : deriv Real.sinc 0 = -deriv Real.sinc 0 :=
      (hneg.congr_of_eventuallyEq hev).deriv
    have hzero : deriv Real.sinc 0 = 0 := by linarith
    have hhd : HasDerivAt Real.sinc (deriv Real.sinc 0) 0 := hd.hasDerivAt
    rwa [hzero] at hhd
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (ha h))]
    have hdiv : HasDerivAt (fun t : ℝ ↦ Real.sin t / t)
        ((Real.cos a * a - Real.sin a * 1) / a ^ 2) a :=
      (Real.hasDerivAt_sin a).div (hasDerivAt_id a) ha
    have heq : (Real.cos a * a - Real.sin a * 1) / a ^ 2 =
        (Real.cos a - Real.sinc a) / a := by
      rw [Real.sinc_of_ne_zero ha]
      field_simp
    rw [heq] at hdiv
    refine hdiv.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds ha] with t ht
    exact Real.sinc_of_ne_zero ht

/-- `Real.sinc` is differentiable everywhere on $\mathbb{R}$. -/
theorem differentiable_sinc : Differentiable ℝ Real.sinc :=
  fun a ↦ (hasDerivAt_sinc a).differentiableAt

/-- Analytic state Jacobian $E = \frac{\partial \mathbf{f}}{\partial \mathbf{x}}(\mathbf{x},
\mathbf{u}, \mathbf{w}) \in \mathbb{R}^{3 \times 3}$ of the differential-drive model. -/
noncomputable def diffDriveJacX (τ : ℝ) (x : Fin 3 → ℝ) (u : Fin 2 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let a := u 1 * τ / 2
  !![1, 0, -(τ * (u 0 * Real.sinc a * Real.sin (x 2 + a)));
     0, 1, τ * (u 0 * Real.sinc a * Real.cos (x 2 + a));
     0, 0, 1]

/-- Analytic control Jacobian $B = \frac{\partial \mathbf{f}}{\partial \mathbf{u}}(\mathbf{x},
\mathbf{u}, \mathbf{w}) \in \mathbb{R}^{3 \times 2}$ of the differential-drive model. -/
noncomputable def diffDriveJacU (τ : ℝ) (x : Fin 3 → ℝ) (u : Fin 2 → ℝ) :
    Matrix (Fin 3) (Fin 2) ℝ :=
  let a := u 1 * τ / 2
  let ds := if a = 0 then 0 else (Real.cos a - Real.sinc a) / a
  !![τ * (Real.sinc a * Real.cos (x 2 + a)),
       τ * u 0 * (τ / 2) * (ds * Real.cos (x 2 + a) - Real.sinc a * Real.sin (x 2 + a));
     τ * (Real.sinc a * Real.sin (x 2 + a)),
       τ * u 0 * (τ / 2) * (ds * Real.sin (x 2 + a) + Real.sinc a * Real.cos (x 2 + a));
     0, τ]

/-- Analytic process-noise Jacobian $D = \frac{\partial \mathbf{f}}{\partial \mathbf{w}}(\mathbf{x},
\mathbf{u}, \mathbf{w}) = I_3$ of the differential-drive model. -/
def diffDriveJacW : Matrix (Fin 3) (Fin 3) ℝ := 1

private lemma hasFDerivAt_proj3 (i : Fin 3) (x : Fin 3 → ℝ) :
    HasFDerivAt (fun z : Fin 3 → ℝ ↦ z i)
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) i) x :=
  (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) i).hasFDerivAt

private lemma hasFDerivAt_proj2 (i : Fin 2) (u : Fin 2 → ℝ) :
    HasFDerivAt (fun z : Fin 2 → ℝ ↦ z i)
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) i) u :=
  (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) i).hasFDerivAt

/-- Exact Fréchet derivative of `diffDriveStep` with respect to the robot state $\mathbf{x}$. -/
theorem hasFDerivAt_diffDriveStep_state (τ : ℝ) (x : Fin 3 → ℝ) (u : Fin 2 → ℝ)
    (w : Fin 3 → ℝ) :
    HasFDerivAt (fun x' ↦ diffDriveStep τ x' u w)
      (Matrix.mulVecLin (diffDriveJacX τ x u)).toContinuousLinearMap x := by
  have hcos := (Real.hasDerivAt_cos (x 2 + u 1 * τ / 2)).comp_hasFDerivAt x
    ((hasFDerivAt_proj3 2 x).add_const (u 1 * τ / 2))
  have hsin := (Real.hasDerivAt_sin (x 2 + u 1 * τ / 2)).comp_hasFDerivAt x
    ((hasFDerivAt_proj3 2 x).add_const (u 1 * τ / 2))
  have h0 := ((hasFDerivAt_proj3 0 x).add
    (hcos.const_mul (τ * (u 0 * Real.sinc (u 1 * τ / 2))))).add_const (w 0)
  have h1 := ((hasFDerivAt_proj3 1 x).add
    (hsin.const_mul (τ * (u 0 * Real.sinc (u 1 * τ / 2))))).add_const (w 1)
  have h2 := ((hasFDerivAt_proj3 2 x).add_const (τ * u 1)).add_const (w 2)
  have hL : (Matrix.mulVecLin (diffDriveJacX τ x u)).toContinuousLinearMap =
      ContinuousLinearMap.pi fun i : Fin 3 ↦
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) i).comp
          (Matrix.mulVecLin (diffDriveJacX τ x u)).toContinuousLinearMap := by
    ext dx i; rfl
  rw [hL, hasFDerivAt_pi]
  intro i
  fin_cases i
  · refine (h0.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
      simp [diffDriveStep]; ring)).congr_fderiv (ContinuousLinearMap.ext fun dx ↦ ?_)
    simp [diffDriveJacX, dotProduct, Fin.sum_univ_three]
    ring
  · refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
      simp [diffDriveStep]; ring)).congr_fderiv (ContinuousLinearMap.ext fun dx ↦ ?_)
    simp [diffDriveJacX, dotProduct, Fin.sum_univ_three]
    ring
  · refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
      simp [diffDriveStep])).congr_fderiv (ContinuousLinearMap.ext fun dx ↦ ?_)
    simp [diffDriveJacX, dotProduct, Fin.sum_univ_three]

/-- Exact Fréchet derivative of `diffDriveStep` with respect to the control input $\mathbf{u}$
at every point (including $\omega = 0$). -/
theorem hasFDerivAt_diffDriveStep_control (τ : ℝ) (x : Fin 3 → ℝ) (u : Fin 2 → ℝ)
    (w : Fin 3 → ℝ) :
    HasFDerivAt (fun u' ↦ diffDriveStep τ x u' w)
      (Matrix.mulVecLin (diffDriveJacU τ x u)).toContinuousLinearMap u := by
  set a := u 1 * τ / 2
  have ha : HasFDerivAt (fun u' : Fin 2 → ℝ ↦ u' 1 * τ / 2)
      ((τ / 2) • ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 1) u := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      ((hasFDerivAt_proj2 1 u).mul_const (τ / 2))
  have hsinc := (hasDerivAt_sinc a).comp_hasFDerivAt u ha
  have hang := ha.const_add (x 2)
  have hcos := (Real.hasDerivAt_cos (x 2 + a)).comp_hasFDerivAt u hang
  have hsin := (Real.hasDerivAt_sin (x 2 + a)).comp_hasFDerivAt u hang
  have h0 := ((((hasFDerivAt_proj2 0 u).mul hsinc).mul hcos).const_mul τ).const_add (x 0)
    |>.add_const (w 0)
  have h1 := ((((hasFDerivAt_proj2 0 u).mul hsinc).mul hsin).const_mul τ).const_add (x 1)
    |>.add_const (w 1)
  have h2 := (((hasFDerivAt_proj2 1 u).const_mul τ).const_add (x 2)).add_const (w 2)
  have hL : (Matrix.mulVecLin (diffDriveJacU τ x u)).toContinuousLinearMap =
      ContinuousLinearMap.pi fun i : Fin 3 ↦
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) i).comp
          (Matrix.mulVecLin (diffDriveJacU τ x u)).toContinuousLinearMap := by
    ext du i; rfl
  rw [hL, hasFDerivAt_pi]
  intro i
  fin_cases i
  · refine (h0.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
      simp [diffDriveStep])).congr_fderiv (ContinuousLinearMap.ext fun du ↦ ?_)
    simp [diffDriveJacU, dotProduct, Fin.sum_univ_two, a]
    split_ifs <;> simp <;> ring
  · refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
      simp [diffDriveStep])).congr_fderiv (ContinuousLinearMap.ext fun du ↦ ?_)
    simp [diffDriveJacU, dotProduct, Fin.sum_univ_two, a]
    split_ifs <;> simp <;> ring
  · refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
      simp [diffDriveStep])).congr_fderiv (ContinuousLinearMap.ext fun du ↦ ?_)
    simp [diffDriveJacU, dotProduct, Fin.sum_univ_two]

/-- Exact Fréchet derivative of `diffDriveStep` with respect to the process noise $\mathbf{w}$. -/
theorem hasFDerivAt_diffDriveStep_noise (τ : ℝ) (x : Fin 3 → ℝ) (u : Fin 2 → ℝ)
    (w : Fin 3 → ℝ) :
    HasFDerivAt (fun w' ↦ diffDriveStep τ x u w')
      (Matrix.mulVecLin diffDriveJacW).toContinuousLinearMap w := by
  have h0 := (hasFDerivAt_proj3 0 w).const_add
    (x 0 + τ * (u 0 * Real.sinc (u 1 * τ / 2) * Real.cos (x 2 + u 1 * τ / 2)))
  have h1 := (hasFDerivAt_proj3 1 w).const_add
    (x 1 + τ * (u 0 * Real.sinc (u 1 * τ / 2) * Real.sin (x 2 + u 1 * τ / 2)))
  have h2 := (hasFDerivAt_proj3 2 w).const_add (x 2 + τ * u 1)
  have hL : (Matrix.mulVecLin diffDriveJacW).toContinuousLinearMap =
      ContinuousLinearMap.pi fun i : Fin 3 ↦
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) i).comp
          (Matrix.mulVecLin diffDriveJacW).toContinuousLinearMap := by
    ext dw i; rfl
  rw [hL, hasFDerivAt_pi]
  intro i
  fin_cases i
  · refine h0.congr_fderiv (ContinuousLinearMap.ext fun dw ↦ ?_)
    simp [diffDriveJacW]
  · refine h1.congr_fderiv (ContinuousLinearMap.ext fun dw ↦ ?_)
    simp [diffDriveJacW]
  · refine h2.congr_fderiv (ContinuousLinearMap.ext fun dw ↦ ?_)
    simp [diffDriveJacW]

end DifferentialDriveKinematics

/-! ### Section 4.2: Planar rotation $R(\theta) \in SO(2)$, body frame, and FoV landmark set -/

section PlanarRotationAndBodyFrame

/-- Planar 2-D rotation matrix $R(\theta) \in SO(2)$. -/
noncomputable def rot2D (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, -Real.sin θ;
     Real.sin θ, Real.cos θ]

/-- Angular derivative $R'(\theta) = \frac{d}{d\theta} R(\theta)$ of the 2-D rotation matrix. -/
noncomputable def rot2DDeriv (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-Real.sin θ, -Real.cos θ;
     Real.cos θ, -Real.sin θ]

/-- Definitional equation for `rot2D`. -/
theorem rot2D_def (θ : ℝ) :
    rot2D θ = !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] := rfl

/-- Definitional equation for `rot2DDeriv`. -/
theorem rot2DDeriv_def (θ : ℝ) :
    rot2DDeriv θ = !![-Real.sin θ, -Real.cos θ; Real.cos θ, -Real.sin θ] := rfl

/-- Zero-angle rotation $R(0) = I_2$. -/
@[simp]
theorem rot2D_zero : rot2D 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot2D]

/-- Transpose identity $R(-\theta) = R(\theta)^\top$. -/
@[simp]
theorem rot2D_neg (θ : ℝ) : rot2D (-θ) = (rot2D θ)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot2D]

/-- Angle-addition group homomorphism $R(\theta_1 + \theta_2) = R(\theta_1) R(\theta_2)$. -/
theorem rot2D_add (θ₁ θ₂ : ℝ) : rot2D (θ₁ + θ₂) = rot2D θ₁ * rot2D θ₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot2D, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

/-- Orthogonality relation $R(\theta)^\top R(\theta) = I_2$. -/
@[simp]
theorem rot2D_transpose_mul_self (θ : ℝ) : (rot2D θ)ᵀ * rot2D θ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot2D, Matrix.mul_apply, Fin.sum_univ_two]
  · nlinarith [Real.sin_sq_add_cos_sq θ]
  · ring
  · ring
  · nlinarith [Real.sin_sq_add_cos_sq θ]

/-- Orthogonality relation $R(\theta) R(\theta)^\top = I_2$. -/
@[simp]
theorem rot2D_mul_transpose_self (θ : ℝ) : rot2D θ * (rot2D θ)ᵀ = 1 := by
  rw [← rot2D_neg, ← rot2D_add, add_neg_cancel, rot2D_zero]

/-- Unit determinant $\det R(\theta) = 1$. -/
@[simp]
theorem det_rot2D (θ : ℝ) : (rot2D θ).det = 1 := by
  simp only [rot2D, Matrix.det_fin_two_of]
  nlinarith [Real.sin_sq_add_cos_sq θ]

/-- Every 2-D rotation matrix $R(\theta)$ belongs to the special orthogonal group $SO(2)$. -/
theorem rot2D_mem_specialOrthogonalGroup (θ : ℝ) :
    rot2D θ ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  rw [rot2D_def, Matrix.of_mem_specialOrthogonalGroup_fin_two_iff]
  refine ⟨rfl, ?_, ?_⟩
  · simp
  · nlinarith [Real.sin_sq_add_cos_sq θ]

/-- Invertibility of $R(\theta)$. -/
theorem isUnit_rot2D (θ : ℝ) : IsUnit (rot2D θ) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [det_rot2D]; exact isUnit_one)

section RotDeriv

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

/-- Exact derivative $\frac{d}{d\theta} R(\theta) = R'(\theta)$. -/
theorem hasDerivAt_rot2D (θ : ℝ) : HasDerivAt rot2D (rot2DDeriv θ) θ := by
  let J : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
  have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos t • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      ((-Real.sin θ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) θ :=
    (Real.hasDerivAt_cos θ).smul_const (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin t • J) ((Real.cos θ) • J) θ :=
    (Real.hasDerivAt_sin θ).smul_const J
  have hsum := hcos.add hsin
  have hfun : ((fun t : ℝ ↦ Real.cos t • (1 : Matrix (Fin 2) (Fin 2) ℝ)) +
      fun t : ℝ ↦ Real.sin t • J) = rot2D := by
    ext t i j
    fin_cases i <;> fin_cases j <;> simp [rot2D, J]
  have hder : (-Real.sin θ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.cos θ • J =
      rot2DDeriv θ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rot2DDeriv, J]
  rwa [hfun, hder] at hsum

end RotDeriv

/-- Robot body-frame coordinates $\mathbf{q}(\mathbf{x}, \mathbf{y}^{(j)}) =
R(\theta)^\top (\mathbf{y}^{(j)} - \mathbf{p})$ of a landmark $\mathbf{y}^{(j)} \in \mathbb{R}^2$
relative to robot pose $\mathbf{x} = [p_x, p_y, \theta]^\top$. -/
noncomputable def bodyFrameCoord (x : Fin 3 → ℝ) (y : Fin 2 → ℝ) : Fin 2 → ℝ :=
  (rot2D (x 2))ᵀ *ᵥ (y - ![x 0, x 1])

/-- Definitional equation for `bodyFrameCoord`. -/
theorem bodyFrameCoord_def (x : Fin 3 → ℝ) (y : Fin 2 → ℝ) :
    bodyFrameCoord x y = (rot2D (x 2))ᵀ *ᵥ (y - ![x 0, x 1]) := rfl

/-- Jacobian $\frac{\partial \mathbf{q}}{\partial \mathbf{x}}(\mathbf{x}, \mathbf{y}) =
R'(\theta)^\top (\mathbf{y} - \mathbf{p}) \mathbf{e}_3^\top - R(\theta)^\top
[I_2\ \mathbf{0}_{2 \times 1}] \in \mathbb{R}^{2 \times 3}$ of body-frame coordinates with
respect to robot pose $\mathbf{x}$. -/
noncomputable def bodyFrameStateJac (x : Fin 3 → ℝ) (y : Fin 2 → ℝ) :
    Matrix (Fin 2) (Fin 3) ℝ :=
  let d := y - ![x 0, x 1]
  let rd := (rot2DDeriv (x 2))ᵀ *ᵥ d
  !![-Real.cos (x 2), -Real.sin (x 2), rd 0;
     Real.sin (x 2), -Real.cos (x 2), rd 1]

/-- Exact Fréchet derivative of $\mathbf{y} \mapsto \mathbf{q}(\mathbf{x}, \mathbf{y})$ is
$R(\theta)^\top$, matching $\bar{H}(\mathbf{x}_k, \mathbf{y}^{(j)}) = R(\theta_k)^\top$. -/
theorem hasFDerivAt_bodyFrameCoord_landmark (x : Fin 3 → ℝ) (y : Fin 2 → ℝ) :
    HasFDerivAt (fun y' ↦ bodyFrameCoord x y')
      (Matrix.mulVecLin (rot2D (x 2))ᵀ).toContinuousLinearMap y := by
  have hsub : HasFDerivAt (fun y' : Fin 2 → ℝ ↦ y' - ![x 0, x 1])
      (ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) y :=
    (hasFDerivAt_id y).sub_const _
  have hcomp := (Matrix.mulVecLin (rot2D (x 2))ᵀ).toContinuousLinearMap.hasFDerivAt.comp y hsub
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun dy ↦ ?_)
  simp

/-- Exact Fréchet derivative of $\mathbf{x} \mapsto \mathbf{q}(\mathbf{x}, \mathbf{y})$ with
respect to the robot pose $\mathbf{x}$. -/
theorem hasFDerivAt_bodyFrameCoord_state (x : Fin 3 → ℝ) (y : Fin 2 → ℝ) :
    HasFDerivAt (fun x' ↦ bodyFrameCoord x' y)
      (Matrix.mulVecLin (bodyFrameStateJac x y)).toContinuousLinearMap x := by
  have h0 := (hasFDerivAt_proj3 0 x).const_sub (y 0)
  have h1 := (hasFDerivAt_proj3 1 x).const_sub (y 1)
  have hcos := (Real.hasDerivAt_cos (x 2)).comp_hasFDerivAt x (hasFDerivAt_proj3 2 x)
  have hsin := (Real.hasDerivAt_sin (x 2)).comp_hasFDerivAt x (hasFDerivAt_proj3 2 x)
  have hc0 := (hcos.mul h0).add (hsin.mul h1)
  have hc1 := (hsin.neg.mul h0).add (hcos.mul h1)
  have hL : (Matrix.mulVecLin (bodyFrameStateJac x y)).toContinuousLinearMap =
      ContinuousLinearMap.pi fun i : Fin 2 ↦
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) i).comp
          (Matrix.mulVecLin (bodyFrameStateJac x y)).toContinuousLinearMap := by
    ext dx i; rfl
  rw [hL, hasFDerivAt_pi]
  intro i
  fin_cases i
  · refine (hc0.congr_of_eventuallyEq (Eventually.of_forall fun x' ↦ ?_)).congr_fderiv
      (ContinuousLinearMap.ext fun dx ↦ ?_)
    · simp [bodyFrameCoord, rot2D, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [bodyFrameStateJac, rot2DDeriv, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Fin.sum_univ_three]
      ring
  · refine (hc1.congr_of_eventuallyEq (Eventually.of_forall fun x' ↦ ?_)).congr_fderiv
      (ContinuousLinearMap.ext fun dx ↦ ?_)
    · simp [bodyFrameCoord, rot2D, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [bodyFrameStateJac, rot2DDeriv, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Fin.sum_univ_three]
      ring

/-- Index set $\mathcal{I}_{k, \mathcal{F}} = \{j \in \{0, \dots, n_l - 1\} \mid
\mathbf{q}(\mathbf{x}, \mathbf{y}^{(j)}) \in \mathcal{F}\}$ of landmarks lying within the
robot's field of view $\mathcal{F} \subset \mathbb{R}^2$. -/
def fovLandmarkSet {n_l : ℕ} (F : Set (Fin 2 → ℝ)) (x : Fin 3 → ℝ)
    (y : Fin n_l → Fin 2 → ℝ) : Set (Fin n_l) :=
  {j | bodyFrameCoord x (y j) ∈ F}

/-- Definitional equation for `fovLandmarkSet`. -/
theorem fovLandmarkSet_def {n_l : ℕ} (F : Set (Fin 2 → ℝ)) (x : Fin 3 → ℝ)
    (y : Fin n_l → Fin 2 → ℝ) :
    fovLandmarkSet F x y = {j | bodyFrameCoord x (y j) ∈ F} := rfl

/-- Membership characterization for `fovLandmarkSet`. -/
@[simp, grind =]
lemma mem_fovLandmarkSet {n_l : ℕ} (F : Set (Fin 2 → ℝ)) (x : Fin 3 → ℝ)
    (y : Fin n_l → Fin 2 → ℝ) (j : Fin n_l) :
    j ∈ fovLandmarkSet F x y ↔ bodyFrameCoord x (y j) ∈ F := Iff.rfl

end PlanarRotationAndBodyFrame

/-! ### Section 4.3: Signed distance, Gaussian CDF $\Phi_\kappa$, differentiable FoV, and
block-diagonal Riccati decoupling -/

section DifferentiableFoVAndBlockRiccati

/-- Canonical continuous linear equivalence identifying $\mathbb{R}^2$ (`Fin 2 → ℝ`) with
Euclidean 2-space `EuclideanSpace ℝ (Fin 2)` equipped with the $L^2$ norm. -/
noncomputable def toEuclid2 : (Fin 2 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv

/-- Signed distance function $d(\mathbf{q}, \mathcal{F})$ associated with a field-of-view set
$\mathcal{F} \subset \mathbb{R}^2$: negative of the Euclidean distance to $\partial\mathcal{F}$
for $\mathbf{q} \in \mathcal{F}$, and positive of the Euclidean distance to $\partial\mathcal{F}$
for $\mathbf{q} \notin \mathcal{F}$. -/
noncomputable def signedDist (F : Set (Fin 2 → ℝ)) (q : Fin 2 → ℝ) : ℝ :=
  let d := Metric.infDist (toEuclid2 q) (frontier (toEuclid2 '' F))
  @ite _ (q ∈ F) (Classical.propDecidable _) (-d) d

/-- Definitional equation for `signedDist`. -/
theorem signedDist_def (F : Set (Fin 2 → ℝ)) (q : Fin 2 → ℝ) [Decidable (q ∈ F)] :
    signedDist F q =
      let d := Metric.infDist (toEuclid2 q) (frontier (toEuclid2 '' F))
      if q ∈ F then -d else d := by
  dsimp only [signedDist]
  congr 1

/-- The absolute value of `signedDist F q` equals the Euclidean distance from `q` to the
boundary $\partial \mathcal{F}$. -/
theorem abs_signedDist (F : Set (Fin 2 → ℝ)) (q : Fin 2 → ℝ) :
    |signedDist F q| = Metric.infDist (toEuclid2 q) (frontier (toEuclid2 '' F)) := by
  classical
  rw [signedDist_def]
  dsimp only
  split_ifs
  · rw [abs_neg, abs_of_nonneg Metric.infDist_nonneg]
  · exact abs_of_nonneg Metric.infDist_nonneg

/-- For $\mathbf{q} \in \mathcal{F}$, the signed distance $d(\mathbf{q}, \mathcal{F})$ is
nonpositive. -/
theorem signedDist_nonpos_of_mem {F : Set (Fin 2 → ℝ)} {q : Fin 2 → ℝ} (hq : q ∈ F) :
    signedDist F q ≤ 0 := by
  classical
  rw [signedDist_def]
  dsimp only
  rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hq)]
  exact neg_nonpos.mpr Metric.infDist_nonneg

/-- For $\mathbf{q} \notin \mathcal{F}$, the signed distance $d(\mathbf{q}, \mathcal{F})$ is
nonnegative. -/
theorem signedDist_nonneg_of_notMem {F : Set (Fin 2 → ℝ)} {q : Fin 2 → ℝ} (hq : q ∉ F) :
    0 ≤ signedDist F q := by
  classical
  rw [signedDist_def]
  dsimp only
  rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hq h)]
  exact Metric.infDist_nonneg

/-- When $\partial \mathcal{F}$ is nonempty, $d(\mathbf{q}, \mathcal{F}) = 0$ if and only if
$\mathbf{q} \in \partial \mathcal{F}$. -/
theorem signedDist_eq_zero_iff_mem_frontier {F : Set (Fin 2 → ℝ)} {q : Fin 2 → ℝ}
    (hne : (frontier F).Nonempty) :
    signedDist F q = 0 ↔ q ∈ frontier F := by
  have himg : frontier (toEuclid2 '' F) = toEuclid2 '' frontier F :=
    (toEuclid2.toHomeomorph.image_frontier F).symm
  have hne' : (frontier (toEuclid2 '' F)).Nonempty := by
    rw [himg]; exact hne.image toEuclid2
  rw [← abs_eq_zero, abs_signedDist, ← isClosed_frontier.mem_iff_infDist_zero hne', himg,
    toEuclid2.injective.mem_set_image]

/-- When $\partial \mathcal{F}$ is nonempty, every interior point $\mathbf{q} \in
\mathrm{int}(\mathcal{F})$ has strictly negative signed distance
$d(\mathbf{q}, \mathcal{F}) < 0$. -/
theorem signedDist_neg_of_mem_interior {F : Set (Fin 2 → ℝ)} {q : Fin 2 → ℝ}
    (hne : (frontier F).Nonempty) (hq : q ∈ interior F) :
    signedDist F q < 0 := by
  have hle := signedDist_nonpos_of_mem (interior_subset hq)
  have hne0 : signedDist F q ≠ 0 := by
    rw [ne_eq, signedDist_eq_zero_iff_mem_frontier hne]
    exact fun hf ↦ hf.2 hq
  exact lt_of_le_of_ne hle hne0

/-- When $\partial \mathcal{F}$ is nonempty, every exterior point $\mathbf{q} \notin
\overline{\mathcal{F}}$ has strictly positive signed distance
$d(\mathbf{q}, \mathcal{F}) > 0$. -/
theorem signedDist_pos_of_notMem_closure {F : Set (Fin 2 → ℝ)} {q : Fin 2 → ℝ}
    (hne : (frontier F).Nonempty) (hq : q ∉ closure F) :
    0 < signedDist F q := by
  have hge := signedDist_nonneg_of_notMem fun h ↦ hq (subset_closure h)
  have hne0 : signedDist F q ≠ 0 := by
    rw [ne_eq, signedDist_eq_zero_iff_mem_frontier hne]
    exact fun hf ↦ hq hf.1
  exact lt_of_le_of_ne hge hne0.symm

/-- Shifted Gaussian cumulative distribution function $\Phi_\kappa(x) =
\frac{1}{2}[1 + \mathrm{erf}(x / (\sqrt{2}\,\kappa) - 2)]$ used to smooth the field-of-view
boundary. -/
noncomputable def gaussianCdf (κ x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (1 + TauCeti.Real.erf (x / (Real.sqrt 2 * κ) - 2))

/-- Definitional equation for `gaussianCdf`. -/
theorem gaussianCdf_def (κ x : ℝ) :
    gaussianCdf κ x =
      (1 / 2 : ℝ) * (1 + TauCeti.Real.erf (x / (Real.sqrt 2 * κ) - 2)) := rfl

/-- Strict positivity $\Phi_\kappa(x) > 0$. -/
theorem gaussianCdf_pos (κ x : ℝ) : 0 < gaussianCdf κ x := by
  rw [gaussianCdf_def]
  have h := TauCeti.Real.neg_one_lt_erf (x / (Real.sqrt 2 * κ) - 2)
  linarith

/-- Strict upper bound $\Phi_\kappa(x) < 1$. -/
theorem gaussianCdf_lt_one (κ x : ℝ) : gaussianCdf κ x < 1 := by
  rw [gaussianCdf_def]
  have h := TauCeti.Real.erf_lt_one (x / (Real.sqrt 2 * κ) - 2)
  linarith

/-- Strict positivity $1 - \Phi_\kappa(x) > 0$ of the FoV information weight. -/
theorem one_sub_gaussianCdf_pos (κ x : ℝ) : 0 < 1 - gaussianCdf κ x :=
  sub_pos.mpr (gaussianCdf_lt_one κ x)

/-- Strict upper bound $1 - \Phi_\kappa(x) < 1$ of the FoV information weight. -/
theorem one_sub_gaussianCdf_lt_one (κ x : ℝ) : 1 - gaussianCdf κ x < 1 :=
  sub_lt_self 1 (gaussianCdf_pos κ x)

/-- Strict monotonicity of $\Phi_\kappa$ for smoothing parameter $\kappa > 0$. -/
theorem strictMono_gaussianCdf {κ : ℝ} (hκ : 0 < κ) : StrictMono (gaussianCdf κ) := by
  intro x y hxy
  have hden : 0 < Real.sqrt 2 * κ := by positivity
  rw [gaussianCdf_def, gaussianCdf_def]
  have harg : x / (Real.sqrt 2 * κ) - 2 < y / (Real.sqrt 2 * κ) - 2 :=
    sub_lt_sub_right (div_lt_div_of_pos_right hxy hden) 2
  have herf := TauCeti.Real.strictMono_erf harg
  linarith

/-- Strict antitonicity of $x \mapsto 1 - \Phi_\kappa(x)$ for $\kappa > 0$. -/
theorem strictAnti_one_sub_gaussianCdf {κ : ℝ} (hκ : 0 < κ) :
    StrictAnti (fun x ↦ 1 - gaussianCdf κ x) :=
  fun _ _ hxy ↦ sub_lt_sub_left (strictMono_gaussianCdf hκ hxy) 1

/-- Analytic derivative of `gaussianCdf κ` for $\kappa > 0$. -/
theorem hasDerivAt_gaussianCdf {κ : ℝ} (hκ : 0 < κ) (x : ℝ) :
    HasDerivAt (gaussianCdf κ)
      ((1 / 2 : ℝ) * ((2 / Real.sqrt Real.pi *
        Real.exp (-(x / (Real.sqrt 2 * κ) - 2) ^ 2)) * (Real.sqrt 2 * κ)⁻¹)) x := by
  have hden : Real.sqrt 2 * κ ≠ 0 := by positivity
  have hlin : HasDerivAt (fun t : ℝ ↦ t / (Real.sqrt 2 * κ) - 2) (Real.sqrt 2 * κ)⁻¹ x := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id x).mul_const (Real.sqrt 2 * κ)⁻¹).sub_const 2
  have herf := (TauCeti.Real.hasDerivAt_erf (x / (Real.sqrt 2 * κ) - 2)).comp x hlin
  exact (herf.const_add 1).const_mul (1 / 2 : ℝ)

/-- Differentiability of `gaussianCdf κ` for $\kappa > 0$. -/
theorem differentiable_gaussianCdf {κ : ℝ} (hκ : 0 < κ) : Differentiable ℝ (gaussianCdf κ) :=
  fun x ↦ (hasDerivAt_gaussianCdf hκ x).differentiableAt

/-- Inside the FoV ($x \to -\infty$), the information weight $1 - \Phi_\kappa(x)$ tends to $1$. -/
theorem tendsto_one_sub_gaussianCdf_atBot {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun x ↦ 1 - gaussianCdf κ x) atBot (𝓝 1) := by
  have hden : 0 < Real.sqrt 2 * κ := by positivity
  have hlin : Tendsto (fun x : ℝ ↦ x / (Real.sqrt 2 * κ) - 2) atBot atBot :=
    (tendsto_id.atBot_div_const hden).atBot_add tendsto_const_nhds
  have herf := TauCeti.Real.tendsto_erf_atBot.comp hlin
  have hlim : Tendsto (fun x ↦ 1 - (1 / 2 : ℝ) *
      (1 + TauCeti.Real.erf (x / (Real.sqrt 2 * κ) - 2))) atBot
      (𝓝 (1 - (1 / 2 : ℝ) * (1 + (-1)))) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_const_nhds.add herf))
  norm_num at hlim
  exact hlim

/-- Far outside the FoV ($x \to +\infty$), the information weight $1 - \Phi_\kappa(x)$ tends to
$0$. -/
theorem tendsto_one_sub_gaussianCdf_atTop {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun x ↦ 1 - gaussianCdf κ x) atTop (𝓝 0) := by
  have hden : 0 < Real.sqrt 2 * κ := by positivity
  have hlin : Tendsto (fun x : ℝ ↦ x / (Real.sqrt 2 * κ) - 2) atTop atTop :=
    (tendsto_id.atTop_div_const hden).atTop_add tendsto_const_nhds
  have herf := TauCeti.Real.tendsto_erf_atTop.comp hlin
  have hlim : Tendsto (fun x ↦ 1 - (1 / 2 : ℝ) *
      (1 + TauCeti.Real.erf (x / (Real.sqrt 2 * κ) - 2))) atTop
      (𝓝 (1 - (1 / 2 : ℝ) * (1 + 1))) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_const_nhds.add herf))
  norm_num at hlim
  exact hlim

/-- Block-diagonal assembly $\mathrm{diag}(B_0, \dots, B_{n_l - 1}) \in
\mathbb{R}^{(n_l \times 2) \times (n_l \times 2)}$ of $n_l$ $2 \times 2$ blocks. -/
def blockDiag2 {n_l : ℕ} (B : Fin n_l → Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin n_l × Fin 2) (Fin n_l × Fin 2) ℝ :=
  Matrix.of fun ⟨j, i⟩ ⟨j', i'⟩ ↦ if j = j' then B j i i' else 0

/-- Definitional equation for `blockDiag2`. -/
theorem blockDiag2_def {n_l : ℕ} (B : Fin n_l → Matrix (Fin 2) (Fin 2) ℝ) :
    blockDiag2 B = Matrix.of fun ⟨j, i⟩ ⟨j', i'⟩ ↦ if j = j' then B j i i' else 0 := rfl

/-- Diagonal block evaluation of `blockDiag2`. -/
@[simp, grind =]
lemma blockDiag2_apply_eq {n_l : ℕ} (B : Fin n_l → Matrix (Fin 2) (Fin 2) ℝ)
    (j : Fin n_l) (i i' : Fin 2) :
    blockDiag2 B (j, i) (j, i') = B j i i' := by
  simp [blockDiag2_def]

/-- Off-diagonal block vanishing of `blockDiag2`. -/
lemma blockDiag2_apply_ne {n_l : ℕ} (B : Fin n_l → Matrix (Fin 2) (Fin 2) ℝ)
    {j j' : Fin n_l} (h : j ≠ j') (i i' : Fin 2) :
    blockDiag2 B (j, i) (j', i') = 0 := by
  simp [blockDiag2_def, h]

/-- Additivity of `blockDiag2`. -/
@[simp]
theorem blockDiag2_add {n_l : ℕ} (A B : Fin n_l → Matrix (Fin 2) (Fin 2) ℝ) :
    blockDiag2 (A + B) = blockDiag2 A + blockDiag2 B := by
  ext ⟨j, i⟩ ⟨j', i'⟩
  by_cases h : j = j'
  · subst h; simp
  · simp [blockDiag2_apply_ne _ h]

/-- Multiplicativity of `blockDiag2`. -/
@[simp]
theorem blockDiag2_mul {n_l : ℕ} (A B : Fin n_l → Matrix (Fin 2) (Fin 2) ℝ) :
    blockDiag2 (fun j ↦ A j * B j) = blockDiag2 A * blockDiag2 B := by
  ext ⟨j, i⟩ ⟨j', i'⟩
  simp only [blockDiag2_def, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases h : j = j'
  · subst h
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · intro hk; exact False.elim (hk (Finset.mem_univ j))
  · simp only [h, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hjk : j = k
    · subst hjk; simp [h]
    · simp [hjk]

/-- Transpose of `blockDiag2`. -/
@[simp]
theorem blockDiag2_transpose {n_l : ℕ} (B : Fin n_l → Matrix (Fin 2) (Fin 2) ℝ) :
    (blockDiag2 B)ᵀ = blockDiag2 (fun j ↦ (B j)ᵀ) := by
  ext ⟨j, i⟩ ⟨j', i'⟩
  by_cases h : j = j'
  · subst h; simp
  · simp [blockDiag2_apply_ne _ h, blockDiag2_apply_ne _ (Ne.symm h)]

/-- Identity block-diagonal matrix. -/
@[simp]
theorem blockDiag2_one {n_l : ℕ} :
    blockDiag2 (fun _ : Fin n_l ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 1 := by
  ext ⟨j, i⟩ ⟨j', i'⟩
  by_cases h : j = j'
  · subst h; simp [Matrix.one_apply]
  · simp [blockDiag2_apply_ne _ h, h]

/-- Inverse of a block-diagonal matrix with invertible blocks. -/
theorem blockDiag2_inv {n_l : ℕ} (B : Fin n_l → Matrix (Fin 2) (Fin 2) ℝ)
    (hB : ∀ j, IsUnit (B j)) :
    (blockDiag2 B)⁻¹ = blockDiag2 (fun j ↦ (B j)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [← blockDiag2_mul]
  have h1 : (fun j ↦ B j * (B j)⁻¹) = fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    funext fun j ↦ Matrix.mul_nonsing_inv (B j) ((Matrix.isUnit_iff_isUnit_det _).mp (hB j))
  rw [h1, blockDiag2_one]

/-- Trace of `blockDiag2` equals the sum of traces of its $2 \times 2$ blocks. -/
theorem trace_blockDiag2 {n_l : ℕ} (B : Fin n_l → Matrix (Fin 2) (Fin 2) ℝ) :
    (blockDiag2 B).trace = ∑ j : Fin n_l, (B j).trace := by
  simp [Matrix.trace, Matrix.diag, Fintype.sum_prod_type]

private lemma finsupp_quadForm_blockDiag2 {n_l : ℕ} (B : Fin n_l → Matrix (Fin 2) (Fin 2) ℝ)
    (v : Fin n_l × Fin 2 →₀ ℝ) (slice : Fin n_l → Fin 2 →₀ ℝ)
    (hslice : ∀ j i, slice j i = v (j, i)) :
    (v.sum fun p vp ↦ v.sum fun q vq ↦ star vp * blockDiag2 B p q * vq) =
      ∑ j : Fin n_l, (slice j).sum fun i xi ↦
        (slice j).sum fun i' xi' ↦ star xi * B j i i' * xi' := by
  rw [Finsupp.sum_fintype v _ (fun _ ↦ by simp)]
  have hinner : ∀ p : Fin n_l × Fin 2,
      (v.sum fun q vq ↦ star (v p) * blockDiag2 B p q * vq) =
        ∑ q : Fin n_l × Fin 2, star (v p) * blockDiag2 B p q * v q :=
    fun p ↦ Finsupp.sum_fintype v _ (fun _ ↦ by simp)
  simp_rw [hinner, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finsupp.sum_fintype (slice j) _ (fun _ ↦ by simp)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finsupp.sum_fintype (slice j) _ (fun _ ↦ by simp), Finset.sum_eq_single j]
  · simp [hslice]
  · intro j' _ hj'; simp [blockDiag2_apply_ne _ (Ne.symm hj')]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

/-- Positive definiteness of `blockDiag2 B` holds iff every $2 \times 2$ block $B_j$ is positive
definite. -/
theorem posDef_blockDiag2_iff {n_l : ℕ} (B : Fin n_l → Matrix (Fin 2) (Fin 2) ℝ) :
    (blockDiag2 B).PosDef ↔ ∀ j, (B j).PosDef := by
  constructor
  · intro hPD j
    have heq : B j = (blockDiag2 B).submatrix (fun i : Fin 2 ↦ (j, i))
        (fun i : Fin 2 ↦ (j, i)) :=
      ext fun i i' ↦ (blockDiag2_apply_eq B j i i').symm
    rw [heq]
    exact hPD.submatrix (fun _ _ h ↦ (Prod.mk.inj h).2)
  · intro hPD
    refine ⟨?_, fun v hv ↦ ?_⟩
    · ext ⟨j, i⟩ ⟨j', i'⟩
      by_cases h : j = j'
      · subst h
        have hsym := congrFun (congrFun (hPD j).isHermitian.eq i) i'
        simpa using hsym
      · simp [blockDiag2_apply_ne _ h, blockDiag2_apply_ne _ (Ne.symm h)]
    · let slice : Fin n_l → Fin 2 →₀ ℝ := fun j ↦
        Finsupp.onFinset Finset.univ (fun i ↦ v (j, i)) (fun _ _ ↦ Finset.mem_univ _)
      have hex : ∃ j, slice j ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hv
        ext ⟨j, i⟩
        exact congrFun (congrArg DFunLike.coe (hall j)) i
      obtain ⟨j₀, hj₀⟩ := hex
      rw [finsupp_quadForm_blockDiag2 B v slice (fun _ _ ↦ rfl)]
      exact Finset.sum_pos' (fun j _ ↦ (hPD j).posSemidef.2 (slice j))
        ⟨j₀, Finset.mem_univ j₀, (hPD j₀).2 hj₀⟩

/-- Positive semidefiniteness of `blockDiag2 B` holds iff every $2 \times 2$ block $B_j$ is
positive semidefinite. -/
theorem posSemidef_blockDiag2_iff {n_l : ℕ} (B : Fin n_l → Matrix (Fin 2) (Fin 2) ℝ) :
    (blockDiag2 B).PosSemidef ↔ ∀ j, (B j).PosSemidef := by
  constructor
  · intro hPSD j
    have heq : B j = (blockDiag2 B).submatrix (fun i : Fin 2 ↦ (j, i))
        (fun i : Fin 2 ↦ (j, i)) :=
      ext fun i i' ↦ (blockDiag2_apply_eq B j i i').symm
    rw [heq]
    exact hPSD.submatrix (fun i : Fin 2 ↦ (j, i))
  · intro hPSD
    refine ⟨?_, fun v ↦ ?_⟩
    · ext ⟨j, i⟩ ⟨j', i'⟩
      by_cases h : j = j'
      · subst h
        have hsym := congrFun (congrFun (hPSD j).isHermitian.eq i) i'
        simpa using hsym
      · simp [blockDiag2_apply_ne _ h, blockDiag2_apply_ne _ (Ne.symm h)]
    · let slice : Fin n_l → Fin 2 →₀ ℝ := fun j ↦
        Finsupp.onFinset Finset.univ (fun i ↦ v (j, i)) (fun _ _ ↦ Finset.mem_univ _)
      rw [finsupp_quadForm_blockDiag2 B v slice (fun _ _ ↦ rfl)]
      exact Finset.sum_nonneg fun j _ ↦ (hPSD j).2 (slice j)

/-- Differentiable FoV noise covariance $\bar{V}(\mathbf{x}, \mathbf{y}^{(j)}) =
(1 - \Phi_\kappa(d(\mathbf{q}(\mathbf{x}, \mathbf{y}^{(j)}), \mathcal{F})))^{-1}
\Gamma(\mathbf{x}, \mathbf{y}^{(j)})$ for a single landmark. -/
noncomputable def fovBlockCov (F : Set (Fin 2 → ℝ)) (κ : ℝ)
    (Γ : (Fin 3 → ℝ) → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (x : Fin 3 → ℝ) (yj : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 - gaussianCdf κ (signedDist F (bodyFrameCoord x yj)))⁻¹ • Γ x yj

/-- Full block-diagonal differentiable FoV noise covariance matrix $V(\mathbf{x})$. -/
noncomputable def fovCovMatrix {n_l : ℕ} (F : Set (Fin 2 → ℝ)) (κ : ℝ)
    (Γ : (Fin 3 → ℝ) → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (x : Fin 3 → ℝ) (y : Fin n_l → Fin 2 → ℝ) :
    Matrix (Fin n_l × Fin 2) (Fin n_l × Fin 2) ℝ :=
  blockDiag2 (fun j ↦ fovBlockCov F κ Γ x (y j))

/-- Single-landmark linearized observation matrix
$\bar{H}(\mathbf{x}, \mathbf{y}^{(j)}) = R(\theta)^\top$. -/
noncomputable def fovBlockObs (x : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (rot2D (x 2))ᵀ

/-- Full block-diagonal linearized observation matrix $H(\mathbf{x})$. -/
noncomputable def fovObsMatrix {n_l : ℕ} (x : Fin 3 → ℝ) :
    Matrix (Fin n_l × Fin 2) (Fin n_l × Fin 2) ℝ :=
  blockDiag2 (fun _ : Fin n_l ↦ fovBlockObs x)

/-- Single-landmark sensor information matrix
$\bar{M}(\mathbf{x}, \mathbf{y}^{(j)}) =
(1 - \Phi_\kappa(d(\mathbf{q}(\mathbf{x}, \mathbf{y}^{(j)}), \mathcal{F})))
R(\theta) \Gamma(\mathbf{x}, \mathbf{y}^{(j)})^{-1} R(\theta)^\top$. -/
noncomputable def fovBlockInfo (F : Set (Fin 2 → ℝ)) (κ : ℝ)
    (Γ : (Fin 3 → ℝ) → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (x : Fin 3 → ℝ) (yj : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 - gaussianCdf κ (signedDist F (bodyFrameCoord x yj))) •
    (rot2D (x 2) * (Γ x yj)⁻¹ * (rot2D (x 2))ᵀ)

/-- Full block-diagonal sensor information matrix $M(\mathbf{x})$. -/
noncomputable def fovInfoMatrix {n_l : ℕ} (F : Set (Fin 2 → ℝ)) (κ : ℝ)
    (Γ : (Fin 3 → ℝ) → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (x : Fin 3 → ℝ) (y : Fin n_l → Fin 2 → ℝ) :
    Matrix (Fin n_l × Fin 2) (Fin n_l × Fin 2) ℝ :=
  blockDiag2 (fun j ↦ fovBlockInfo F κ Γ x (y j))

private lemma inv_smul_matrix {n : Type*} [Fintype n] [DecidableEq n] {c : ℝ} (hc : c ≠ 0)
    (A : Matrix n n ℝ) :
    (c⁻¹ • A)⁻¹ = c • A⁻¹ := by
  by_cases hA : IsUnit A.det
  · refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul,
      Matrix.mul_nonsing_inv A hA]
  · have hA' : ¬ IsUnit (c⁻¹ • A).det := by
      rw [Matrix.det_smul]
      exact fun hu ↦ hA (isUnit_of_mul_isUnit_right hu)
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hA', Matrix.nonsing_inv_apply_not_isUnit _ hA,
      smul_zero]

/-- Block-level identity $\bar{H}^\top \bar{V}^{-1} \bar{H} = \bar{M}$. -/
theorem fovBlockInfo_eq_sensorInfo (F : Set (Fin 2 → ℝ)) (κ : ℝ)
    (Γ : (Fin 3 → ℝ) → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (x : Fin 3 → ℝ) (yj : Fin 2 → ℝ) :
    (fovBlockObs x)ᵀ * (fovBlockCov F κ Γ x yj)⁻¹ * fovBlockObs x =
      fovBlockInfo F κ Γ x yj := by
  have hc : 1 - gaussianCdf κ (signedDist F (bodyFrameCoord x yj)) ≠ 0 :=
    (one_sub_gaussianCdf_pos _ _).ne'
  rw [fovBlockObs, fovBlockCov, fovBlockInfo, Matrix.transpose_transpose,
    inv_smul_matrix hc, Matrix.mul_smul, Matrix.smul_mul]

/-- Full matrix identity $H(\mathbf{x})^\top V(\mathbf{x})^{-1} H(\mathbf{x}) =
M(\mathbf{x})$ when each sensor noise covariance $\Gamma(\mathbf{x}, \mathbf{y}^{(j)})$ is
invertible. -/
theorem fovInfoMatrix_eq_sensorInfo {n_l : ℕ} (F : Set (Fin 2 → ℝ)) (κ : ℝ)
    (Γ : (Fin 3 → ℝ) → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (x : Fin 3 → ℝ) (y : Fin n_l → Fin 2 → ℝ)
    (hΓ : ∀ j, IsUnit (Γ x (y j))) :
    (fovObsMatrix x)ᵀ * (fovCovMatrix F κ Γ x y)⁻¹ * fovObsMatrix x =
      fovInfoMatrix F κ Γ x y := by
  have hcov : ∀ j, IsUnit (fovBlockCov F κ Γ x (y j)) := by
    intro j
    rw [Matrix.isUnit_iff_isUnit_det, fovBlockCov, Matrix.det_smul, Fintype.card_fin]
    have hc : IsUnit ((1 - gaussianCdf κ (signedDist F (bodyFrameCoord x (y j))))⁻¹ ^ 2) :=
      Ne.isUnit (pow_ne_zero 2 (inv_ne_zero (one_sub_gaussianCdf_pos _ _).ne'))
    exact hc.mul ((Matrix.isUnit_iff_isUnit_det _).mp (hΓ j))
  rw [fovObsMatrix, fovCovMatrix, fovInfoMatrix, blockDiag2_transpose,
    blockDiag2_inv _ hcov, ← blockDiag2_mul, ← blockDiag2_mul]
  congr 1
  ext j i i'
  exact congrFun (congrFun (fovBlockInfo_eq_sensorInfo F κ Γ x (y j)) i) i'

/-- Symmetry of `fovBlockInfo` when $\Gamma(\mathbf{x}, \mathbf{y}^{(j)})$ is symmetric. -/
theorem isSymm_fovBlockInfo (F : Set (Fin 2 → ℝ)) (κ : ℝ)
    (Γ : (Fin 3 → ℝ) → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (x : Fin 3 → ℝ) (yj : Fin 2 → ℝ) (hΓ : (Γ x yj).IsSymm) :
    (fovBlockInfo F κ Γ x yj).IsSymm := by
  rw [← fovBlockInfo_eq_sensorInfo]
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hV : (fovBlockCov F κ Γ x yj).IsSymm := by
    rw [fovBlockCov, Matrix.IsSymm, Matrix.transpose_smul, hΓ.eq]
  rw [hV.inv.eq, Matrix.mul_assoc]

/-- Positive semidefiniteness of `fovBlockInfo` when $\Gamma(\mathbf{x}, \mathbf{y}^{(j)})$ is
positive definite. -/
theorem posSemidef_fovBlockInfo (F : Set (Fin 2 → ℝ)) (κ : ℝ)
    (Γ : (Fin 3 → ℝ) → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (x : Fin 3 → ℝ) (yj : Fin 2 → ℝ) (hΓ : (Γ x yj).PosDef) :
    (fovBlockInfo F κ Γ x yj).PosSemidef := by
  have hconj : (rot2D (x 2) * (Γ x yj)⁻¹ * (rot2D (x 2))ᵀ).PosSemidef := by
    have ht : rot2D (x 2) = ((rot2D (x 2))ᵀ)ᴴ := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
    rw [ht]
    exact hΓ.inv.posSemidef.conjTranspose_mul_mul_same (rot2D (x 2))ᵀ
  have hc : 0 ≤ 1 - gaussianCdf κ (signedDist F (bodyFrameCoord x yj)) :=
    (one_sub_gaussianCdf_pos _ _).le
  refine ⟨?_, fun v ↦ ?_⟩
  · ext i i'
    have hsym := congrFun (congrFun hconj.isHermitian.eq i) i'
    simp only [fovBlockInfo, Matrix.conjTranspose_apply, Matrix.smul_apply, star_trivial,
      smul_eq_mul] at hsym ⊢
    rw [hsym]
  · simp only [fovBlockInfo, Matrix.smul_apply, smul_eq_mul]
    have hsum :
        (v.sum fun i xi ↦ v.sum fun j xj ↦
          star xi * ((1 - gaussianCdf κ (signedDist F (bodyFrameCoord x yj))) *
            (rot2D (x 2) * (Γ x yj)⁻¹ * (rot2D (x 2))ᵀ) i j) * xj) =
          (1 - gaussianCdf κ (signedDist F (bodyFrameCoord x yj))) *
            (v.sum fun i xi ↦ v.sum fun j xj ↦
              star xi * (rot2D (x 2) * (Γ x yj)⁻¹ * (rot2D (x 2))ᵀ) i j * xj) := by
      simp_rw [Finsupp.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum]
    exact mul_nonneg hc (hconj.2 v)

/-- Positive semidefiniteness of the full sensor information matrix `fovInfoMatrix`. -/
theorem posSemidef_fovInfoMatrix {n_l : ℕ} (F : Set (Fin 2 → ℝ)) (κ : ℝ)
    (Γ : (Fin 3 → ℝ) → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (x : Fin 3 → ℝ) (y : Fin n_l → Fin 2 → ℝ)
    (hΓ : ∀ j, (Γ x (y j)).PosDef) :
    (fovInfoMatrix F κ Γ x y).PosSemidef :=
  (posSemidef_blockDiag2_iff _).mpr fun j ↦ posSemidef_fovBlockInfo F κ Γ x (y j) (hΓ j)

/-- Block-diagonal posterior covariance decoupling: for static landmarks ($A = I$, $\Xi = 0$),
inverting $(\mathrm{diag}(\Sigma_k^{(j)})^{-1} + M(\mathbf{x}_{k+1}))$ decouples into
independent $2 \times 2$ Riccati updates on each landmark covariance block. -/
theorem inv_add_fovInfoMatrix_blockDiag2 {n_l : ℕ} (F : Set (Fin 2 → ℝ)) (κ : ℝ)
    (Γ : (Fin 3 → ℝ) → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (x : Fin 3 → ℝ) (y : Fin n_l → Fin 2 → ℝ)
    (S_k : Fin n_l → Matrix (Fin 2) (Fin 2) ℝ)
    (hS : ∀ j, (S_k j).PosDef) (hΓ : ∀ j, (Γ x (y j)).PosDef) :
    ((blockDiag2 S_k)⁻¹ + fovInfoMatrix F κ Γ x y)⁻¹ =
      blockDiag2 (fun j ↦ ((S_k j)⁻¹ + fovBlockInfo F κ Γ x (y j))⁻¹) := by
  have hS_unit : ∀ j, IsUnit (S_k j) := fun j ↦ (hS j).isUnit
  have hpost : ∀ j, IsUnit ((S_k j)⁻¹ + fovBlockInfo F κ Γ x (y j)) := fun j ↦
    ((hS j).inv.add_posSemidef (posSemidef_fovBlockInfo F κ Γ x (y j) (hΓ j))).isUnit
  rw [blockDiag2_inv S_k hS_unit, fovInfoMatrix, ← blockDiag2_add]
  exact blockDiag2_inv _ hpost

/-- Flattening a block-diagonal $2 \times 2$ matrix from `Fin n_l × Fin 2` to `Fin (n_l * 2)`
for direct specialization of `covRiccatiStep`. -/
def reindexBlockDiag2 {n_l : ℕ} (B : Fin n_l → Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin (n_l * 2)) (Fin (n_l * 2)) ℝ :=
  (blockDiag2 B).submatrix finProdFinEquiv.symm finProdFinEquiv.symm

/-- Exact decoupling of `covRiccatiStep 1 0` under static landmark dynamics ($A = I_{2 n_l}$,
$\Xi_k = 0$) and differentiable field of view: $\Sigma_{k+1} =
\mathrm{diag}(\Sigma_{k+1}^{(1)}, \dots, \Sigma_{k+1}^{(n_l)})$ where
$\Sigma_{k+1}^{(j)} = ((\Sigma_k^{(j)})^{-1} + \bar{M}(\mathbf{x}_{k+1},
\hat{\mathbf{y}}^{(j)}))^{-1}$. -/
theorem covRiccatiStep_blockDiag2 {n_l : ℕ} (F : Set (Fin 2 → ℝ)) (κ : ℝ)
    (Γ : (Fin 3 → ℝ) → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (x : Fin 3 → ℝ) (y : Fin n_l → Fin 2 → ℝ)
    (S_k : Fin n_l → Matrix (Fin 2) (Fin 2) ℝ)
    (hS : ∀ j, (S_k j).PosDef) (hΓ : ∀ j, (Γ x (y j)).PosDef) :
    covRiccatiStep 1 0
        (reindexBlockDiag2 S_k)
        (reindexBlockDiag2 (fun j ↦ fovBlockInfo F κ Γ x (y j))) =
      reindexBlockDiag2 (fun j ↦ covRiccatiStep 1 0 (S_k j) (fovBlockInfo F κ Γ x (y j))) := by
  have h1 : ∀ M : Matrix (Fin (n_l * 2)) (Fin (n_l * 2)) ℝ,
      covRiccatiStep 1 0 (reindexBlockDiag2 S_k) M = ((reindexBlockDiag2 S_k)⁻¹ + M)⁻¹ := by
    intro M
    simp [covRiccatiStep_def]
  rw [h1]
  have hinv_reidx : ∀ A : Matrix (Fin n_l × Fin 2) (Fin n_l × Fin 2) ℝ,
      (A.submatrix finProdFinEquiv.symm finProdFinEquiv.symm)⁻¹ =
        A⁻¹.submatrix finProdFinEquiv.symm finProdFinEquiv.symm :=
    fun A ↦ Matrix.inv_submatrix_equiv A finProdFinEquiv.symm finProdFinEquiv.symm
  have hsub :
      (blockDiag2 S_k)⁻¹.submatrix finProdFinEquiv.symm finProdFinEquiv.symm +
        (blockDiag2 fun j ↦ fovBlockInfo F κ Γ x (y j)).submatrix
          finProdFinEquiv.symm finProdFinEquiv.symm =
      ((blockDiag2 S_k)⁻¹ + blockDiag2 fun j ↦ fovBlockInfo F κ Γ x (y j)).submatrix
        finProdFinEquiv.symm finProdFinEquiv.symm :=
    (congrFun₂ (Matrix.submatrix_add _ _) finProdFinEquiv.symm finProdFinEquiv.symm).symm
  rw [reindexBlockDiag2, reindexBlockDiag2, reindexBlockDiag2, hinv_reidx, hsub, hinv_reidx]
  congr 1
  rw [← fovInfoMatrix, inv_add_fovInfoMatrix_blockDiag2 F κ Γ x y S_k hS hΓ]
  congr 1
  ext j
  simp

/-- Positive definiteness preservation along the decoupled block-diagonal Riccati update. -/
theorem posDef_covRiccatiStep_blockDiag2 {n_l : ℕ} (F : Set (Fin 2 → ℝ)) (κ : ℝ)
    (Γ : (Fin 3 → ℝ) → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (x : Fin 3 → ℝ) (y : Fin n_l → Fin 2 → ℝ)
    (S_k : Fin n_l → Matrix (Fin 2) (Fin 2) ℝ)
    (hS : ∀ j, (S_k j).PosDef) (hΓ : ∀ j, (Γ x (y j)).PosDef) :
    (blockDiag2 (fun j ↦ ((S_k j)⁻¹ + fovBlockInfo F κ Γ x (y j))⁻¹)).PosDef := by
  rw [posDef_blockDiag2_iff]
  intro j
  exact ((hS j).inv.add_posSemidef (posSemidef_fovBlockInfo F κ Γ x (y j) (hΓ j))).inv

end DifferentiableFoVAndBlockRiccati

/-! ### Sections 4.4–4.6: Block vectorization `vecbl`, trace gradient, and EKF-SLAM -/

section BlockVectorizationAndEKF

/-- 3-vector parameterization $[\Sigma_{0,0}, \Sigma_{0,1}, \Sigma_{1,1}]^\top \in \mathbb{R}^3$
of a symmetric $2 \times 2$ covariance block. -/
def vec2Symm (S : Matrix (Fin 2) (Fin 2) ℝ) : Fin 3 → ℝ :=
  ![S 0 0, S 0 1, S 1 1]

/-- Symmetric $2 \times 2$ matrix reconstruction from a 3-vector $[v_0, v_1, v_2]^\top$. -/
def unvec2Symm (v : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![v 0, v 1;
     v 1, v 2]

/-- Symmetry of `unvec2Symm v`. -/
theorem isSymm_unvec2Symm (v : Fin 3 → ℝ) : (unvec2Symm v).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Left-inverse property `unvec2Symm (vec2Symm S) = S` for symmetric $2 \times 2$ matrices. -/
theorem unvec2Symm_vec2Symm {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.IsSymm) :
    unvec2Symm (vec2Symm S) = S := by
  ext i j
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · exact congrFun (congrFun hS.eq 1) 0
  · rfl

/-- Right-inverse property `vec2Symm (unvec2Symm v) = v`. -/
@[simp]
theorem vec2Symm_unvec2Symm (v : Fin 3 → ℝ) : vec2Symm (unvec2Symm v) = v := by
  ext i
  fin_cases i <;> rfl

/-- Block vectorization operator $\mathrm{vecbl}(\Sigma) \in \mathbb{R}^{n_l \times 3}$ mapping a
family of $n_l$ $2 \times 2$ landmark covariance blocks to their stacked 3-vector
representations. -/
def vecbl {n_l : ℕ} (covBlocks : Fin n_l → Matrix (Fin 2) (Fin 2) ℝ) : Fin n_l × Fin 3 → ℝ :=
  fun p ↦ vec2Symm (covBlocks p.1) p.2

/-- Inverse block reconstruction mapping $\boldsymbol{\sigma} \in \mathbb{R}^{n_l \times 3}$
to $n_l$ symmetric $2 \times 2$ blocks. -/
def unvecbl {n_l : ℕ} (σ : Fin n_l × Fin 3 → ℝ) : Fin n_l → Matrix (Fin 2) (Fin 2) ℝ :=
  fun j ↦ unvec2Symm (fun i ↦ σ (j, i))

/-- Symmetry of every reconstructed $2 \times 2$ block in `unvecbl σ`. -/
theorem isSymm_unvecbl {n_l : ℕ} (σ : Fin n_l × Fin 3 → ℝ) (j : Fin n_l) :
    (unvecbl σ j).IsSymm :=
  isSymm_unvec2Symm _

/-- Left-inverse property `unvecbl (vecbl covBlocks) = covBlocks` for symmetric blocks. -/
theorem unvecbl_vecbl {n_l : ℕ} {covBlocks : Fin n_l → Matrix (Fin 2) (Fin 2) ℝ}
    (hS : ∀ j, (covBlocks j).IsSymm) :
    unvecbl (vecbl covBlocks) = covBlocks := by
  ext j i i'
  exact congrFun (congrFun (unvec2Symm_vec2Symm (hS j)) i) i'

/-- Right-inverse property `vecbl (unvecbl σ) = σ`. -/
@[simp]
theorem vecbl_unvecbl {n_l : ℕ} (σ : Fin n_l × Fin 3 → ℝ) :
    vecbl (unvecbl σ) = σ := by
  ext ⟨j, i⟩
  exact congrFun (vec2Symm_unvec2Symm (fun k ↦ σ (j, k))) i

/-- Single-landmark trace cost gradient vector $\boldsymbol{\eta} = [1, 0, 1]^\top \in
\mathbb{R}^3$. -/
def traceCostGradBlock : Fin 3 → ℝ := ![1, 0, 1]

/-- Stacked trace cost gradient $\bar{\mathbf{b}}_k = [\boldsymbol{\eta}^\top, \dots,
\boldsymbol{\eta}^\top]^\top \in \mathbb{R}^{n_l \times 3}$. -/
def traceCostGrad (n_l : ℕ) : Fin n_l × Fin 3 → ℝ :=
  fun p ↦ traceCostGradBlock p.2

/-- Exact linear representation of the block-diagonal covariance trace:
$\mathrm{tr}(\mathrm{diag}(\Sigma^{(1)}, \dots, \Sigma^{(n_l)})) =
\bar{\mathbf{b}}_k^\top \mathrm{vecbl}(\Sigma) =
\sum_{j=0}^{n_l - 1} (\sigma_0^{(j)} + \sigma_2^{(j)})$. -/
theorem trace_blockDiag2_eq_dotProduct_vecbl {n_l : ℕ}
    (covBlocks : Fin n_l → Matrix (Fin 2) (Fin 2) ℝ) :
    (blockDiag2 covBlocks).trace = dotProduct (traceCostGrad n_l) (vecbl covBlocks) := by
  rw [trace_blockDiag2]
  simp [Matrix.trace, Matrix.diag, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three,
    Fin.sum_univ_two, traceCostGrad, traceCostGradBlock, vecbl, vec2Symm]

/-- Exact Fréchet derivative of the trace objective
$\boldsymbol{\sigma} \mapsto \mathrm{tr}(\mathrm{diag}(\mathrm{unvecbl}(\boldsymbol{\sigma})))$
is the constant linear functional $\delta\boldsymbol{\sigma} \mapsto
\bar{\mathbf{b}}_k^\top \delta\boldsymbol{\sigma}$ (so $C_k = 0$ and
$\bar{\mathbf{b}}_k = [\boldsymbol{\eta}^\top, \dots, \boldsymbol{\eta}^\top]^\top$). -/
theorem hasFDerivAt_trace_unvecbl {n_l : ℕ} (σ : Fin n_l × Fin 3 → ℝ) :
    HasFDerivAt (fun σ' : Fin n_l × Fin 3 → ℝ ↦ (blockDiag2 (unvecbl σ')).trace)
      (LinearMap.toContinuousLinearMap
        { toFun := fun δ ↦ dotProduct (traceCostGrad n_l) δ
          map_add' := fun δ₁ δ₂ ↦ dotProduct_add (traceCostGrad n_l) δ₁ δ₂
          map_smul' := fun (c : ℝ) δ ↦ by
            rw [RingHom.id_apply, dotProduct_smul] }) σ := by
  have heq : (fun σ' : Fin n_l × Fin 3 → ℝ ↦ (blockDiag2 (unvecbl σ')).trace) =
      fun σ' ↦ dotProduct (traceCostGrad n_l) σ' := by
    ext σ'
    rw [trace_blockDiag2_eq_dotProduct_vecbl, vecbl_unvecbl]
  rw [heq]
  exact (LinearMap.toContinuousLinearMap
    { toFun := fun δ ↦ dotProduct (traceCostGrad n_l) δ
      map_add' := fun δ₁ δ₂ ↦ dotProduct_add (traceCostGrad n_l) δ₁ δ₂
      map_smul' := fun (c : ℝ) δ ↦ by
        rw [RingHom.id_apply, dotProduct_smul] }).hasFDerivAt

/-- Predicted landmark measurement stack $\mathbf{h}(\hat{\mathbf{x}}, \hat{\mathbf{y}}) =
[\mathbf{q}(\hat{\mathbf{x}}, \hat{\mathbf{y}}^{(0)}), \dots,
\mathbf{q}(\hat{\mathbf{x}}, \hat{\mathbf{y}}^{(n_l - 1)})]$ in robot body-frame coordinates. -/
noncomputable def slamPredMeas {n_l : ℕ} (x : Fin 3 → ℝ) (y : Fin n_l → Fin 2 → ℝ) :
    Fin n_l → Fin 2 → ℝ :=
  fun j ↦ bodyFrameCoord x (y j)

/-- Reconstructed full measurement vector $\mathbf{z}_k \in \mathbb{R}^{n_l \times 2}$ in
EKF-SLAM: uses the actual sensor measurement $\mathbf{z}_{\mathrm{obs}}^{(j)}$ when
$j \in \mathcal{I}_{k, \mathcal{F}}$, and substitutes the predicted body-frame coordinate
$\mathbf{q}(\hat{\mathbf{x}}_k^-, \hat{\mathbf{y}}_{k-1}^{(j)})$ outside the field of view. -/
noncomputable def reconstructedSlamMeas {n_l : ℕ} (F : Set (Fin 2 → ℝ))
    (x_gate : Fin 3 → ℝ) (y_gate : Fin n_l → Fin 2 → ℝ)
    (x_pred : Fin 3 → ℝ) (y_est : Fin n_l → Fin 2 → ℝ)
    (z_obs : Fin n_l → Fin 2 → ℝ) : Fin n_l → Fin 2 → ℝ :=
  fun j ↦
    @ite _ (j ∈ fovLandmarkSet F x_gate y_gate) (Classical.propDecidable _)
      (z_obs j)
      (bodyFrameCoord x_pred (y_est j))

/-- Innovation-zeroing property outside the field of view: for every landmark index
$j \notin \mathcal{I}_{k, \mathcal{F}}$, the $j$-th block of the EKF innovation
$\mathbf{z}_k - \mathbf{h}(\hat{\mathbf{x}}_k^-, \hat{\mathbf{y}}_{k-1})$ vanishes identically. -/
theorem reconstructedSlamInnovation_eq_zero_of_notMem {n_l : ℕ} (F : Set (Fin 2 → ℝ))
    (x_gate : Fin 3 → ℝ) (y_gate : Fin n_l → Fin 2 → ℝ)
    (x_pred : Fin 3 → ℝ) (y_est : Fin n_l → Fin 2 → ℝ)
    (z_obs : Fin n_l → Fin 2 → ℝ) {j : Fin n_l}
    (hj : j ∉ fovLandmarkSet F x_gate y_gate) :
    (reconstructedSlamMeas F x_gate y_gate x_pred y_est z_obs -
      slamPredMeas x_pred y_est) j = 0 := by
  classical
  simp [reconstructedSlamMeas, slamPredMeas, hj]

/-- Inside the field of view ($j \in \mathcal{I}_{k, \mathcal{F}}$), the $j$-th EKF innovation
block equals $\mathbf{z}_{\mathrm{obs}}^{(j)} -
\mathbf{q}(\hat{\mathbf{x}}_k^-, \hat{\mathbf{y}}_{k-1}^{(j)})$. -/
theorem reconstructedSlamInnovation_of_mem {n_l : ℕ} (F : Set (Fin 2 → ℝ))
    (x_gate : Fin 3 → ℝ) (y_gate : Fin n_l → Fin 2 → ℝ)
    (x_pred : Fin 3 → ℝ) (y_est : Fin n_l → Fin 2 → ℝ)
    (z_obs : Fin n_l → Fin 2 → ℝ) {j : Fin n_l}
    (hj : j ∈ fovLandmarkSet F x_gate y_gate) :
    (reconstructedSlamMeas F x_gate y_gate x_pred y_est z_obs -
      slamPredMeas x_pred y_est) j = z_obs j - bodyFrameCoord x_pred (y_est j) := by
  classical
  simp [reconstructedSlamMeas, slamPredMeas, hj]

end BlockVectorizationAndEKF

end Papers.arxiv_2110_07546

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Negin Musavi, Ziyao Guo, Geir E. Dullerud,
   Yingying Li, "Finite Sample Identification of Analytic Nonlinear Systems", arXiv:2608.29908
   (v1), https://arxiv.org/abs/2608.29908. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_29908.ProblemFormulation

import PaperLib.Analysis.Analytic.TaylorHadamard
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Quadrotor and GELU Neural Network LPN System Examples

This module formalizes the 13-state discretized quadrotor (drone) system and single-hidden-layer
Gaussian Error Linear Unit (GELU) neural network feature systems as linearly parameterized
nonlinear (LPN) models from Negin Musavi, Ziyao Guo, Geir E. Dullerud, and Yingying Li, *Finite
Sample Identification of Analytic Nonlinear Systems* (`arXiv:2608.29908v1`), verified under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2608.29908».quadrotorRotationMatrix`,
  `Papers.«arxiv-2608.29908».quadrotorOmegaMatrix`,
  `Papers.«arxiv-2608.29908».quadrotorPhysicalParams`,
  `Papers.«arxiv-2608.29908».quadrotorFeatures`,
  `Papers.«arxiv-2608.29908».hasRealAnalyticFeatures_quadrotorFeatures`,
  `Papers.«arxiv-2608.29908».linearIndependent_quadrotorFeatures`,
  `Papers.«arxiv-2608.29908».quadrotorLPNSystem`: 13-state, 4-input Euler-discretized quadrotor
  dynamics around hover with cubic real-analytic linearly independent features.
* `Papers.«arxiv-2608.29908».gelu`,
  `Papers.«arxiv-2608.29908».analyticOnNhd_gelu`,
  `Papers.«arxiv-2608.29908».geluLayerFeatures`,
  `Papers.«arxiv-2608.29908».hasRealAnalyticFeatures_geluLayerFeatures`,
  `Papers.«arxiv-2608.29908».geluLPNSystem`,
  `Papers.«arxiv-2608.29908».geluCoordLPNSystem`: real-analyticity of the GELU activation function
  and LPN neural network feature systems with adapted output weights.

## Source correspondence

* Section 2 (`Problem_Formulation.tex:83-111`): Example 2 (`\label{ex:quadrotor}`) and Example 3
  (`\label{ex:neural network}`).
* Section 6 (`Numerical_Examples.tex:23-48`): 7-parameter quadrotor parameterization.
-/

public section
noncomputable section

open MeasureTheory Filter Set
open scoped Matrix

namespace Papers.arxiv_2608_29908

/-! ### 1. Example 2: Discretized Quadrotor (Drone) LPN System -/

section Quadrotor

/-- Quaternion rotation matrix $Q(q) \in \mathbb{R}^{3 \times 3}$ mapping body-frame forces to the
inertial frame for a quaternion $q = (q_0, q_1, q_2, q_3)^\intercal$. -/
def quadrotorRotationMatrix (q : Fin 4 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![
    ![q 0 ^ 2 + q 1 ^ 2 - q 2 ^ 2 - q 3 ^ 2, 2 * (q 1 * q 2 - q 0 * q 3),
      2 * (q 1 * q 3 + q 0 * q 2)],
    ![2 * (q 1 * q 2 + q 0 * q 3), q 0 ^ 2 - q 1 ^ 2 + q 2 ^ 2 - q 3 ^ 2,
      2 * (q 2 * q 3 - q 0 * q 1)],
    ![2 * (q 1 * q 3 - q 0 * q 2), 2 * (q 2 * q 3 + q 0 * q 1),
      q 0 ^ 2 - q 1 ^ 2 - q 2 ^ 2 + q 3 ^ 2]]

/-- Definitional unfolding of `quadrotorRotationMatrix`. -/
theorem quadrotorRotationMatrix_def (q : Fin 4 → ℝ) :
    quadrotorRotationMatrix q = Matrix.of ![
      ![q 0 ^ 2 + q 1 ^ 2 - q 2 ^ 2 - q 3 ^ 2, 2 * (q 1 * q 2 - q 0 * q 3),
        2 * (q 1 * q 3 + q 0 * q 2)],
      ![2 * (q 1 * q 2 + q 0 * q 3), q 0 ^ 2 - q 1 ^ 2 + q 2 ^ 2 - q 3 ^ 2,
        2 * (q 2 * q 3 - q 0 * q 1)],
      ![2 * (q 1 * q 3 - q 0 * q 2), 2 * (q 2 * q 3 + q 0 * q 1),
        q 0 ^ 2 - q 1 ^ 2 - q 2 ^ 2 + q 3 ^ 2]] := by rfl

/-- At hover quaternion $q_{\mathrm{eq}} = (1, 0, 0, 0)^\intercal$, `quadrotorRotationMatrix` is
$I_3$. -/
@[simp, grind =] theorem quadrotorRotationMatrix_hover :
    quadrotorRotationMatrix ![1, 0, 0, 0] = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [quadrotorRotationMatrix]

/-- For any unit quaternion $q_0^2 + q_1^2 + q_2^2 + q_3^2 = 1$, `quadrotorRotationMatrix q` is
orthogonal ($Q(q)^\intercal Q(q) = I_3$). -/
theorem quadrotorRotationMatrix_transpose_mul_self (q : Fin 4 → ℝ)
    (hq : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 = 1) :
    (quadrotorRotationMatrix q)ᵀ * quadrotorRotationMatrix q = 1 := by
  have hnorm : (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2) ^ 2 = 1 := by rw [hq]; norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quadrotorRotationMatrix, Matrix.mul_apply, Fin.sum_univ_three] <;>
    linarith [
      show (q 0 ^ 2 + q 1 ^ 2 - q 2 ^ 2 - q 3 ^ 2) ^ 2 + (2 * (q 1 * q 2 + q 0 * q 3)) ^ 2 +
          (2 * (q 1 * q 3 - q 0 * q 2)) ^ 2 = (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2) ^ 2 by ring,
      show (2 * (q 1 * q 2 - q 0 * q 3)) ^ 2 + (q 0 ^ 2 - q 1 ^ 2 + q 2 ^ 2 - q 3 ^ 2) ^ 2 +
          (2 * (q 2 * q 3 + q 0 * q 1)) ^ 2 = (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2) ^ 2 by ring,
      show (2 * (q 1 * q 3 + q 0 * q 2)) ^ 2 + (2 * (q 2 * q 3 - q 0 * q 1)) ^ 2 +
          (q 0 ^ 2 - q 1 ^ 2 - q 2 ^ 2 + q 3 ^ 2) ^ 2 =
            (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2) ^ 2 by ring,
      show (q 0 ^ 2 + q 1 ^ 2 - q 2 ^ 2 - q 3 ^ 2) * (2 * (q 1 * q 2 - q 0 * q 3)) +
          2 * (q 1 * q 2 + q 0 * q 3) * (q 0 ^ 2 - q 1 ^ 2 + q 2 ^ 2 - q 3 ^ 2) +
          2 * (q 1 * q 3 - q 0 * q 2) * (2 * (q 2 * q 3 + q 0 * q 1)) = 0 by ring,
      show (q 0 ^ 2 + q 1 ^ 2 - q 2 ^ 2 - q 3 ^ 2) * (2 * (q 1 * q 3 + q 0 * q 2)) +
          2 * (q 1 * q 2 + q 0 * q 3) * (2 * (q 2 * q 3 - q 0 * q 1)) +
          2 * (q 1 * q 3 - q 0 * q 2) * (q 0 ^ 2 - q 1 ^ 2 - q 2 ^ 2 + q 3 ^ 2) = 0 by ring,
      show 2 * (q 1 * q 2 - q 0 * q 3) * (2 * (q 1 * q 3 + q 0 * q 2)) +
          (q 0 ^ 2 - q 1 ^ 2 + q 2 ^ 2 - q 3 ^ 2) * (2 * (q 2 * q 3 - q 0 * q 1)) +
          2 * (q 2 * q 3 + q 0 * q 1) * (q 0 ^ 2 - q 1 ^ 2 - q 2 ^ 2 + q 3 ^ 2) = 0 by ring]

/-- Skew-symmetric quaternion kinematics matrix $\Omega(\omega) \in \mathbb{R}^{4 \times 4}$ in
$\dot{q} = \frac{1}{2} \Omega(\omega) q$ for body angular velocity $\omega \in \mathbb{R}^3$. -/
def quadrotorOmegaMatrix (ω : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, -ω 0, -ω 1, -ω 2], ![ω 0, 0, ω 2, -ω 1],
    ![ω 1, -ω 2, 0, ω 0], ![ω 2, ω 1, -ω 0, 0]]

/-- Definitional unfolding of `quadrotorOmegaMatrix`. -/
theorem quadrotorOmegaMatrix_def (ω : Fin 3 → ℝ) :
    quadrotorOmegaMatrix ω = Matrix.of ![![0, -ω 0, -ω 1, -ω 2], ![ω 0, 0, ω 2, -ω 1],
      ![ω 1, -ω 2, 0, ω 0], ![ω 2, ω 1, -ω 0, 0]] := by rfl

/-- `quadrotorOmegaMatrix` vanishes at zero angular velocity. -/
@[simp, grind =] theorem quadrotorOmegaMatrix_zero : quadrotorOmegaMatrix 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [quadrotorOmegaMatrix]

/-- `quadrotorOmegaMatrix ω` is skew-symmetric: $\Omega(\omega)^\intercal = -\Omega(\omega)$. -/
theorem quadrotorOmegaMatrix_transpose (ω : Fin 3 → ℝ) :
    (quadrotorOmegaMatrix ω)ᵀ = -quadrotorOmegaMatrix ω := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [quadrotorOmegaMatrix]

/-- Seven-dimensional unknown physical parameter vector
$\theta_* = (1/M,\ 1/I_{xx},\ (I_{yy} - I_{zz})/I_{xx},\ 1/I_{yy},\ (I_{zz} - I_{xx})/I_{yy},\
1/I_{zz},\ (I_{xx} - I_{yy})/I_{zz})^\intercal$ of the quadrotor with diagonal inertia matrix. -/
def quadrotorPhysicalParams (M I_xx I_yy I_zz : ℝ) : Fin 7 → ℝ :=
  ![1 / M, 1 / I_xx, (I_yy - I_zz) / I_xx, 1 / I_yy, (I_zz - I_xx) / I_yy,
    1 / I_zz, (I_xx - I_yy) / I_zz]

/-- Definitional unfolding of `quadrotorPhysicalParams`. -/
theorem quadrotorPhysicalParams_def (M I_xx I_yy I_zz : ℝ) :
    quadrotorPhysicalParams M I_xx I_yy I_zz =
      ![1 / M, 1 / I_xx, (I_yy - I_zz) / I_xx, 1 / I_yy, (I_zz - I_xx) / I_yy,
        1 / I_zz, (I_xx - I_yy) / I_zz] := by rfl

/-- Shifted quaternion $q = (1 + x_6, x_7, x_8, x_9)^\intercal$ around hover equilibrium. -/
def quadrotorQuat (x : EuclideanSpace ℝ (Fin 13)) : Fin 4 → ℝ :=
  ![1 + x.ofLp 6, x.ofLp 7, x.ofLp 8, x.ofLp 9]

/-- Definitional unfolding of `quadrotorQuat`. -/
theorem quadrotorQuat_def (x : EuclideanSpace ℝ (Fin 13)) :
    quadrotorQuat x = ![1 + x.ofLp 6, x.ofLp 7, x.ofLp 8, x.ofLp 9] := by rfl

/-- Body angular-velocity slice $\omega = (x_{10}, x_{11}, x_{12})^\intercal$ of $x$. -/
def quadrotorAngVel (x : EuclideanSpace ℝ (Fin 13)) : Fin 3 → ℝ :=
  ![x.ofLp 10, x.ofLp 11, x.ofLp 12]

/-- Definitional unfolding of `quadrotorAngVel`. -/
theorem quadrotorAngVel_def (x : EuclideanSpace ℝ (Fin 13)) :
    quadrotorAngVel x = ![x.ofLp 10, x.ofLp 11, x.ofLp 12] := by rfl

/-- Cubic polynomial feature map $\phi : \mathbb{R}^{13} \times \mathbb{R}^4 \to \mathbb{R}^{29}$
for the Euler-discretized quadrotor shifted around hover $(x, u) = (0, 0)$. -/
def quadrotorFeatures
    (z : EuclideanSpace ℝ (Fin 13) × EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 29) :=
  let q := quadrotorQuat z.1
  let ω := quadrotorAngVel z.1
  let Q := quadrotorRotationMatrix q
  let Ωq := (quadrotorOmegaMatrix ω).mulVec q
  WithLp.toLp 2 fun j : Fin 29 ↦
    if h : j.1 < 13 then z.1.ofLp ⟨j.1, h⟩
    else match j.1 - 13 with
      | 0 => Q 0 2 | 1 => Q 1 2 | 2 => Q 2 2 - 1
      | 3 => Ωq 0 | 4 => Ωq 1 | 5 => Ωq 2 | 6 => Ωq 3
      | 7 => Q 0 2 * z.2.ofLp 0 | 8 => Q 1 2 * z.2.ofLp 0 | 9 => Q 2 2 * z.2.ofLp 0
      | 10 => z.2.ofLp 1 | 11 => z.2.ofLp 2 | 12 => z.2.ofLp 3
      | 13 => ω 1 * ω 2 | 14 => ω 2 * ω 0 | _ => ω 0 * ω 1

/-- Definitional unfolding of `quadrotorFeatures`. -/
theorem quadrotorFeatures_def
    (z : EuclideanSpace ℝ (Fin 13) × EuclideanSpace ℝ (Fin 4)) :
    (quadrotorFeatures z).ofLp = fun j : Fin 29 ↦
      let q := quadrotorQuat z.1
      let ω := quadrotorAngVel z.1
      let Q := quadrotorRotationMatrix q
      let Ωq := (quadrotorOmegaMatrix ω).mulVec q
      if h : j.1 < 13 then z.1.ofLp ⟨j.1, h⟩
      else match j.1 - 13 with
        | 0 => Q 0 2 | 1 => Q 1 2 | 2 => Q 2 2 - 1
        | 3 => Ωq 0 | 4 => Ωq 1 | 5 => Ωq 2 | 6 => Ωq 3
        | 7 => Q 0 2 * z.2.ofLp 0 | 8 => Q 1 2 * z.2.ofLp 0 | 9 => Q 2 2 * z.2.ofLp 0
        | 10 => z.2.ofLp 1 | 11 => z.2.ofLp 2 | 12 => z.2.ofLp 3
        | 13 => ω 1 * ω 2 | 14 => ω 2 * ω 0 | _ => ω 0 * ω 1 := by rfl

/-- `quadrotorFeatures` vanishes at hover equilibrium $(0, 0)$. -/
@[simp, grind =] theorem quadrotorFeatures_zero : quadrotorFeatures 0 = 0 := by
  ext j
  by_cases hj : j.1 < 13
  · simp [quadrotorFeatures_def, hj]
  · have hsub : j.1 - 13 < 16 := by omega
    rcases heq : j.1 - 13 with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n
    · simp [quadrotorFeatures_def, hj, heq, quadrotorQuat, quadrotorRotationMatrix]
    · simp [quadrotorFeatures_def, hj, heq, quadrotorQuat, quadrotorRotationMatrix]
    · simp [quadrotorFeatures_def, hj, heq, quadrotorQuat, quadrotorRotationMatrix]
    · simp [quadrotorFeatures_def, hj, heq, quadrotorQuat, quadrotorAngVel, quadrotorOmegaMatrix,
        Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    · simp [quadrotorFeatures_def, hj, heq, quadrotorQuat, quadrotorAngVel, quadrotorOmegaMatrix,
        Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    · simp [quadrotorFeatures_def, hj, heq, quadrotorQuat, quadrotorAngVel, quadrotorOmegaMatrix,
        Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    · simp [quadrotorFeatures_def, hj, heq, quadrotorQuat, quadrotorAngVel, quadrotorOmegaMatrix,
        Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    · simp [quadrotorFeatures_def, hj, heq]
    · simp [quadrotorFeatures_def, hj, heq]
    · simp [quadrotorFeatures_def, hj, heq]
    · simp [quadrotorFeatures_def, hj, heq]
    · simp [quadrotorFeatures_def, hj, heq]
    · simp [quadrotorFeatures_def, hj, heq]
    · simp [quadrotorFeatures_def, hj, heq, quadrotorAngVel]
    · simp [quadrotorFeatures_def, hj, heq, quadrotorAngVel]
    · simp [quadrotorFeatures_def, hj, heq, quadrotorAngVel]
    · omega

/-- Every component of `quadrotorFeatures` is a polynomial of degree at most $3$ in $(x, u)$ and
is therefore globally real-analytic on $\mathbb{R}^{13} \times \mathbb{R}^4$. -/
theorem hasRealAnalyticFeatures_quadrotorFeatures : HasRealAnalyticFeatures quadrotorFeatures := by
  rw [hasRealAnalyticFeatures_iff]
  intro j z₀ _
  have hx : ∀ i : Fin 13, AnalyticAt ℝ
      (fun z : EuclideanSpace ℝ (Fin 13) × EuclideanSpace ℝ (Fin 4) ↦ z.1.ofLp i) z₀ := fun i ↦
    ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 13) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 13))
        (EuclideanSpace ℝ (Fin 4)))).analyticAt z₀
  have hu : ∀ k : Fin 4, AnalyticAt ℝ
      (fun z : EuclideanSpace ℝ (Fin 13) × EuclideanSpace ℝ (Fin 4) ↦ z.2.ofLp k) z₀ := fun k ↦
    ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 13))
        (EuclideanSpace ℝ (Fin 4)))).analyticAt z₀
  by_cases hj : j.1 < 13
  · simpa only [quadrotorFeatures_def, hj, ↓reduceDIte] using hx ⟨j.1, hj⟩
  · have hq : ∀ k : Fin 4, AnalyticAt ℝ
        (fun z : EuclideanSpace ℝ (Fin 13) × EuclideanSpace ℝ (Fin 4) ↦ quadrotorQuat z.1 k) z₀ :=
      fun k ↦ by
        fin_cases k
        · exact analyticAt_const.add (hx 6)
        · exact hx 7
        · exact hx 8
        · exact hx 9
    have hQ : ∀ r : Fin 3, AnalyticAt ℝ
        (fun z : EuclideanSpace ℝ (Fin 13) × EuclideanSpace ℝ (Fin 4) ↦
          quadrotorRotationMatrix (quadrotorQuat z.1) r 2) z₀ := fun r ↦ by
      fin_cases r
      · exact analyticAt_const.mul (((hq 1).mul (hq 3)).add ((hq 0).mul (hq 2)))
      · exact analyticAt_const.mul (((hq 2).mul (hq 3)).sub ((hq 0).mul (hq 1)))
      · exact ((((hq 0).pow 2).sub ((hq 1).pow 2)).sub ((hq 2).pow 2)).add ((hq 3).pow 2)
    have hω : ∀ r : Fin 3, AnalyticAt ℝ
        (fun z : EuclideanSpace ℝ (Fin 13) × EuclideanSpace ℝ (Fin 4) ↦ quadrotorAngVel z.1 r)
        z₀ := fun r ↦ by
      fin_cases r
      · exact hx 10
      · exact hx 11
      · exact hx 12
    have hΩ : ∀ k : Fin 4, AnalyticAt ℝ
        (fun z : EuclideanSpace ℝ (Fin 13) × EuclideanSpace ℝ (Fin 4) ↦
          ((quadrotorOmegaMatrix (quadrotorAngVel z.1)).mulVec (quadrotorQuat z.1)) k) z₀ := by
      have h0 : AnalyticAt ℝ (fun z : EuclideanSpace ℝ (Fin 13) × EuclideanSpace ℝ (Fin 4) ↦
          ((quadrotorOmegaMatrix (quadrotorAngVel z.1)).mulVec (quadrotorQuat z.1)) 0) z₀ := by
        rw [show (fun z : EuclideanSpace ℝ (Fin 13) × EuclideanSpace ℝ (Fin 4) ↦
            ((quadrotorOmegaMatrix (quadrotorAngVel z.1)).mulVec (quadrotorQuat z.1)) 0) =
            fun z ↦ (-quadrotorAngVel z.1 0) * quadrotorQuat z.1 1 +
              (-quadrotorAngVel z.1 1) * quadrotorQuat z.1 2 +
              (-quadrotorAngVel z.1 2) * quadrotorQuat z.1 3 by
            ext z; simp [quadrotorOmegaMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]]
        exact (((hω 0).neg.mul (hq 1)).add ((hω 1).neg.mul (hq 2))).add ((hω 2).neg.mul (hq 3))
      have h1 : AnalyticAt ℝ (fun z : EuclideanSpace ℝ (Fin 13) × EuclideanSpace ℝ (Fin 4) ↦
          ((quadrotorOmegaMatrix (quadrotorAngVel z.1)).mulVec (quadrotorQuat z.1)) 1) z₀ := by
        rw [show (fun z : EuclideanSpace ℝ (Fin 13) × EuclideanSpace ℝ (Fin 4) ↦
            ((quadrotorOmegaMatrix (quadrotorAngVel z.1)).mulVec (quadrotorQuat z.1)) 1) =
            fun z ↦ quadrotorAngVel z.1 0 * quadrotorQuat z.1 0 +
              quadrotorAngVel z.1 2 * quadrotorQuat z.1 2 +
              (-quadrotorAngVel z.1 1) * quadrotorQuat z.1 3 by
            ext z; simp [quadrotorOmegaMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]]
        exact (((hω 0).mul (hq 0)).add ((hω 2).mul (hq 2))).add ((hω 1).neg.mul (hq 3))
      have h2 : AnalyticAt ℝ (fun z : EuclideanSpace ℝ (Fin 13) × EuclideanSpace ℝ (Fin 4) ↦
          ((quadrotorOmegaMatrix (quadrotorAngVel z.1)).mulVec (quadrotorQuat z.1)) 2) z₀ := by
        rw [show (fun z : EuclideanSpace ℝ (Fin 13) × EuclideanSpace ℝ (Fin 4) ↦
            ((quadrotorOmegaMatrix (quadrotorAngVel z.1)).mulVec (quadrotorQuat z.1)) 2) =
            fun z ↦ quadrotorAngVel z.1 1 * quadrotorQuat z.1 0 +
              (-quadrotorAngVel z.1 2) * quadrotorQuat z.1 1 +
              quadrotorAngVel z.1 0 * quadrotorQuat z.1 3 by
            ext z; simp [quadrotorOmegaMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]]
        exact (((hω 1).mul (hq 0)).add ((hω 2).neg.mul (hq 1))).add ((hω 0).mul (hq 3))
      have h3 : AnalyticAt ℝ (fun z : EuclideanSpace ℝ (Fin 13) × EuclideanSpace ℝ (Fin 4) ↦
          ((quadrotorOmegaMatrix (quadrotorAngVel z.1)).mulVec (quadrotorQuat z.1)) 3) z₀ := by
        rw [show (fun z : EuclideanSpace ℝ (Fin 13) × EuclideanSpace ℝ (Fin 4) ↦
            ((quadrotorOmegaMatrix (quadrotorAngVel z.1)).mulVec (quadrotorQuat z.1)) 3) =
            fun z ↦ quadrotorAngVel z.1 2 * quadrotorQuat z.1 0 +
              quadrotorAngVel z.1 1 * quadrotorQuat z.1 1 +
              (-quadrotorAngVel z.1 0) * quadrotorQuat z.1 2 by
            ext z; simp [quadrotorOmegaMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]]
        exact (((hω 2).mul (hq 0)).add ((hω 1).mul (hq 1))).add ((hω 0).neg.mul (hq 2))
      rintro ⟨k, hk⟩
      rcases k with _ | _ | _ | _ | n
      · exact h0
      · exact h1
      · exact h2
      · exact h3
      · omega
    have hsub : j.1 - 13 < 16 := by omega
    simp only [quadrotorFeatures_def, hj, ↓reduceDIte]
    rcases h : j.1 - 13 with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n
    · exact hQ 0
    · exact hQ 1
    · exact (hQ 2).sub analyticAt_const
    · exact hΩ 0
    · exact hΩ 1
    · exact hΩ 2
    · exact hΩ 3
    · exact (hQ 0).mul (hu 0)
    · exact (hQ 1).mul (hu 0)
    · exact (hQ 2).mul (hu 0)
    · exact hu 1
    · exact hu 2
    · exact hu 3
    · exact (hω 1).mul (hω 2)
    · exact (hω 2).mul (hω 0)
    · exact (hω 0).mul (hω 1)
    · omega

private lemma sum_fin29 (f : Fin 29 → ℝ) :
    (∑ j : Fin 29, f j) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 +
      f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 +
      f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 := by
  simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]
  rfl

/-- The $29$ cubic polynomial feature functions of `quadrotorFeatures` are linearly independent
over $\mathbb{R}$. -/
theorem linearIndependent_quadrotorFeatures :
    LinearIndependent ℝ (fun (j : Fin 29) z ↦ (quadrotorFeatures z).ofLp j) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hpoly : ∀ (p0 p1 p2 v0 v1 v2 a b q2 d w0 w1 w2 u0 u1 u2 u3 : ℝ),
      c 0 * p0 + c 1 * p1 + c 2 * p2 + c 3 * v0 + c 4 * v1 + c 5 * v2 +
      c 6 * a + c 7 * b + c 8 * q2 + c 9 * d + c 10 * w0 + c 11 * w1 + c 12 * w2 +
      c 13 * (2 * (b * d + (1 + a) * q2)) + c 14 * (2 * (q2 * d - (1 + a) * b)) +
      c 15 * ((1 + a) ^ 2 - b ^ 2 - q2 ^ 2 + d ^ 2 - 1) +
      c 16 * (-w0 * b - w1 * q2 - w2 * d) +
      c 17 * (w0 * (1 + a) + w2 * q2 - w1 * d) +
      c 18 * (w1 * (1 + a) - w2 * b + w0 * d) +
      c 19 * (w2 * (1 + a) + w1 * b - w0 * q2) +
      c 20 * (2 * (b * d + (1 + a) * q2) * u0) +
      c 21 * (2 * (q2 * d - (1 + a) * b) * u0) +
      c 22 * (((1 + a) ^ 2 - b ^ 2 - q2 ^ 2 + d ^ 2) * u0) +
      c 23 * u1 + c 24 * u2 + c 25 * u3 +
      c 26 * (w1 * w2) + c 27 * (w2 * w0) + c 28 * (w0 * w1) = 0 := by
    intro p0 p1 p2 v0 v1 v2 a b q2 d w0 w1 w2 u0 u1 u2 u3
    let x : EuclideanSpace ℝ (Fin 13) := WithLp.toLp 2 fun i : Fin 13 ↦
      match i.1 with
      | 0 => p0 | 1 => p1 | 2 => p2 | 3 => v0 | 4 => v1 | 5 => v2
      | 6 => a | 7 => b | 8 => q2 | 9 => d | 10 => w0 | 11 => w1 | _ => w2
    let u : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![u0, u1, u2, u3]
    have h0 := congrFun hc (x, u)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
    rw [sum_fin29] at h0
    simp [quadrotorFeatures_def, quadrotorQuat, quadrotorAngVel, quadrotorRotationMatrix,
      quadrotorOmegaMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four, x, u] at h0
    linarith
  have hc23 : c 23 = 0 := by linarith [hpoly 0 0 0 0 0 0 0 0 0 0 0 0 0 0 1 0 0]
  have hc24 : c 24 = 0 := by linarith [hpoly 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 1 0]
  have hc25 : c 25 = 0 := by linarith [hpoly 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 1]
  have hc22 : c 22 = 0 := by linarith [hpoly 0 0 0 0 0 0 0 0 0 0 0 0 0 1 0 0 0]
  have hc20 : c 20 = 0 := by
    linarith [hpoly 0 0 0 0 0 0 0 0 1 0 0 0 0 1 0 0 0,
      hpoly 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 0, hc22]
  have hc21 : c 21 = 0 := by
    linarith [hpoly 0 0 0 0 0 0 0 1 0 0 0 0 0 1 0 0 0,
      hpoly 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 0 0, hc22]
  have hc16 : c 16 = 0 := by
    linarith [hpoly 0 0 0 0 0 0 0 (-1) 0 0 1 0 0 0 0 0 0,
      hpoly 0 0 0 0 0 0 0 (-1) 0 0 0 0 0 0 0 0 0, hpoly 0 0 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0]
  have hc17 : c 17 = 0 := by
    linarith [hpoly 0 0 0 0 0 0 1 0 0 0 1 0 0 0 0 0 0,
      hpoly 0 0 0 0 0 0 1 0 0 0 0 0 0 0 0 0 0, hpoly 0 0 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0]
  have hc18 : c 18 = 0 := by
    linarith [hpoly 0 0 0 0 0 0 0 0 0 1 1 0 0 0 0 0 0,
      hpoly 0 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0, hpoly 0 0 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0]
  have hc19 : c 19 = 0 := by
    linarith [hpoly 0 0 0 0 0 0 0 0 (-1) 0 1 0 0 0 0 0 0,
      hpoly 0 0 0 0 0 0 0 0 (-1) 0 0 0 0 0 0 0 0, hpoly 0 0 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0]
  have hc15 : c 15 = 0 := by
    linarith [hpoly 0 0 0 0 0 0 1 0 0 0 0 0 0 0 0 0 0, hpoly 0 0 0 0 0 0 (-1) 0 0 0 0 0 0 0 0 0 0]
  have hc13 : c 13 = 0 := by
    linarith [hpoly 0 0 0 0 0 0 1 0 1 0 0 0 0 0 0 0 0,
      hpoly 0 0 0 0 0 0 (-1) 0 (-1) 0 0 0 0 0 0 0 0, hc15]
  have hc14 : c 14 = 0 := by
    linarith [hpoly 0 0 0 0 0 0 0 0 1 1 0 0 0 0 0 0 0,
      hpoly 0 0 0 0 0 0 0 0 (-1) (-1) 0 0 0 0 0 0 0, hc15]
  have hc26 : c 26 = 0 := by
    linarith [hpoly 0 0 0 0 0 0 0 0 0 0 0 1 1 0 0 0 0,
      hpoly 0 0 0 0 0 0 0 0 0 0 0 (-1) (-1) 0 0 0 0]
  have hc27 : c 27 = 0 := by
    linarith [hpoly 0 0 0 0 0 0 0 0 0 0 1 0 1 0 0 0 0,
      hpoly 0 0 0 0 0 0 0 0 0 0 (-1) 0 (-1) 0 0 0 0]
  have hc28 : c 28 = 0 := by
    linarith [hpoly 0 0 0 0 0 0 0 0 0 0 1 1 0 0 0 0 0,
      hpoly 0 0 0 0 0 0 0 0 0 0 (-1) (-1) 0 0 0 0 0]
  have hc0 : c 0 = 0 := by linarith [hpoly 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0]
  have hc1 : c 1 = 0 := by linarith [hpoly 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0]
  have hc2 : c 2 = 0 := by linarith [hpoly 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0]
  have hc3 : c 3 = 0 := by linarith [hpoly 0 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0]
  have hc4 : c 4 = 0 := by linarith [hpoly 0 0 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0]
  have hc5 : c 5 = 0 := by linarith [hpoly 0 0 0 0 0 1 0 0 0 0 0 0 0 0 0 0 0]
  have hc6 : c 6 = 0 := by linarith [hpoly 0 0 0 0 0 0 1 0 0 0 0 0 0 0 0 0 0, hc15]
  have hc7 : c 7 = 0 := by linarith [hpoly 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 0 0, hc14, hc15]
  have hc8 : c 8 = 0 := by linarith [hpoly 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 0, hc13, hc15]
  have hc9 : c 9 = 0 := by linarith [hpoly 0 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0, hc15]
  have hc10 : c 10 = 0 := by linarith [hpoly 0 0 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0, hc17]
  have hc11 : c 11 = 0 := by linarith [hpoly 0 0 0 0 0 0 0 0 0 0 0 1 0 0 0 0 0, hc18]
  have hc12 : c 12 = 0 := by linarith [hpoly 0 0 0 0 0 0 0 0 0 0 0 0 1 0 0 0 0, hc19]
  intro j
  rcases j with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
    _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n, hj⟩ <;>
    first | assumption | omega

/-- Parameter matrix $\Theta_* \in \mathbb{R}^{13 \times 29}$ of the Euler-discretized quadrotor
encoding step size $\Delta_T$, gravitational acceleration $g$, and the seven unknown mass and
principal-inertia parameters `quadrotorPhysicalParams M I_xx I_yy I_zz`. -/
def quadrotorThetaStar (Δ_T g M I_xx I_yy I_zz : ℝ) : Matrix (Fin 13) (Fin 29) ℝ :=
  let θ := quadrotorPhysicalParams M I_xx I_yy I_zz
  Matrix.of fun (i : Fin 13) (j : Fin 29) ↦
    (if i.1 = j.1 then 1 else 0) +
      match i.1, j.1 with
      | 0, 3 | 1, 4 | 2, 5 => Δ_T
      | 3, 13 | 4, 14 | 5, 15 => Δ_T * g
      | 3, 20 | 4, 21 | 5, 22 => Δ_T * θ 0
      | 6, 16 | 7, 17 | 8, 18 | 9, 19 => Δ_T / 2
      | 10, 23 => Δ_T * θ 1 | 10, 26 => Δ_T * θ 2
      | 11, 24 => Δ_T * θ 3 | 11, 27 => Δ_T * θ 4
      | 12, 25 => Δ_T * θ 5 | 12, 28 => Δ_T * θ 6
      | _, _ => 0

/-- Definitional unfolding of `quadrotorThetaStar`. -/
theorem quadrotorThetaStar_def (Δ_T g M I_xx I_yy I_zz : ℝ)
    (i : Fin 13) (j : Fin 29) :
    quadrotorThetaStar Δ_T g M I_xx I_yy I_zz i j =
      let θ := quadrotorPhysicalParams M I_xx I_yy I_zz
      (if i.1 = j.1 then 1 else 0) +
        match i.1, j.1 with
        | 0, 3 | 1, 4 | 2, 5 => Δ_T
        | 3, 13 | 4, 14 | 5, 15 => Δ_T * g
        | 3, 20 | 4, 21 | 5, 22 => Δ_T * θ 0
        | 6, 16 | 7, 17 | 8, 18 | 9, 19 => Δ_T / 2
        | 10, 23 => Δ_T * θ 1 | 10, 26 => Δ_T * θ 2
        | 11, 24 => Δ_T * θ 3 | 11, 27 => Δ_T * θ 4
        | 12, 25 => Δ_T * θ 5 | 12, 28 => Δ_T * θ 6
        | _, _ => 0 := by rfl

/-- Discretized 13-state, 4-input quadrotor LPN system (`Example 2`) shifted around hover
equilibrium. -/
def quadrotorLPNSystem (Δ_T g M I_xx I_yy I_zz : ℝ) : LPNSystem 13 4 29 where
  Θ_star := quadrotorThetaStar Δ_T g M I_xx I_yy I_zz
  φ := quadrotorFeatures
  equilibrium := by rw [quadrotorFeatures_zero, map_zero]
  features_linIndep := linearIndependent_quadrotorFeatures

/-- Parameter matrix of `quadrotorLPNSystem`. -/
@[simp, grind =] theorem quadrotorLPNSystem_Θ_star (Δ_T g M I_xx I_yy I_zz : ℝ) :
    (quadrotorLPNSystem Δ_T g M I_xx I_yy I_zz).Θ_star =
      quadrotorThetaStar Δ_T g M I_xx I_yy I_zz := by rfl

/-- Feature map of `quadrotorLPNSystem`. -/
@[simp, grind =] theorem quadrotorLPNSystem_φ (Δ_T g M I_xx I_yy I_zz : ℝ) :
    (quadrotorLPNSystem Δ_T g M I_xx I_yy I_zz).φ = quadrotorFeatures := by rfl

private lemma sum_fin29_two (f : Fin 29 → ℝ) {a b : Fin 29} (hab : a ≠ b)
    (h0 : ∀ j : Fin 29, j ≠ a → j ≠ b → f j = 0) :
    (∑ j : Fin 29, f j) = f a + f b := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
    Finset.sum_eq_zero (fun j hj ↦ by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
      exact h0 j hj.2 hj.1),
    add_zero]

private lemma sum_fin29_three (f : Fin 29 → ℝ) {a b c : Fin 29} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (h0 : ∀ j : Fin 29, j ≠ a → j ≠ b → j ≠ c → f j = 0) :
    (∑ j : Fin 29, f j) = f a + f b + f c := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr
      ⟨hbc.symm, Finset.mem_erase.mpr ⟨hac.symm, Finset.mem_univ c⟩⟩),
    Finset.sum_eq_zero (fun j hj ↦ by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
      exact h0 j hj.2.2 hj.2.1 hj.1),
    add_zero, add_assoc]

private lemma quadrotorThetaStar_pos_sum (Δ_T g M I_xx I_yy I_zz : ℝ) (F : Fin 29 → ℝ)
    (k : Fin 3) :
    (∑ j : Fin 29, quadrotorThetaStar Δ_T g M I_xx I_yy I_zz ⟨k.1, by omega⟩ j * F j) =
      F ⟨k.1, by omega⟩ + Δ_T * F ⟨k.1 + 3, by omega⟩ := by
  have hk : k.1 < 3 := k.2
  refine (sum_fin29_two (fun j ↦ quadrotorThetaStar Δ_T g M I_xx I_yy I_zz ⟨k.1, by omega⟩ j * F j)
    (a := ⟨k.1, by omega⟩) (b := ⟨k.1 + 3, by omega⟩)
    (Fin.ne_of_val_ne (by dsimp; omega)) ?_).trans ?_
  · intro j h1 h2
    suffices quadrotorThetaStar Δ_T g M I_xx I_yy I_zz ⟨k.1, by omega⟩ j = 0 by rw [this, zero_mul]
    have hj1 : j.1 ≠ k.1 := fun h ↦ h1 (Fin.ext h)
    have hj2 : j.1 ≠ k.1 + 3 := fun h ↦ h2 (Fin.ext h)
    rw [quadrotorThetaStar_def, ite_eq_right (Ne.symm hj1), zero_add]
    rcases k with ⟨k', hk'⟩; interval_cases k' <;>
      (rcases j with ⟨n, hn⟩; interval_cases n <;> simp_all)
  · fin_cases k <;> simp [quadrotorThetaStar_def]

private lemma quadrotorThetaStar_vel_sum (Δ_T g M I_xx I_yy I_zz : ℝ) (F : Fin 29 → ℝ)
    (k : Fin 3) :
    (∑ j : Fin 29, quadrotorThetaStar Δ_T g M I_xx I_yy I_zz ⟨k.1 + 3, by omega⟩ j * F j) =
      F ⟨k.1 + 3, by omega⟩ + (Δ_T * g) * F ⟨k.1 + 13, by omega⟩ +
        (Δ_T * (1 / M)) * F ⟨k.1 + 20, by omega⟩ := by
  refine (sum_fin29_three
    (fun j ↦ quadrotorThetaStar Δ_T g M I_xx I_yy I_zz ⟨k.1 + 3, by omega⟩ j * F j)
    (a := ⟨k.1 + 3, by omega⟩) (b := ⟨k.1 + 13, by omega⟩)
    (c := ⟨k.1 + 20, by omega⟩) (Fin.ne_of_val_ne (by dsimp; omega))
    (Fin.ne_of_val_ne (by dsimp; omega)) (Fin.ne_of_val_ne (by dsimp; omega)) ?_).trans ?_
  · intro j h1 h2 h3
    suffices quadrotorThetaStar Δ_T g M I_xx I_yy I_zz ⟨k.1 + 3, by omega⟩ j = 0 by
      rw [this, zero_mul]
    have hj1 : j.1 ≠ k.1 + 3 := fun h ↦ h1 (Fin.ext h)
    have hj2 : j.1 ≠ k.1 + 13 := fun h ↦ h2 (Fin.ext h)
    have hj3 : j.1 ≠ k.1 + 20 := fun h ↦ h3 (Fin.ext h)
    rw [quadrotorThetaStar_def, ite_eq_right (Ne.symm hj1), zero_add]
    rcases k with ⟨k', hk'⟩; interval_cases k' <;>
      (rcases j with ⟨n, hn⟩; interval_cases n <;> simp_all)
  · fin_cases k <;> simp [quadrotorThetaStar_def, quadrotorPhysicalParams]

private lemma quadrotorThetaStar_quat_sum (Δ_T g M I_xx I_yy I_zz : ℝ) (F : Fin 29 → ℝ)
    (k : Fin 4) :
    (∑ j : Fin 29, quadrotorThetaStar Δ_T g M I_xx I_yy I_zz ⟨k.1 + 6, by omega⟩ j * F j) =
      F ⟨k.1 + 6, by omega⟩ + (Δ_T / 2) * F ⟨k.1 + 16, by omega⟩ := by
  refine (sum_fin29_two
    (fun j ↦ quadrotorThetaStar Δ_T g M I_xx I_yy I_zz ⟨k.1 + 6, by omega⟩ j * F j)
    (a := ⟨k.1 + 6, by omega⟩) (b := ⟨k.1 + 16, by omega⟩)
    (Fin.ne_of_val_ne (by dsimp; omega)) ?_).trans ?_
  · intro j h1 h2
    suffices quadrotorThetaStar Δ_T g M I_xx I_yy I_zz ⟨k.1 + 6, by omega⟩ j = 0 by
      rw [this, zero_mul]
    have hj1 : j.1 ≠ k.1 + 6 := fun h ↦ h1 (Fin.ext h)
    have hj2 : j.1 ≠ k.1 + 16 := fun h ↦ h2 (Fin.ext h)
    rw [quadrotorThetaStar_def, ite_eq_right (Ne.symm hj1), zero_add]
    rcases k with ⟨k', hk'⟩; interval_cases k' <;>
      (rcases j with ⟨n, hn⟩; interval_cases n <;> simp_all)
  · fin_cases k <;> simp [quadrotorThetaStar_def]

private lemma quadrotorThetaStar_ang_sum (Δ_T g M I_xx I_yy I_zz : ℝ) (F : Fin 29 → ℝ)
    (k : Fin 3) :
    (∑ j : Fin 29, quadrotorThetaStar Δ_T g M I_xx I_yy I_zz ⟨k.1 + 10, by omega⟩ j * F j) =
      F ⟨k.1 + 10, by omega⟩ +
        (Δ_T * quadrotorPhysicalParams M I_xx I_yy I_zz ⟨2 * k.1 + 1, by omega⟩) *
          F ⟨k.1 + 23, by omega⟩ +
        (Δ_T * quadrotorPhysicalParams M I_xx I_yy I_zz ⟨2 * k.1 + 2, by omega⟩) *
          F ⟨k.1 + 26, by omega⟩ := by
  refine (sum_fin29_three
    (fun j ↦ quadrotorThetaStar Δ_T g M I_xx I_yy I_zz ⟨k.1 + 10, by omega⟩ j * F j)
    (a := ⟨k.1 + 10, by omega⟩) (b := ⟨k.1 + 23, by omega⟩)
    (c := ⟨k.1 + 26, by omega⟩) (Fin.ne_of_val_ne (by dsimp; omega))
    (Fin.ne_of_val_ne (by dsimp; omega)) (Fin.ne_of_val_ne (by dsimp; omega)) ?_).trans ?_
  · intro j h1 h2 h3
    suffices quadrotorThetaStar Δ_T g M I_xx I_yy I_zz ⟨k.1 + 10, by omega⟩ j = 0 by
      rw [this, zero_mul]
    have hj1 : j.1 ≠ k.1 + 10 := fun h ↦ h1 (Fin.ext h)
    have hj2 : j.1 ≠ k.1 + 23 := fun h ↦ h2 (Fin.ext h)
    have hj3 : j.1 ≠ k.1 + 26 := fun h ↦ h3 (Fin.ext h)
    rw [quadrotorThetaStar_def, ite_eq_right (Ne.symm hj1), zero_add]
    rcases k with ⟨k', hk'⟩; interval_cases k' <;>
      (rcases j with ⟨n, hn⟩; interval_cases n <;> simp_all)
  · fin_cases k <;> simp [quadrotorThetaStar_def, quadrotorPhysicalParams]

/-- Euler-discretized position, velocity, quaternion, and rigid-body angular-velocity step
equations of `quadrotorLPNSystem` matching Example 2 and the 7-parameter diagonal-inertia model. -/
theorem quadrotorLPNSystem_step_equations (Δ_T g M I_xx I_yy I_zz : ℝ) (hM : M ≠ 0)
    (x : EuclideanSpace ℝ (Fin 13)) (u : EuclideanSpace ℝ (Fin 4))
    (w : EuclideanSpace ℝ (Fin 13)) :
    let step := (quadrotorLPNSystem Δ_T g M I_xx I_yy I_zz).step x u w
    let q := quadrotorQuat x
    let ω := quadrotorAngVel x
    let Q := quadrotorRotationMatrix q
    let f_u : Fin 3 → ℝ := ![0, 0, M * g + u.ofLp 0]
    let e_z : Fin 3 → ℝ := ![0, 0, 1]
    (∀ k : Fin 3, step.ofLp ⟨k.1, by omega⟩ =
        x.ofLp ⟨k.1, by omega⟩ + Δ_T * x.ofLp ⟨k.1 + 3, by omega⟩ +
          w.ofLp ⟨k.1, by omega⟩) ∧
      (∀ k : Fin 3, step.ofLp ⟨k.1 + 3, by omega⟩ =
        x.ofLp ⟨k.1 + 3, by omega⟩ +
          Δ_T * (-g * e_z k + (1 / M) * (Q.mulVec f_u) k) +
          w.ofLp ⟨k.1 + 3, by omega⟩) ∧
      (∀ k : Fin 4, step.ofLp ⟨k.1 + 6, by omega⟩ =
        x.ofLp ⟨k.1 + 6, by omega⟩ +
          (Δ_T / 2) * ((quadrotorOmegaMatrix ω).mulVec q) k +
          w.ofLp ⟨k.1 + 6, by omega⟩) ∧
      step.ofLp 10 = x.ofLp 10 +
        Δ_T * ((1 / I_xx) * u.ofLp 1 + ((I_yy - I_zz) / I_xx) * (ω 1 * ω 2)) +
        w.ofLp 10 ∧
      step.ofLp 11 = x.ofLp 11 +
        Δ_T * ((1 / I_yy) * u.ofLp 2 + ((I_zz - I_xx) / I_yy) * (ω 2 * ω 0)) +
        w.ofLp 11 ∧
      step.ofLp 12 = x.ofLp 12 +
        Δ_T * ((1 / I_zz) * u.ofLp 3 + ((I_xx - I_yy) / I_zz) * (ω 0 * ω 1)) +
        w.ofLp 12 := by
  intro step q ω Q f_u e_z
  have hrow : ∀ i : Fin 13, step.ofLp i =
      (∑ j : Fin 29, quadrotorThetaStar Δ_T g M I_xx I_yy I_zz i j *
        (quadrotorFeatures (x, u)).ofLp j) + w.ofLp i := fun i ↦ by
    simp only [step, LPNSystem.step_apply, quadrotorLPNSystem_Θ_star, quadrotorLPNSystem_φ,
      WithLp.ofLp_add, Pi.add_apply]
    rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    rfl
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, ?_, ?_, ?_⟩
  · rw [hrow, quadrotorThetaStar_pos_sum]
    fin_cases k <;> simp [quadrotorFeatures_def]
  · rw [hrow, quadrotorThetaStar_vel_sum]
    fin_cases k <;>
      (simp [quadrotorFeatures_def, f_u, e_z, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Q, q]
       field_simp [hM]; ring)
  · rw [hrow, quadrotorThetaStar_quat_sum]
    fin_cases k <;> simp [quadrotorFeatures_def, q, ω]
  · have h10 := quadrotorThetaStar_ang_sum Δ_T g M I_xx I_yy I_zz
      (quadrotorFeatures (x, u)).ofLp 0
    change (∑ j : Fin 29, quadrotorThetaStar Δ_T g M I_xx I_yy I_zz 10 j *
      (quadrotorFeatures (x, u)).ofLp j) = _ at h10
    rw [hrow 10, h10]; simp [quadrotorFeatures_def, quadrotorPhysicalParams, ω]; ring
  · have h11 := quadrotorThetaStar_ang_sum Δ_T g M I_xx I_yy I_zz
      (quadrotorFeatures (x, u)).ofLp 1
    change (∑ j : Fin 29, quadrotorThetaStar Δ_T g M I_xx I_yy I_zz 11 j *
      (quadrotorFeatures (x, u)).ofLp j) = _ at h11
    rw [hrow 11, h11]; simp [quadrotorFeatures_def, quadrotorPhysicalParams, ω]; ring
  · have h12 := quadrotorThetaStar_ang_sum Δ_T g M I_xx I_yy I_zz
      (quadrotorFeatures (x, u)).ofLp 2
    change (∑ j : Fin 29, quadrotorThetaStar Δ_T g M I_xx I_yy I_zz 12 j *
      (quadrotorFeatures (x, u)).ofLp j) = _ at h12
    rw [hrow 12, h12]; simp [quadrotorFeatures_def, quadrotorPhysicalParams, ω]; ring

end Quadrotor

/-! ### 2. Example 3: GELU Activation and Neural Network Feature Systems -/

section GELUNeuralNetwork

/-- Gaussian Error Linear Unit (GELU) activation function
$\mathrm{GELU}(x) = \frac{x}{\sqrt{2 \pi}} \int_{-\infty}^x e^{-t^2 / 2}\,dt$. -/
def gelu (x : ℝ) : ℝ :=
  (x / Real.sqrt (2 * Real.pi)) * ∫ t in Set.Iic x, Real.exp (-t ^ 2 / 2)

/-- Definitional unfolding of `gelu`. -/
theorem gelu_def (x : ℝ) :
    gelu x = (x / Real.sqrt (2 * Real.pi)) * ∫ t in Set.Iic x, Real.exp (-t ^ 2 / 2) := by rfl

/-- `gelu` vanishes at the origin: $\mathrm{GELU}(0) = 0$. -/
@[simp, grind =] theorem gelu_zero : gelu 0 = 0 := by simp [gelu_def]

private lemma integrable_exp_neg_half_sq :
    Integrable (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2)) volume := by
  have heq : (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2)) =
      fun t : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by ext t; ring_nf
  rw [heq]; exact integrable_exp_neg_mul_sq (by norm_num)

private lemma setIntegral_Iic_exp_split (c x : ℝ) :
    (∫ t in Set.Iic x, Real.exp (-t ^ 2 / 2)) =
      (∫ t in Set.Iic c, Real.exp (-t ^ 2 / 2)) + ∫ t in c..x, Real.exp (-t ^ 2 / 2) := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (-t ^ 2 / 2)
  have hg := integrable_exp_neg_half_sq
  have hle : ∀ a b : ℝ, a ≤ b →
      (∫ t in Set.Iic b, g t) = (∫ t in Set.Iic a, g t) + ∫ t in a..b, g t := fun a b hab ↦ by
    rw [← Set.Iic_union_Ioc_eq_Iic hab, setIntegral_union (Set.Iic_disjoint_Ioc le_rfl)
      measurableSet_Ioc hg.integrableOn hg.integrableOn, intervalIntegral.integral_of_le hab]
  rcases le_total c x with hcx | hxc
  · exact hle c x hcx
  · have hswap := hle x c hxc
    rw [intervalIntegral.integral_symm c x] at hswap; linarith

private lemma intervalIntegral_exp_eq_sub_mul_unit (c x : ℝ) :
    (∫ t in c..x, Real.exp (-t ^ 2 / 2)) =
      (x - c) * ∫ s in (0 : ℝ)..1,
        (1 : ℝ) • Real.exp (-(c + (s • ContinuousLinearMap.id ℝ ℝ) (x - c)) ^ 2 / 2) := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (-t ^ 2 / 2)
  by_cases hxc : x - c = 0
  · simp [sub_eq_zero.mp hxc]
  · have hcomp := intervalIntegral.integral_comp_add_mul g hxc c (a := (0 : ℝ)) (b := 1)
    have hlin : (∫ s in (0 : ℝ)..1,
        (1 : ℝ) • g (c + (s • ContinuousLinearMap.id ℝ ℝ) (x - c))) =
        ∫ s in (0 : ℝ)..1, g (c + (x - c) * s) :=
      intervalIntegral.integral_congr fun _ _ ↦ by simp [mul_comm]
    rw [hlin, hcomp]
    simp only [mul_zero, add_zero, mul_one, add_sub_cancel, smul_eq_mul,
      mul_inv_cancel_left₀ hxc, g]

/-- The GELU activation function is globally real-analytic on $\mathbb{R}$. -/
theorem analyticOnNhd_gelu : AnalyticOnNhd ℝ gelu Set.univ := by
  intro c _
  let g : ℝ → ℝ := fun t ↦ Real.exp (-t ^ 2 / 2)
  have hg : AnalyticAt ℝ g c := by
    have hquad : AnalyticAt ℝ (fun t : ℝ ↦ -(t ^ 2) * (1 / 2 : ℝ)) c :=
      ((analyticAt_id.pow 2).neg).mul analyticAt_const
    have heq : g = Real.exp ∘ fun t : ℝ ↦ -(t ^ 2) * (1 / 2 : ℝ) := by ext t; simp [g]; ring_nf
    rw [heq]; exact hquad.rexp
  let L : ℝ → ℝ →L[ℝ] ℝ := fun s ↦ s • ContinuousLinearMap.id ℝ ℝ
  have hL_cont : Continuous L := continuous_id.smul continuous_const
  have hL1 : ∀ᵐ s : ℝ, s ∈ Set.uIoc (0 : ℝ) 1 → ‖L s‖ ≤ 1 := by
    refine Filter.Eventually.of_forall fun s hs ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at hs
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs.1]
    exact (mul_le_of_le_one_right hs.1.le ContinuousLinearMap.norm_id_le).trans hs.2
  have hint_unit : AnalyticAt ℝ
      (fun x : ℝ ↦ ∫ s in (0 : ℝ)..1, (1 : ℝ) • g (c + L s (x - c))) c :=
    hg.intervalIntegral_smul_comp (M := 1) aestronglyMeasurable_const
      (Filter.Eventually.of_forall fun _ _ ↦ by simp)
      hL_cont.aestronglyMeasurable hL1
  have hcdf : AnalyticAt ℝ (fun x : ℝ ↦ ∫ t in Set.Iic x, g t) c := by
    have heq : (fun x : ℝ ↦ ∫ t in Set.Iic x, g t) =
        fun x : ℝ ↦ (∫ t in Set.Iic c, g t) +
          (x - c) * ∫ s in (0 : ℝ)..1, (1 : ℝ) • g (c + L s (x - c)) := by
      ext x; rw [setIntegral_Iic_exp_split c x, intervalIntegral_exp_eq_sub_mul_unit c x]
    rw [heq]; exact analyticAt_const.add ((analyticAt_id.sub analyticAt_const).mul hint_unit)
  have hgelu_eq : gelu = fun x : ℝ ↦
      (x * (Real.sqrt (2 * Real.pi))⁻¹) * ∫ t in Set.Iic x, g t := by
    ext x; simp [gelu_def, g, div_eq_mul_inv]
  rw [hgelu_eq]; exact (analyticAt_id.mul analyticAt_const).mul hcdf

/-- `gelu` satisfies `IsRealAnalyticMap`. -/
theorem isRealAnalyticMap_gelu : IsRealAnalyticMap gelu :=
  isRealAnalyticMap_iff.mpr analyticOnNhd_gelu

/-- Strict positivity $\mathrm{GELU}(x) > 0$ for every $x > 0$. -/
theorem gelu_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < gelu x := by
  rw [gelu_def]
  refine mul_pos (div_pos hx (by positivity)) ?_
  have hsub : Set.Icc (-1 : ℝ) 0 ⊆ Set.Iic x := fun _ ht ↦ ht.2.trans hx.le
  have hmono := setIntegral_mono_set integrable_exp_neg_half_sq.integrableOn
    (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _) hsub.eventuallySubset
  have hlow : Real.exp (-1) ≤ ∫ t in Set.Icc (-1 : ℝ) 0, Real.exp (-t ^ 2 / 2) := by
    rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
    have hconst : (∫ _ : ℝ in (-1 : ℝ)..0, Real.exp (-1)) = Real.exp (-1) := by simp
    rw [← hconst]
    refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
      integrable_exp_neg_half_sq.intervalIntegrable fun t ht ↦ ?_
    exact Real.exp_le_exp.mpr (by nlinarith [ht.1, ht.2])
  exact (Real.exp_pos (-1)).trans_le (hlow.trans hmono)

/-- Single-hidden-layer GELU neural network feature map
$\phi(x, u)_i = \mathrm{GELU}((W_x x + W_u u + b)_i)$ with hidden weights
$W_x \in \mathbb{R}^{m \times n_x}$, $W_u \in \mathbb{R}^{m \times n_u}$, and bias $b$. -/
def geluLayerFeatures {nx nu m : ℕ}
    (W_x : Matrix (Fin m) (Fin nx) ℝ) (W_u : Matrix (Fin m) (Fin nu) ℝ) (b : Fin m → ℝ)
    (z : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i : Fin m ↦
    gelu ((W_x.mulVec z.1.ofLp) i + (W_u.mulVec z.2.ofLp) i + b i)

/-- Unapplied definitional unfolding of `geluLayerFeatures`. -/
theorem geluLayerFeatures_def {nx nu m : ℕ}
    (W_x : Matrix (Fin m) (Fin nx) ℝ) (W_u : Matrix (Fin m) (Fin nu) ℝ) (b : Fin m → ℝ) :
    geluLayerFeatures W_x W_u b = fun z ↦ WithLp.toLp 2 fun i : Fin m ↦
      gelu ((W_x.mulVec z.1.ofLp) i + (W_u.mulVec z.2.ofLp) i + b i) := by rfl

/-- Coordinatewise evaluation of `geluLayerFeatures`. -/
@[simp, grind =] theorem geluLayerFeatures_ofLp {nx nu m : ℕ}
    (W_x : Matrix (Fin m) (Fin nx) ℝ) (W_u : Matrix (Fin m) (Fin nu) ℝ) (b : Fin m → ℝ)
    (z : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu)) (i : Fin m) :
    (geluLayerFeatures W_x W_u b z).ofLp i =
      gelu ((W_x.mulVec z.1.ofLp) i + (W_u.mulVec z.2.ofLp) i + b i) := by rfl

/-- With zero hidden bias $b = 0$, `geluLayerFeatures` vanishes at $(0, 0)$. -/
@[simp, grind =] theorem geluLayerFeatures_zero_bias_zero {nx nu m : ℕ}
    (W_x : Matrix (Fin m) (Fin nx) ℝ) (W_u : Matrix (Fin m) (Fin nu) ℝ) :
    geluLayerFeatures W_x W_u 0 0 = 0 := by ext i; simp

/-- Every single-hidden-layer GELU feature map `geluLayerFeatures W_x W_u b` satisfies
`HasRealAnalyticFeatures`. -/
theorem hasRealAnalyticFeatures_geluLayerFeatures {nx nu m : ℕ}
    (W_x : Matrix (Fin m) (Fin nx) ℝ) (W_u : Matrix (Fin m) (Fin nu) ℝ) (b : Fin m → ℝ) :
    HasRealAnalyticFeatures (geluLayerFeatures W_x W_u b) := by
  rw [hasRealAnalyticFeatures_iff]
  intro i z₀ _
  let Lx : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) →L[ℝ] ℝ :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).comp
      (W_x.toEuclideanLin.toContinuousLinearMap.comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin nx)) (EuclideanSpace ℝ (Fin nu))))
  let Lu : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) →L[ℝ] ℝ :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).comp
      (W_u.toEuclideanLin.toContinuousLinearMap.comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin nx)) (EuclideanSpace ℝ (Fin nu))))
  have heq : (fun z : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) ↦
      (geluLayerFeatures W_x W_u b z).ofLp i) = gelu ∘ fun z ↦ Lx z + Lu z + b i := by
    ext z; simp [geluLayerFeatures_ofLp, Lx, Lu, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  rw [heq]
  exact (analyticOnNhd_gelu _ trivial).comp
    (((Lx.analyticAt z₀).add (Lu.analyticAt z₀)).add analyticAt_const)

/-- If the hidden pre-activation map $(x, u) \mapsto W_x x + W_u u$ is surjective and $b = 0$,
then the $m$ GELU feature functions in `geluLayerFeatures W_x W_u 0` are linearly independent over
$\mathbb{R}$. -/
theorem linearIndependent_geluLayerFeatures_of_surjective {nx nu m : ℕ}
    {W_x : Matrix (Fin m) (Fin nx) ℝ} {W_u : Matrix (Fin m) (Fin nu) ℝ}
    (hsurj : Function.Surjective
      (fun z : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) ↦
        W_x.mulVec z.1.ofLp + W_u.mulVec z.2.ofLp)) :
    LinearIndependent ℝ (fun (i : Fin m) z ↦ (geluLayerFeatures W_x W_u 0 z).ofLp i) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  obtain ⟨z_k, hz_k⟩ := hsurj (Pi.single k (1 : ℝ))
  have hk := congrFun hc z_k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    geluLayerFeatures_ofLp, add_zero] at hk
  have hval : ∀ i : Fin m, (W_x.mulVec z_k.1.ofLp) i + (W_u.mulVec z_k.2.ofLp) i =
      (Pi.single k (1 : ℝ) : Fin m → ℝ) i := fun i ↦ congrFun hz_k i
  simp_rw [hval] at hk
  have hsum : (∑ i : Fin m, c i * gelu ((Pi.single k (1 : ℝ) : Fin m → ℝ) i)) =
      c k * gelu 1 := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik; simp [Pi.single_eq_of_ne hik]
    · intro hk_abs; exact False.elim (hk_abs (Finset.mem_univ k))
  rw [hsum] at hk
  exact (mul_eq_zero.mp hk).resolve_right (gelu_pos_of_pos zero_lt_one).ne'

/-- Single-hidden-layer GELU neural network LPN system (`Example 3`) with adapted final linear
layer $\Theta_* \in \mathbb{R}^{n_x \times m}$ and surjective zero-bias hidden pre-activations. -/
def geluLPNSystem {nx nu m : ℕ}
    (Θ_star : Matrix (Fin nx) (Fin m) ℝ)
    (W_x : Matrix (Fin m) (Fin nx) ℝ) (W_u : Matrix (Fin m) (Fin nu) ℝ)
    (hsurj : Function.Surjective
      (fun z : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) ↦
        W_x.mulVec z.1.ofLp + W_u.mulVec z.2.ofLp)) :
    LPNSystem nx nu m where
  Θ_star := Θ_star
  φ := geluLayerFeatures W_x W_u 0
  equilibrium := by rw [geluLayerFeatures_zero_bias_zero, map_zero]
  features_linIndep := linearIndependent_geluLayerFeatures_of_surjective hsurj

/-- Every `geluLPNSystem` satisfies `HasRealAnalyticFeatures`. -/
theorem hasRealAnalyticFeatures_geluLPNSystem {nx nu m : ℕ}
    (Θ_star : Matrix (Fin nx) (Fin m) ℝ)
    (W_x : Matrix (Fin m) (Fin nx) ℝ) (W_u : Matrix (Fin m) (Fin nu) ℝ)
    (hsurj : Function.Surjective
      (fun z : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) ↦
        W_x.mulVec z.1.ofLp + W_u.mulVec z.2.ofLp)) :
    HasRealAnalyticFeatures (geluLPNSystem Θ_star W_x W_u hsurj).φ :=
  hasRealAnalyticFeatures_geluLayerFeatures W_x W_u 0

/-- Concrete unconditional GELU neural network LPN system applying `gelu` coordinatewise to the
stacked state-action vector $(x, u) \in \mathbb{R}^{n_x + n_u}$ with arbitrary output weight matrix
$\Theta_* \in \mathbb{R}^{n_x \times (n_x + n_u)}$. -/
def geluCoordLPNSystem {nx nu : ℕ} (Θ_star : Matrix (Fin nx) (Fin (nx + nu)) ℝ) :
    LPNSystem nx nu (nx + nu) :=
  let W_x : Matrix (Fin (nx + nu)) (Fin nx) ℝ :=
    Matrix.of fun k i ↦ if k.1 = i.1 then 1 else 0
  let W_u : Matrix (Fin (nx + nu)) (Fin nu) ℝ :=
    Matrix.of fun k j ↦ if k.1 = nx + j.1 then 1 else 0
  geluLPNSystem Θ_star W_x W_u (by
    intro y
    refine ⟨(WithLp.toLp 2 fun i : Fin nx ↦ y (Fin.castAdd nu i),
      WithLp.toLp 2 fun j : Fin nu ↦ y (Fin.natAdd nx j)), ?_⟩
    ext k
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simp only [W_x, W_u, Matrix.of_apply, Fin.val_castAdd]
      have h1 : (∑ i' : Fin nx, (if i.1 = i'.1 then (1 : ℝ) else 0) * y (Fin.castAdd nu i')) =
          y (Fin.castAdd nu i) := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro i' _ hne; simp [Fin.ext_iff.ne.mp hne.symm]
        · intro habs; exact False.elim (habs (Finset.mem_univ i))
      have h2 : (∑ j' : Fin nu, (if i.1 = nx + j'.1 then (1 : ℝ) else 0) *
          y (Fin.natAdd nx j')) = 0 := Finset.sum_eq_zero fun j' _ ↦ by
        simp [(lt_of_lt_of_le i.2 (Nat.le_add_right nx j'.1)).ne]
      rw [h1, h2, add_zero]
    · simp only [W_x, W_u, Matrix.of_apply, Fin.val_natAdd]
      have h1 : (∑ i' : Fin nx, (if nx + j.1 = i'.1 then (1 : ℝ) else 0) *
          y (Fin.castAdd nu i')) = 0 := Finset.sum_eq_zero fun i' _ ↦ by
        simp [(lt_of_lt_of_le i'.2 (Nat.le_add_right nx j.1)).ne']
      have h2 : (∑ j' : Fin nu, (if nx + j.1 = nx + j'.1 then (1 : ℝ) else 0) *
          y (Fin.natAdd nx j')) = y (Fin.natAdd nx j) := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro j' _ hne; simp [Fin.ext_iff.ne.mp hne.symm]
        · intro habs; exact False.elim (habs (Finset.mem_univ j))
      rw [h1, h2, zero_add])

/-- Every `geluCoordLPNSystem` satisfies `HasRealAnalyticFeatures`. -/
theorem hasRealAnalyticFeatures_geluCoordLPNSystem {nx nu : ℕ}
    (Θ_star : Matrix (Fin nx) (Fin (nx + nu)) ℝ) :
    HasRealAnalyticFeatures (geluCoordLPNSystem Θ_star).φ :=
  hasRealAnalyticFeatures_geluLayerFeatures _ _ 0

end GELUNeuralNetwork

end Papers.arxiv_2608_29908

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Fang, Keyi Shen, Anutam Srinivasan,
   Glen Chou, "GPU-Parallel Linearization Error Bounds for Real-Time Robust Optimal Control of
   Nonlinear and Neural Network Dynamics", arXiv:2607.01203 (v1),
   https://arxiv.org/abs/2607.01203. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Papers.arxiv_2607_01203.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Benchmark Nonlinear Dynamical Systems

Formalization of the three benchmark nonlinear dynamical systems from `arXiv:2607.01203v1`,
together with their forward Euler discrete-time maps
$x_{k+1} = x_k + \Delta t \, \dot{x}_k$, constant disturbance scaling matrices $E$, smoothness
guarantees, conservation/equilibrium properties, and concrete non-vacuity checks:

1. **Satellite (7D)**: attitude quaternion $q \in \mathbb{R}^4$ and angular velocity
   $\omega \in \mathbb{R}^3$ with torque input $v \in \mathbb{R}^3$, inertia
   $I_S = \mathrm{diag}(5, 2, 1)$, skew-symmetric quaternion kinematics $\zeta(\omega)$,
   global $C^\infty$ / analytic smoothness, quaternion-norm conservation, and zero-torque
   kinetic energy conservation.
   *Notation note*: in the source equation $I_S^{-1}(v - w \times (I_S \omega))$, the symbol $w$
   is a typographical variant of the angular velocity state $\omega$ (the state is
   $x = (q, \omega) \in \mathbb{R}^4 \times \mathbb{R}^3$ and $v \in \mathbb{R}^3$ is the control
   torque).
2. **Planar Quadrotor (6D)**: state $(p_x, p_y, \phi, v_x, v_y, \dot{\phi}) \in \mathbb{R}^6$,
   rotor thrusts $(u_1, u_2) \in \mathbb{R}^2$, both parameterized and with concrete constants
   $m = 2.0576$, $g = 9.81$, $L = 0.25$, $J = 0.01$, global smoothness, and hover equilibrium.
3. **Coupled 3D Quadrotors ($12N$D)**: $N$ quadrotors with individual 12D rigid-body Euler-angle
   dynamics and centroid spring-damper coupling ($\alpha = 0.75$, $\gamma = 0.25$), state/input
   stacking equivalences to $\mathbb{R}^{12N}$ and $\mathbb{R}^{4N}$, smoothness away from the
   pitch gimbal-lock singularity $\cos \theta_i = 0$, and exact centroid decoupling.

## Main declarations

- Satellite: `satQuat`, `satOmega`, `satelliteInertia`, `satelliteInertiaInv`,
  `satelliteOmegaSkew`, `satelliteVecField`, `satelliteEuler`, `satelliteDisturbance`,
  `contDiff_satelliteVecField`, `sum_quat_mul_satelliteVecField_eq_zero`.
- Planar quadrotor: `planarQuadrotorVecFieldParam`, `planarQuadrotorVecField`,
  `planarQuadrotorEuler`, `planarQuadrotorDisturbance`, `contDiff_planarQuadrotorVecField`,
  `planarQuadrotorVecField_hover_eq_zero`.
- Coupled 3D quadrotors: `quad3DVecField`, `centroidPos`, `centroidVel`, `couplingAccel`,
  `coupledQuadVecField`, `coupledQuadEuler`, `coupledQuadVecFieldStacked`,
  `coupledQuadEulerStacked`, `coupledQuadDisturbance`, `contDiffAt_coupledQuadVecField`,
  `sum_couplingAccel_eq_zero`, `centroidAccel_decoupled`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_01203

open scoped Pointwise Matrix

/-! ### Satellite (7D) -/

/-- Extract the 4D attitude quaternion $q \in \mathbb{R}^4$ from a 7D satellite state
$x = (q, \omega) \in \mathbb{R}^7$. -/
def satQuat (x : Fin 7 → ℝ) : Fin 4 → ℝ :=
  fun i ↦ x (Fin.castAdd 3 i)

/-- Definitional expansion of `satQuat`. -/
theorem satQuat_def (x : Fin 7 → ℝ) :
    satQuat x = fun i ↦ x (Fin.castAdd 3 i) := by
  funext i; rw [satQuat]

/-- Component evaluation of `satQuat`. -/
@[simp, grind =]
lemma satQuat_apply (x : Fin 7 → ℝ) (i : Fin 4) :
    satQuat x i = x (Fin.castAdd 3 i) := by
  rw [satQuat]

/-- Extract the 3D angular velocity $\omega \in \mathbb{R}^3$ from a 7D satellite state
$x = (q, \omega) \in \mathbb{R}^7$. -/
def satOmega (x : Fin 7 → ℝ) : Fin 3 → ℝ :=
  fun j ↦ x (Fin.natAdd 4 j)

/-- Definitional expansion of `satOmega`. -/
theorem satOmega_def (x : Fin 7 → ℝ) :
    satOmega x = fun j ↦ x (Fin.natAdd 4 j) := by
  funext j; rw [satOmega]

/-- Component evaluation of `satOmega`. -/
@[simp, grind =]
lemma satOmega_apply (x : Fin 7 → ℝ) (j : Fin 3) :
    satOmega x j = x (Fin.natAdd 4 j) := by
  rw [satOmega]

/-- Diagonal entries `(5, 2, 1)` of the satellite inertia matrix $I_S$. -/
def satelliteInertiaDiag : Fin 3 → ℝ
  | 0 => 5
  | 1 => 2
  | 2 => 1

/-- Symmetric satellite inertia matrix $I_S = \mathrm{diag}(5, 2, 1)$. -/
def satelliteInertia : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal satelliteInertiaDiag

/-- Diagonal entries `(1/5, 1/2, 1)` of the inverse satellite inertia matrix $I_S^{-1}$. -/
noncomputable def satelliteInertiaInvDiag : Fin 3 → ℝ
  | 0 => 1 / 5
  | 1 => 1 / 2
  | 2 => 1

/-- Inverse satellite inertia matrix $I_S^{-1} = \mathrm{diag}(1/5, 1/2, 1)$. -/
noncomputable def satelliteInertiaInv : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal satelliteInertiaInvDiag

/-- Right-inverse identity $I_S I_S^{-1} = I_3$. -/
theorem satelliteInertia_mul_inv :
    satelliteInertia * satelliteInertiaInv = 1 := by
  rw [satelliteInertia, satelliteInertiaInv, Matrix.diagonal_mul_diagonal]
  ext i j
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> norm_num [satelliteInertiaDiag, satelliteInertiaInvDiag]

/-- Left-inverse identity $I_S^{-1} I_S = I_3$. -/
theorem satelliteInertiaInv_mul :
    satelliteInertiaInv * satelliteInertia = 1 := by
  rw [satelliteInertia, satelliteInertiaInv, Matrix.diagonal_mul_diagonal]
  ext i j
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> norm_num [satelliteInertiaDiag, satelliteInertiaInvDiag]

/-- Quaternion kinematics skew-symmetric matrix $\zeta(\omega) \in \mathbb{R}^{4 \times 4}$. -/
noncomputable def satelliteOmegaSkew (ω : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ (1 / 2 : ℝ) * match i, j with
    | 0, 0 => 0
    | 0, 1 => -ω 0
    | 0, 2 => -ω 1
    | 0, 3 => -ω 2
    | 1, 0 => ω 0
    | 1, 1 => 0
    | 1, 2 => ω 2
    | 1, 3 => -ω 1
    | 2, 0 => ω 1
    | 2, 1 => -ω 2
    | 2, 2 => 0
    | 2, 3 => ω 0
    | 3, 0 => ω 2
    | 3, 1 => ω 1
    | 3, 2 => -ω 0
    | 3, 3 => 0

/-- Skew-symmetry of the quaternion kinematics matrix: $\zeta(\omega)^\top = -\zeta(\omega)$. -/
theorem satelliteOmegaSkew_transpose (ω : Fin 3 → ℝ) :
    (satelliteOmegaSkew ω)ᵀ = -satelliteOmegaSkew ω := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, satelliteOmegaSkew, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> norm_num

/-- Orthogonality of $\zeta(\omega) q$ to $q$: $q \cdot (\zeta(\omega) q) = 0$. -/
theorem dotProduct_satelliteOmegaSkew_mulVec (q : Fin 4 → ℝ) (ω : Fin 3 → ℝ) :
    q ⬝ᵥ (satelliteOmegaSkew ω *ᵥ q) = 0 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, satelliteOmegaSkew, Matrix.of_apply]
  ring

/-- Continuous-time 7D satellite vector field
$\dot{x} = (\zeta(\omega) q,\; I_S^{-1}(v - \omega \times (I_S \omega)))$. -/
noncomputable def satelliteVecField (x : Fin 7 → ℝ) (v : Fin 3 → ℝ) : Fin 7 → ℝ :=
  fun k ↦
    if hk : k.1 < 4 then
      (satelliteOmegaSkew (satOmega x) *ᵥ satQuat x) ⟨k.1, hk⟩
    else
      (satelliteInertiaInv *ᵥ
        (v - satOmega x ⨯₃ (satelliteInertia *ᵥ satOmega x))) ⟨k.1 - 4, by omega⟩

/-- Quaternion coordinates of `satelliteVecField`. -/
theorem satelliteVecField_castAdd (x : Fin 7 → ℝ) (v : Fin 3 → ℝ) (i : Fin 4) :
    satelliteVecField x v (Fin.castAdd 3 i) =
      (satelliteOmegaSkew (satOmega x) *ᵥ satQuat x) i := by
  rw [satelliteVecField]
  simp only [Fin.val_castAdd, i.isLt, ↓reduceDIte, Fin.eta]

/-- Angular-velocity coordinates of `satelliteVecField`. -/
theorem satelliteVecField_natAdd (x : Fin 7 → ℝ) (v : Fin 3 → ℝ) (j : Fin 3) :
    satelliteVecField x v (Fin.natAdd 4 j) =
      (satelliteInertiaInv *ᵥ (v - satOmega x ⨯₃ (satelliteInertia *ᵥ satOmega x))) j := by
  rw [satelliteVecField]
  have hnot : ¬ (4 + j.1 < 4) := by omega
  simp only [Fin.val_natAdd, hnot, ↓reduceDIte]
  congr 1
  ext
  simp

/-- Forward Euler discrete-time dynamics $x_{k+1} = x_k + \Delta t \, \dot{x}_k$ for the 7D
satellite. -/
noncomputable def satelliteEuler (dt : ℝ) (x : Fin 7 → ℝ) (v : Fin 3 → ℝ) : Fin 7 → ℝ :=
  x + dt • satelliteVecField x v

/-- Definitional expansion of `satelliteEuler`. -/
theorem satelliteEuler_def (dt : ℝ) (x : Fin 7 → ℝ) (v : Fin 3 → ℝ) :
    satelliteEuler dt x v = x + dt • satelliteVecField x v := by
  rw [satelliteEuler]

/-- Component evaluation of `satelliteEuler`. -/
@[simp, grind =]
lemma satelliteEuler_apply (dt : ℝ) (x : Fin 7 → ℝ) (v : Fin 3 → ℝ) (k : Fin 7) :
    satelliteEuler dt x v k = x k + dt * satelliteVecField x v k := by
  rw [satelliteEuler]; rfl

/-- Constant disturbance scaling matrix $E = 5 \cdot 10^{-3} \cdot \mathrm{diag}(0,0,0,0,1,1,1)$
for the 7D satellite. -/
noncomputable def satelliteDisturbance : Matrix (Fin 7) (Fin 7) ℝ :=
  (5e-3 : ℝ) • Matrix.diagonal (fun k : Fin 7 ↦ if k.1 < 4 then (0 : ℝ) else 1)

private lemma contDiff_satCoord {n : WithTop ℕ∞} (k : Fin 7) :
    ContDiff ℝ n (fun p : (Fin 7 → ℝ) × (Fin 3 → ℝ) ↦ p.1 k) :=
  (contDiff_apply ℝ (fun _ : Fin 7 ↦ ℝ) k).comp contDiff_fst

private lemma contDiff_satInput {n : WithTop ℕ∞} (j : Fin 3) :
    ContDiff ℝ n (fun p : (Fin 7 → ℝ) × (Fin 3 → ℝ) ↦ p.2 j) :=
  (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) j).comp contDiff_snd

private lemma contDiff_satQuatComp {n : WithTop ℕ∞} (i : Fin 4) :
    ContDiff ℝ n (fun p : (Fin 7 → ℝ) × (Fin 3 → ℝ) ↦ satQuat p.1 i) := by
  simpa [satQuat_apply] using contDiff_satCoord (n := n) (Fin.castAdd 3 i)

private lemma contDiff_satOmegaComp {n : WithTop ℕ∞} (j : Fin 3) :
    ContDiff ℝ n (fun p : (Fin 7 → ℝ) × (Fin 3 → ℝ) ↦ satOmega p.1 j) := by
  simpa [satOmega_apply] using contDiff_satCoord (n := n) (Fin.natAdd 4 j)

private lemma contDiff_satelliteOmegaSkew_entry {n : WithTop ℕ∞} (i j : Fin 4) :
    ContDiff ℝ n (fun p : (Fin 7 → ℝ) × (Fin 3 → ℝ) ↦
      satelliteOmegaSkew (satOmega p.1) i j) := by
  simp only [satelliteOmegaSkew, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> dsimp only
  · exact contDiff_const
  · exact contDiff_const.mul (contDiff_satOmegaComp 0).neg
  · exact contDiff_const.mul (contDiff_satOmegaComp 1).neg
  · exact contDiff_const.mul (contDiff_satOmegaComp 2).neg
  · exact contDiff_const.mul (contDiff_satOmegaComp 0)
  · exact contDiff_const
  · exact contDiff_const.mul (contDiff_satOmegaComp 2)
  · exact contDiff_const.mul (contDiff_satOmegaComp 1).neg
  · exact contDiff_const.mul (contDiff_satOmegaComp 1)
  · exact contDiff_const.mul (contDiff_satOmegaComp 2).neg
  · exact contDiff_const
  · exact contDiff_const.mul (contDiff_satOmegaComp 0)
  · exact contDiff_const.mul (contDiff_satOmegaComp 2)
  · exact contDiff_const.mul (contDiff_satOmegaComp 1)
  · exact contDiff_const.mul (contDiff_satOmegaComp 0).neg
  · exact contDiff_const

private lemma contDiff_satelliteInertia_mulVec {n : WithTop ℕ∞} (j : Fin 3) :
    ContDiff ℝ n (fun p : (Fin 7 → ℝ) × (Fin 3 → ℝ) ↦
      (satelliteInertia *ᵥ satOmega p.1) j) := by
  simp only [satelliteInertia, Matrix.mulVec_diagonal]
  exact contDiff_const.mul (contDiff_satOmegaComp j)

private lemma contDiff_satelliteCross {n : WithTop ℕ∞} (j : Fin 3) :
    ContDiff ℝ n (fun p : (Fin 7 → ℝ) × (Fin 3 → ℝ) ↦
      (satOmega p.1 ⨯₃ (satelliteInertia *ᵥ satOmega p.1)) j) := by
  simp only [cross_apply]
  fin_cases j
  · exact ((contDiff_satOmegaComp 1).mul (contDiff_satelliteInertia_mulVec 2)).sub
      ((contDiff_satOmegaComp 2).mul (contDiff_satelliteInertia_mulVec 1))
  · exact ((contDiff_satOmegaComp 2).mul (contDiff_satelliteInertia_mulVec 0)).sub
      ((contDiff_satOmegaComp 0).mul (contDiff_satelliteInertia_mulVec 2))
  · exact ((contDiff_satOmegaComp 0).mul (contDiff_satelliteInertia_mulVec 1)).sub
      ((contDiff_satOmegaComp 1).mul (contDiff_satelliteInertia_mulVec 0))

/-- Joint smoothness of the continuous-time 7D satellite vector field on
$\mathbb{R}^7 \times \mathbb{R}^3$ for every smoothness order `n`. -/
theorem contDiff_satelliteVecField (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun p : (Fin 7 → ℝ) × (Fin 3 → ℝ) ↦ satelliteVecField p.1 p.2) := by
  refine contDiff_pi' fun k ↦ ?_
  by_cases hk : k.1 < 4
  · have hfun :
        (fun p : (Fin 7 → ℝ) × (Fin 3 → ℝ) ↦ satelliteVecField p.1 p.2 k) =
          fun p ↦ ∑ j : Fin 4,
            satelliteOmegaSkew (satOmega p.1) ⟨k.1, hk⟩ j * satQuat p.1 j := by
      ext p
      rw [satelliteVecField]
      simp [hk, Matrix.mulVec, dotProduct]
    rw [hfun]
    exact ContDiff.sum fun j _ ↦
      (contDiff_satelliteOmegaSkew_entry ⟨k.1, hk⟩ j).mul (contDiff_satQuatComp j)
  · have hfun :
        (fun p : (Fin 7 → ℝ) × (Fin 3 → ℝ) ↦ satelliteVecField p.1 p.2 k) =
          fun p ↦ satelliteInertiaInvDiag ⟨k.1 - 4, by omega⟩ *
            (p.2 ⟨k.1 - 4, by omega⟩ -
              (satOmega p.1 ⨯₃
                (satelliteInertia *ᵥ satOmega p.1)) ⟨k.1 - 4, by omega⟩) := by
      ext p
      rw [satelliteVecField]
      simp [hk, satelliteInertiaInv, Matrix.mulVec_diagonal]
    rw [hfun]
    exact contDiff_const.mul
      ((contDiff_satInput ⟨k.1 - 4, by omega⟩).sub
        (contDiff_satelliteCross ⟨k.1 - 4, by omega⟩))

/-- Joint smoothness of the forward Euler 7D satellite map for every timestep `dt` and smoothness
order `n`. -/
theorem contDiff_satelliteEuler (dt : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun p : (Fin 7 → ℝ) × (Fin 3 → ℝ) ↦ satelliteEuler dt p.1 p.2) :=
  contDiff_fst.add ((contDiff_satelliteVecField n).const_smul dt)

/-- Exact quaternion-norm derivative vanishing along the 7D satellite vector field:
$\sum_{i=0}^{3} q_i \dot{q}_i = 0$. -/
theorem sum_quat_mul_satelliteVecField_eq_zero (x : Fin 7 → ℝ) (v : Fin 3 → ℝ) :
    ∑ i : Fin 4, x (Fin.castAdd 3 i) * satelliteVecField x v (Fin.castAdd 3 i) = 0 := by
  have hdot :
      (∑ i : Fin 4, x (Fin.castAdd 3 i) * satelliteVecField x v (Fin.castAdd 3 i)) =
        satQuat x ⬝ᵥ (satelliteOmegaSkew (satOmega x) *ᵥ satQuat x) := by
    simp only [dotProduct, satQuat_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [satelliteVecField_castAdd]
  rw [hdot, dotProduct_satelliteOmegaSkew_mulVec]

/-- Zero-torque rotational kinetic energy conservation: $\omega \cdot (I_S \dot{\omega}) = 0$
when $v = 0$. -/
theorem satOmega_dot_inertia_accel_zero_torque (x : Fin 7 → ℝ) :
    satOmega x ⬝ᵥ
      (satelliteInertia *ᵥ fun j ↦ satelliteVecField x 0 (Fin.natAdd 4 j)) = 0 := by
  have hacc :
      (fun j ↦ satelliteVecField x 0 (Fin.natAdd 4 j)) =
        satelliteInertiaInv *ᵥ (-(satOmega x ⨯₃ (satelliteInertia *ᵥ satOmega x))) := by
    ext j
    rw [satelliteVecField_natAdd, zero_sub]
  rw [hacc, Matrix.mulVec_mulVec, satelliteInertia_mul_inv, Matrix.one_mulVec,
    dotProduct_neg, dot_self_cross, neg_zero]

/-- Any non-rotating state ($\omega = 0$) with zero torque ($v = 0$) is an equilibrium of the 7D
satellite dynamics. -/
theorem satelliteVecField_eq_zero_of_omega_zero (x : Fin 7 → ℝ) (hω : satOmega x = 0) :
    satelliteVecField x 0 = 0 := by
  have hsat : ∀ q : Fin 4 → ℝ, satelliteOmegaSkew 0 *ᵥ q = 0 := by
    intro q
    ext i
    simp only [Matrix.mulVec, dotProduct, satelliteOmegaSkew, Matrix.of_apply, Pi.zero_apply,
      Fin.sum_univ_four]
    fin_cases i <;> simp
  ext k
  by_cases hk : k.1 < 4
  · have hq : satelliteVecField x 0 k =
        (satelliteOmegaSkew (satOmega x) *ᵥ satQuat x) ⟨k.1, hk⟩ := by
      rw [satelliteVecField]; simp [hk]
    rw [hq, hω, hsat]
    rfl
  · have ha : satelliteVecField x 0 k =
        (satelliteInertiaInv *ᵥ
          (0 - satOmega x ⨯₃ (satelliteInertia *ᵥ satOmega x))) ⟨k.1 - 4, by omega⟩ := by
      rw [satelliteVecField]; simp [hk]
    rw [ha, hω]
    simp

/-! ### Planar Quadrotor (6D) -/

/-- Default planar quadrotor mass $m = 2.0576$. -/
def planarMass : ℝ := 2.0576

/-- Default gravitational acceleration $g = 9.81$. -/
def planarGravity : ℝ := 9.81

/-- Default planar quadrotor arm length $L = 0.25$. -/
def planarArmLength : ℝ := 0.25

/-- Default planar quadrotor pitch moment of inertia $J = 0.01$. -/
def planarInertia : ℝ := 0.01

/-- Parameterized continuous-time 6D planar quadrotor vector field with state
$(p_x, p_y, \phi, v_x, v_y, \dot{\phi}) \in \mathbb{R}^6$ and rotor thrusts
$(u_1, u_2) \in \mathbb{R}^2$. -/
noncomputable def planarQuadrotorVecFieldParam (m g L J : ℝ) (x : Fin 6 → ℝ) (u : Fin 2 → ℝ) :
    Fin 6 → ℝ :=
  fun i ↦ match i with
    | 0 => x 3
    | 1 => x 4
    | 2 => x 5
    | 3 => -(1 / m) * (u 0 + u 1) * Real.sin (x 2)
    | 4 => (1 / m) * (u 0 + u 1) * Real.cos (x 2) - g
    | 5 => (L / J) * (u 1 - u 0)

/-- Component evaluation of `planarQuadrotorVecFieldParam`. -/
@[simp, grind =]
lemma planarQuadrotorVecFieldParam_apply (m g L J : ℝ) (x : Fin 6 → ℝ) (u : Fin 2 → ℝ)
    (i : Fin 6) :
    planarQuadrotorVecFieldParam m g L J x u i = match i with
      | 0 => x 3
      | 1 => x 4
      | 2 => x 5
      | 3 => -(1 / m) * (u 0 + u 1) * Real.sin (x 2)
      | 4 => (1 / m) * (u 0 + u 1) * Real.cos (x 2) - g
      | 5 => (L / J) * (u 1 - u 0) := by
  rw [planarQuadrotorVecFieldParam.eq_def]
  fin_cases i <;> rfl

/-- Continuous-time 6D planar quadrotor vector field instantiated with `planarMass`,
`planarGravity`, `planarArmLength`, and `planarInertia`. -/
noncomputable def planarQuadrotorVecField (x : Fin 6 → ℝ) (u : Fin 2 → ℝ) : Fin 6 → ℝ :=
  planarQuadrotorVecFieldParam planarMass planarGravity planarArmLength planarInertia x u

/-- Definitional expansion of `planarQuadrotorVecField`. -/
theorem planarQuadrotorVecField_def (x : Fin 6 → ℝ) (u : Fin 2 → ℝ) :
    planarQuadrotorVecField x u =
      planarQuadrotorVecFieldParam
        planarMass planarGravity planarArmLength planarInertia x u := by
  rw [planarQuadrotorVecField]

/-- Parameterized forward Euler discrete-time dynamics for the 6D planar quadrotor. -/
noncomputable def planarQuadrotorEulerParam (m g L J dt : ℝ) (x : Fin 6 → ℝ) (u : Fin 2 → ℝ) :
    Fin 6 → ℝ :=
  x + dt • planarQuadrotorVecFieldParam m g L J x u

/-- Forward Euler discrete-time dynamics for the 6D planar quadrotor with concrete defaults. -/
noncomputable def planarQuadrotorEuler (dt : ℝ) (x : Fin 6 → ℝ) (u : Fin 2 → ℝ) : Fin 6 → ℝ :=
  x + dt • planarQuadrotorVecField x u

/-- Constant disturbance scaling matrix $E = 5 \cdot 10^{-2} \cdot \mathrm{diag}(0,0,0,1,1,0)$
for the 6D planar quadrotor. -/
noncomputable def planarQuadrotorDisturbance : Matrix (Fin 6) (Fin 6) ℝ :=
  (5e-2 : ℝ) • Matrix.diagonal (fun i : Fin 6 ↦ if i = 3 ∨ i = 4 then (1 : ℝ) else 0)

/-- Joint smoothness of `planarQuadrotorVecFieldParam` on $\mathbb{R}^6 \times \mathbb{R}^2$ for
every parameter tuple and every smoothness order `n`. -/
theorem contDiff_planarQuadrotorVecFieldParam (m g L J : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n
      (fun p : (Fin 6 → ℝ) × (Fin 2 → ℝ) ↦ planarQuadrotorVecFieldParam m g L J p.1 p.2) := by
  refine contDiff_pi' fun i ↦ ?_
  have hx : ∀ k : Fin 6, ContDiff ℝ n (fun p : (Fin 6 → ℝ) × (Fin 2 → ℝ) ↦ p.1 k) :=
    fun k ↦ (contDiff_apply ℝ (fun _ : Fin 6 ↦ ℝ) k).comp contDiff_fst
  have hu : ∀ k : Fin 2, ContDiff ℝ n (fun p : (Fin 6 → ℝ) × (Fin 2 → ℝ) ↦ p.2 k) :=
    fun k ↦ (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) k).comp contDiff_snd
  fin_cases i <;> simp only [planarQuadrotorVecFieldParam_apply]
  · exact hx 3
  · exact hx 4
  · exact hx 5
  · exact (contDiff_const.mul ((hu 0).add (hu 1))).mul (Real.contDiff_sin.comp (hx 2))
  · exact ((contDiff_const.mul ((hu 0).add (hu 1))).mul
      (Real.contDiff_cos.comp (hx 2))).sub contDiff_const
  · exact contDiff_const.mul ((hu 1).sub (hu 0))

/-- Joint smoothness of `planarQuadrotorVecField` for every smoothness order `n`. -/
theorem contDiff_planarQuadrotorVecField (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun p : (Fin 6 → ℝ) × (Fin 2 → ℝ) ↦ planarQuadrotorVecField p.1 p.2) :=
  contDiff_planarQuadrotorVecFieldParam _ _ _ _ n

/-- Joint smoothness of `planarQuadrotorEulerParam` for every timestep `dt` and smoothness order
`n`. -/
theorem contDiff_planarQuadrotorEulerParam (m g L J dt : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n
      (fun p : (Fin 6 → ℝ) × (Fin 2 → ℝ) ↦ planarQuadrotorEulerParam m g L J dt p.1 p.2) :=
  contDiff_fst.add ((contDiff_planarQuadrotorVecFieldParam m g L J n).const_smul dt)

/-- Joint smoothness of `planarQuadrotorEuler` for every timestep `dt` and smoothness order `n`.
-/
theorem contDiff_planarQuadrotorEuler (dt : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun p : (Fin 6 → ℝ) × (Fin 2 → ℝ) ↦ planarQuadrotorEuler dt p.1 p.2) :=
  contDiff_fst.add ((contDiff_planarQuadrotorVecField n).const_smul dt)

/-- Hover equilibrium theorem for the parameterized planar quadrotor: zero pitch, zero velocities,
and balanced rotor thrusts $u_1 = u_2 = m g / 2$ give $\dot{x} = 0$ at any position $(p_x, p_y)$.
-/
theorem planarQuadrotorVecFieldParam_hover_eq_zero {m : ℝ} (hm : m ≠ 0) (g L J : ℝ)
    {x : Fin 6 → ℝ} {u : Fin 2 → ℝ} (hφ : x 2 = 0) (hvx : x 3 = 0) (hvy : x 4 = 0)
    (hdφ : x 5 = 0) (hu0 : u 0 = m * g / 2) (hu1 : u 1 = m * g / 2) :
    planarQuadrotorVecFieldParam m g L J x u = 0 := by
  ext i
  fin_cases i <;>
    simp only [planarQuadrotorVecFieldParam_apply, Pi.zero_apply, hφ, hvx, hvy, hdφ, hu0, hu1,
      Real.sin_zero, Real.cos_zero]
  · ring
  · field_simp [hm]
    ring
  · ring

/-- Hover equilibrium theorem for the planar quadrotor with concrete default parameters. -/
theorem planarQuadrotorVecField_hover_eq_zero {x : Fin 6 → ℝ} {u : Fin 2 → ℝ}
    (hφ : x 2 = 0) (hvx : x 3 = 0) (hvy : x 4 = 0) (hdφ : x 5 = 0)
    (hu0 : u 0 = planarMass * planarGravity / 2)
    (hu1 : u 1 = planarMass * planarGravity / 2) :
    planarQuadrotorVecField x u = 0 :=
  planarQuadrotorVecFieldParam_hover_eq_zero (by norm_num [planarMass]) planarGravity
    planarArmLength planarInertia hφ hvx hvy hdφ hu0 hu1

/-- Discrete-time hover invariance under forward Euler for the planar quadrotor. -/
theorem planarQuadrotorEuler_hover_eq_self (dt : ℝ) {x : Fin 6 → ℝ} {u : Fin 2 → ℝ}
    (hφ : x 2 = 0) (hvx : x 3 = 0) (hvy : x 4 = 0) (hdφ : x 5 = 0)
    (hu0 : u 0 = planarMass * planarGravity / 2)
    (hu1 : u 1 = planarMass * planarGravity / 2) :
    planarQuadrotorEuler dt x u = x := by
  rw [planarQuadrotorEuler, planarQuadrotorVecField_hover_eq_zero hφ hvx hvy hdφ hu0 hu1,
    smul_zero, add_zero]

/-! ### Coupled 3D Quadrotors (`12N`D) -/

/-- Index equivalence stacking `N` quadrotor blocks of dimension `k` into `Fin (k * N)`. -/
def quadBlockIndexEquiv (N k : ℕ) : Fin N × Fin k ≃ Fin (k * N) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm N k))

/-- Equivalence between per-quadrotor vectors `Fin N → Fin k → ℝ` and stacked vectors
`Fin (k * N) → ℝ`. -/
def quadBlockEquiv (N k : ℕ) : (Fin N → Fin k → ℝ) ≃ (Fin (k * N) → ℝ) where
  toFun x idx :=
    let p := (quadBlockIndexEquiv N k).symm idx
    x p.1 p.2
  invFun v i j := v (quadBlockIndexEquiv N k (i, j))
  left_inv x := by
    ext i j
    simp
  right_inv v := by
    ext idx
    simp

/-- State stacking equivalence between `Fin N → Fin 12 → ℝ` and `Fin (12 * N) → ℝ`. -/
def stackQuadState (N : ℕ) : (Fin N → Fin 12 → ℝ) ≃ (Fin (12 * N) → ℝ) :=
  quadBlockEquiv N 12

/-- Input stacking equivalence between `Fin N → Fin 4 → ℝ` and `Fin (4 * N) → ℝ`. -/
def stackQuadInput (N : ℕ) : (Fin N → Fin 4 → ℝ) ≃ (Fin (4 * N) → ℝ) :=
  quadBlockEquiv N 4

/-- Component evaluation of `stackQuadState`. -/
@[simp, grind =]
lemma stackQuadState_apply (N : ℕ) (x : Fin N → Fin 12 → ℝ) (idx : Fin (12 * N)) :
    stackQuadState N x idx =
      x ((quadBlockIndexEquiv N 12).symm idx).1 ((quadBlockIndexEquiv N 12).symm idx).2 := by
  rfl

/-- Component evaluation of `(stackQuadState N).symm`. -/
@[simp, grind =]
lemma stackQuadState_symm_apply (N : ℕ) (x : Fin (12 * N) → ℝ) (i : Fin N) (j : Fin 12) :
    (stackQuadState N).symm x i j = x (quadBlockIndexEquiv N 12 (i, j)) := by
  rfl

/-- Component evaluation of `stackQuadInput`. -/
@[simp, grind =]
lemma stackQuadInput_apply (N : ℕ) (u : Fin N → Fin 4 → ℝ) (idx : Fin (4 * N)) :
    stackQuadInput N u idx =
      u ((quadBlockIndexEquiv N 4).symm idx).1 ((quadBlockIndexEquiv N 4).symm idx).2 := by
  rfl

/-- Component evaluation of `(stackQuadInput N).symm`. -/
@[simp, grind =]
lemma stackQuadInput_symm_apply (N : ℕ) (u : Fin (4 * N) → ℝ) (i : Fin N) (j : Fin 4) :
    (stackQuadInput N).symm u i j = u (quadBlockIndexEquiv N 4 (i, j)) := by
  rfl

private lemma contDiff_quadBlockEquiv (N k : ℕ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (quadBlockEquiv N k) :=
  contDiff_pi' fun idx ↦ contDiff_apply_apply ℝ
    ((quadBlockIndexEquiv N k).symm idx).1 ((quadBlockIndexEquiv N k).symm idx).2

private lemma contDiff_quadBlockEquiv_symm (N k : ℕ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (quadBlockEquiv N k).symm :=
  contDiff_pi' fun i ↦ contDiff_pi' fun j ↦
    contDiff_apply ℝ (fun _ : Fin (k * N) ↦ ℝ) (quadBlockIndexEquiv N k (i, j))

/-- Uncoupled 12D single-quadrotor continuous-time vector field with state
$\xi = (p_x, p_y, p_z, \phi, \theta, \psi, v_x, v_y, v_z, p, q, r) \in \mathbb{R}^{12}$ and input
$\upsilon = (T, \tau_\phi, \tau_\theta, \tau_\psi) \in \mathbb{R}^4$. -/
noncomputable def quad3DVecField (m g Jx Jy Jz : ℝ) (ξ : Fin 12 → ℝ) (υ : Fin 4 → ℝ) :
    Fin 12 → ℝ :=
  fun j ↦ match j with
    | 0 => ξ 6
    | 1 => ξ 7
    | 2 => ξ 8
    | 3 => ξ 9 + (ξ 10 * Real.sin (ξ 3) + ξ 11 * Real.cos (ξ 3)) * Real.tan (ξ 4)
    | 4 => ξ 10 * Real.cos (ξ 3) - ξ 11 * Real.sin (ξ 3)
    | 5 => (ξ 10 * Real.sin (ξ 3) + ξ 11 * Real.cos (ξ 3)) / Real.cos (ξ 4)
    | 6 => (υ 0 / m) *
        (Real.cos (ξ 5) * Real.sin (ξ 4) * Real.cos (ξ 3) + Real.sin (ξ 5) * Real.sin (ξ 3))
    | 7 => (υ 0 / m) *
        (Real.sin (ξ 5) * Real.sin (ξ 4) * Real.cos (ξ 3) - Real.cos (ξ 5) * Real.sin (ξ 3))
    | 8 => (υ 0 / m) * (Real.cos (ξ 4) * Real.cos (ξ 3)) - g
    | 9 => ((Jy - Jz) / Jx) * ξ 10 * ξ 11 + υ 1 / Jx
    | 10 => ((Jz - Jx) / Jy) * ξ 9 * ξ 11 + υ 2 / Jy
    | 11 => ((Jx - Jy) / Jz) * ξ 9 * ξ 10 + υ 3 / Jz

/-- Component evaluation of `quad3DVecField`. -/
@[simp, grind =]
lemma quad3DVecField_apply (m g Jx Jy Jz : ℝ) (ξ : Fin 12 → ℝ) (υ : Fin 4 → ℝ) (j : Fin 12) :
    quad3DVecField m g Jx Jy Jz ξ υ j = match j with
      | 0 => ξ 6
      | 1 => ξ 7
      | 2 => ξ 8
      | 3 => ξ 9 + (ξ 10 * Real.sin (ξ 3) + ξ 11 * Real.cos (ξ 3)) * Real.tan (ξ 4)
      | 4 => ξ 10 * Real.cos (ξ 3) - ξ 11 * Real.sin (ξ 3)
      | 5 => (ξ 10 * Real.sin (ξ 3) + ξ 11 * Real.cos (ξ 3)) / Real.cos (ξ 4)
      | 6 => (υ 0 / m) *
          (Real.cos (ξ 5) * Real.sin (ξ 4) * Real.cos (ξ 3) + Real.sin (ξ 5) * Real.sin (ξ 3))
      | 7 => (υ 0 / m) *
          (Real.sin (ξ 5) * Real.sin (ξ 4) * Real.cos (ξ 3) - Real.cos (ξ 5) * Real.sin (ξ 3))
      | 8 => (υ 0 / m) * (Real.cos (ξ 4) * Real.cos (ξ 3)) - g
      | 9 => ((Jy - Jz) / Jx) * ξ 10 * ξ 11 + υ 1 / Jx
      | 10 => ((Jz - Jx) / Jy) * ξ 9 * ξ 11 + υ 2 / Jy
      | 11 => ((Jx - Jy) / Jz) * ξ 9 * ξ 10 + υ 3 / Jz := by
  rw [quad3DVecField.eq_def]
  fin_cases j <;> rfl

/-- Local smoothness of the 12D single-quadrotor vector field away from pitch gimbal lock
$\cos \theta = 0$. -/
theorem contDiffAt_quad3DVecField (m g Jx Jy Jz : ℝ) {ξ : Fin 12 → ℝ} {υ : Fin 4 → ℝ}
    (hθ : Real.cos (ξ 4) ≠ 0) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n
      (fun p : (Fin 12 → ℝ) × (Fin 4 → ℝ) ↦ quad3DVecField m g Jx Jy Jz p.1 p.2) (ξ, υ) := by
  refine contDiffAt_pi' fun j ↦ ?_
  have hξ : ∀ k : Fin 12,
      ContDiffAt ℝ n (fun p : (Fin 12 → ℝ) × (Fin 4 → ℝ) ↦ p.1 k) (ξ, υ) :=
    fun k ↦ ((contDiff_apply ℝ (fun _ : Fin 12 ↦ ℝ) k).comp contDiff_fst).contDiffAt
  have hυ : ∀ k : Fin 4,
      ContDiffAt ℝ n (fun p : (Fin 12 → ℝ) × (Fin 4 → ℝ) ↦ p.2 k) (ξ, υ) :=
    fun k ↦ ((contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) k).comp contDiff_snd).contDiffAt
  have hsin3 := Real.contDiff_sin.contDiffAt.comp (ξ, υ) (hξ 3)
  have hcos3 := Real.contDiff_cos.contDiffAt.comp (ξ, υ) (hξ 3)
  have hsin4 := Real.contDiff_sin.contDiffAt.comp (ξ, υ) (hξ 4)
  have hcos4 := Real.contDiff_cos.contDiffAt.comp (ξ, υ) (hξ 4)
  have hsin5 := Real.contDiff_sin.contDiffAt.comp (ξ, υ) (hξ 5)
  have hcos5 := Real.contDiff_cos.contDiffAt.comp (ξ, υ) (hξ 5)
  have htan4 : ContDiffAt ℝ n (fun p : (Fin 12 → ℝ) × (Fin 4 → ℝ) ↦ Real.tan (p.1 4)) (ξ, υ) := by
    simp_rw [Real.tan_eq_sin_div_cos]
    exact hsin4.div hcos4 hθ
  have hcomb : ContDiffAt ℝ n
      (fun p : (Fin 12 → ℝ) × (Fin 4 → ℝ) ↦
        p.1 10 * Real.sin (p.1 3) + p.1 11 * Real.cos (p.1 3)) (ξ, υ) :=
    ((hξ 10).mul hsin3).add ((hξ 11).mul hcos3)
  fin_cases j <;> simp only [quad3DVecField_apply]
  · exact hξ 6
  · exact hξ 7
  · exact hξ 8
  · exact (hξ 9).add (hcomb.mul htan4)
  · exact ((hξ 10).mul hcos3).sub ((hξ 11).mul hsin3)
  · exact hcomb.div hcos4 hθ
  · exact ((hυ 0).div_const m).mul (((hcos5.mul hsin4).mul hcos3).add (hsin5.mul hsin3))
  · exact ((hυ 0).div_const m).mul (((hsin5.mul hsin4).mul hcos3).sub (hcos5.mul hsin3))
  · exact (((hυ 0).div_const m).mul (hcos4.mul hcos3)).sub contDiffAt_const
  · exact ((contDiffAt_const.mul (hξ 10)).mul (hξ 11)).add ((hυ 1).div_const Jx)
  · exact ((contDiffAt_const.mul (hξ 9)).mul (hξ 11)).add ((hυ 2).div_const Jy)
  · exact ((contDiffAt_const.mul (hξ 9)).mul (hξ 10)).add ((hυ 3).div_const Jz)

/-- Hover equilibrium for a single 12D quadrotor: zero Euler angles, zero velocities, zero body
angular rates, thrust $T = m g$, and zero body torques yield $\dot{\xi} = 0$. -/
theorem quad3DVecField_hover_eq_zero {m : ℝ} (hm : m ≠ 0) (g Jx Jy Jz : ℝ)
    {ξ : Fin 12 → ℝ} {υ : Fin 4 → ℝ}
    (hφ : ξ 3 = 0) (hθ : ξ 4 = 0) (hψ : ξ 5 = 0)
    (hvx : ξ 6 = 0) (hvy : ξ 7 = 0) (hvz : ξ 8 = 0)
    (hp : ξ 9 = 0) (hq : ξ 10 = 0) (hr : ξ 11 = 0)
    (hT : υ 0 = m * g) (hτφ : υ 1 = 0) (hτθ : υ 2 = 0) (hτψ : υ 3 = 0) :
    quad3DVecField m g Jx Jy Jz ξ υ = 0 := by
  ext j
  fin_cases j <;>
    simp only [quad3DVecField_apply, Pi.zero_apply, hφ, hθ, hψ, hvx, hvy, hvz, hp, hq, hr, hT,
      hτφ, hτθ, hτψ, Real.sin_zero, Real.cos_zero, Real.tan_zero, mul_zero, zero_mul, add_zero,
      sub_zero, mul_one, div_eq_mul_inv]
  rw [mul_right_comm, mul_inv_cancel₀ hm, one_mul, sub_self]

/-- Default spring coupling stiffness $\alpha = 0.75$ for coupled 3D quadrotors. -/
def coupledQuadDefaultAlpha : ℝ := 0.75

/-- Default damping coupling gain $\gamma = 0.25$ for coupled 3D quadrotors. -/
def coupledQuadDefaultGamma : ℝ := 0.25

/-- Swarm centroid position $\bar{p} = \frac{1}{N} \sum_{i=1}^N p_i \in \mathbb{R}^3$. -/
noncomputable def centroidPos {N : ℕ} (x : Fin N → Fin 12 → ℝ) (c : Fin 3) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, x i ⟨c.1, by omega⟩

/-- Swarm centroid velocity $\bar{v} = \frac{1}{N} \sum_{i=1}^N v_i \in \mathbb{R}^3$. -/
noncomputable def centroidVel {N : ℕ} (x : Fin N → Fin 12 → ℝ) (c : Fin 3) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, x i ⟨6 + c.1, by omega⟩

/-- Centroid spring-damper coupling acceleration
$a_i^{\mathrm{coup}} = -\alpha N (p_i - \bar{p}) - \gamma (v_i - \bar{v}) \in \mathbb{R}^3$
applied to quadrotor `i`. -/
noncomputable def couplingAccel {N : ℕ} (α γ : ℝ) (x : Fin N → Fin 12 → ℝ)
    (i : Fin N) (c : Fin 3) : ℝ :=
  -α * (N : ℝ) * (x i ⟨c.1, by omega⟩ - centroidPos x c) -
    γ * (x i ⟨6 + c.1, by omega⟩ - centroidVel x c)

/-- Continuous-time coupled vector field for `N` 3D quadrotors on `Fin N → Fin 12 → ℝ`. -/
noncomputable def coupledQuadVecField {N : ℕ} (m g Jx Jy Jz α γ : ℝ)
    (x : Fin N → Fin 12 → ℝ) (u : Fin N → Fin 4 → ℝ) (i : Fin N) (j : Fin 12) : ℝ :=
  quad3DVecField m g Jx Jy Jz (x i) (u i) j +
    if hj : 6 ≤ j.1 ∧ j.1 < 9 then couplingAccel α γ x i ⟨j.1 - 6, by omega⟩ else 0

/-- Forward Euler discrete-time update for `N` coupled 3D quadrotors on `Fin N → Fin 12 → ℝ`. -/
noncomputable def coupledQuadEuler {N : ℕ} (m g Jx Jy Jz α γ dt : ℝ)
    (x : Fin N → Fin 12 → ℝ) (u : Fin N → Fin 4 → ℝ) : Fin N → Fin 12 → ℝ :=
  fun i ↦ x i + dt • coupledQuadVecField m g Jx Jy Jz α γ x u i

/-- Stacked continuous-time coupled 3D quadrotor vector field on $\mathbb{R}^{12N}$. -/
noncomputable def coupledQuadVecFieldStacked {N : ℕ} (m g Jx Jy Jz α γ : ℝ)
    (x : Fin (12 * N) → ℝ) (u : Fin (4 * N) → ℝ) : Fin (12 * N) → ℝ :=
  stackQuadState N
    (coupledQuadVecField m g Jx Jy Jz α γ ((stackQuadState N).symm x) ((stackQuadInput N).symm u))

/-- Stacked forward Euler discrete-time update on $\mathbb{R}^{12N}$. -/
noncomputable def coupledQuadEulerStacked {N : ℕ} (m g Jx Jy Jz α γ dt : ℝ)
    (x : Fin (12 * N) → ℝ) (u : Fin (4 * N) → ℝ) : Fin (12 * N) → ℝ :=
  x + dt • coupledQuadVecFieldStacked m g Jx Jy Jz α γ x u

/-- Compatibility between stacked and unstacked coupled Euler updates via `stackQuadState`. -/
theorem coupledQuadEulerStacked_eq {N : ℕ} (m g Jx Jy Jz α γ dt : ℝ)
    (x : Fin N → Fin 12 → ℝ) (u : Fin N → Fin 4 → ℝ) :
    coupledQuadEulerStacked m g Jx Jy Jz α γ dt (stackQuadState N x) (stackQuadInput N u) =
      stackQuadState N (coupledQuadEuler m g Jx Jy Jz α γ dt x u) := by
  ext idx
  simp [coupledQuadEulerStacked, coupledQuadVecFieldStacked, coupledQuadEuler]

/-- Constant disturbance scaling matrix $E = 2 \cdot 10^{-2} \cdot I_{12N}$ for `N` coupled 3D
quadrotors. -/
noncomputable def coupledQuadDisturbance (N : ℕ) : Matrix (Fin (12 * N)) (Fin (12 * N)) ℝ :=
  (2e-2 : ℝ) • (1 : Matrix (Fin (12 * N)) (Fin (12 * N)) ℝ)

private lemma contDiff_centroidPos {N : ℕ} (c : Fin 3) (n : WithTop ℕ∞) :
    ContDiff ℝ n
      (fun p : (Fin N → Fin 12 → ℝ) × (Fin N → Fin 4 → ℝ) ↦ centroidPos p.1 c) := by
  simp only [centroidPos]
  exact contDiff_const.mul
    (ContDiff.sum fun k _ ↦
      (contDiff_apply_apply ℝ k (⟨c.1, by omega⟩ : Fin 12)).comp contDiff_fst)

private lemma contDiff_centroidVel {N : ℕ} (c : Fin 3) (n : WithTop ℕ∞) :
    ContDiff ℝ n
      (fun p : (Fin N → Fin 12 → ℝ) × (Fin N → Fin 4 → ℝ) ↦ centroidVel p.1 c) := by
  simp only [centroidVel]
  exact contDiff_const.mul
    (ContDiff.sum fun k _ ↦
      (contDiff_apply_apply ℝ k (⟨6 + c.1, by omega⟩ : Fin 12)).comp contDiff_fst)

private lemma contDiff_couplingAccel {N : ℕ} (α γ : ℝ) (i : Fin N) (c : Fin 3)
    (n : WithTop ℕ∞) :
    ContDiff ℝ n
      (fun p : (Fin N → Fin 12 → ℝ) × (Fin N → Fin 4 → ℝ) ↦ couplingAccel α γ p.1 i c) := by
  simp only [couplingAccel]
  have hp : ContDiff ℝ n (fun p : (Fin N → Fin 12 → ℝ) × (Fin N → Fin 4 → ℝ) ↦
      p.1 i ⟨c.1, by omega⟩) :=
    (contDiff_apply_apply ℝ i (⟨c.1, by omega⟩ : Fin 12)).comp contDiff_fst
  have hv : ContDiff ℝ n (fun p : (Fin N → Fin 12 → ℝ) × (Fin N → Fin 4 → ℝ) ↦
      p.1 i ⟨6 + c.1, by omega⟩) :=
    (contDiff_apply_apply ℝ i (⟨6 + c.1, by omega⟩ : Fin 12)).comp contDiff_fst
  exact (contDiff_const.mul (hp.sub (contDiff_centroidPos c n))).sub
    (contDiff_const.mul (hv.sub (contDiff_centroidVel c n)))

/-- Local smoothness of the coupled `12N`-D quadrotor vector field on
`(Fin N → Fin 12 → ℝ) × (Fin N → Fin 4 → ℝ)` away from pitch gimbal lock $\cos \theta_i = 0$
for all $i$. -/
theorem contDiffAt_coupledQuadVecField {N : ℕ} (m g Jx Jy Jz α γ : ℝ)
    {x : Fin N → Fin 12 → ℝ} {u : Fin N → Fin 4 → ℝ}
    (hθ : ∀ i : Fin N, Real.cos (x i 4) ≠ 0) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n
      (fun p : (Fin N → Fin 12 → ℝ) × (Fin N → Fin 4 → ℝ) ↦
        coupledQuadVecField m g Jx Jy Jz α γ p.1 p.2) (x, u) := by
  refine contDiffAt_pi' fun i ↦ contDiffAt_pi' fun j ↦ ?_
  have hproj : ContDiff ℝ n
      (fun p : (Fin N → Fin 12 → ℝ) × (Fin N → Fin 4 → ℝ) ↦ (p.1 i, p.2 i)) :=
    ((contDiff_apply ℝ (fun _ : Fin N ↦ Fin 12 → ℝ) i).comp contDiff_fst).prodMk
      ((contDiff_apply ℝ (fun _ : Fin N ↦ Fin 4 → ℝ) i).comp contDiff_snd)
  have hsingleBase : ContDiffAt ℝ n
      (fun p : (Fin 12 → ℝ) × (Fin 4 → ℝ) ↦ quad3DVecField m g Jx Jy Jz p.1 p.2 j)
      (x i, u i) :=
    contDiffAt_pi.mp (contDiffAt_quad3DVecField m g Jx Jy Jz (hθ i) n) j
  have h3d : ContDiffAt ℝ n
      (fun p : (Fin N → Fin 12 → ℝ) × (Fin N → Fin 4 → ℝ) ↦
        quad3DVecField m g Jx Jy Jz (p.1 i) (p.2 i) j) (x, u) := by
    simpa only [Function.comp_def] using hsingleBase.comp (x, u) hproj.contDiffAt
  by_cases hj : 6 ≤ j.1 ∧ j.1 < 9
  · have hcoup : ContDiffAt ℝ n
        (fun p : (Fin N → Fin 12 → ℝ) × (Fin N → Fin 4 → ℝ) ↦
          couplingAccel α γ p.1 i ⟨j.1 - 6, by omega⟩) (x, u) :=
      (contDiff_couplingAccel α γ i ⟨j.1 - 6, by omega⟩ n).contDiffAt
    simpa [coupledQuadVecField, hj] using h3d.add hcoup
  · simpa [coupledQuadVecField, hj] using h3d

/-- Local smoothness of the forward Euler coupled 3D quadrotor map away from pitch gimbal lock. -/
theorem contDiffAt_coupledQuadEuler {N : ℕ} (m g Jx Jy Jz α γ dt : ℝ)
    {x : Fin N → Fin 12 → ℝ} {u : Fin N → Fin 4 → ℝ}
    (hθ : ∀ i : Fin N, Real.cos (x i 4) ≠ 0) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n
      (fun p : (Fin N → Fin 12 → ℝ) × (Fin N → Fin 4 → ℝ) ↦
        coupledQuadEuler m g Jx Jy Jz α γ dt p.1 p.2) (x, u) :=
  contDiffAt_fst.add
    ((contDiffAt_coupledQuadVecField m g Jx Jy Jz α γ hθ n).const_smul dt)

/-- Local smoothness of the stacked `12N`-D coupled quadrotor vector field on
$\mathbb{R}^{12N} \times \mathbb{R}^{4N}$ away from pitch gimbal lock. -/
theorem contDiffAt_coupledQuadVecFieldStacked {N : ℕ} (m g Jx Jy Jz α γ : ℝ)
    {x : Fin (12 * N) → ℝ} {u : Fin (4 * N) → ℝ}
    (hθ : ∀ i : Fin N, Real.cos ((stackQuadState N).symm x i 4) ≠ 0) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n
      (fun p : (Fin (12 * N) → ℝ) × (Fin (4 * N) → ℝ) ↦
        coupledQuadVecFieldStacked m g Jx Jy Jz α γ p.1 p.2) (x, u) := by
  have hunstack : ContDiff ℝ n
      (fun p : (Fin (12 * N) → ℝ) × (Fin (4 * N) → ℝ) ↦
        ((stackQuadState N).symm p.1, (stackQuadInput N).symm p.2)) :=
    ((contDiff_quadBlockEquiv_symm N 12 n).comp contDiff_fst).prodMk
      ((contDiff_quadBlockEquiv_symm N 4 n).comp contDiff_snd)
  have hbase : ContDiffAt ℝ n
      (fun p : (Fin N → Fin 12 → ℝ) × (Fin N → Fin 4 → ℝ) ↦
        coupledQuadVecField m g Jx Jy Jz α γ p.1 p.2)
      ((stackQuadState N).symm x, (stackQuadInput N).symm u) :=
    contDiffAt_coupledQuadVecField m g Jx Jy Jz α γ hθ n
  have hmid : ContDiffAt ℝ n
      (fun p : (Fin (12 * N) → ℝ) × (Fin (4 * N) → ℝ) ↦
        coupledQuadVecField m g Jx Jy Jz α γ
          ((stackQuadState N).symm p.1) ((stackQuadInput N).symm p.2)) (x, u) := by
    simpa only [Function.comp_def] using hbase.comp (x, u) hunstack.contDiffAt
  simpa only [Function.comp_def, coupledQuadVecFieldStacked, stackQuadState] using
    (contDiff_quadBlockEquiv N 12 n).contDiffAt.comp (x, u) hmid

/-- Local smoothness of the stacked forward Euler coupled 3D quadrotor map on
$\mathbb{R}^{12N} \times \mathbb{R}^{4N}$ away from pitch gimbal lock. -/
theorem contDiffAt_coupledQuadEulerStacked {N : ℕ} (m g Jx Jy Jz α γ dt : ℝ)
    {x : Fin (12 * N) → ℝ} {u : Fin (4 * N) → ℝ}
    (hθ : ∀ i : Fin N, Real.cos ((stackQuadState N).symm x i 4) ≠ 0) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n
      (fun p : (Fin (12 * N) → ℝ) × (Fin (4 * N) → ℝ) ↦
        coupledQuadEulerStacked m g Jx Jy Jz α γ dt p.1 p.2) (x, u) :=
  contDiffAt_fst.add
    ((contDiffAt_coupledQuadVecFieldStacked m g Jx Jy Jz α γ hθ n).const_smul dt)

/-- Zero-sum conservation of internal spring-damper coupling accelerations across all `N`
quadrotors, componentwise on each axis `c : Fin 3`. -/
theorem sum_couplingAccel_eq_zero {N : ℕ} (α γ : ℝ) (x : Fin N → Fin 12 → ℝ) (c : Fin 3) :
    ∑ i : Fin N, couplingAccel α γ x i c = 0 := by
  by_cases hN : N = 0
  · subst hN
    simp
  · have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    have hsumP : ∑ i : Fin N, (x i ⟨c.1, by omega⟩ - centroidPos x c) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, centroidPos]
      field_simp [hNr]
      ring
    have hsumV : ∑ i : Fin N, (x i ⟨6 + c.1, by omega⟩ - centroidVel x c) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, centroidVel]
      field_simp [hNr]
      ring
    simp only [couplingAccel, Finset.sum_sub_distrib, ← Finset.mul_sum, hsumP, hsumV,
      mul_zero, sub_self]

/-- Vector-valued zero-sum conservation of internal spring-damper coupling accelerations:
$\sum_{i=1}^N a_i^{\mathrm{coup}} = 0 \in \mathbb{R}^3$. -/
theorem sum_couplingAccel_vec_eq_zero {N : ℕ} (α γ : ℝ) (x : Fin N → Fin 12 → ℝ) :
    ∑ i : Fin N, couplingAccel α γ x i = 0 := by
  ext c
  rw [Finset.sum_apply, Pi.zero_apply]
  exact sum_couplingAccel_eq_zero α γ x c

/-- Centroid decoupling: the average translational acceleration of the coupled `N`-quadrotor
swarm equals the average uncoupled translational acceleration, independent of $(\alpha, \gamma)$.
-/
theorem centroidAccel_decoupled {N : ℕ} (m g Jx Jy Jz α γ : ℝ)
    (x : Fin N → Fin 12 → ℝ) (u : Fin N → Fin 4 → ℝ) (c : Fin 3) :
    (1 / (N : ℝ)) * ∑ i : Fin N,
        coupledQuadVecField m g Jx Jy Jz α γ x u i ⟨6 + c.1, by omega⟩ =
      (1 / (N : ℝ)) * ∑ i : Fin N,
        quad3DVecField m g Jx Jy Jz (x i) (u i) ⟨6 + c.1, by omega⟩ := by
  have hc : c.1 < 3 := c.isLt
  have hj : 6 ≤ (⟨6 + c.1, by omega⟩ : Fin 12).1 ∧
      (⟨6 + c.1, by omega⟩ : Fin 12).1 < 9 := by
    dsimp only; omega
  have hterm : ∀ i : Fin N,
      coupledQuadVecField m g Jx Jy Jz α γ x u i ⟨6 + c.1, by omega⟩ =
        quad3DVecField m g Jx Jy Jz (x i) (u i) ⟨6 + c.1, by omega⟩ +
          couplingAccel α γ x i c := by
    intro i
    rw [coupledQuadVecField]
    split_ifs
    have hsub : (⟨(6 + c.1) - 6, by omega⟩ : Fin 3) = c := by
      ext; dsimp only; omega
    rw [hsub]
  simp_rw [hterm, Finset.sum_add_distrib, sum_couplingAccel_eq_zero, add_zero]

/-- Synchronized hover equilibrium for `N` coupled 3D quadrotors: if all quadrotors share a
common position `(px, py, pz)` with zero orientation, velocity, body rates, and hover thrust
`T = m * g`, then `coupledQuadVecField = 0`. -/
theorem coupledQuadVecField_hover_eq_zero {N : ℕ} [NeZero N] {m : ℝ} (hm : m ≠ 0)
    (g Jx Jy Jz α γ px py pz : ℝ) (x : Fin N → Fin 12 → ℝ) (u : Fin N → Fin 4 → ℝ)
    (hp0 : ∀ i, x i 0 = px) (hp1 : ∀ i, x i 1 = py) (hp2 : ∀ i, x i 2 = pz)
    (hφ : ∀ i, x i 3 = 0) (hθ : ∀ i, x i 4 = 0) (hψ : ∀ i, x i 5 = 0)
    (hvx : ∀ i, x i 6 = 0) (hvy : ∀ i, x i 7 = 0) (hvz : ∀ i, x i 8 = 0)
    (hp : ∀ i, x i 9 = 0) (hq : ∀ i, x i 10 = 0) (hr : ∀ i, x i 11 = 0)
    (hT : ∀ i, u i 0 = m * g) (hτφ : ∀ i, u i 1 = 0) (hτθ : ∀ i, u i 2 = 0)
    (hτψ : ∀ i, u i 3 = 0) :
    coupledQuadVecField m g Jx Jy Jz α γ x u = 0 := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  ext i j
  have h3d : quad3DVecField m g Jx Jy Jz (x i) (u i) = 0 :=
    quad3DVecField_hover_eq_zero hm g Jx Jy Jz (hφ i) (hθ i) (hψ i)
      (hvx i) (hvy i) (hvz i) (hp i) (hq i) (hr i) (hT i) (hτφ i) (hτθ i) (hτψ i)
  have hcoup : ∀ c : Fin 3, couplingAccel α γ x i c = 0 := by
    intro c
    simp only [couplingAccel, centroidPos, centroidVel]
    have hsumP : ∑ k : Fin N, x k ⟨c.1, by omega⟩ = (N : ℝ) * x i ⟨c.1, by omega⟩ := by
      fin_cases c <;>
        simp [hp0, hp1, hp2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hsumV : ∑ k : Fin N, x k ⟨6 + c.1, by omega⟩ = 0 := by
      fin_cases c <;> simp [hvx, hvy, hvz]
    have hxiV : x i ⟨6 + c.1, by omega⟩ = 0 := by
      fin_cases c <;> simp [hvx, hvy, hvz]
    rw [hsumP, hsumV, hxiV]
    field_simp [hNr]
    ring
  rw [coupledQuadVecField, h3d]
  simp only [Pi.zero_apply, zero_add]
  split_ifs
  · exact hcoup _
  · rfl

/-! ### Concrete Non-Vacuity Witnesses -/

/-- Concrete non-vacuity check for the 7D satellite: unit quaternion `q = (1/2, 1/2, 1/2, 1/2)`,
non-principal angular velocity `ω = (1, 2, -1)`, and nonzero torque `v = (1, 0, 0)` satisfy
quaternion-norm conservation, zero-torque kinetic energy conservation, and nontrivial continuous
and discrete evolution. -/
theorem satellite_nonvacuity_witness :
    let x : Fin 7 → ℝ := ![1 / 2, 1 / 2, 1 / 2, 1 / 2, 1, 2, -1]
    let v : Fin 3 → ℝ := ![1, 0, 0]
    (∑ i : Fin 4, (satQuat x i) ^ 2 = 1) ∧
    (∑ i : Fin 4, x (Fin.castAdd 3 i) * satelliteVecField x v (Fin.castAdd 3 i) = 0) ∧
    (satOmega x ⬝ᵥ (satelliteInertia *ᵥ fun j ↦ satelliteVecField x 0 (Fin.natAdd 4 j)) = 0) ∧
    satelliteVecField x v ≠ 0 ∧
    satelliteVecField x 0 ≠ 0 ∧
    satelliteEuler 0.1 x v ≠ x := by
  intro x v
  refine ⟨?_, sum_quat_mul_satelliteVecField_eq_zero x v,
    satOmega_dot_inertia_accel_zero_torque x, ?_, ?_, ?_⟩
  · simp [x, Fin.sum_univ_four]
    norm_num
  · intro h0
    have h4 := congrFun h0 4
    have hval : satelliteVecField x v 4 = -1 / 5 := by
      rw [satelliteVecField]
      simp [x, v, satelliteInertiaInv, satelliteInertia, Matrix.mulVec_diagonal,
        cross_apply, satelliteInertiaDiag, satelliteInertiaInvDiag]
      norm_num
    rw [hval] at h4
    simp only [Pi.zero_apply] at h4
    norm_num at h4
  · intro h0
    have h4 := congrFun h0 4
    have hval : satelliteVecField x 0 4 = -2 / 5 := by
      rw [satelliteVecField]
      simp [x, satelliteInertiaInv, satelliteInertia, Matrix.mulVec_diagonal,
        cross_apply, satelliteInertiaDiag, satelliteInertiaInvDiag]
      norm_num
    rw [hval] at h4
    simp only [Pi.zero_apply] at h4
    norm_num at h4
  · intro heq
    have h4 := congrFun heq 4
    have hval : satelliteVecField x v 4 = -1 / 5 := by
      rw [satelliteVecField]
      simp [x, v, satelliteInertiaInv, satelliteInertia, Matrix.mulVec_diagonal,
        cross_apply, satelliteInertiaDiag, satelliteInertiaInvDiag]
      norm_num
    rw [satelliteEuler_apply, hval] at h4
    simp only [x] at h4
    norm_num at h4

/-- Concrete non-vacuity check for the 6D planar quadrotor: nontrivial hover equilibrium at
`(px, py) = (1, 2)` and nontrivial vertical/angular acceleration under asymmetric thrusts
`(12, 8)`. -/
theorem planarQuadrotor_nonvacuity_witness :
    let xHover : Fin 6 → ℝ := ![1, 2, 0, 0, 0, 0]
    let uHover : Fin 2 → ℝ := ![planarMass * planarGravity / 2, planarMass * planarGravity / 2]
    let xPert : Fin 6 → ℝ := ![0, 0, 0, 0, 0, 0]
    let uPert : Fin 2 → ℝ := ![12, 8]
    planarQuadrotorVecField xHover uHover = 0 ∧
    planarQuadrotorEuler 0.05 xHover uHover = xHover ∧
    planarQuadrotorVecField xPert uPert 4 ≠ 0 ∧
    planarQuadrotorVecField xPert uPert 5 ≠ 0 := by
  intro xHover uHover xPert uPert
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact planarQuadrotorVecField_hover_eq_zero rfl rfl rfl rfl rfl rfl
  · exact planarQuadrotorEuler_hover_eq_self 0.05 rfl rfl rfl rfl rfl rfl
  · simp [planarQuadrotorVecField, planarQuadrotorVecFieldParam_apply, xPert, uPert,
      planarMass, planarGravity]
    norm_num
  · simp [planarQuadrotorVecField, planarQuadrotorVecFieldParam_apply, xPert, uPert,
      planarArmLength, planarInertia]
    norm_num

/-- Concrete non-vacuity check for `N = 2` coupled 3D quadrotors: distinct positions and
velocities give nontrivial coupling acceleration, exact zero-sum coupling cancellation, well-posed
smoothness away from gimbal lock, and nontrivial stacked dynamics. -/
theorem coupledQuad_two_nonvacuity_witness :
    let x : Fin 2 → Fin 12 → ℝ := fun i ↦ match i with
      | 0 => ![1, 0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0]
      | 1 => ![-1, 2, 0, 0, 0, 0, -3, 2, 0, 0, 0, 0]
    let u : Fin 2 → Fin 4 → ℝ := fun _ ↦ ![9.81, 0, 0, 0]
    (∀ i : Fin 2, Real.cos (x i 4) ≠ 0) ∧
    couplingAccel coupledQuadDefaultAlpha coupledQuadDefaultGamma x 0 0 ≠ 0 ∧
    (∑ i : Fin 2, couplingAccel coupledQuadDefaultAlpha coupledQuadDefaultGamma x i = 0) ∧
    coupledQuadVecField 1 9.81 1 1 1 coupledQuadDefaultAlpha coupledQuadDefaultGamma x u ≠ 0 ∧
    coupledQuadVecFieldStacked 1 9.81 1 1 1 coupledQuadDefaultAlpha coupledQuadDefaultGamma
      (stackQuadState 2 x) (stackQuadInput 2 u) ≠ 0 := by
  intro x u
  refine ⟨?_, ?_, sum_couplingAccel_vec_eq_zero _ _ x, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [x]
  · simp [couplingAccel, centroidPos, centroidVel, coupledQuadDefaultAlpha,
      coupledQuadDefaultGamma, x, Fin.sum_univ_two]
    norm_num
  · intro h0
    have h06 := congrFun (congrFun h0 0) 6
    have hval : coupledQuadVecField 1 9.81 1 1 1
        coupledQuadDefaultAlpha coupledQuadDefaultGamma x u 0 6 = -2 := by
      simp [coupledQuadVecField, quad3DVecField_apply, couplingAccel, centroidPos, centroidVel,
        coupledQuadDefaultAlpha, coupledQuadDefaultGamma, x, u, Fin.sum_univ_two]
      norm_num
    rw [hval] at h06
    norm_num at h06
  · intro h0
    have hidx := congrFun h0 (quadBlockIndexEquiv 2 12 (0, 6))
    simp only [coupledQuadVecFieldStacked, stackQuadState_apply, Equiv.symm_apply_apply,
      Pi.zero_apply] at hidx
    have hval : coupledQuadVecField 1 9.81 1 1 1
        coupledQuadDefaultAlpha coupledQuadDefaultGamma x u 0 6 = -2 := by
      simp [coupledQuadVecField, quad3DVecField_apply, couplingAccel, centroidPos, centroidVel,
        coupledQuadDefaultAlpha, coupledQuadDefaultGamma, x, u, Fin.sum_univ_two]
      norm_num
    rw [hval] at hidx
    norm_num at hidx

end Papers.arxiv_2607_01203

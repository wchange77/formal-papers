module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mateusz Baran, Ronny Bergmann, "A geometric perspective of state estimation using Kalman filters",
arXiv:2506.01086 (v1), https://arxiv.org/abs/2506.01086v1. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Geometry.Riemannian.SasakiMetric
public import Mathlib.LinearAlgebra.CrossProduct
public import Papers.arxiv_2506_01086.SpecialEuclideanManifold
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Lie Group $\mathrm{SE}(2)$ and Sphere Tangent-Bundle $TS^2$ Tracking (`arXiv:2506.01086v1`)

Formalization of Section IV (`content.tex:466–781`, Eqs. (31)–(33): `\label{eq:car_h}`) of
Mateusz Baran and Ronny Bergmann,
*A geometric perspective of state estimation using Kalman filters* (`arXiv:2506.01086v1`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Planar car model on $\mathrm{SE}(2)$ (`content.tex:473–499`)**: `carControl`, `carSkewAlg`,
  `isSkewSymm_carSkewAlg`, `exp_carSkewAlg_mem_so2`, `printed_carSkewAlg_mem_so2_iff`,
  `printed_car_not_mem_so2`, `carDynamicsStep`, `carDynamicsStep_zero_dt`, `carMeasFn`,
  `carTrueProcCov`, `carMeasCov`, `carInitCov`, `carFilterProcCov`, `carStochasticSystem`,
  `witness_carStochasticSystem_step`.
- **Sphere tangent-bundle $TS^2$ model (`content.tex:611–636`)**: `SphereTangentBundle`,
  `sasakiInner_sphereTwo_tangentEquiv`, `sphereFirstOrderRetr`,
  `hasDerivAt_sphereFirstOrderRetr_zero`, `sphereFirstOrderInvRetr`,
  `isSphereTangent_sphereFirstOrderInvRetr`, `sphereFirstOrderInvRetr_retr`,
  `sphereFirstOrderRetr_invRetr`, `isSphereTangent_cross_right`,
  `printed_sphereDynamicsPos_not_mem_sphere`, `printed_sphereDynamicsVel_not_tangent`,
  `sphereDynamicsStep`, `sphereMeasFn`, `sphereInitPos`, `sphereInitState`,
  `sasakiInner_sphereInitState_witness`, `sphereTrueProcCov`, `sphereMeasCov`, `sphereInitCov`,
  `sphereFilterProcCov`, `sphereStochasticSystem`, `witness_sphereStochasticSystem_step`.

## Formalization notes

1. In $\tilde{f}_{\text{car}}$ (`content.tex:478–483`), the rotation component is printed as
   `carSkewAlg q w₁` without exponentiating the scaled increment (`printed_car_not_mem_so2`);
   `carDynamicsStep` formalizes the repaired $\mathrm{SE}(2)$ update.
2. In Eq. (32) $\tilde{f}_{\text{sphere}}$ (`content.tex:617–622`), the position component omits
   the basepoint and retraction (`printed_sphereDynamicsPos_not_mem_sphere`), and the velocity
   component uses $p \times \dots$ instead of $p' \times \dots$
   (`printed_sphereDynamicsVel_not_tangent`); `sphereDynamicsStep` formalizes the repaired $TS^2$
   update.
-/

public section

namespace Papers.arxiv_2506_01086

open Bundle Manifold
open scoped ContDiff Manifold Matrix RealInnerProductSpace

private lemma posDef_diagonal_real {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) :
    (Matrix.diagonal d).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply, star_trivial]
    split_ifs <;> simp_all
  · have hmul : ∀ i, (Matrix.diagonal d *ᵥ x) i = d i * x i := fun i ↦ by
      simp [Matrix.mulVec, Matrix.diagonal_apply, dotProduct]
    simp only [dotProduct, hmul, star_trivial]
    rcases Function.ne_iff.mp hx with ⟨i₀, hi₀⟩
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · have := mul_nonneg (le_of_lt (hd i)) (mul_self_nonneg (x i)); nlinarith
    · have := mul_self_pos.mpr hi₀; nlinarith [hd i₀]

section PlanarCarSE2

/-- System control input $q(t) = \sin(t / 2)$ (`content.tex:485`). -/
noncomputable def carControl (t : ℝ) : ℝ := Real.sin (t / 2)

/-- Definitional expansion of `carControl`. -/
theorem carControl_def (t : ℝ) : carControl t = Real.sin (t / 2) := by rw [carControl]

/-- Evaluating `carControl` at `t = 0` yields `0`. -/
@[simp] theorem carControl_zero : carControl 0 = 0 := by simp [carControl_def]

/-- Planar car angular velocity generator in $\mathfrak{so}(2)$ (`content.tex:479–482`). -/
def carSkewAlg (q w₁ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, -(q + w₁); q + w₁, 0]

/-- Definitional expansion of `carSkewAlg`. -/
theorem carSkewAlg_def (q w₁ : ℝ) : carSkewAlg q w₁ = !![0, -(q + w₁); q + w₁, 0] := by
  rw [carSkewAlg]

/-- At zero inputs, `carSkewAlg 0 0` is the zero matrix. -/
@[simp] theorem carSkewAlg_zero : carSkewAlg 0 0 = 0 := by
  rw [carSkewAlg_def]; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `carSkewAlg q w₁` is skew-symmetric and belongs to $\mathfrak{so}(2)$. -/
theorem isSkewSymm_carSkewAlg (q w₁ : ℝ) : IsSkewSymmMatrix (carSkewAlg q w₁) := by
  rw [isSkewSymmMatrix_def, carSkewAlg_def]; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The matrix exponential of `carSkewAlg q w₁` lies in $\mathrm{SO}(2)$. -/
theorem exp_carSkewAlg_mem_so2 (q w₁ : ℝ) :
    NormedSpace.exp (carSkewAlg q w₁) ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
  exp_mem_specialOrthogonalGroup (isSkewSymm_carSkewAlg q w₁)

/-- Literal printed rotation matrix `carSkewAlg q w₁` (`content.tex:479–482`) lies in
$\mathrm{SO}(2)$ iff $(q + w_1)^2 = 1$. -/
theorem printed_carSkewAlg_mem_so2_iff (q w₁ : ℝ) :
    carSkewAlg q w₁ ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ ↔ (q + w₁) ^ 2 = 1 := by
  rw [carSkewAlg_def, Matrix.mem_specialOrthogonalGroup_fin_two_iff]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
    Matrix.cons_val_one, zero_pow two_ne_zero, zero_add, neg_sq, true_and]

/-- Counterexample refuting the literal printed $\tilde{f}_{\text{car}}$ rotation block
(`content.tex:478–483`): at zero noise $w_1 = 0$, `carSkewAlg (carControl t) 0` fails to lie in
$\mathrm{SO}(2)$ at $t = 0$ and on the entire simulation interval $t \in [0, 2]$. -/
theorem printed_car_not_mem_so2 :
    carSkewAlg (carControl 0) 0 ∉ Matrix.specialOrthogonalGroup (Fin 2) ℝ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 2,
        carSkewAlg (carControl t) 0 ∉ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  have hIcc : ∀ t ∈ Set.Icc (0 : ℝ) 2,
      carSkewAlg (carControl t) 0 ∉ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
    intro t ht
    rw [printed_carSkewAlg_mem_so2_iff, carControl_def, add_zero]
    have ht0 : 0 ≤ t / 2 := by linarith [ht.1]
    have ht1 : t / 2 ≤ 1 := by linarith [ht.2]
    have hsin_nonneg : 0 ≤ Real.sin (t / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi ht0 (ht1.trans (by linarith [Real.two_le_pi]))
    have hsin_lt : Real.sin (t / 2) < 1 := by
      rcases eq_or_lt_of_le ht0 with h0 | hpos
      · rw [← h0, Real.sin_zero]; norm_num
      · exact (Real.sin_lt hpos).trans_le ht1
    exact ne_of_lt (by nlinarith : Real.sin (t / 2) ^ 2 < 1)
  exact ⟨hIcc 0 ⟨le_rfl, by norm_num⟩, hIcc⟩

/-- Repaired discrete stochastic dynamics $\tilde{f}_{\text{car}}$ on $\mathrm{SE}(2)$
(`content.tex:478–483`): translates $p$ by $\Delta t \, X v + \sqrt{\Delta t}\,[w_2, w_3]$ and
updates orientation via $X \exp(\mathrm{carSkewAlg}(\Delta t\, q, \sqrt{\Delta t}\, w_1))$. -/
noncomputable def carDynamicsStep (dt : ℝ) (v : Fin 2 → ℝ) (state : SpecialEuclideanGroup 2)
    (q : ℝ) (w : Fin 3 → ℝ) (_t : ℝ) : SpecialEuclideanGroup 2 :=
  ⟨Matrix.seMatrix
    (state.1.toBlocks₁₁ * (⟨NormedSpace.exp (carSkewAlg (dt * q) (Real.sqrt dt * w 0)),
      exp_carSkewAlg_mem_so2 _ _⟩ : Matrix.specialOrthogonalGroup (Fin 2) ℝ).1)
    (Matrix.seTranslation state.1 + dt • (state.1.toBlocks₁₁ *ᵥ v) +
      Real.sqrt dt • ![w 1, w 2]),
    Matrix.seMatrix_mem_specialEuclideanGroup (Submonoid.mul_mem _
      (Matrix.toBlocks₁₁_mem_specialOrthogonalGroup state.2) (exp_carSkewAlg_mem_so2 _ _)) _⟩

/-- Definitional expansion of `carDynamicsStep`. -/
theorem carDynamicsStep_def (dt : ℝ) (v : Fin 2 → ℝ) (state : SpecialEuclideanGroup 2)
    (q : ℝ) (w : Fin 3 → ℝ) (t : ℝ) :
    carDynamicsStep dt v state q w t = ⟨Matrix.seMatrix
      (state.1.toBlocks₁₁ * (⟨NormedSpace.exp (carSkewAlg (dt * q) (Real.sqrt dt * w 0)),
        exp_carSkewAlg_mem_so2 _ _⟩ : Matrix.specialOrthogonalGroup (Fin 2) ℝ).1)
      (Matrix.seTranslation state.1 + dt • (state.1.toBlocks₁₁ *ᵥ v) +
        Real.sqrt dt • ![w 1, w 2]),
      Matrix.seMatrix_mem_specialEuclideanGroup (Submonoid.mul_mem _
        (Matrix.toBlocks₁₁_mem_specialOrthogonalGroup state.2) (exp_carSkewAlg_mem_so2 _ _)) _⟩ :=
  by rw [carDynamicsStep]

/-- Underlying homogeneous matrix of `carDynamicsStep`. -/
theorem carDynamicsStep_val (dt : ℝ) (v : Fin 2 → ℝ) (state : SpecialEuclideanGroup 2)
    (q : ℝ) (w : Fin 3 → ℝ) (t : ℝ) :
    (carDynamicsStep dt v state q w t).1 = Matrix.seMatrix
      (state.1.toBlocks₁₁ * NormedSpace.exp (carSkewAlg (dt * q) (Real.sqrt dt * w 0)))
      (Matrix.seTranslation state.1 + dt • (state.1.toBlocks₁₁ *ᵥ v) +
        Real.sqrt dt • ![w 1, w 2]) := by rw [carDynamicsStep_def]

/-- At zero time step `dt = 0`, `carDynamicsStep` fixes `state`. -/
@[simp] theorem carDynamicsStep_zero_dt (v : Fin 2 → ℝ) (state : SpecialEuclideanGroup 2)
    (q : ℝ) (w : Fin 3 → ℝ) (t : ℝ) : carDynamicsStep 0 v state q w t = state := by
  ext1; rw [carDynamicsStep_val]
  simp only [zero_mul, Real.sqrt_zero, carSkewAlg_zero, NormedSpace.exp_zero, Matrix.mul_one,
    zero_smul, add_zero]
  exact (Matrix.eq_seMatrix_of_mem_specialEuclideanGroup state.2).symm

/-- Planar car measurement function $h_c((p, X), q, w, t) = p + w$ (Eq. (31),
`content.tex:489`). -/
def carMeasFn (state : SpecialEuclideanGroup 2) (_q : ℝ) (w : Fin 2 → ℝ) (_t : ℝ) :
    Fin 2 → ℝ := Matrix.seTranslation state.1 + w

/-- Definitional expansion of `carMeasFn`. -/
theorem carMeasFn_def (state : SpecialEuclideanGroup 2) (q : ℝ) (w : Fin 2 → ℝ) (t : ℝ) :
    carMeasFn state q w t = Matrix.seTranslation state.1 + w := by rw [carMeasFn]

/-- True process noise covariance $\mathrm{diag}(10, 100, 100)$ (`content.tex:493`). -/
def carTrueProcCov : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![10, 100, 100]

/-- Definitional expansion of `carTrueProcCov`. -/
theorem carTrueProcCov_def : carTrueProcCov = Matrix.diagonal ![10, 100, 100] := by
  rw [carTrueProcCov]

/-- Measurement noise covariance $\mathrm{diag}(0.01, 0.01)$ (`content.tex:493, 495`). -/
noncomputable def carMeasCov : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 100, 1 / 100]

/-- Definitional expansion of `carMeasCov`. -/
theorem carMeasCov_def : carMeasCov = Matrix.diagonal ![1 / 100, 1 / 100] := by rw [carMeasCov]

/-- Initial state covariance $\mathrm{diag}(0.1, 0.1, 0.1)$ (`content.tex:495`). -/
noncomputable def carInitCov : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![1 / 10, 1 / 10, 1 / 10]

/-- Definitional expansion of `carInitCov`. -/
theorem carInitCov_def : carInitCov = Matrix.diagonal ![1 / 10, 1 / 10, 1 / 10] := by
  rw [carInitCov]

/-- Filter process covariance $\mathrm{diag}(2, 2, 2)$ (`content.tex:495`). -/
def carFilterProcCov : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2, 2, 2]

/-- Definitional expansion of `carFilterProcCov`. -/
theorem carFilterProcCov_def : carFilterProcCov = Matrix.diagonal ![2, 2, 2] := by
  rw [carFilterProcCov]

/-- `carTrueProcCov` is positive definite. -/
theorem posDef_carTrueProcCov : carTrueProcCov.PosDef := by
  rw [carTrueProcCov_def]; exact posDef_diagonal_real fun i ↦ by fin_cases i <;> norm_num

/-- `carMeasCov` is positive definite. -/
theorem posDef_carMeasCov : carMeasCov.PosDef := by
  rw [carMeasCov_def]; exact posDef_diagonal_real fun i ↦ by fin_cases i <;> norm_num

/-- `carInitCov` is positive definite. -/
theorem posDef_carInitCov : carInitCov.PosDef := by
  rw [carInitCov_def]; exact posDef_diagonal_real fun i ↦ by fin_cases i <;> norm_num

/-- `carFilterProcCov` is positive definite. -/
theorem posDef_carFilterProcCov : carFilterProcCov.PosDef := by
  rw [carFilterProcCov_def]; exact posDef_diagonal_real fun i ↦ by fin_cases i <;> norm_num

/-- Discrete stochastic system on $\mathrm{SE}(2)$ for the 200-step planar car simulation with
time step $\Delta t = 0.01$ and initial state $1 \in \mathrm{SE}(2)$ (`content.tex:493–495`). -/
noncomputable def carStochasticSystem (v : Fin 2 → ℝ) (procNoise : Fin 200 → Fin 3 → ℝ)
    (obsNoise : Fin 200 → Fin 2 → ℝ) :
    DiscreteStochasticSystem (SpecialEuclideanGroup 2) (Fin 2 → ℝ) ℝ 3 2 200 where
  p₀ := 1; dt := 1 / 100; fTilde := carDynamicsStep (1 / 100) v; hMeas := carMeasFn
  controls := fun n ↦ carControl ((n.val : ℝ) * (1 / 100)); procNoise := procNoise
  procCov := fun _ ↦ carTrueProcCov; obsNoise := obsNoise; obsCov := fun _ ↦ carMeasCov

/-- Definitional expansion of `carStochasticSystem`. -/
theorem carStochasticSystem_def (v : Fin 2 → ℝ) (procNoise : Fin 200 → Fin 3 → ℝ)
    (obsNoise : Fin 200 → Fin 2 → ℝ) :
    carStochasticSystem v procNoise obsNoise =
      { p₀ := 1, dt := 1 / 100, fTilde := carDynamicsStep (1 / 100) v, hMeas := carMeasFn,
        controls := fun n ↦ carControl ((n.val : ℝ) * (1 / 100)), procNoise := procNoise,
        procCov := fun _ ↦ carTrueProcCov, obsNoise := obsNoise,
        obsCov := fun _ ↦ carMeasCov } := by rw [carStochasticSystem]

/-- Non-vacuity witness for `carStochasticSystem`: for forward velocity `v = ![1, 0]` and zero
noise, the first state step satisfies `sys.trueState 1 ≠ sys.p₀`. -/
theorem witness_carStochasticSystem_step :
    ∃ (v : Fin 2 → ℝ) (procNoise : Fin 200 → Fin 3 → ℝ) (obsNoise : Fin 200 → Fin 2 → ℝ),
      (carStochasticSystem v procNoise obsNoise).trueState 1 ≠
        (carStochasticSystem v procNoise obsNoise).p₀ := by
  let v : Fin 2 → ℝ := ![1, 0]
  let sys := carStochasticSystem v 0 0
  refine ⟨v, 0, 0, ?_⟩
  have hp0 : sys.p₀ = 1 := by simp [sys, carStochasticSystem_def]
  have hstep : sys.trueState 1 = carDynamicsStep (1 / 100) v 1 (carControl 0) 0 0 := by
    change sys.trueState (0 : Fin 200).succ = _
    rw [DiscreteStochasticSystem.trueState_succ, Fin.castSucc_zero,
      DiscreteStochasticSystem.trueState_zero]; simp [sys, carStochasticSystem_def]
  have h11 : (1 : SpecialEuclideanGroup 2).1.toBlocks₁₁ = 1 := by
    ext i j; simp [Matrix.toBlocks₁₁, Matrix.one_apply]
  have htr1 : Matrix.seTranslation (1 : SpecialEuclideanGroup 2).1 = 0 := by
    ext i; simp [Matrix.seTranslation_apply]
  have htr0 : Matrix.seTranslation (sys.trueState 1).1 0 = 1 / 100 := by
    rw [hstep, carDynamicsStep_val, Matrix.seTranslation_seMatrix, htr1, h11,
      Matrix.one_mulVec, zero_add]; simp [v]
  have hp00 : Matrix.seTranslation sys.p₀.1 0 = 0 := by rw [hp0, htr1]; rfl
  intro heq
  have hcon := congrArg (fun g : SpecialEuclideanGroup 2 ↦ Matrix.seTranslation g.1 0) heq
  linarith

end PlanarCarSE2

section SphereTangentTracking

/-- Tangent bundle $TS^2$ of the unit $2$-sphere, formalized via `TangentBundle` and
`UnitSphere 2` (`content.tex:612`). -/
abbrev SphereTangentBundle := TangentBundle (𝓡 2) (UnitSphere 2)

/-- Bridge connecting `SphereTangentBundle`, `RiemannianGeometry.sasakiRiemannianMetric`,
`RiemannianGeometry.sasakiInner`, and `TauCeti.sphereTangentEquiv` (`content.tex:612`). -/
theorem sasakiInner_sphereTwo_tangentEquiv
    (z : SphereTangentBundle) (u₁ u₂ w₁ w₂ : TangentSpace (𝓡 2) z.proj) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    let hl := RiemannianGeometry.horizontalLift
      (CovariantDerivative.leviCivitaConnection (𝓡 2) (UnitSphere 2)) z
    let vl := RiemannianGeometry.verticalLift z
    ((RiemannianGeometry.sasakiRiemannianMetric (I := 𝓡 2) (M := UnitSphere 2) 1).inner z)
        (hl u₁ + vl w₁) (hl u₂ + vl w₂) =
      inner ℝ (TauCeti.sphereTangentEquiv z.proj u₁ : EuclideanSpace ℝ (Fin 3))
          (TauCeti.sphereTangentEquiv z.proj u₂ : EuclideanSpace ℝ (Fin 3)) +
        inner ℝ (TauCeti.sphereTangentEquiv z.proj w₁ : EuclideanSpace ℝ (Fin 3))
          (TauCeti.sphereTangentEquiv z.proj w₂ : EuclideanSpace ℝ (Fin 3)) := by
  intro _ hl vl
  rw [RiemannianGeometry.sasakiRiemannianMetric_inner,
    RiemannianGeometry.sasakiInner_add_left, RiemannianGeometry.sasakiInner_add_right,
    RiemannianGeometry.sasakiInner_add_right, RiemannianGeometry.sasakiInner_horizontalLift,
    RiemannianGeometry.sasakiInner_horizontalLift_verticalLift,
    RiemannianGeometry.sasakiInner_symm z (vl w₁),
    RiemannianGeometry.sasakiInner_horizontalLift_verticalLift,
    RiemannianGeometry.sasakiInner_verticalLift, add_zero, zero_add]
  exact congrArg₂ (· + ·) ((TauCeti.sphereTangentEquiv z.proj).inner_map_map u₁ u₂).symm
    ((TauCeti.sphereTangentEquiv z.proj).inner_map_map w₁ w₂).symm

/-- Pythagoras norm-squared identity $\lVert p + \xi \rVert^2 = 1 + \lVert \xi \rVert^2$ for
$\xi \in T_p S^n$. -/
theorem norm_add_sphere_sq {n : ℕ} {p : UnitSphere n}
    {ξ : EuclideanSpace ℝ (Fin (n + 1))} (hξ : IsSphereTangent p ξ) :
    ‖p.1 + ξ‖ ^ 2 = 1 + ‖ξ‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  have hpξ : inner ℝ p.1 ξ = 0 := (isSphereTangent_iff p ξ).mp hξ
  have hξp : inner ℝ ξ p.1 = 0 := by rw [real_inner_comm, hpξ]
  have hξξ : inner ℝ ξ ξ = ‖ξ‖ ^ 2 := real_inner_self_eq_norm_sq ξ
  simp only [inner_add_left, inner_add_right, UnitSphere.inner_self_val, hpξ, hξp, hξξ]; ring

/-- Normalized radial projection $\frac{p + \xi}{\lVert p + \xi \rVert}$ lies on $S^n$ for
every $\xi \in T_p S^n$. -/
theorem sphereFirstOrderRetr_mem {n : ℕ} {p : UnitSphere n}
    {ξ : EuclideanSpace ℝ (Fin (n + 1))} (hξ : IsSphereTangent p ξ) :
    ‖p.1 + ξ‖⁻¹ • (p.1 + ξ) ∈ UnitSphere n := by
  have hsq : ‖p.1 + ξ‖ ^ 2 = 1 + ‖ξ‖ ^ 2 := norm_add_sphere_sq hξ
  have hne : ‖p.1 + ξ‖ ≠ 0 := fun h0 ↦ by
    have : 1 + ‖ξ‖ ^ 2 = 0 := by rw [← hsq, h0]; norm_num
    nlinarith [sq_nonneg ‖ξ‖]
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hne]

/-- First-order radial retraction $\mathrm{retr}_p(\xi) = \frac{p + \xi}{\|p + \xi\|}$ on $S^n$
for $\xi \in T_p S^n$ (`content.tex:613`). -/
noncomputable def sphereFirstOrderRetr {n : ℕ} (p : UnitSphere n)
    (ξ : EuclideanSpace ℝ (Fin (n + 1))) : UnitSphere n := by
  classical
  exact if hξ : IsSphereTangent p ξ then ⟨‖p.1 + ξ‖⁻¹ • (p.1 + ξ), sphereFirstOrderRetr_mem hξ⟩
  else p

/-- Definitional expansion of `sphereFirstOrderRetr`. -/
theorem sphereFirstOrderRetr_def {n : ℕ} (p : UnitSphere n)
    (ξ : EuclideanSpace ℝ (Fin (n + 1))) :
    sphereFirstOrderRetr p ξ = by
      classical
      exact if hξ : IsSphereTangent p ξ then
        ⟨‖p.1 + ξ‖⁻¹ • (p.1 + ξ), sphereFirstOrderRetr_mem hξ⟩
      else p := by rw [sphereFirstOrderRetr]

/-- Ambient vector value of `sphereFirstOrderRetr p ξ` when `ξ` is tangent at `p`. -/
@[simp] theorem sphereFirstOrderRetr_val_of_tangent {n : ℕ} {p : UnitSphere n}
    {ξ : EuclideanSpace ℝ (Fin (n + 1))} (hξ : IsSphereTangent p ξ) :
    (sphereFirstOrderRetr p ξ).1 = ‖p.1 + ξ‖⁻¹ • (p.1 + ξ) := by
  classical
  simp [sphereFirstOrderRetr_def, hξ]

/-- Centering property `sphereFirstOrderRetr p 0 = p`. -/
@[simp] theorem sphereFirstOrderRetr_zero {n : ℕ} (p : UnitSphere n) :
    sphereFirstOrderRetr p 0 = p := by
  ext1; rw [sphereFirstOrderRetr_val_of_tangent (isSphereTangent_zero p)]; simp

/-- First-order rigidity of `sphereFirstOrderRetr`: for `X ∈ T_p S^n`,
$\left.\frac{\mathrm{d}}{\mathrm{d}t}\right|_{t=0} \mathrm{retr}_p(t X) = X$. -/
theorem hasDerivAt_sphereFirstOrderRetr_zero {n : ℕ} {p : UnitSphere n}
    {X : EuclideanSpace ℝ (Fin (n + 1))} (hX : IsSphereTangent p X) :
    HasDerivAt (fun t : ℝ ↦ (sphereFirstOrderRetr p (t • X)).1) X 0 := by
  have htan : ∀ t : ℝ, IsSphereTangent p (t • X) := fun t ↦ by
    rw [isSphereTangent_iff, inner_smul_right, (isSphereTangent_iff p X).mp hX, mul_zero]
  have hfun : (fun t : ℝ ↦ (sphereFirstOrderRetr p (t • X)).1) =
      fun t : ℝ ↦ (Real.sqrt (1 + t ^ 2 * ‖X‖ ^ 2))⁻¹ • (p.1 + t • X) := by
    funext t; rw [sphereFirstOrderRetr_val_of_tangent (htan t)]
    have hnorm : ‖p.1 + t • X‖ = Real.sqrt (1 + t ^ 2 * ‖X‖ ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_add_sphere_sq (htan t), norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hnorm]
  rw [hfun]
  have hg : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2 * ‖X‖ ^ 2) 0 0 := by
    simpa using ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖X‖ ^ 2)).const_add 1
  have hs : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + t ^ 2 * ‖X‖ ^ 2)) 0 0 := by
    have h1 := hg.sqrt (by norm_num); rw [zero_div] at h1; exact h1
  have hr : HasDerivAt (fun t : ℝ ↦ (Real.sqrt (1 + t ^ 2 * ‖X‖ ^ 2))⁻¹) 0 0 := by
    have h1 := hs.inv (by norm_num); rw [neg_zero, zero_div] at h1; exact h1
  have hu : HasDerivAt (fun t : ℝ ↦ p.1 + t • X) X 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const X).const_add p.1; rw [one_smul] at h1; exact h1
  have hsm := hr.smul hu
  rw [zero_pow two_ne_zero, zero_mul, add_zero, Real.sqrt_one, inv_one, one_smul,
    zero_smul, add_zero] at hsm
  exact hsm

/-- Inverse of the first-order retraction on $S^n$:
$\mathrm{retr}_p^{-1}(q) = \frac{q}{\langle p, q \rangle} - p$ on $\langle p, q \rangle > 0$
(`content.tex:613`). -/
noncomputable def sphereFirstOrderInvRetr {n : ℕ} (p q : UnitSphere n) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  if 0 < inner ℝ p.1 q.1 then (inner ℝ p.1 q.1)⁻¹ • q.1 - p.1 else 0

/-- Definitional expansion of `sphereFirstOrderInvRetr`. -/
theorem sphereFirstOrderInvRetr_def {n : ℕ} (p q : UnitSphere n) :
    sphereFirstOrderInvRetr p q =
      if 0 < inner ℝ p.1 q.1 then (inner ℝ p.1 q.1)⁻¹ • q.1 - p.1 else 0 := by
  rw [sphereFirstOrderInvRetr]

/-- `sphereFirstOrderInvRetr p q` always lies in $T_p S^n$. -/
theorem isSphereTangent_sphereFirstOrderInvRetr {n : ℕ} (p q : UnitSphere n) :
    IsSphereTangent p (sphereFirstOrderInvRetr p q) := by
  rw [sphereFirstOrderInvRetr_def]
  split_ifs with h
  · rw [isSphereTangent_iff, inner_sub_right, inner_smul_right, inv_mul_cancel₀ h.ne',
      UnitSphere.inner_self_val, sub_self]
  · exact isSphereTangent_zero p

/-- Evaluating `sphereFirstOrderInvRetr p p` returns `0`. -/
@[simp] theorem sphereFirstOrderInvRetr_self {n : ℕ} (p : UnitSphere n) :
    sphereFirstOrderInvRetr p p = 0 := by
  rw [sphereFirstOrderInvRetr_def, UnitSphere.inner_self_val]
  split_ifs with h
  · simp
  · exact absurd zero_lt_one h

/-- Global left-inverse identity $\mathrm{retr}_p^{-1}(\mathrm{retr}_p(X)) = X$ for all
$X \in T_p S^n$. -/
theorem sphereFirstOrderInvRetr_retr {n : ℕ} {p : UnitSphere n}
    {X : EuclideanSpace ℝ (Fin (n + 1))} (hX : IsSphereTangent p X) :
    sphereFirstOrderInvRetr p (sphereFirstOrderRetr p X) = X := by
  have hsq : ‖p.1 + X‖ ^ 2 = 1 + ‖X‖ ^ 2 := norm_add_sphere_sq hX
  have hnorm_pos : 0 < ‖p.1 + X‖ := lt_of_le_of_ne (norm_nonneg _) fun h0 ↦ by
    have : 1 + ‖X‖ ^ 2 = 0 := by rw [← hsq, ← h0]; norm_num
    nlinarith [sq_nonneg ‖X‖]
  have hpX : inner ℝ p.1 X = 0 := (isSphereTangent_iff p X).mp hX
  have hinn : inner ℝ p.1 (sphereFirstOrderRetr p X).1 = ‖p.1 + X‖⁻¹ := by
    rw [sphereFirstOrderRetr_val_of_tangent hX, inner_smul_right, inner_add_right,
      UnitSphere.inner_self_val, hpX, add_zero, mul_one]
  rw [sphereFirstOrderInvRetr_def, hinn]
  split_ifs with h
  · rw [inv_inv, sphereFirstOrderRetr_val_of_tangent hX, smul_smul, mul_inv_cancel₀ hnorm_pos.ne',
      one_smul, add_sub_cancel_left]
  · exact absurd (inv_pos.mpr hnorm_pos) h

/-- Right-inverse identity $\mathrm{retr}_p(\mathrm{retr}_p^{-1}(q)) = q$ on $\langle p, q \rangle
> 0$. -/
theorem sphereFirstOrderRetr_invRetr {n : ℕ} {p q : UnitSphere n} (hpq : 0 < inner ℝ p.1 q.1) :
    sphereFirstOrderRetr p (sphereFirstOrderInvRetr p q) = q := by
  have htan := isSphereTangent_sphereFirstOrderInvRetr p q
  ext1; rw [sphereFirstOrderRetr_val_of_tangent htan, sphereFirstOrderInvRetr_def]; split_ifs
  have hsum : p.1 + ((inner ℝ p.1 q.1)⁻¹ • q.1 - p.1) = (inner ℝ p.1 q.1)⁻¹ • q.1 := by abel
  rw [hsum, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpq, UnitSphere.norm_val, mul_one,
    inv_inv, smul_smul, mul_inv_cancel₀ hpq.ne', one_smul]

/-- Cross product `p × y` is tangent to $S^2$ at `p`. -/
theorem isSphereTangent_cross_right (p : UnitSphere 2) (y : Fin 3 → ℝ) :
    IsSphereTangent p (WithLp.toLp 2 (crossProduct p.1.ofLp y)) := by
  rw [isSphereTangent_iff, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, crossProduct, LinearMap.mk₂_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- Counterexample 1 to literal printed Eq. (32) `\label{eq:sphere_f_tilde}`
(`content.tex:617–622`): without a retraction around $v X + c_{B_p}^{-1}([w_3, w_4])$,
$v X \notin S^2$ for $p_0 = (1, 0, 0)$, $X_0 = (0, 1, 0)$, $v = 1 / 2$, $w = 0$ (and $0 \notin S^2$
at $X = 0, w = 0$). -/
theorem printed_sphereDynamicsPos_not_mem_sphere :
    ∃ (p₀ : UnitSphere 2) (X₀ : EuclideanSpace ℝ (Fin 3)) (v : ℝ),
      p₀.1 = !₂[1, 0, 0] ∧ X₀ = !₂[0, 1, 0] ∧ IsSphereTangent p₀ X₀ ∧ v = 1 / 2 ∧
        (∀ B : Module.Basis (Fin 2) ℝ (SphereTangent p₀),
          v • X₀ + ((basisCoord B).symm (0 : Fin 2 → ℝ)).1 ∉ UnitSphere 2) ∧
        v • X₀ ∉ UnitSphere 2 ∧ (0 : EuclideanSpace ℝ (Fin 3)) ∉ UnitSphere 2 := by
  let p₀Vec : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]
  let p₀ : UnitSphere 2 := ⟨p₀Vec, by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]; simp [p₀Vec, Fin.sum_univ_three]⟩
  let X₀ : EuclideanSpace ℝ (Fin 3) := !₂[0, 1, 0]
  have hX₀ : IsSphereTangent p₀ X₀ := by
    rw [isSphereTangent_iff, PiLp.inner_apply, Fin.sum_univ_three]; simp [p₀, p₀Vec, X₀]
  have hhalf : ((1 / 2 : ℝ) • X₀) ∉ UnitSphere 2 := by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]; simp [X₀, Fin.sum_univ_three]
  have hzero : (0 : EuclideanSpace ℝ (Fin 3)) ∉ UnitSphere 2 := by
    rw [mem_sphere_zero_iff_norm, norm_zero]; norm_num
  refine ⟨p₀, X₀, 1 / 2, rfl, rfl, hX₀, rfl, fun B ↦ by simpa using hhalf, hhalf, hzero⟩

/-- Counterexample 2 to literal printed Eq. (32) `\label{eq:sphere_f_tilde}`
(`content.tex:617–622`): for $p_0 = (1, 0, 0)$, $X_0 = (0, 1, 0)$, $v = 1$, $q = 0$,
$w = ![0, 1, 0, 0]$, $p_0 \times [0, q v + w_1, w_2]$ is not tangent at
$p' = \mathrm{retr}_{p_0}(v X_0)$. -/
theorem printed_sphereDynamicsVel_not_tangent :
    let p₀Vec : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]
    ∃ p₀ : UnitSphere 2, p₀.1 = p₀Vec ∧
      let X₀ : EuclideanSpace ℝ (Fin 3) := !₂[0, 1, 0]
      let v : ℝ := 1; let q : ℝ := 0; let w : Fin 4 → ℝ := ![0, 1, 0, 0]
      let p' := sphereFirstOrderRetr p₀ (v • X₀)
      IsSphereTangent p₀ X₀ ∧
        ¬ IsSphereTangent p' (WithLp.toLp 2 (crossProduct p₀.1.ofLp ![0, q * v + w 0, w 1])) := by
  let p₀Vec : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]
  let p₀ : UnitSphere 2 := ⟨p₀Vec, by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]; simp [p₀Vec, Fin.sum_univ_three]⟩
  let X₀ : EuclideanSpace ℝ (Fin 3) := !₂[0, 1, 0]
  have hX₀ : IsSphereTangent p₀ X₀ := by
    rw [isSphereTangent_iff, PiLp.inner_apply, Fin.sum_univ_three]; simp [p₀, p₀Vec, X₀]
  refine ⟨p₀, rfl, hX₀, ?_⟩; dsimp only
  rw [one_smul, isSphereTangent_iff, sphereFirstOrderRetr_val_of_tangent hX₀, inner_smul_left,
    conj_trivial, PiLp.inner_apply, Fin.sum_univ_three]
  have hnorm_pos : 0 < ‖p₀.1 + X₀‖ := lt_of_le_of_ne (norm_nonneg _) fun h0 ↦ by
    have hsq := norm_add_sphere_sq hX₀; rw [← h0] at hsq; nlinarith [sq_nonneg ‖X₀‖]
  have hcross_eq :
      crossProduct p₀.1.ofLp ![0, (0 : ℝ) * 1 + ![0, 1, 0, 0] 0, ![0, 1, 0, 0] 1] =
        ![0, -1, 0] := by ext i; fin_cases i <;> simp [crossProduct, p₀, p₀Vec]
  intro hzero
  simp only [RCLike.inner_apply, conj_trivial] at hzero
  rw [hcross_eq] at hzero
  have h1val : (p₀.1 + X₀).ofLp 1 = 1 := by simp [p₀, p₀Vec, X₀]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h1val,
    zero_mul, add_zero] at hzero
  exact inv_ne_zero hnorm_pos.ne' (by linarith)

/-- Tangent vector orthogonality characterization for `TauCeti.sphereTangentEquiv`. -/
theorem isSphereTangent_coe_sphereTangentEquiv (p : UnitSphere 2) (X : TangentSpace (𝓡 2) p) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    IsSphereTangent p (TauCeti.sphereTangentEquiv p X : EuclideanSpace ℝ (Fin 3)) := by
  intro _; rw [isSphereTangent_iff]
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (TauCeti.sphereTangentEquiv p X).2

/-- Repaired discrete stochastic dynamics $\tilde{f}_{\text{sphere}}$ on $TS^2$
(`content.tex:619–622`): advances basepoint via
`sphereFirstOrderRetr p (v • X + c_{B_p}^{-1}([w₃, w₄]))` to $p' \in S^2$ and updates velocity
via $(p' \times [0, q v + w_1, w_2]) \in T_{p'} S^2$. -/
noncomputable def sphereDynamicsStep (v : ℝ)
    (B : ∀ p : UnitSphere 2, Module.Basis (Fin 2) ℝ (SphereTangent p))
    (state : SphereTangentBundle) (q : ℝ) (w : Fin 4 → ℝ) (_t : ℝ) : SphereTangentBundle :=
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let p' := sphereFirstOrderRetr state.proj
    (v • (TauCeti.sphereTangentEquiv state.proj state.2 : EuclideanSpace ℝ (Fin 3)) +
      ((basisCoord (B state.proj)).symm ![w 2, w 3]).1)
  TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) p' ((TauCeti.sphereTangentEquiv p').symm
    ⟨WithLp.toLp 2 (crossProduct p'.1.ofLp ![0, q * v + w 0, w 1]),
      Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
        ((isSphereTangent_iff p' _).mp (isSphereTangent_cross_right p' _))⟩)

/-- Definitional expansion of `sphereDynamicsStep`. -/
theorem sphereDynamicsStep_def (v : ℝ)
    (B : ∀ p : UnitSphere 2, Module.Basis (Fin 2) ℝ (SphereTangent p))
    (state : SphereTangentBundle) (q : ℝ) (w : Fin 4 → ℝ) (t : ℝ) :
    sphereDynamicsStep v B state q w t =
      let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
        ⟨finrank_euclideanSpace_fin⟩
      let p' := sphereFirstOrderRetr state.proj
        (v • (TauCeti.sphereTangentEquiv state.proj state.2 : EuclideanSpace ℝ (Fin 3)) +
          ((basisCoord (B state.proj)).symm ![w 2, w 3]).1)
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) p' ((TauCeti.sphereTangentEquiv p').symm
        ⟨WithLp.toLp 2 (crossProduct p'.1.ofLp ![0, q * v + w 0, w 1]),
          Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
            ((isSphereTangent_iff p' _).mp (isSphereTangent_cross_right p' _))⟩) := by
  rw [sphereDynamicsStep]

/-- Basepoint projection of `sphereDynamicsStep`. -/
@[simp] theorem sphereDynamicsStep_proj (v : ℝ)
    (B : ∀ p : UnitSphere 2, Module.Basis (Fin 2) ℝ (SphereTangent p))
    (state : SphereTangentBundle) (q : ℝ) (w : Fin 4 → ℝ) (t : ℝ) :
    (sphereDynamicsStep v B state q w t).proj =
      let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
        ⟨finrank_euclideanSpace_fin⟩
      sphereFirstOrderRetr state.proj
        (v • (TauCeti.sphereTangentEquiv state.proj state.2 : EuclideanSpace ℝ (Fin 3)) +
          ((basisCoord (B state.proj)).symm ![w 2, w 3]).1) := by rw [sphereDynamicsStep_def]

/-- Ambient tangent velocity produced by `sphereDynamicsStep`. -/
theorem coe_sphereTangentEquiv_sphereDynamicsStep_snd (v : ℝ)
    (B : ∀ p : UnitSphere 2, Module.Basis (Fin 2) ℝ (SphereTangent p))
    (state : SphereTangentBundle) (q : ℝ) (w : Fin 4 → ℝ) (t : ℝ) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    let next := sphereDynamicsStep v B state q w t
    (TauCeti.sphereTangentEquiv next.proj next.2 : EuclideanSpace ℝ (Fin 3)) =
      WithLp.toLp 2 (crossProduct next.proj.1.ofLp ![0, q * v + w 0, w 1]) := by
  intro _ next
  have h := congrArg (fun z : SphereTangentBundle ↦
    (TauCeti.sphereTangentEquiv z.proj z.2 : EuclideanSpace ℝ (Fin 3)))
    (sphereDynamicsStep_def v B state q w t)
  change (TauCeti.sphereTangentEquiv next.proj next.2 : EuclideanSpace ℝ (Fin 3)) = _ at h
  dsimp only at h
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  exact h.trans (by rw [← sphereDynamicsStep_proj v B state q w t])

/-- Sphere measurement function $h_s((p, X), q, w, t) = \exp_p(c_{B_p}^{-1}(w))$
(Eq. (33), `content.tex:627`). -/
noncomputable def sphereMeasFn
    (B : ∀ p : UnitSphere 2, Module.Basis (Fin 2) ℝ (SphereTangent p))
    (state : SphereTangentBundle) (_q : ℝ) (w : Fin 2 → ℝ) (_t : ℝ) : UnitSphere 2 :=
  sphereExp state.proj ((basisCoord (B state.proj)).symm w).1

/-- Definitional expansion of `sphereMeasFn`. -/
theorem sphereMeasFn_def
    (B : ∀ p : UnitSphere 2, Module.Basis (Fin 2) ℝ (SphereTangent p))
    (state : SphereTangentBundle) (q : ℝ) (w : Fin 2 → ℝ) (t : ℝ) :
    sphereMeasFn B state q w t =
      sphereExp state.proj ((basisCoord (B state.proj)).symm w).1 := by rw [sphereMeasFn]

/-- Initial sphere position $[1, 0, 0] \in S^2$ (`content.tex:631`). -/
noncomputable def sphereInitPos : UnitSphere 2 :=
  ⟨!₂[1, 0, 0], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]⟩

/-- Underlying vector of `sphereInitPos`. -/
@[simp] theorem sphereInitPos_val : sphereInitPos.1 = !₂[1, 0, 0] := by rw [sphereInitPos]

/-- Initial state $p_0 = ([1, 0, 0], [0, 1, 0]) \in TS^2$ (`content.tex:631`). -/
noncomputable def sphereInitState : SphereTangentBundle :=
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) sphereInitPos
    ((TauCeti.sphereTangentEquiv sphereInitPos).symm
      ⟨!₂[0, 1, 0], Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (by
        rw [PiLp.inner_apply, sphereInitPos_val, Fin.sum_univ_three]; simp)⟩)

/-- Basepoint projection of `sphereInitState`. -/
@[simp] theorem sphereInitState_proj : sphereInitState.proj = sphereInitPos := by
  rw [sphereInitState]

/-- Ambient tangent velocity of `sphereInitState` is `[0, 1, 0]`. -/
theorem coe_sphereTangentEquiv_sphereInitState_snd :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    (TauCeti.sphereTangentEquiv sphereInitState.proj sphereInitState.2 :
      EuclideanSpace ℝ (Fin 3)) = !₂[0, 1, 0] := by
  intro _; rw [sphereInitState]; simp

/-- Concrete Sasaki metric witness at `sphereInitState = ([1, 0, 0], [0, 1, 0])`: the horizontal
lift plus vertical lift of the initial velocity has Sasaki squared norm `2`. -/
theorem sasakiInner_sphereInitState_witness :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    let v : TangentSpace (𝓡 2) sphereInitState.proj := sphereInitState.2
    let hl := RiemannianGeometry.horizontalLift
      (CovariantDerivative.leviCivitaConnection (𝓡 2) (UnitSphere 2)) sphereInitState
    let vl := RiemannianGeometry.verticalLift sphereInitState
    RiemannianGeometry.sasakiInner sphereInitState (hl v + vl v) (hl v + vl v) = 2 := by
  intro _ v hl vl
  have hrw := (RiemannianGeometry.sasakiRiemannianMetric_inner (I := 𝓡 2)
    (M := UnitSphere 2) 1 sphereInitState (hl v + vl v) (hl v + vl v)).symm
  rw [hrw, sasakiInner_sphereTwo_tangentEquiv]
  dsimp only [v]; rw [coe_sphereTangentEquiv_sphereInitState_snd, PiLp.inner_apply,
    Fin.sum_univ_three]; norm_num

/-- True process noise covariance $\mathrm{diag}(10, 10, 1, 1)$ (`content.tex:631`). -/
def sphereTrueProcCov : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![10, 10, 1, 1]

/-- Definitional expansion of `sphereTrueProcCov`. -/
theorem sphereTrueProcCov_def : sphereTrueProcCov = Matrix.diagonal ![10, 10, 1, 1] := by
  rw [sphereTrueProcCov]

/-- Measurement noise covariance $\mathrm{diag}(0.01, 0.01)$ (`content.tex:631, 633`). -/
noncomputable def sphereMeasCov : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 100, 1 / 100]

/-- Definitional expansion of `sphereMeasCov`. -/
theorem sphereMeasCov_def : sphereMeasCov = Matrix.diagonal ![1 / 100, 1 / 100] := by
  rw [sphereMeasCov]

/-- Initial uncertainty covariance $\mathrm{diag}(0.1, 0.1, 0.1, 0.1)$ (`content.tex:633`). -/
noncomputable def sphereInitCov : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1 / 10, 1 / 10, 1 / 10, 1 / 10]

/-- Definitional expansion of `sphereInitCov`. -/
theorem sphereInitCov_def :
    sphereInitCov = Matrix.diagonal ![1 / 10, 1 / 10, 1 / 10, 1 / 10] := by rw [sphereInitCov]

/-- Filter process covariance $\mathrm{diag}(0.1, 0.1, 0.01, 0.01)$ (`content.tex:633`). -/
noncomputable def sphereFilterProcCov : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1 / 10, 1 / 10, 1 / 100, 1 / 100]

/-- Definitional expansion of `sphereFilterProcCov`. -/
theorem sphereFilterProcCov_def :
    sphereFilterProcCov = Matrix.diagonal ![1 / 10, 1 / 10, 1 / 100, 1 / 100] := by
  rw [sphereFilterProcCov]

/-- `sphereTrueProcCov` is positive definite. -/
theorem posDef_sphereTrueProcCov : sphereTrueProcCov.PosDef := by
  rw [sphereTrueProcCov_def]; exact posDef_diagonal_real fun i ↦ by fin_cases i <;> norm_num

/-- `sphereMeasCov` is positive definite. -/
theorem posDef_sphereMeasCov : sphereMeasCov.PosDef := by
  rw [sphereMeasCov_def]; exact posDef_diagonal_real fun i ↦ by fin_cases i <;> norm_num

/-- `sphereInitCov` is positive definite. -/
theorem posDef_sphereInitCov : sphereInitCov.PosDef := by
  rw [sphereInitCov_def]; exact posDef_diagonal_real fun i ↦ by fin_cases i <;> norm_num

/-- `sphereFilterProcCov` is positive definite. -/
theorem posDef_sphereFilterProcCov : sphereFilterProcCov.PosDef := by
  rw [sphereFilterProcCov_def]; exact posDef_diagonal_real fun i ↦ by fin_cases i <;> norm_num

/-- Discrete stochastic system on $TS^2$ for the 200-step sphere tracking simulation with time
step $\Delta t = 0.01$ and initial state `sphereInitState` (`content.tex:631–635`). -/
noncomputable def sphereStochasticSystem (v : ℝ)
    (B : ∀ p : UnitSphere 2, Module.Basis (Fin 2) ℝ (SphereTangent p))
    (procNoise : Fin 200 → Fin 4 → ℝ) (obsNoise : Fin 200 → Fin 2 → ℝ) :
    DiscreteStochasticSystem SphereTangentBundle (UnitSphere 2) ℝ 4 2 200 where
  p₀ := sphereInitState; dt := 1 / 100; fTilde := sphereDynamicsStep v B
  hMeas := sphereMeasFn B; controls := fun n ↦ carControl ((n.val : ℝ) * (1 / 100))
  procNoise := procNoise; procCov := fun _ ↦ sphereTrueProcCov; obsNoise := obsNoise
  obsCov := fun _ ↦ sphereMeasCov

/-- Definitional expansion of `sphereStochasticSystem`. -/
theorem sphereStochasticSystem_def (v : ℝ)
    (B : ∀ p : UnitSphere 2, Module.Basis (Fin 2) ℝ (SphereTangent p))
    (procNoise : Fin 200 → Fin 4 → ℝ) (obsNoise : Fin 200 → Fin 2 → ℝ) :
    sphereStochasticSystem v B procNoise obsNoise =
      { p₀ := sphereInitState, dt := 1 / 100, fTilde := sphereDynamicsStep v B,
        hMeas := sphereMeasFn B, controls := fun n ↦ carControl ((n.val : ℝ) * (1 / 100)),
        procNoise := procNoise, procCov := fun _ ↦ sphereTrueProcCov, obsNoise := obsNoise,
        obsCov := fun _ ↦ sphereMeasCov } := by rw [sphereStochasticSystem]

/-- Non-vacuity witness for `sphereStochasticSystem`: for `v = 1 / 100`, an orthonormal basis
field `B`, and zero noise, the first state step satisfies `sys.trueState 1 ≠ sys.p₀`. -/
theorem witness_sphereStochasticSystem_step :
    ∃ (v : ℝ) (B : ∀ p : UnitSphere 2, Module.Basis (Fin 2) ℝ (SphereTangent p))
      (procNoise : Fin 200 → Fin 4 → ℝ) (obsNoise : Fin 200 → Fin 2 → ℝ),
      (sphereStochasticSystem v B procNoise obsNoise).trueState 1 ≠
        (sphereStochasticSystem v B procNoise obsNoise).p₀ := by
  let B : ∀ p : UnitSphere 2, Module.Basis (Fin 2) ℝ (SphereTangent p) := fun p ↦
    ((stdOrthonormalBasis ℝ (SphereTangent p)).reindex
      (finCongr (finrank_sphereTangent p))).toBasis
  let sys := sphereStochasticSystem (1 / 100) B 0 0
  refine ⟨1 / 100, B, 0, 0, ?_⟩
  have hp0 : sys.p₀ = sphereInitState := by simp [sys, sphereStochasticSystem_def]
  have hstep : sys.trueState 1 =
      sphereDynamicsStep (1 / 100) B sphereInitState (carControl 0) 0 0 := by
    change sys.trueState (0 : Fin 200).succ = _
    rw [DiscreteStochasticSystem.trueState_succ, Fin.castSucc_zero,
      DiscreteStochasticSystem.trueState_zero]; simp [sys, sphereStochasticSystem_def]
  intro heq
  have hproj : (sys.trueState 1).proj = sys.p₀.proj := congrArg TotalSpace.proj heq
  rw [hstep, hp0, sphereDynamicsStep_proj] at hproj; dsimp only at hproj
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have h0 : (![(0 : Fin 4 → ℝ) 2, (0 : Fin 4 → ℝ) 3] : Fin 2 → ℝ) = 0 := by
    ext i; fin_cases i <;> rfl
  rw [coe_sphereTangentEquiv_sphereInitState_snd, sphereInitState_proj, h0, map_zero,
    ZeroMemClass.coe_zero, add_zero] at hproj
  have htan : IsSphereTangent sphereInitPos ((1 / 100 : ℝ) • !₂[0, 1, 0]) := by
    rw [isSphereTangent_iff, inner_smul_right, PiLp.inner_apply, sphereInitPos_val,
      Fin.sum_univ_three]; simp
  have hinv := congrArg (sphereFirstOrderInvRetr sphereInitPos) hproj
  rw [sphereFirstOrderInvRetr_retr htan, sphereFirstOrderInvRetr_self] at hinv
  have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 1) hinv
  simp at h1

end SphereTangentTracking

end Papers.arxiv_2506_01086

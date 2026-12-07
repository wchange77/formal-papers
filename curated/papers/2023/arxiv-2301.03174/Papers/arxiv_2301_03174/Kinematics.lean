module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Liqun Qi, Xiangke Wang, Chunfeng Cui, "Augmented Quaternion and Augmented Unit Quaternion
   Optimization", arXiv:2301.03174 (v1), https://arxiv.org/abs/2301.03174. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2301_03174.Algebra

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Error Model, Kinematics, and Proportional Stabilization of Augmented Unit Quaternions

Kinematical error model, tangent space characterization, genuine-carrier discrepancy witnesses,
and sharp exponential stabilization theorems for augmented unit quaternions from
`main.tex` (`arXiv:2301.03174v1`, Section 4, Error Model and
Kinematics), proved under standard Lean axioms:

* **Main declarations**: `axisAngleQuat_deriv_eq_half_mul`, `hasDerivAt_axisAngleQuat_half`,
  `hasDerivAt_auq_axisAngle`, `tangent_at_one_mem_avq`, `exists_auq_curve_hasDerivAt_of_mem_avq`,
  `auqError`, `angVelError`, `hasDerivAt_star_mul_quat_error`, `rotTransposeAct_ofVec`,
  `kinematicInput`, `printedKinematicInput`, `kinematicInput_eq_iff`,
  `erratum_equ_xie_counterexample`, `thm_kinematical_error_model_of_trans_deriv`,
  `thm_kinematical_error_model`, `diagGain`, `minGain`, `maxGain`, `jointMinGain`,
  `propControlLaw`, `compensatedControlLaw`, `lyapunovVe`, `hasDerivAt_norm_quatLogVec_sq`,
  `inner_quatLogVec_angVel_eq_two_inner_deriv`, `erratum_equ_thetadot_counterexample`,
  `erratum_antipodal_equilibrium`, `erratum_lyapunovVe_deriv_pos_under_true_kinematics`,
  `thm_compensated_control_exponential_stability`, `thm_prop_control_exponential_stability`,
  `thm_prop_control_tracking_convergence`, `prop_control_coupled_trajectory_witness`,
  `compensated_control_coupled_trajectory_witness`.
* **Source correspondence** (`main.tex`, `arXiv:2301.03174v1`):
  Section 4 (`\label{equ:error}`, `\label{equ:dotpe}`, `\label{equ:contol}`, `\label{equ:xie}`,
  `\label{equ:controllaw}`, `\label{equ:thetadot}`, `\label{equ:we}`, `\label{equ:dotve}`,
  `\label{equ:Ve}`).
* **Formalization notes**:
  1. In Theorem 4.1 (Eq. (21)), expanding `-R(\tilde w_e)^\top \vec t_e` via Eq. (7)
     (cited as Eq. (8) in the proof) for a pure vector quaternion `\tilde w_e =
     [0, \vec w_e]` gives `+ (\vec w_e^\top \vec w_e) \vec t_e` rather than
     `+ 2 (\vec w_e^\top \vec w_e) \vec t_e` (`erratum_equ_xie_counterexample`, repaired in
     `kinematicInput` and `thm_kinematical_error_model`).
  2. In Theorem 4.2, Eq. (23) writes `\vec \theta_e^\top \vec w_e =
     \vec \theta_e^\top \dot{\vec \theta}_e`, whereas `\ln[\cos(\theta/2), \sin(\theta/2)\vec l] =
     [0, (\theta/2)\vec l]` and `\vec w_e = \dot\theta \vec l` give `\vec \theta_e^\top \vec w_e =
     2 \vec \theta_e^\top \dot{\vec \theta}_e`, i.e. `\frac{d}{d\tau}\|\vec \theta_e\|^2 =
     \vec \theta_e^\top \vec w_e` for `\tilde p_e \ne -1` (`erratum_equ_thetadot_counterexample`,
     `hasDerivAt_norm_quatLogVec_sq`); moreover, `x_e = [-1, \vec 0] \in \mathbb{AU}` is a
     stationary equilibrium of Eq. (22) (`erratum_antipodal_equilibrium`), so
     stabilization in `\mathbb{AU}` requires `\tilde p_e(0) \ne -1`.
  3. Substituting repaired Eq. (21) into verbatim Eq. (22) replaces
     `- (\vec w_e^\top \vec w_e) \vec t_e` in Eq. (25) by
     `- \frac{1}{2} (\vec w_e^\top \vec w_e) \vec t_e`, allowing quadratic `V_e` in Eq. (26)
     to increase initially (`erratum_lyapunovVe_deriv_pos_under_true_kinematics`).
     Both `compensatedControlLaw` (`thm_compensated_control_exponential_stability`) and a nonlinear
     Grönwall multiplier analysis for verbatim `propControlLaw`
     (`thm_prop_control_exponential_stability`, `thm_prop_control_tracking_convergence`) prove
     exponential stabilization on `\tilde p_e(0) \ne -1`.
-/

public section

namespace Papers.arxiv_2301_03174

open scoped Matrix Quaternion RealInnerProductSpace

private theorem norm_quat_sq (q : ℍ[ℝ]) : ‖q‖ ^ 2 = Quaternion.normSq q := by
  rw [sq, Quaternion.normSq_eq_norm_mul_self]

private theorem finDim_aq : FiniteDimensional ℝ AugmentedQuaternion :=
  FiniteDimensional.of_finrank_pos (by rw [AugmentedQuaternion.finrank_eq_seven]; norm_num)

private noncomputable def reCLM : ℍ[ℝ] →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ⟨⟨fun q ↦ q.re, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
private noncomputable def vecPartCLM : ℍ[ℝ] →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap ⟨⟨Quaternion.vecPart, Quaternion.vecPart_add⟩,
    Quaternion.vecPart_smul⟩
private noncomputable def ofVecCLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℍ[ℝ] :=
  LinearMap.toContinuousLinearMap ⟨⟨Quaternion.ofVec, Quaternion.ofVec_add⟩, Quaternion.ofVec_smul⟩
private noncomputable def scalarQuatCLM : ℝ →L[ℝ] ℍ[ℝ] :=
  LinearMap.toContinuousLinearMap (Algebra.linearMap ℝ ℍ[ℝ])
private noncomputable def starQuatCLM : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  LinearMap.toContinuousLinearMap
    ⟨⟨star, star_add⟩, fun c q ↦ by simp [QuaternionAlgebra.star_smul]⟩
private noncomputable def quatProjCLM : AugmentedQuaternion →L[ℝ] ℍ[ℝ] :=
  have := finDim_aq
  LinearMap.toContinuousLinearMap
    ⟨⟨AugmentedQuaternion.quat, AugmentedQuaternion.add_quat⟩, AugmentedQuaternion.smul_quat⟩
private noncomputable def transProjCLM : AugmentedQuaternion →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  have := finDim_aq
  LinearMap.toContinuousLinearMap
    ⟨⟨AugmentedQuaternion.trans, AugmentedQuaternion.add_trans⟩, AugmentedQuaternion.smul_trans⟩
private noncomputable def quatInCLM : ℍ[ℝ] →L[ℝ] AugmentedQuaternion :=
  LinearMap.toContinuousLinearMap ⟨⟨fun q ↦ ⟨q, 0⟩, fun _ _ ↦ by ext1 <;> simp⟩,
    fun _ _ ↦ by ext1 <;> simp⟩
private noncomputable def transInCLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] AugmentedQuaternion :=
  LinearMap.toContinuousLinearMap ⟨⟨fun t ↦ ⟨0, t⟩, fun _ _ ↦ by ext1 <;> simp⟩,
    fun _ _ ↦ by ext1 <;> simp⟩

private theorem hasDerivAt_star_quat {q : ℝ → ℍ[ℝ]} {dq : ℍ[ℝ]} {s : ℝ} (hq : HasDerivAt q dq s) :
    HasDerivAt (fun τ ↦ star (q τ)) (star dq) s :=
  starQuatCLM.hasFDerivAt.comp_hasDerivAt s hq

private theorem mkVec_eq_scalar_add_ofVec (u : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    Quaternion.mkVec u v = scalarQuatCLM u + ofVecCLM v := by
  ext <;> simp [scalarQuatCLM, ofVecCLM, Quaternion.mkVec_def, Quaternion.ofVec_def]

private theorem hasDerivAt_quat_iff {q : ℝ → ℍ[ℝ]} {dq : ℍ[ℝ]} {s : ℝ} :
    HasDerivAt q dq s ↔ HasDerivAt (fun τ ↦ (q τ).re) dq.re s ∧
      HasDerivAt (fun τ ↦ (q τ).vecPart) dq.vecPart s := by
  refine ⟨fun h ↦ ⟨reCLM.hasFDerivAt.comp_hasDerivAt s h,
    vecPartCLM.hasFDerivAt.comp_hasDerivAt s h⟩, fun ⟨hre, hvec⟩ ↦ ?_⟩
  have hsum := (scalarQuatCLM.hasFDerivAt.comp_hasDerivAt s hre).add
    (ofVecCLM.hasFDerivAt.comp_hasDerivAt s hvec)
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ ?_)).congr_deriv ?_
  · dsimp; rw [← mkVec_eq_scalar_add_ofVec, Quaternion.mkVec_re_vecPart]
  · rw [← mkVec_eq_scalar_add_ofVec, Quaternion.mkVec_re_vecPart]

private theorem hasDerivAt_aq_iff {f : ℝ → AugmentedQuaternion} {df : AugmentedQuaternion} {s : ℝ} :
    HasDerivAt f df s ↔
      HasDerivAt (fun τ ↦ (f τ).quat) df.quat s ∧ HasDerivAt (fun τ ↦ (f τ).trans) df.trans s := by
  refine ⟨fun h ↦ ⟨quatProjCLM.hasFDerivAt.comp_hasDerivAt s h,
    transProjCLM.hasFDerivAt.comp_hasDerivAt s h⟩, fun ⟨hq, ht⟩ ↦ ?_⟩
  have hsum := (quatInCLM.hasFDerivAt.comp_hasDerivAt s hq).add
    (transInCLM.hasFDerivAt.comp_hasDerivAt s ht)
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ ?_)).congr_deriv ?_ <;>
    (ext1 <;> simp [quatInCLM, transInCLM])

private theorem hasDerivAt_aq_mk {q : ℝ → ℍ[ℝ]} {dq : ℍ[ℝ]}
    {t : ℝ → EuclideanSpace ℝ (Fin 3)} {dt : EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    (hq : HasDerivAt q dq s) (ht : HasDerivAt t dt s) :
    HasDerivAt (fun τ ↦ (⟨q τ, t τ⟩ : AugmentedQuaternion)) ⟨dq, dt⟩ s :=
  hasDerivAt_aq_iff.mpr ⟨hq, ht⟩

private theorem hasDerivAt_norm_vec_sq {f : ℝ → EuclideanSpace ℝ (Fin 3)}
    {df : EuclideanSpace ℝ (Fin 3)} {s : ℝ} (hf : HasDerivAt f df s) :
    HasDerivAt (fun τ ↦ ‖f τ‖ ^ 2) (2 * ⟪f s, df⟫) s :=
  ((hf.inner ℝ hf).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun τ ↦ (real_inner_self_eq_norm_sq (f τ)).symm)).congr_deriv
    (by rw [real_inner_comm df (f s), two_mul])

/-! ### 1. Axis–Angle Attitude Kinematics, Tangent Space, and Error Configuration -/

/-- Algebraic equivalence between the componentwise derivative of `axisAngleQuat l (θ / 2)` and
`(1 / 2) • (axisAngleQuat l (θ / 2) * ofVec (θ' • l))` for a unit axis `‖l‖ = 1`. -/
theorem axisAngleQuat_deriv_eq_half_mul {l : EuclideanSpace ℝ (Fin 3)} (hl : ‖l‖ = 1) (θ θ' : ℝ) :
    Quaternion.mkVec (-(θ' / 2) * Real.sin (θ / 2)) ((θ' / 2 * Real.cos (θ / 2)) • l) =
      (1 / 2 : ℝ) • (Quaternion.axisAngleQuat l (θ / 2) * Quaternion.ofVec (θ' • l)) := by
  have hll : ⟪l, l⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hl, one_pow]
  rw [Quaternion.axisAngleQuat_def, Quaternion.ofVec_def, Quaternion.mkVec_mul_mkVec,
    Quaternion.mkVec_smul, Quaternion.mkVec_inj]
  refine ⟨by rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, hll]; ring, ?_⟩
  have hc : WithLp.toLp 2 (WithLp.ofLp (Real.sin (θ / 2) • l) ⨯₃ WithLp.ofLp (θ' • l)) = 0 := by
    ext i; simp [WithLp.ofLp_smul, cross_self]
  rw [hc, zero_smul, add_zero, add_zero, smul_smul, smul_smul]; congr 1; ring

/-- Derivative `(1 / 2) • (p * [0, θ' l])` of `τ ↦ axisAngleQuat l (θ τ / 2)` for `‖l‖ = 1`. -/
theorem hasDerivAt_axisAngleQuat_half {l : EuclideanSpace ℝ (Fin 3)} (hl : ‖l‖ = 1)
    {θ : ℝ → ℝ} {θ' s : ℝ} (hθ : HasDerivAt θ θ' s) :
    HasDerivAt (fun τ ↦ Quaternion.axisAngleQuat l (θ τ / 2))
      ((1 / 2 : ℝ) • (Quaternion.axisAngleQuat l (θ s / 2) * Quaternion.ofVec (θ' • l))) s := by
  rw [← axisAngleQuat_deriv_eq_half_mul hl (θ s) θ', hasDerivAt_quat_iff, Quaternion.re_mkVec,
    Quaternion.vecPart_mkVec]
  have hhalf : HasDerivAt (fun τ ↦ θ τ / 2) (θ' / 2) s := hθ.div_const 2
  refine ⟨?_, ?_⟩
  · simp only [Quaternion.re_axisAngleQuat]
    refine ((Real.hasDerivAt_cos (θ s / 2)).scomp s hhalf).congr_deriv ?_
    simp only [smul_eq_mul]; ring
  · simp only [Quaternion.vecPart_axisAngleQuat]
    exact (((Real.hasDerivAt_sin (θ s / 2)).scomp s hhalf).smul_const l).congr_deriv
      (by simp only [smul_eq_mul])

/-- Derivative `[(1 / 2) p [0, θ' l], dt]` of an axis–angle augmented unit quaternion curve. -/
theorem hasDerivAt_auq_axisAngle {l : EuclideanSpace ℝ (Fin 3)} (hl : ‖l‖ = 1)
    {θ : ℝ → ℝ} {θ' s : ℝ} {t : ℝ → EuclideanSpace ℝ (Fin 3)} {dt : EuclideanSpace ℝ (Fin 3)}
    (hθ : HasDerivAt θ θ' s) (ht : HasDerivAt t dt s) :
    HasDerivAt (fun τ ↦ ((⟨Quaternion.axisAngleQuat l (θ τ / 2), t τ,
        Quaternion.normSq_axisAngleQuat hl (θ τ / 2)⟩ : AugmentedUnitQuaternion) :
      AugmentedQuaternion))
      ⟨(1 / 2 : ℝ) • (Quaternion.axisAngleQuat l (θ s / 2) * Quaternion.ofVec (θ' • l)), dt⟩ s :=
  hasDerivAt_aq_iff.mpr ⟨hasDerivAt_axisAngleQuat_half hl hθ, ht⟩

/-- Velocity vectors at `1` of differentiable curves in `𝔸𝕌` lie in `AugmentedVectorQuaternion`. -/
theorem tangent_at_one_mem_avq {x : ℝ → AugmentedUnitQuaternion} {dx : AugmentedQuaternion}
    {s : ℝ} (hx1 : x s = 1) (hdx : HasDerivAt (fun τ ↦ (x τ : AugmentedQuaternion)) dx s) :
    dx ∈ AugmentedVectorQuaternion := by
  rw [AugmentedVectorQuaternion.mem_iff]
  have hq : HasDerivAt (fun τ ↦ (x τ).quat) dx.quat s := (hasDerivAt_aq_iff.mp hdx).1
  have hprod := (hq.mul (hasDerivAt_star_quat hq)).congr_of_eventuallyEq (f₁ := fun _ ↦ (1 : ℍ[ℝ]))
    (Filter.Eventually.of_forall fun τ ↦ by
      dsimp; rw [Quaternion.self_mul_star, (x τ).normSq_eq, Quaternion.coe_one])
  have h0 := hprod.unique (hasDerivAt_const s (1 : ℍ[ℝ]))
  rw [hx1, AugmentedUnitQuaternion.one_quat, star_one, mul_one, one_mul] at h0
  have hre := congrArg QuaternionAlgebra.re h0
  simp only [QuaternionAlgebra.re_add, QuaternionAlgebra.re_star, QuaternionAlgebra.re_zero] at hre
  linarith

/-- Every element of `AugmentedVectorQuaternion` is realized as a curve velocity at `1 ∈ 𝔸𝕌`. -/
theorem exists_auq_curve_hasDerivAt_of_mem_avq {ξ : AugmentedQuaternion}
    (hξ : ξ ∈ AugmentedVectorQuaternion) :
    ∃ x : ℝ → AugmentedUnitQuaternion,
      x 0 = 1 ∧ HasDerivAt (fun τ ↦ (x τ : AugmentedQuaternion)) ξ 0 := by
  let w : EuclideanSpace ℝ (Fin 3) := (2 : ℝ) • ξ.quat.vecPart
  have hξ_eq : ξ = ⟨(1 / 2 : ℝ) • Quaternion.ofVec w, ξ.trans⟩ := by
    ext1
    · rw [Quaternion.ofVec_smul, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul,
        Quaternion.ofVec_def]
      have hre : ξ.quat.re = 0 := hξ
      conv_lhs => rw [← Quaternion.mkVec_re_vecPart ξ.quat, hre]
    · rfl
  by_cases hw : w = 0
  · refine ⟨fun τ ↦ AugmentedUnitQuaternion.pureTrans (τ • ξ.trans), by ext1 <;> simp, ?_⟩
    rw [hξ_eq, hw, Quaternion.ofVec_zero, smul_zero]
    exact hasDerivAt_aq_iff.mpr ⟨by simpa using hasDerivAt_const (0 : ℝ) (1 : ℍ[ℝ]),
      by simpa using (hasDerivAt_id (0 : ℝ)).smul_const ξ.trans⟩
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    let l : EuclideanSpace ℝ (Fin 3) := ‖w‖⁻¹ • w
    have hl : ‖l‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos), inv_mul_cancel₀ hw_pos.ne']
    refine ⟨fun τ ↦ ⟨Quaternion.axisAngleQuat l (‖w‖ * τ / 2), τ • ξ.trans,
        Quaternion.normSq_axisAngleQuat hl _⟩,
      by ext1 <;> simp [Quaternion.axisAngleQuat_zero], ?_⟩
    rw [hξ_eq]
    exact (hasDerivAt_auq_axisAngle hl (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul ‖w‖)
      (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const ξ.trans)).congr_deriv
      (by rw [mul_zero, zero_div, Quaternion.axisAngleQuat_zero, one_mul, smul_smul,
        mul_inv_cancel₀ hw_pos.ne', one_smul])

/-- Configuration error `x_e = x⁻¹ * x_d ∈ 𝔸𝕌` between current state `x` and target `x_d`. -/
noncomputable def auqError (x x_d : AugmentedUnitQuaternion) : AugmentedUnitQuaternion := x⁻¹ * x_d
/-- Explicit definition of `auqError`. -/
theorem auqError_def (x x_d : AugmentedUnitQuaternion) : auqError x x_d = x⁻¹ * x_d := by rfl
/-- Attitude error component `(auqError x x_d).quat = star x.quat * x_d.quat`. -/
@[simp, grind =] theorem auqError_quat (x x_d : AugmentedUnitQuaternion) :
    (auqError x x_d).quat = star x.quat * x_d.quat := by
  rw [auqError_def, AugmentedUnitQuaternion.mul_quat, AugmentedUnitQuaternion.inv_quat]
/-- Intermediate rotation-composition form of `(auqError x x_d).trans`. -/
theorem auqError_trans_rotAct (x x_d : AugmentedUnitQuaternion) :
    (auqError x x_d).trans =
      -AugmentedQuaternion.rotTransposeAct x_d.quat (AugmentedQuaternion.rotAct x.quat x.trans) +
        x_d.trans := by simp [auqError_def, add_comm]
/-- Translation error formula `(auqError x x_d).trans = -R(p_e)ᵀ t + t_d`. -/
@[simp, grind =] theorem auqError_trans (x x_d : AugmentedUnitQuaternion) :
    (auqError x x_d).trans =
      -AugmentedQuaternion.rotTransposeAct (auqError x x_d).quat x.trans + x_d.trans := by
  rw [auqError_trans_rotAct, auqError_quat, AugmentedQuaternion.rotTransposeAct_mul,
    AugmentedQuaternion.rotTransposeAct_star]
/-- Rotation matrix factorization `R(p_e) = R(p)ᵀ * R(p_d)` of the attitude error. -/
theorem rotMatrix_auqError (x x_d : AugmentedUnitQuaternion) :
    Quaternion.rotMatrix (auqError x x_d).quat =
      (Quaternion.rotMatrix x.quat)ᵀ * Quaternion.rotMatrix x_d.quat := by
  rw [auqError_quat, Quaternion.rotMatrix_mul, Quaternion.rotMatrix_star]
/-- The configuration error `auqError x x_d` equals `1` if and only if `x = x_d`. -/
@[simp, grind =] theorem auqError_eq_one_iff (x x_d : AugmentedUnitQuaternion) :
    auqError x x_d = 1 ↔ x = x_d := by rw [auqError_def, inv_mul_eq_one]
/-- Exact recovery `x * auqError x x_d = x_d`. -/
@[simp, grind =] theorem mul_auqError (x x_d : AugmentedUnitQuaternion) :
    x * auqError x x_d = x_d := mul_inv_cancel_left x x_d

/-- Angular velocity error `w_e = w_d - R(p_e)ᵀ w` in the target body frame. -/
noncomputable def angVelError (p_e : ℍ[ℝ]) (w w_d : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) := w_d - AugmentedQuaternion.rotTransposeAct p_e w
/-- Explicit definition of `angVelError`. -/
theorem angVelError_def (p_e : ℍ[ℝ]) (w w_d : EuclideanSpace ℝ (Fin 3)) :
    angVelError p_e w w_d = w_d - AugmentedQuaternion.rotTransposeAct p_e w := by rfl

/-- Vector-quaternion representation `[0, w_e] = [0, w_d] - p_e* [0, w] p_e` of `angVelError`. -/
theorem ofVec_angVelError (p_e : ℍ[ℝ]) (w w_d : EuclideanSpace ℝ (Fin 3)) :
    Quaternion.ofVec (angVelError p_e w w_d) =
      Quaternion.ofVec w_d - star p_e * Quaternion.ofVec w * p_e := by
  have hneg : Quaternion.ofVec (-AugmentedQuaternion.rotTransposeAct p_e w) =
      -Quaternion.ofVec (AugmentedQuaternion.rotTransposeAct p_e w) := by
    rw [← neg_one_smul ℝ (AugmentedQuaternion.rotTransposeAct p_e w), Quaternion.ofVec_smul,
      neg_one_smul]
  rw [angVelError_def, sub_eq_add_neg, Quaternion.ofVec_add, hneg,
    ← ofVec_rotTransposeAct_eq_conj, ← sub_eq_add_neg]

/-- Attitude error kinematics `d/dτ (p(τ)* p_d(τ)) = (1 / 2) • (p_e * [0, w_e])` along unit
quaternion trajectories `p` and `p_d`. -/
theorem hasDerivAt_star_mul_quat_error {p p_d : ℝ → ℍ[ℝ]} {w w_d : EuclideanSpace ℝ (Fin 3)}
    {s : ℝ} (hp1 : Quaternion.normSq (p s) = 1) (hpd1 : Quaternion.normSq (p_d s) = 1)
    (hp : HasDerivAt p ((1 / 2 : ℝ) • (p s * Quaternion.ofVec w)) s)
    (hpd : HasDerivAt p_d ((1 / 2 : ℝ) • (p_d s * Quaternion.ofVec w_d)) s) :
    HasDerivAt (fun τ ↦ star (p τ) * p_d τ) ((1 / 2 : ℝ) •
      ((star (p s) * p_d s) * Quaternion.ofVec (angVelError (star (p s) * p_d s) w w_d))) s := by
  refine (((hasDerivAt_star_quat hp).mul hpd).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  have hcancel : ∀ q u : ℍ[ℝ], q * star q = 1 → q * (star q * u * q) = u * q := fun q u hq ↦ by
    rw [← mul_assoc, ← mul_assoc, hq, one_mul]
  let p_e : ℍ[ℝ] := star (p s) * p_d s
  have hpe1 : p_e * star p_e = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq.map_mul, Quaternion.normSq_star, hp1, hpd1,
      mul_one, Quaternion.coe_one]
  rw [ofVec_angVelError, mul_sub, hcancel p_e _ hpe1,
    QuaternionAlgebra.star_smul, star_mul, Quaternion.star_ofVec, neg_mul,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_add]
  congr 1; simp only [p_e, neg_mul, mul_assoc, sub_eq_add_neg]; abel

/-! ### 2. Kinematical Error Model: Discrepancy Witness and Repaired Formulation -/

private noncomputable def stdBasis0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
private noncomputable def stdBasis1 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]

private theorem norm_stdBasis0 : ‖stdBasis0‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← real_inner_self_eq_norm_sq,
    PiLp.inner_apply, Fin.sum_univ_three]; norm_num [stdBasis0]

private theorem norm_stdBasis1 : ‖stdBasis1‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← real_inner_self_eq_norm_sq,
    PiLp.inner_apply, Fin.sum_univ_three]; norm_num [stdBasis1]

private theorem inner_stdBasis0_stdBasis1 : ⟪stdBasis0, stdBasis1⟫ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; norm_num [stdBasis0, stdBasis1]

/-- Action of `R([0, w_e])ᵀ` on `t_e` for any pure vector quaternion `[0, w_e]`. -/
theorem rotTransposeAct_ofVec (w_e t_e : EuclideanSpace ℝ (Fin 3)) :
    AugmentedQuaternion.rotTransposeAct (Quaternion.ofVec w_e) t_e =
      (2 * ⟪w_e, t_e⟫) • w_e - ⟪w_e, w_e⟫ • t_e := by
  have hww : ⟪w_e, w_e⟫ = w_e 0 * w_e 0 + w_e 1 * w_e 1 + w_e 2 * w_e 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]; simp; ring
  have hwt : ⟪w_e, t_e⟫ = t_e 0 * w_e 0 + t_e 1 * w_e 1 + t_e 2 * w_e 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]; simp
  rw [hww, hwt]; ext i
  have h := congrFun (AugmentedQuaternion.ofLp_rotTransposeAct (Quaternion.ofVec w_e) t_e) i
  change AugmentedQuaternion.rotTransposeAct (Quaternion.ofVec w_e) t_e i = _ at h; rw [h]
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Quaternion.ofVec_def, Quaternion.mkVec_def] <;> ring

private theorem half_mul_trans_of_ofVec (x_e : AugmentedUnitQuaternion) (ξ : AugmentedQuaternion)
    (w : EuclideanSpace ℝ (Fin 3)) (hξ : ξ.quat = Quaternion.ofVec w) :
    ((1 / 2 : ℝ) • ((x_e : AugmentedQuaternion) * ξ)).trans =
      (1 / 2 : ℝ) • ξ.trans + ⟪w, x_e.trans⟫ • w - (1 / 2 : ℝ) • ‖w‖ ^ 2 • x_e.trans := by
  rw [AugmentedQuaternion.smul_trans, AugmentedQuaternion.mul_trans,
    AugmentedUnitQuaternion.toAQ_trans, hξ, rotTransposeAct_ofVec, real_inner_self_eq_norm_sq]
  ext i; simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]; ring

/-- Corrected kinematical control input
`ξ_e = [[0, w_e], 2 dt_e - 2 ⟪w_e, t_e⟫ w_e + ⟪w_e, w_e⟫ t_e]`. -/
noncomputable def kinematicInput (w_e t_e dt_e : EuclideanSpace ℝ (Fin 3)) : AugmentedQuaternion :=
  ⟨Quaternion.ofVec w_e, (2 : ℝ) • dt_e - (2 * ⟪w_e, t_e⟫) • w_e + ⟪w_e, w_e⟫ • t_e⟩
/-- Explicit definition of `kinematicInput`. -/
theorem kinematicInput_def (w_e t_e dt_e : EuclideanSpace ℝ (Fin 3)) :
    kinematicInput w_e t_e dt_e =
      ⟨Quaternion.ofVec w_e, (2 : ℝ) • dt_e - (2 * ⟪w_e, t_e⟫) • w_e + ⟪w_e, w_e⟫ • t_e⟩ := by rfl
/-- Quaternion part `[0, w_e]` of `kinematicInput w_e t_e dt_e`. -/
@[simp, grind =] theorem kinematicInput_quat (w_e t_e dt_e : EuclideanSpace ℝ (Fin 3)) :
    (kinematicInput w_e t_e dt_e).quat = Quaternion.ofVec w_e := by rw [kinematicInput_def]
/-- Translation part `2 dt_e - 2 ⟪w_e, t_e⟫ w_e + ⟪w_e, w_e⟫ t_e` of `kinematicInput`. -/
@[simp, grind =] theorem kinematicInput_trans (w_e t_e dt_e : EuclideanSpace ℝ (Fin 3)) :
    (kinematicInput w_e t_e dt_e).trans =
      (2 : ℝ) • dt_e - (2 * ⟪w_e, t_e⟫) • w_e + ⟪w_e, w_e⟫ • t_e := by rw [kinematicInput_def]
/-- `kinematicInput w_e t_e dt_e` belongs to `AugmentedVectorQuaternion`. -/
theorem kinematicInput_mem_avq (w_e t_e dt_e : EuclideanSpace ℝ (Fin 3)) :
    kinematicInput w_e t_e dt_e ∈ AugmentedVectorQuaternion := by
  rw [AugmentedVectorQuaternion.mem_iff, kinematicInput_quat, Quaternion.re_ofVec]

/-- Verbatim printed kinematical input formula carrying a factor-of-two discrepancy on
`⟪w_e, w_e⟫ • t_e`. -/
noncomputable def printedKinematicInput (w_e t_e dt_e : EuclideanSpace ℝ (Fin 3)) :
    AugmentedQuaternion :=
  ⟨Quaternion.ofVec w_e, (2 : ℝ) • dt_e - (2 * ⟪w_e, t_e⟫) • w_e + (2 * ⟪w_e, w_e⟫) • t_e⟩
/-- Explicit definition of `printedKinematicInput`. -/
theorem printedKinematicInput_def (w_e t_e dt_e : EuclideanSpace ℝ (Fin 3)) :
    printedKinematicInput w_e t_e dt_e =
      ⟨Quaternion.ofVec w_e,
        (2 : ℝ) • dt_e - (2 * ⟪w_e, t_e⟫) • w_e + (2 * ⟪w_e, w_e⟫) • t_e⟩ := by rfl
/-- Quaternion part `[0, w_e]` of `printedKinematicInput w_e t_e dt_e`. -/
@[simp, grind =] theorem printedKinematicInput_quat (w_e t_e dt_e : EuclideanSpace ℝ (Fin 3)) :
    (printedKinematicInput w_e t_e dt_e).quat = Quaternion.ofVec w_e := by
  rw [printedKinematicInput_def]
/-- Translation part of `printedKinematicInput w_e t_e dt_e`. -/
@[simp, grind =] theorem printedKinematicInput_trans (w_e t_e dt_e : EuclideanSpace ℝ (Fin 3)) :
    (printedKinematicInput w_e t_e dt_e).trans =
      (2 : ℝ) • dt_e - (2 * ⟪w_e, t_e⟫) • w_e + (2 * ⟪w_e, w_e⟫) • t_e := by
  rw [printedKinematicInput_def]

private theorem half_mul_kinematicInput (x_e : AugmentedUnitQuaternion)
    (w_e dt_e : EuclideanSpace ℝ (Fin 3)) :
    (1 / 2 : ℝ) • ((x_e : AugmentedQuaternion) * kinematicInput w_e x_e.trans dt_e) =
      ⟨(1 / 2 : ℝ) • (x_e.quat * Quaternion.ofVec w_e), dt_e⟩ := by
  ext1
  · simp
  · rw [half_mul_trans_of_ofVec x_e _ w_e (kinematicInput_quat _ _ _), kinematicInput_trans,
      real_inner_self_eq_norm_sq]
    ext i; simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]; ring

/-- Exact algebraic characterization and uniqueness of `kinematicInput`: for any `x_e ∈ 𝔸𝕌`,
`dx_e = (1 / 2) • (x_e * ξ_e)` holds if and only if `ξ_e = kinematicInput w_e x_e.trans dt_e`. -/
theorem kinematicInput_eq_iff (x_e : AugmentedUnitQuaternion)
    (w_e dt_e : EuclideanSpace ℝ (Fin 3)) (ξ_e : AugmentedQuaternion) :
    (⟨(1 / 2 : ℝ) • (x_e.quat * Quaternion.ofVec w_e), dt_e⟩ : AugmentedQuaternion) =
        (1 / 2 : ℝ) • ((x_e : AugmentedQuaternion) * ξ_e) ↔
      ξ_e = kinematicInput w_e x_e.trans dt_e := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, half_mul_kinematicInput]⟩
  rw [← half_mul_kinematicInput x_e w_e dt_e] at h
  have h2 : (x_e : AugmentedQuaternion) * kinematicInput w_e x_e.trans dt_e =
      (x_e : AugmentedQuaternion) * ξ_e := by simpa [smul_smul] using congrArg ((2 : ℝ) • ·) h
  have h3 := congrArg (((x_e⁻¹ : AugmentedUnitQuaternion) : AugmentedQuaternion) * ·) h2
  rw [← mul_assoc, ← mul_assoc, ← AugmentedUnitQuaternion.toAQ_mul, inv_mul_cancel,
    AugmentedUnitQuaternion.toAQ_one, one_mul, one_mul] at h3
  exact h3.symm

/-- Genuine-carrier counterexample to the printed factor of `2` in `printedKinematicInput`:
explicit smooth trajectories `x, x_d : ℝ → 𝔸𝕌` violate `dx_e = (1 / 2) • (x_e * ξ_e_printed)` at
`τ = 0`. -/
theorem erratum_equ_xie_counterexample :
    ∃ (x x_d : ℝ → AugmentedUnitQuaternion) (w w_d dt dt_d dt_e : EuclideanSpace ℝ (Fin 3)),
      HasDerivAt (fun τ ↦ (x τ).quat) ((1 / 2 : ℝ) • ((x 0).quat * Quaternion.ofVec w)) 0 ∧
      HasDerivAt (fun τ ↦ (x τ).trans) dt 0 ∧
      HasDerivAt (fun τ ↦ (x_d τ).quat) ((1 / 2 : ℝ) • ((x_d 0).quat * Quaternion.ofVec w_d)) 0 ∧
      HasDerivAt (fun τ ↦ (x_d τ).trans) dt_d 0 ∧
      HasDerivAt (fun τ ↦ (auqError (x τ) (x_d τ) : AugmentedQuaternion))
        ⟨(1 / 2 : ℝ) • ((auqError (x 0) (x_d 0)).quat *
          Quaternion.ofVec (angVelError (auqError (x 0) (x_d 0)).quat w w_d)), dt_e⟩ 0 ∧
      (⟨(1 / 2 : ℝ) • ((auqError (x 0) (x_d 0)).quat *
          Quaternion.ofVec (angVelError (auqError (x 0) (x_d 0)).quat w w_d)), dt_e⟩ :
        AugmentedQuaternion) ≠
        (1 / 2 : ℝ) • ((auqError (x 0) (x_d 0) : AugmentedQuaternion) *
          printedKinematicInput (angVelError (auqError (x 0) (x_d 0)).quat w w_d)
            (auqError (x 0) (x_d 0)).trans dt_e) := by
  let x : ℝ → AugmentedUnitQuaternion := fun _ ↦ 1
  let x_d : ℝ → AugmentedUnitQuaternion := fun τ ↦
    ⟨Quaternion.axisAngleQuat stdBasis0 (τ / 2), stdBasis1,
      Quaternion.normSq_axisAngleQuat norm_stdBasis0 (τ / 2)⟩
  have hxe : ∀ τ, auqError (x τ) (x_d τ) = x_d τ := fun _ ↦ by simp [x, auqError_def]
  have hxd_q : HasDerivAt (fun τ ↦ (x_d τ).quat)
      ((1 / 2 : ℝ) • ((x_d 0).quat * Quaternion.ofVec stdBasis0)) 0 := by
    simpa [x_d] using hasDerivAt_axisAngleQuat_half norm_stdBasis0 (hasDerivAt_id (0 : ℝ))
  have hxd_t : HasDerivAt (fun τ ↦ (x_d τ).trans) 0 0 := by
    simpa [x_d] using hasDerivAt_const (0 : ℝ) stdBasis1
  have hwe : angVelError (auqError (x 0) (x_d 0)).quat 0 stdBasis0 = stdBasis0 := by
    simp [angVelError_def]
  refine ⟨x, x_d, 0, stdBasis0, 0, 0, 0,
    by simpa [x] using hasDerivAt_const (0 : ℝ) (1 : ℍ[ℝ]),
    by simpa [x] using hasDerivAt_const (0 : ℝ) (0 : EuclideanSpace ℝ (Fin 3)),
    hxd_q, hxd_t, ?_, ?_⟩
  · refine ((hasDerivAt_aq_mk hxd_q hxd_t).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦ by rw [hxe]; rfl)).congr_deriv ?_
    rw [hwe, hxe 0]
  · rw [Ne, kinematicInput_eq_iff]; intro heq
    have htrans := congrArg (fun a : AugmentedQuaternion ↦ a.trans 1) heq
    rw [hwe, hxe 0] at htrans
    simp [printedKinematicInput_trans, kinematicInput_trans, x_d, PiLp.inner_apply,
      Fin.sum_univ_three, stdBasis0, stdBasis1] at htrans

/-- Repaired kinematical error model and uniqueness of `kinematicInput` for any error-translation
derivative `dt_e`. -/
theorem thm_kinematical_error_model_of_trans_deriv {x x_d : ℝ → AugmentedUnitQuaternion}
    {w w_d dt_e : EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    (hx_q : HasDerivAt (fun τ ↦ (x τ).quat) ((1 / 2 : ℝ) • ((x s).quat * Quaternion.ofVec w)) s)
    (hxd_q : HasDerivAt (fun τ ↦ (x_d τ).quat)
      ((1 / 2 : ℝ) • ((x_d s).quat * Quaternion.ofVec w_d)) s)
    (ht_e : HasDerivAt (fun τ ↦ (auqError (x τ) (x_d τ)).trans) dt_e s) :
    HasDerivAt (fun τ ↦ (auqError (x τ) (x_d τ) : AugmentedQuaternion))
        ((1 / 2 : ℝ) • ((auqError (x s) (x_d s) : AugmentedQuaternion) *
          kinematicInput (angVelError (auqError (x s) (x_d s)).quat w w_d)
            (auqError (x s) (x_d s)).trans dt_e)) s ∧
      ∀ ξ_e : AugmentedQuaternion,
        HasDerivAt (fun τ ↦ (auqError (x τ) (x_d τ) : AugmentedQuaternion))
          ((1 / 2 : ℝ) • ((auqError (x s) (x_d s) : AugmentedQuaternion) * ξ_e)) s ↔
          ξ_e = kinematicInput (angVelError (auqError (x s) (x_d s)).quat w w_d)
            (auqError (x s) (x_d s)).trans dt_e := by
  have hpe : HasDerivAt (fun τ ↦ (auqError (x τ) (x_d τ)).quat)
      ((1 / 2 : ℝ) • ((auqError (x s) (x_d s)).quat *
        Quaternion.ofVec (angVelError (auqError (x s) (x_d s)).quat w w_d))) s :=
    hasDerivAt_star_mul_quat_error (x s).normSq_eq (x_d s).normSq_eq hx_q hxd_q
  have hxe := (hasDerivAt_aq_mk hpe ht_e).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hmain : HasDerivAt (fun τ ↦ (auqError (x τ) (x_d τ) : AugmentedQuaternion))
      ((1 / 2 : ℝ) • ((auqError (x s) (x_d s) : AugmentedQuaternion) *
        kinematicInput (angVelError (auqError (x s) (x_d s)).quat w w_d)
          (auqError (x s) (x_d s)).trans dt_e)) s := by rwa [half_mul_kinematicInput]
  exact ⟨hmain, fun ξ_e ↦
    ⟨fun hξ ↦ (kinematicInput_eq_iff _ _ _ ξ_e).mp (hxe.unique hξ), fun hξ ↦ hξ ▸ hmain⟩⟩

/-- Repaired kinematical error model and uniqueness of the control input `ξ_e` along arbitrary
differentiable augmented unit quaternion trajectories `x` and `x_d`. -/
theorem thm_kinematical_error_model {x x_d : ℝ → AugmentedUnitQuaternion}
    {w w_d dt dt_d : EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    (hx_q : HasDerivAt (fun τ ↦ (x τ).quat) ((1 / 2 : ℝ) • ((x s).quat * Quaternion.ofVec w)) s)
    (hx_t : HasDerivAt (fun τ ↦ (x τ).trans) dt s)
    (hxd_q : HasDerivAt (fun τ ↦ (x_d τ).quat)
      ((1 / 2 : ℝ) • ((x_d s).quat * Quaternion.ofVec w_d)) s)
    (hxd_t : HasDerivAt (fun τ ↦ (x_d τ).trans) dt_d s) :
    ∃ dt_e : EuclideanSpace ℝ (Fin 3),
      HasDerivAt (fun τ ↦ (auqError (x τ) (x_d τ)).trans) dt_e s ∧
      HasDerivAt (fun τ ↦ (auqError (x τ) (x_d τ) : AugmentedQuaternion))
        ((1 / 2 : ℝ) • ((auqError (x s) (x_d s) : AugmentedQuaternion) *
          kinematicInput (angVelError (auqError (x s) (x_d s)).quat w w_d)
            (auqError (x s) (x_d s)).trans dt_e)) s ∧
      ∀ ξ_e : AugmentedQuaternion,
        HasDerivAt (fun τ ↦ (auqError (x τ) (x_d τ) : AugmentedQuaternion))
          ((1 / 2 : ℝ) • ((auqError (x s) (x_d s) : AugmentedQuaternion) * ξ_e)) s ↔
          ξ_e = kinematicInput (angVelError (auqError (x s) (x_d s)).quat w w_d)
            (auqError (x s) (x_d s)).trans dt_e := by
  have hpe : HasDerivAt (fun τ ↦ (auqError (x τ) (x_d τ)).quat)
      ((1 / 2 : ℝ) • ((auqError (x s) (x_d s)).quat *
        Quaternion.ofVec (angVelError (auqError (x s) (x_d s)).quat w w_d))) s :=
    hasDerivAt_star_mul_quat_error (x s).normSq_eq (x_d s).normSq_eq hx_q hxd_q
  have hrot_raw := vecPartCLM.hasFDerivAt.comp_hasDerivAt s
    (((hasDerivAt_star_quat hpe).mul (ofVecCLM.hasFDerivAt.comp_hasDerivAt s hx_t)).mul hpe)
  have hrot := hrot_raw.congr_of_eventuallyEq
    (f₁ := fun τ ↦ AugmentedQuaternion.rotTransposeAct (auqError (x τ) (x_d τ)).quat (x τ).trans)
    (Filter.Eventually.of_forall fun τ ↦ by
      dsimp [vecPartCLM, ofVecCLM]
      rw [ofVec_rotTransposeAct_eq_conj, Quaternion.vecPart_ofVec])
  have ht_e := (hrot.neg.add hxd_t).congr_of_eventuallyEq
    (f₁ := fun τ ↦ (auqError (x τ) (x_d τ)).trans)
    (Filter.Eventually.of_forall fun τ ↦ auqError_trans (x τ) (x_d τ))
  rcases thm_kinematical_error_model_of_trans_deriv hx_q hxd_q ht_e with ⟨hm, hu⟩
  exact ⟨_, ht_e, hm, hu⟩

/-! ### 3. Proportional Control Law: Discrepancies, Counterexamples, and Exponential Stability -/

private theorem three_le_pi : (3 : ℝ) ≤ Real.pi := by
  have h1 : (1 / 2 : ℝ) ≤ |Real.pi / 6| := by
    rw [← Real.sin_pi_div_six]; exact (le_abs_self _).trans Real.abs_sin_le_abs
  rw [abs_of_pos (by positivity)] at h1; linarith

/-- Coordinatewise diagonal gain operator `K v = diag(k) v` on `EuclideanSpace ℝ (Fin 3)`. -/
def diagGain (k : Fin 3 → ℝ) (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i ↦ k i * v i)
/-- Explicit definition of `diagGain`. -/
theorem diagGain_def (k : Fin 3 → ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    diagGain k v = WithLp.toLp 2 (fun i ↦ k i * v i) := by rfl
/-- Coordinate evaluation `(diagGain k v) i = k i * v i`. -/
@[simp, grind =] theorem diagGain_apply (k : Fin 3 → ℝ) (v : EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) : diagGain k v i = k i * v i := by rfl
/-- `diagGain k` maps `0` to `0`. -/
@[simp, grind =] theorem diagGain_zero (k : Fin 3 → ℝ) : diagGain k 0 = 0 := by ext i; simp
/-- Matrix-vector representation `ofLp (diagGain k v) = Matrix.diagonal k *ᵥ ofLp v`. -/
theorem ofLp_diagGain_eq_diagonal_mulVec (k : Fin 3 → ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    WithLp.ofLp (diagGain k v) = Matrix.diagonal k *ᵥ WithLp.ofLp v := by
  ext i; simp [diagGain_def, Matrix.mulVec_diagonal]

/-- Minimum diagonal entry `min (k 0) (min (k 1) (k 2))`. -/
def minGain (k : Fin 3 → ℝ) : ℝ := min (k 0) (min (k 1) (k 2))
/-- Explicit definition of `minGain`. -/
theorem minGain_def (k : Fin 3 → ℝ) : minGain k = min (k 0) (min (k 1) (k 2)) := by rfl
/-- Maximum diagonal entry `max (k 0) (max (k 1) (k 2))`. -/
def maxGain (k : Fin 3 → ℝ) : ℝ := max (k 0) (max (k 1) (k 2))
/-- Explicit definition of `maxGain`. -/
theorem maxGain_def (k : Fin 3 → ℝ) : maxGain k = max (k 0) (max (k 1) (k 2)) := by rfl
/-- Joint minimum gain `min (minGain k_r) (minGain k_t)`. -/
def jointMinGain (k_r k_t : Fin 3 → ℝ) : ℝ := min (minGain k_r) (minGain k_t)
/-- Explicit definition of `jointMinGain`. -/
theorem jointMinGain_def (k_r k_t : Fin 3 → ℝ) :
    jointMinGain k_r k_t = min (minGain k_r) (minGain k_t) := by rfl
/-- Positivity of `minGain k` when every coordinate `k i` is positive. -/
theorem minGain_pos {k : Fin 3 → ℝ} (hk : ∀ i, 0 < k i) : 0 < minGain k :=
  lt_min (hk 0) (lt_min (hk 1) (hk 2))
/-- Positivity of `jointMinGain k_r k_t` for positive definite gains `k_r` and `k_t`. -/
theorem jointMinGain_pos {k_r k_t : Fin 3 → ℝ} (hkr : ∀ i, 0 < k_r i) (hkt : ∀ i, 0 < k_t i) :
    0 < jointMinGain k_r k_t := lt_min (minGain_pos hkr) (minGain_pos hkt)

private theorem minGain_le (k : Fin 3 → ℝ) (i : Fin 3) : minGain k ≤ k i := by
  fin_cases i
  exacts [min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _)]

private theorem le_maxGain (k : Fin 3 → ℝ) (i : Fin 3) : k i ≤ maxGain k := by
  fin_cases i
  exacts [le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)]

private theorem inner_diagGain_ge (k : Fin 3 → ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    minGain k * ‖v‖ ^ 2 ≤ ⟪v, diagGain k v⟫ := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three,
    Fin.sum_univ_three]; simp only [diagGain_apply, RCLike.inner_apply, conj_trivial]
  nlinarith [minGain_le k 0, minGain_le k 1, minGain_le k 2,
    sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

private theorem norm_diagGain_sq_le {k : Fin 3 → ℝ} (hk : ∀ i, 0 < k i)
    (v : EuclideanSpace ℝ (Fin 3)) : ‖diagGain k v‖ ^ 2 ≤ maxGain k ^ 2 * ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, PiLp.inner_apply,
    PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [diagGain_apply, RCLike.inner_apply, conj_trivial]
  have hsq : ∀ i : Fin 3, k i ^ 2 ≤ maxGain k ^ 2 := fun i ↦
    sq_le_sq₀ (hk i).le ((hk i).le.trans (le_maxGain k i)) |>.mpr (le_maxGain k i)
  nlinarith [hsq 0, hsq 1, hsq 2, sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

/-- Verbatim generalized proportional control law
`ξ_e = -2 [0, diagGain k_r (quatLogVec x_e.quat), diagGain k_t x_e.trans]`. -/
noncomputable def propControlLaw (k_r k_t : Fin 3 → ℝ) (x_e : AugmentedUnitQuaternion) :
    AugmentedQuaternion :=
  -(2 : ℝ) •
    AugmentedQuaternion.ofParts 0 (diagGain k_r (quatLogVec x_e.quat)) (diagGain k_t x_e.trans)
/-- Explicit definition of `propControlLaw`. -/
theorem propControlLaw_def (k_r k_t : Fin 3 → ℝ) (x_e : AugmentedUnitQuaternion) :
    propControlLaw k_r k_t x_e = -(2 : ℝ) • AugmentedQuaternion.ofParts 0
      (diagGain k_r (quatLogVec x_e.quat)) (diagGain k_t x_e.trans) := by rfl
/-- Quaternion part `[0, -2 diagGain k_r θ_e]` of `propControlLaw k_r k_t x_e`. -/
@[simp, grind =] theorem propControlLaw_quat (k_r k_t : Fin 3 → ℝ) (x_e : AugmentedUnitQuaternion) :
    (propControlLaw k_r k_t x_e).quat =
      Quaternion.ofVec (-(2 : ℝ) • diagGain k_r (quatLogVec x_e.quat)) := by
  rw [propControlLaw_def, neg_smul, AugmentedQuaternion.neg_quat, AugmentedQuaternion.smul_quat,
    AugmentedQuaternion.ofParts_quat, ← Quaternion.ofVec_def, Quaternion.ofVec_smul, neg_smul,
    ← Quaternion.ofVec_smul]
/-- Translation part `-2 diagGain k_t t_e` of `propControlLaw k_r k_t x_e`. -/
@[simp, grind =] theorem propControlLaw_trans (k_r k_t : Fin 3 → ℝ)
    (x_e : AugmentedUnitQuaternion) :
    (propControlLaw k_r k_t x_e).trans = -(2 : ℝ) • diagGain k_t x_e.trans := by
  simp [propControlLaw_def, neg_smul]

/-- Feedforward-compensated proportional control law subtracting `‖w_e‖² • t_e` in the translation
channel so that true AUQ kinematics realizes `dt_e = -K_t t_e + ⟪w_e, t_e⟫ w_e - ‖w_e‖² t_e`. -/
noncomputable def compensatedControlLaw (k_r k_t : Fin 3 → ℝ) (x_e : AugmentedUnitQuaternion) :
    AugmentedQuaternion :=
  let w_e := -(2 : ℝ) • diagGain k_r (quatLogVec x_e.quat)
  AugmentedQuaternion.ofParts 0 w_e (-(2 : ℝ) • diagGain k_t x_e.trans - ‖w_e‖ ^ 2 • x_e.trans)
/-- Explicit definition of `compensatedControlLaw`. -/
theorem compensatedControlLaw_def (k_r k_t : Fin 3 → ℝ) (x_e : AugmentedUnitQuaternion) :
    compensatedControlLaw k_r k_t x_e =
      AugmentedQuaternion.ofParts 0 (-(2 : ℝ) • diagGain k_r (quatLogVec x_e.quat))
        (-(2 : ℝ) • diagGain k_t x_e.trans -
          ‖-(2 : ℝ) • diagGain k_r (quatLogVec x_e.quat)‖ ^ 2 • x_e.trans) := by rfl
/-- Quaternion part `[0, -2 diagGain k_r θ_e]` of `compensatedControlLaw k_r k_t x_e`. -/
@[simp, grind =] theorem compensatedControlLaw_quat (k_r k_t : Fin 3 → ℝ)
    (x_e : AugmentedUnitQuaternion) :
    (compensatedControlLaw k_r k_t x_e).quat =
      Quaternion.ofVec (-(2 : ℝ) • diagGain k_r (quatLogVec x_e.quat)) := by
  rw [compensatedControlLaw_def, AugmentedQuaternion.ofParts_quat, Quaternion.ofVec_def]
/-- Translation part of `compensatedControlLaw k_r k_t x_e`. -/
@[simp, grind =] theorem compensatedControlLaw_trans (k_r k_t : Fin 3 → ℝ)
    (x_e : AugmentedUnitQuaternion) :
    (compensatedControlLaw k_r k_t x_e).trans =
      -(2 : ℝ) • diagGain k_t x_e.trans -
        ‖-(2 : ℝ) • diagGain k_r (quatLogVec x_e.quat)‖ ^ 2 • x_e.trans := by
  rw [compensatedControlLaw_def, AugmentedQuaternion.ofParts_trans]

/-- Quadratic Lyapunov function `V_e = α ‖quatLogVec x_e.quat‖² + β ‖x_e.trans‖²`. -/
noncomputable def lyapunovVe (α β : ℝ) (x_e : AugmentedUnitQuaternion) : ℝ :=
  α * ‖quatLogVec x_e.quat‖ ^ 2 + β * ‖x_e.trans‖ ^ 2
/-- Explicit definition of `lyapunovVe`. -/
theorem lyapunovVe_def (α β : ℝ) (x_e : AugmentedUnitQuaternion) :
    lyapunovVe α β x_e = α * ‖quatLogVec x_e.quat‖ ^ 2 + β * ‖x_e.trans‖ ^ 2 := by rfl
/-- Nonnegativity of `lyapunovVe α β x_e` for `0 ≤ α` and `0 ≤ β`. -/
theorem lyapunovVe_nonneg {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (x_e : AugmentedUnitQuaternion) :
    0 ≤ lyapunovVe α β x_e :=
  add_nonneg (mul_nonneg hα (sq_nonneg _)) (mul_nonneg hβ (sq_nonneg _))
/-- Coercive lower bound `min α β * (‖quatLogVec x_e.quat‖² + ‖x_e.trans‖²) ≤ lyapunovVe α β x_e`.
-/
theorem min_mul_le_lyapunovVe (α β : ℝ) (x_e : AugmentedUnitQuaternion) :
    min α β * (‖quatLogVec x_e.quat‖ ^ 2 + ‖x_e.trans‖ ^ 2) ≤ lyapunovVe α β x_e := by
  rw [lyapunovVe_def]; nlinarith [min_le_left α β, min_le_right α β,
    sq_nonneg ‖quatLogVec x_e.quat‖, sq_nonneg ‖x_e.trans‖]

private theorem unitQuat_re_sq_add_vecPart_sq {q : ℍ[ℝ]} (hq : Quaternion.normSq q = 1) :
    q.re ^ 2 + ‖q.vecPart‖ ^ 2 = 1 := by
  have h := Quaternion.normSq_mkVec q.re q.vecPart
  rw [Quaternion.mkVec_re_vecPart] at h; exact h.symm.trans hq

private theorem unitQuat_re_mem_Icc {q : ℍ[ℝ]} (hq : Quaternion.normSq q = 1) :
    -1 ≤ q.re ∧ q.re ≤ 1 := by
  have h := unitQuat_re_sq_add_vecPart_sq hq
  exact ⟨by nlinarith [sq_nonneg ‖q.vecPart‖, sq_nonneg (q.re + 1)],
    by nlinarith [sq_nonneg ‖q.vecPart‖, sq_nonneg (q.re - 1)]⟩

private theorem unitQuat_eq_one_iff_re {q : ℍ[ℝ]} (hq : Quaternion.normSq q = 1) :
    q = 1 ↔ q.re = 1 := by
  refine ⟨fun h ↦ by simp [h], fun hre ↦ ?_⟩
  have hs := unitQuat_re_sq_add_vecPart_sq hq; rw [hre] at hs
  have hv : q.vecPart = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  rw [← Quaternion.mkVec_re_vecPart q, hre, hv]; ext <;> simp [Quaternion.mkVec_def]

private theorem unitQuat_eq_neg_one_iff_re {q : ℍ[ℝ]} (hq : Quaternion.normSq q = 1) :
    q = -1 ↔ q.re = -1 := by
  refine ⟨fun h ↦ by simp [h], fun hre ↦ ?_⟩
  have hs := unitQuat_re_sq_add_vecPart_sq hq; rw [hre] at hs
  have hv : q.vecPart = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  rw [← Quaternion.mkVec_re_vecPart q, hre, hv]; ext <;> simp [Quaternion.mkVec_def]

/-- Positive-definiteness of `lyapunovVe α β` on the non-antipodal domain `x_e.quat ≠ -1`. -/
theorem lyapunovVe_eq_zero_iff_of_ne_neg_one {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {x_e : AugmentedUnitQuaternion} (hne : x_e.quat ≠ -1) :
    lyapunovVe α β x_e = 0 ↔ x_e = 1 := by
  rw [lyapunovVe_def, norm_quatLogVec_of_normSq_one_of_ne_neg_one x_e.normSq_eq hne]
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  have ha0 : Real.arccos x_e.quat.re = 0 :=
    sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (Real.arccos x_e.quat.re), sq_nonneg ‖x_e.trans‖])
  have ht0 : x_e.trans = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp
      (by nlinarith [sq_nonneg (Real.arccos x_e.quat.re), sq_nonneg ‖x_e.trans‖]))
  rcases unitQuat_re_mem_Icc x_e.normSq_eq with ⟨h1, h2⟩
  have hcos := congrArg Real.cos ha0; rw [Real.cos_arccos h1 h2, Real.cos_zero] at hcos
  exact AugmentedUnitQuaternion.ext ((unitQuat_eq_one_iff_re x_e.normSq_eq).mpr hcos) ht0

private theorem arccos_sq_le_pi_sq_div_two_mul_one_sub {u : ℝ} (hu1 : -1 ≤ u) (hu2 : u ≤ 1) :
    (Real.arccos u) ^ 2 ≤ (Real.pi ^ 2 / 2) * (1 - u) := by
  set φ : ℝ := Real.arccos u
  have hφ0 : 0 ≤ φ := Real.arccos_nonneg u
  have hsin := Real.mul_le_sin (show 0 ≤ φ / 2 by positivity) (by linarith [Real.arccos_le_pi u])
  rw [show 2 / Real.pi * (φ / 2) = φ / Real.pi by field_simp [Real.pi_ne_zero]] at hsin
  have hsq : (φ / Real.pi) ^ 2 ≤ Real.sin (φ / 2) ^ 2 :=
    sq_le_sq₀ (by positivity) ((by positivity : 0 ≤ φ / Real.pi).trans hsin) |>.mpr hsin
  have hcos : u = Real.cos (φ / 2 + φ / 2) := by
    rw [add_halves]; exact (Real.cos_arccos hu1 hu2).symm
  rw [Real.cos_add] at hcos
  have h1u : 1 - u = 2 * Real.sin (φ / 2) ^ 2 := by
    nlinarith [Real.cos_sq_add_sin_sq (φ / 2), sq (Real.cos (φ / 2)), sq (Real.sin (φ / 2))]
  have h2 : (Real.pi ^ 2 / 2) * (1 - u) = Real.pi ^ 2 * Real.sin (φ / 2) ^ 2 := by rw [h1u]; ring
  have hmul := mul_le_mul_of_nonneg_left hsq (sq_nonneg Real.pi)
  have hφ_eq : Real.pi ^ 2 * (φ / Real.pi) ^ 2 = φ ^ 2 := by field_simp [Real.pi_ne_zero]
  linarith

private theorem hasDerivAt_zero_of_nonneg_of_le {f g : ℝ → ℝ} {s : ℝ}
    (hfs : f s = 0) (hgs : g s = 0) (hf0 : ∀ τ, 0 ≤ f τ) (hfg : ∀ τ, f τ ≤ g τ)
    (hg : HasDerivAt g 0 s) : HasDerivAt f 0 s := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff] at hg ⊢
  intro c hc; filter_upwards [hg hc] with τ hτ
  simp only [hfs, hgs, sub_zero, smul_zero, Real.norm_eq_abs] at hτ ⊢
  rw [abs_of_nonneg (hf0 τ)]; rw [abs_of_nonneg ((hf0 τ).trans (hfg τ))] at hτ
  exact (hfg τ).trans hτ

/-- Exact derivative `d/dτ ‖quatLogVec (p_e τ)‖² = ⟪quatLogVec (p_e s), w_e⟫` along any unit
quaternion curve `p_e` with `p_e s ≠ -1` (including `p_e s = 1`). -/
theorem hasDerivAt_norm_quatLogVec_sq {p_e : ℝ → ℍ[ℝ]} {w_e : EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    (hunit : ∀ τ, Quaternion.normSq (p_e τ) = 1) (hne : p_e s ≠ -1)
    (hp : HasDerivAt p_e ((1 / 2 : ℝ) • (p_e s * Quaternion.ofVec w_e)) s) :
    HasDerivAt (fun τ ↦ ‖quatLogVec (p_e τ)‖ ^ 2) ⟪quatLogVec (p_e s), w_e⟫ s := by
  have hev_eq : (fun τ ↦ ‖quatLogVec (p_e τ)‖ ^ 2) =ᶠ[nhds s]
      fun τ ↦ (Real.arccos (p_e τ).re) ^ 2 :=
    (hp.continuousAt.eventually_ne hne).mono fun τ hτ ↦ by
      dsimp; rw [norm_quatLogVec_of_normSq_one_of_ne_neg_one (hunit τ) hτ]
  have hre : HasDerivAt (fun τ ↦ (p_e τ).re) (-(1 / 2 : ℝ) * ⟪(p_e s).vecPart, w_e⟫) s := by
    refine (hasDerivAt_quat_iff.mp hp).1.congr_deriv ?_
    conv_lhs => rw [← Quaternion.mkVec_re_vecPart (p_e s), Quaternion.ofVec_def]
    rw [QuaternionAlgebra.re_smul, Quaternion.re_mkVec_mul_mkVec, smul_eq_mul]; ring
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev_eq
  by_cases hp1 : p_e s = 1
  · rw [hp1, quatLogVec_one, inner_zero_left]
    have hre0 : HasDerivAt (fun τ ↦ (p_e τ).re) 0 s := by
      simpa [hp1, Quaternion.vecPart_one] using hre
    have hg : HasDerivAt (fun τ ↦ (Real.pi ^ 2 / 2) * (1 - (p_e τ).re)) 0 s := by
      simpa using ((hasDerivAt_const s (1 : ℝ)).sub hre0).const_mul (Real.pi ^ 2 / 2)
    exact hasDerivAt_zero_of_nonneg_of_le (by simp [hp1]) (by simp [hp1]) (fun _ ↦ sq_nonneg _)
      (fun τ ↦ arccos_sq_le_pi_sq_div_two_mul_one_sub (unitQuat_re_mem_Icc (hunit τ)).1
        (unitQuat_re_mem_Icc (hunit τ)).2) hg
  · have hre_ne1 := mt (unitQuat_eq_one_iff_re (hunit s)).mpr hp1
    have hre_ne_neg1 := mt (unitQuat_eq_neg_one_iff_re (hunit s)).mpr hne
    have hsum := unitQuat_re_sq_add_vecPart_sq (hunit s)
    have hv_ne : (p_e s).vecPart ≠ 0 := fun hv ↦ by
      rw [hv, norm_zero] at hsum
      exact (sq_eq_one_iff.mp (by linarith : (p_e s).re ^ 2 = 1)).elim hre_ne1 hre_ne_neg1
    have hv_pos : 0 < ‖(p_e s).vecPart‖ := norm_pos_iff.mpr hv_ne
    have harccos := (Real.hasDerivAt_arccos hre_ne_neg1 hre_ne1).scomp s hre
    refine ((harccos.mul harccos).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by dsimp; ring)).congr_deriv ?_
    have hsqrt : Real.sqrt (1 - (p_e s).re ^ 2) = ‖(p_e s).vecPart‖ := by
      rw [show 1 - (p_e s).re ^ 2 = ‖(p_e s).vecPart‖ ^ 2 by linarith, Real.sqrt_sq hv_pos.le]
    rw [quatLogVec_def, ite_eq_right_iff.mpr fun h ↦ absurd h hv_ne, real_inner_smul_left, hsqrt]
    simp only [Function.comp_apply, smul_eq_mul]; field_simp [hv_pos.ne']; ring

/-- Repaired attitude-logarithm inner-product identity `⟪θ_e, w_e⟫ = 2 ⟪θ_e, dθ_e⟫`. -/
theorem inner_quatLogVec_angVel_eq_two_inner_deriv {p_e : ℝ → ℍ[ℝ]}
    {w_e dθ_e : EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    (hunit : ∀ τ, Quaternion.normSq (p_e τ) = 1) (hne : p_e s ≠ -1)
    (hp : HasDerivAt p_e ((1 / 2 : ℝ) • (p_e s * Quaternion.ofVec w_e)) s)
    (hθ : HasDerivAt (fun τ ↦ quatLogVec (p_e τ)) dθ_e s) :
    ⟪quatLogVec (p_e s), w_e⟫ = 2 * ⟪quatLogVec (p_e s), dθ_e⟫ :=
  (hasDerivAt_norm_quatLogVec_sq hunit hne hp).unique (hasDerivAt_norm_vec_sq hθ)

/-- Genuine-carrier counterexample to printed `⟪θ_e, w_e⟫ = ⟪θ_e, dθ_e⟫`: along
`p_e τ = axisAngleQuat e₀ (τ / 2)` at `τ = 1`, `⟪θ_e 1, w_e⟫ = 1 / 2 ≠ 1 / 4 = ⟪θ_e 1, dθ_e⟫`. -/
theorem erratum_equ_thetadot_counterexample :
    ∃ (p_e : ℝ → ℍ[ℝ]) (w_e dθ_e : EuclideanSpace ℝ (Fin 3)),
      (∀ τ, Quaternion.normSq (p_e τ) = 1) ∧ p_e 1 ≠ -1 ∧
      HasDerivAt p_e ((1 / 2 : ℝ) • (p_e 1 * Quaternion.ofVec w_e)) 1 ∧
      HasDerivAt (fun τ ↦ quatLogVec (p_e τ)) dθ_e 1 ∧
      ⟪quatLogVec (p_e 1), w_e⟫ ≠ ⟪quatLogVec (p_e 1), dθ_e⟫ ∧
      ⟪quatLogVec (p_e 1), w_e⟫ = 2 * ⟪quatLogVec (p_e 1), dθ_e⟫ := by
  let p_e : ℝ → ℍ[ℝ] := fun τ ↦ Quaternion.axisAngleQuat stdBasis0 (τ / 2)
  have hunit : ∀ τ, Quaternion.normSq (p_e τ) = 1 :=
    fun τ ↦ Quaternion.normSq_axisAngleQuat norm_stdBasis0 (τ / 2)
  have hne : p_e 1 ≠ -1 := by
    rw [Ne, unitQuat_eq_neg_one_iff_re (hunit 1)]
    have hpos := Real.cos_pos_of_mem_Ioo (x := (1 / 2 : ℝ))
      ⟨by linarith [three_le_pi], by linarith [three_le_pi]⟩
    simp only [p_e, Quaternion.re_axisAngleQuat]; linarith
  have hp : HasDerivAt p_e ((1 / 2 : ℝ) • (p_e 1 * Quaternion.ofVec stdBasis0)) 1 := by
    simpa [p_e] using hasDerivAt_axisAngleQuat_half norm_stdBasis0 (hasDerivAt_id (1 : ℝ))
  have hev : (fun τ ↦ quatLogVec (p_e τ)) =ᶠ[nhds 1] fun τ : ℝ ↦ (τ / 2) • stdBasis0 := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1)
      (by linarith [three_le_pi] : (1 : ℝ) < 2 * Real.pi)] with τ hτ
    exact quatLogVec_axisAngleQuat norm_stdBasis0 (by linarith [hτ.1]) (by linarith [hτ.2])
  have hθ : HasDerivAt (fun τ ↦ quatLogVec (p_e τ)) ((1 / 2 : ℝ) • stdBasis0) 1 :=
    (((hasDerivAt_id (1 : ℝ)).div_const 2).smul_const stdBasis0).congr_of_eventuallyEq hev
  have hθ1 : quatLogVec (p_e 1) = (1 / 2 : ℝ) • stdBasis0 :=
    quatLogVec_axisAngleQuat norm_stdBasis0 (by norm_num) (by linarith [three_le_pi])
  have h00 : ⟪stdBasis0, stdBasis0⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_stdBasis0, one_pow]
  refine ⟨p_e, stdBasis0, (1 / 2 : ℝ) • stdBasis0, hunit, hne, hp, hθ, ?_,
    inner_quatLogVec_angVel_eq_two_inner_deriv hunit hne hp hθ⟩
  simp only [hθ1, real_inner_smul_left, real_inner_smul_right, h00]; norm_num

/-- Antipodal equilibrium obstruction in `𝔸𝕌`: `x ≡ [-1, 0]` and `x_d ≡ 1` solve the closed-loop
error ODE for all `τ`, yet `‖(x τ : 𝔸) - (x_d τ : 𝔸)‖ = 2` for all `τ`. -/
theorem erratum_antipodal_equilibrium (k_r k_t : Fin 3 → ℝ) :
    ∃ x x_d : ℝ → AugmentedUnitQuaternion,
      (∀ τ, HasDerivAt (fun s ↦ (auqError (x s) (x_d s) : AugmentedQuaternion))
        ((1 / 2 : ℝ) • ((auqError (x τ) (x_d τ) : AugmentedQuaternion) *
          propControlLaw k_r k_t (auqError (x τ) (x_d τ)))) τ) ∧
      ∀ τ, ‖(x τ : AugmentedQuaternion) - (x_d τ : AugmentedQuaternion)‖ = 2 := by
  let x_neg : AugmentedUnitQuaternion := ⟨-1, 0, by simp⟩
  refine ⟨fun _ ↦ x_neg, fun _ ↦ 1, fun τ ↦ ?_, fun _ ↦ ?_⟩
  · have hxe : auqError x_neg 1 = x_neg := by ext1 <;> simp [auqError_def, x_neg]
    have hctrl : propControlLaw k_r k_t x_neg = 0 := by
      ext1 <;> simp [propControlLaw_quat, propControlLaw_trans, x_neg]
    refine ((hasDerivAt_const τ (x_neg : AugmentedQuaternion)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by rw [hxe])).congr_deriv ?_
    ext1 <;> simp [hxe, hctrl, x_neg]
  · rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), AugmentedQuaternion.norm_sq_eq]
    simp [x_neg, Quaternion.normSq_def']; norm_num

/-- Genuine-carrier counterexample showing that under true AUQ error kinematics and verbatim
`propControlLaw`, a global closed-loop trajectory can have strictly positive initial derivative of
`lyapunovVe 1 1`. -/
theorem erratum_lyapunovVe_deriv_pos_under_true_kinematics :
    ∃ (k_r k_t : Fin 3 → ℝ) (x x_d : ℝ → AugmentedUnitQuaternion) (dV : ℝ),
      (∀ i, 0 < k_r i) ∧ (∀ i, 0 < k_t i) ∧ (auqError (x 0) (x_d 0)).quat ≠ -1 ∧
      (∀ τ ≥ 0, HasDerivAt (fun s ↦ (auqError (x s) (x_d s) : AugmentedQuaternion))
        ((1 / 2 : ℝ) • ((auqError (x τ) (x_d τ) : AugmentedQuaternion) *
          propControlLaw k_r k_t (auqError (x τ) (x_d τ)))) τ) ∧
      HasDerivAt (fun τ ↦ lyapunovVe 1 1 (auqError (x τ) (x_d τ))) dV 0 ∧ 0 < dV := by
  let k_r : Fin 3 → ℝ := fun _ ↦ 2; let k_t : Fin 3 → ℝ := fun _ ↦ 1
  let φ : ℝ → ℝ := fun τ ↦ (Real.pi / 3) * Real.exp (-2 * τ)
  let ψ : ℝ → ℝ := fun τ ↦ 10 * Real.exp (-τ + (2 * Real.pi ^ 2 / 9) * (1 - Real.exp (-4 * τ)))
  let x : ℝ → AugmentedUnitQuaternion := fun _ ↦ 1
  let x_d : ℝ → AugmentedUnitQuaternion := fun τ ↦
    ⟨Quaternion.axisAngleQuat stdBasis0 (φ τ), ψ τ • stdBasis0,
      Quaternion.normSq_axisAngleQuat norm_stdBasis0 (φ τ)⟩
  have hxe : ∀ τ, auqError (x τ) (x_d τ) = x_d τ := fun _ ↦ by simp [x, auqError_def]
  have h00 : ⟪stdBasis0, stdBasis0⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_stdBasis0, one_pow]
  have hdiag : ∀ k c : ℝ, diagGain (fun _ ↦ k) (c • stdBasis0) = (k * c) • stdBasis0 :=
    fun k c ↦ by ext i; simp [mul_assoc]
  have hne0 : (x_d 0).quat ≠ -1 := by
    rw [Ne, unitQuat_eq_neg_one_iff_re (x_d 0).normSq_eq]
    simp only [x_d, φ, mul_zero, Real.exp_zero, mul_one, Quaternion.re_axisAngleQuat,
      Real.cos_pi_div_three]; norm_num
  have hlog : ∀ τ ≥ 0, quatLogVec (x_d τ).quat = φ τ • stdBasis0 := fun τ hτ ↦
    quatLogVec_axisAngleQuat norm_stdBasis0 (by positivity) (by
      have hexp : Real.exp (-2 * τ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      dsimp [φ]; nlinarith [Real.pi_pos])
  have hθ_d : ∀ τ, HasDerivAt (fun s ↦ 2 * φ s) (-4 * φ τ) τ := fun τ ↦
    ((((Real.hasDerivAt_exp (-2 * τ)).scomp τ
      ((hasDerivAt_id τ).const_mul (-2))).const_mul (2 * Real.pi / 3)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by dsimp [φ]; ring)).congr_deriv
      (by simp only [φ, smul_eq_mul]; ring)
  have hψ_d : ∀ τ, HasDerivAt ψ ((-1 + 8 * φ τ ^ 2) * ψ τ) τ := fun τ ↦ by
    have he : HasDerivAt (fun s ↦ Real.exp (-4 * s)) (-4 * Real.exp (-4 * τ)) τ :=
      (((Real.hasDerivAt_exp (-4 * τ)).scomp τ
        ((hasDerivAt_id τ).const_mul (-4))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp [smul_eq_mul])
    have h2 : HasDerivAt (fun s ↦ (2 * Real.pi ^ 2 / 9) * (1 - Real.exp (-4 * s)))
        ((8 * Real.pi ^ 2 / 9) * Real.exp (-4 * τ)) τ :=
      (((he.const_sub 1).const_mul (2 * Real.pi ^ 2 / 9)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    have hsum := ((Real.hasDerivAt_exp
      (-τ + (2 * Real.pi ^ 2 / 9) * (1 - Real.exp (-4 * τ)))).scomp τ
      ((hasDerivAt_id τ).neg.add h2)).const_mul 10
    refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    have hexp4 : Real.exp (-4 * τ) = (Real.exp (-2 * τ)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    simp only [ψ, φ, smul_eq_mul, hexp4]; ring
  have hxd_d : ∀ τ, HasDerivAt (fun s ↦ (x_d s : AugmentedQuaternion))
      ⟨(1 / 2 : ℝ) • ((x_d τ).quat * Quaternion.ofVec ((-4 * φ τ) • stdBasis0)),
        ((-1 + 8 * φ τ ^ 2) * ψ τ) • stdBasis0⟩ τ := fun τ ↦
    (((hasDerivAt_auq_axisAngle norm_stdBasis0 (hθ_d τ)
      ((hψ_d τ).smul_const stdBasis0)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ show (x_d s : AugmentedQuaternion) = _ by
        dsimp [x_d]; rw [show 2 * φ s / 2 = φ s by ring])).congr_deriv (by
        dsimp [x_d]; rw [show 2 * φ τ / 2 = φ τ by ring]))
  have hV_att := hasDerivAt_norm_quatLogVec_sq (fun τ ↦ (x_d τ).normSq_eq) hne0
    (hasDerivAt_aq_iff.mp (hxd_d 0)).1
  have hV_sum := (hV_att.const_mul 1).add
    ((hasDerivAt_norm_vec_sq ((hψ_d 0).smul_const stdBasis0)).const_mul 1)
  refine ⟨k_r, k_t, x, x_d,
    1 * ⟪quatLogVec (x_d 0).quat, (-4 * φ 0) • stdBasis0⟫ +
      1 * (2 * ⟪ψ 0 • stdBasis0, ((-1 + 8 * φ 0 ^ 2) * ψ 0) • stdBasis0⟫),
    fun _ ↦ by norm_num [k_r], fun _ ↦ by norm_num [k_t], by rwa [hxe 0], fun τ hτ ↦ ?_, ?_, ?_⟩
  · refine ((hxd_d τ).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by rw [hxe])).congr_deriv ?_
    rw [hxe τ]
    have hw : -(2 : ℝ) • diagGain k_r (quatLogVec (x_d τ).quat) = (-4 * φ τ) • stdBasis0 := by
      rw [hlog τ hτ, hdiag, smul_smul]; congr 1; ring
    ext1
    · simp [propControlLaw_quat, hw]
    · rw [half_mul_trans_of_ofVec (x_d τ) _ _ (by rw [propControlLaw_quat, hw]),
        propControlLaw_trans, show (x_d τ).trans = ψ τ • stdBasis0 by rfl,
        show diagGain k_t (ψ τ • stdBasis0) = (1 * ψ τ) • stdBasis0 from hdiag 1 (ψ τ),
        ← real_inner_self_eq_norm_sq]
      simp only [real_inner_smul_left, real_inner_smul_right, h00, smul_smul]
      ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  · exact hV_sum.congr_of_eventuallyEq
      (f₁ := fun τ ↦ lyapunovVe 1 1 (auqError (x τ) (x_d τ)))
      (Filter.Eventually.of_forall fun τ ↦ by dsimp [lyapunovVe]; rw [hxe])
  · rw [hlog 0 le_rfl]
    simp only [φ, ψ, neg_zero, mul_zero, Real.exp_zero, sub_self, add_zero, mul_one,
      real_inner_smul_left, real_inner_smul_right, h00]
    nlinarith [three_le_pi]

/-! ### Exponential Comparison, Norm Bridges, and Positive Stabilization Theorems -/

private theorem exp_decay_of_hasDerivAt_le (μ : ℝ) {V V' : ℝ → ℝ}
    (hVd : ∀ τ ≥ 0, HasDerivAt V (V' τ) τ)
    (hle : ∀ τ ≥ 0, V' τ ≤ -(μ * V τ)) {τ : ℝ} (hτ : 0 ≤ τ) :
    V τ ≤ Real.exp (-(μ * τ)) * V 0 := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (μ * s) * V s
  have hg : ∀ s ≥ 0, HasDerivAt g (Real.exp (μ * s) * (μ * V s + V' s)) s := fun s hs ↦ by
    have hexp : HasDerivAt (fun u ↦ Real.exp (μ * u)) (Real.exp (μ * s) * μ) s :=
      (((Real.hasDerivAt_exp (μ * s)).scomp s
        ((hasDerivAt_id s).const_mul μ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp [smul_eq_mul]; ring)
    exact ((hexp.mul (hVd s hs)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have hanti : AntitoneOn g (Set.Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun s hs ↦ (hg s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ by rw [interior_Ici] at hs ⊢; exact (hg s hs.le).hasDerivWithinAt)
      (fun s hs ↦ by
        rw [interior_Ici] at hs
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [hle s hs.le]))
  have hg_le : Real.exp (μ * τ) * V τ ≤ V 0 := by simpa [g] using hanti (le_rfl : (0 : ℝ) ≤ 0) hτ hτ
  have hmul := mul_le_mul_of_nonneg_left hg_le (Real.exp_pos (-(μ * τ))).le
  have hexp_cancel : Real.exp (-(μ * τ)) * (Real.exp (μ * τ) * V τ) = V τ := by
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  linarith

private theorem attitude_non_antipodal_and_exp_decay {p_e : ℝ → ℍ[ℝ]} {k_r : Fin 3 → ℝ}
    (hunit : ∀ s, Quaternion.normSq (p_e s) = 1) (hkr : ∀ i, 0 < k_r i) (hne0 : p_e 0 ≠ -1)
    (hp : ∀ τ ≥ 0, HasDerivAt p_e
      ((1 / 2 : ℝ) • (p_e τ * Quaternion.ofVec (-(2 : ℝ) • diagGain k_r (quatLogVec (p_e τ)))))
      τ) :
    (∀ τ ≥ 0, p_e τ ≠ -1) ∧
      ∀ τ ≥ 0, ‖quatLogVec (p_e τ)‖ ^ 2 ≤
        Real.exp (-2 * minGain k_r * τ) * ‖quatLogVec (p_e 0)‖ ^ 2 := by
  have hne_all : ∀ τ ≥ 0, p_e τ ≠ -1 := fun t ht0 hpt ↦ by
    let W : ℝ → ℝ := fun s ↦ (Real.arccos (p_e s).re) ^ 2
    have hp_cont : ContinuousOn p_e (Set.Icc 0 t) :=
      fun s hs ↦ (hp s hs.1).continuousAt.continuousWithinAt
    let tstar := sInf {s ∈ Set.Icc 0 t | p_e s = -1}
    have hmem : tstar ∈ {s ∈ Set.Icc 0 t | p_e s = -1} :=
      (hp_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton).csInf_mem
        ⟨t, ⟨ht0, le_rfl⟩, hpt⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
    have hpos : 0 < tstar := lt_of_le_of_ne hmem.1.1 fun h ↦ hne0 ((congrArg p_e h).trans hmem.2)
    have hW_cont : ContinuousOn W (Set.Icc 0 tstar) := fun s hs ↦
      ((Real.continuous_arccos.pow 2).continuousAt.comp
        (reCLM.continuous.continuousAt.comp (hp s hs.1).continuousAt)).continuousWithinAt
    have hW_deriv : ∀ s ∈ Set.Ioo 0 tstar,
        HasDerivAt W ⟪quatLogVec (p_e s), -(2 : ℝ) • diagGain k_r (quatLogVec (p_e s))⟫ s :=
      fun s hs ↦ by
        have hs_ne : p_e s ≠ -1 := fun h_eq ↦ (not_le_of_gt hs.2)
          (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1.le, hs.2.le.trans hmem.1.2⟩, h_eq⟩)
        have hev : W =ᶠ[nhds s] fun u ↦ ‖quatLogVec (p_e u)‖ ^ 2 :=
          ((hp s hs.1.le).continuousAt.eventually_ne hs_ne).mono fun u hu ↦ by
            dsimp [W]; rw [norm_quatLogVec_of_normSq_one_of_ne_neg_one (hunit u) hu]
        exact (hasDerivAt_norm_quatLogVec_sq hunit hs_ne (hp s hs.1.le)).congr_of_eventuallyEq hev
    have hanti : AntitoneOn W (Set.Icc 0 tstar) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 tstar) hW_cont
        (fun s hs ↦ by rw [interior_Icc] at hs ⊢; exact (hW_deriv s hs).hasDerivWithinAt)
        (fun s hs ↦ by
          rw [interior_Icc] at hs; rw [real_inner_smul_right]
          nlinarith [inner_diagGain_ge k_r (quatLogVec (p_e s)), (minGain_pos hkr).le,
            sq_nonneg ‖quatLogVec (p_e s)‖])
    have hle : W tstar ≤ W 0 := hanti ⟨le_rfl, hpos.le⟩ ⟨hpos.le, le_rfl⟩ hpos.le
    have hWt : W tstar = Real.pi ^ 2 := by simp [W, hmem.2]
    rcases unitQuat_re_mem_Icc (hunit 0) with ⟨h0_lo, h0_hi⟩
    have hre0_ne := mt (unitQuat_eq_neg_one_iff_re (hunit 0)).mpr hne0
    have harc_lt : Real.arccos (p_e 0).re < Real.pi :=
      lt_of_le_of_ne (Real.arccos_le_pi _) fun h_eq ↦ hre0_ne <| by
        have hc := congrArg Real.cos h_eq; rwa [Real.cos_arccos h0_lo h0_hi, Real.cos_pi] at hc
    have hW0_lt : W 0 < Real.pi ^ 2 :=
      sq_lt_sq₀ (Real.arccos_nonneg _) (by linarith [three_le_pi]) |>.mpr harc_lt
    linarith
  refine ⟨hne_all, fun τ hτ ↦ ?_⟩
  have hdec := exp_decay_of_hasDerivAt_le (2 * minGain k_r)
    (fun s hs ↦ hasDerivAt_norm_quatLogVec_sq hunit (hne_all s hs) (hp s hs))
    (fun s _ ↦ by
      rw [real_inner_smul_right]; nlinarith [inner_diagGain_ge k_r (quatLogVec (p_e s))])
    hτ
  simpa [neg_mul] using hdec

private theorem normSq_one_sub_le_norm_quatLogVec_sq {q : ℍ[ℝ]} (hq : Quaternion.normSq q = 1)
    (hne : q ≠ -1) : Quaternion.normSq (1 - q) ≤ ‖quatLogVec q‖ ^ 2 := by
  rcases unitQuat_re_mem_Icc hq with ⟨h1, h2⟩
  set φ : ℝ := Real.arccos q.re
  have hnorm : ‖quatLogVec q‖ = φ := norm_quatLogVec_of_normSq_one_of_ne_neg_one hq hne
  have hsum := unitQuat_re_sq_add_vecPart_sq hq
  have hns : Quaternion.normSq (1 - q) = 2 * (1 - q.re) := by
    have h := Quaternion.normSq_mkVec (1 - q).re (1 - q).vecPart
    rw [Quaternion.mkVec_re_vecPart] at h
    have hv : (1 - q).vecPart = -q.vecPart := by
      rw [sub_eq_add_neg, Quaternion.vecPart_add, Quaternion.vecPart_one, zero_add,
        Quaternion.vecPart_neg]
    rw [h, QuaternionAlgebra.re_sub, QuaternionAlgebra.re_one, hv, norm_neg]; linarith
  have hcos : q.re = Real.cos (φ / 2 + φ / 2) := by
    rw [add_halves]; exact (Real.cos_arccos h1 h2).symm
  rw [Real.cos_add] at hcos
  have hsin_le : Real.sin (φ / 2) ^ 2 ≤ (φ / 2) ^ 2 := by
    rw [← sq_abs, ← sq_abs (φ / 2)]
    exact sq_le_sq₀ (abs_nonneg _) (abs_nonneg _) |>.mpr Real.abs_sin_le_abs
  rw [hns, hnorm]; nlinarith [Real.cos_sq_add_sin_sq (φ / 2), sq (Real.cos (φ / 2))]

private theorem norm_rotAct_sub_self_le {q : ℍ[ℝ]} (hq : Quaternion.normSq q = 1) (hne : q ≠ -1)
    (v : EuclideanSpace ℝ (Fin 3)) :
    ‖AugmentedQuaternion.rotAct q v - v‖ ≤ 2 * ‖quatLogVec q‖ * ‖v‖ := by
  have hof_norm : ∀ u : EuclideanSpace ℝ (Fin 3), ‖Quaternion.ofVec u‖ = ‖u‖ := fun u ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_quat_sq, Quaternion.normSq_ofVec]
  have hconj : Quaternion.ofVec (AugmentedQuaternion.rotAct q v - v) =
      ((q - 1) * Quaternion.ofVec v - Quaternion.ofVec v * (q - 1)) * star q := by
    have hq1 : q * star q = 1 := by rw [Quaternion.self_mul_star, hq, Quaternion.coe_one]
    rw [sub_eq_add_neg (AugmentedQuaternion.rotAct q v), Quaternion.ofVec_add, ← neg_one_smul ℝ v,
      Quaternion.ofVec_smul, neg_one_smul, ← sub_eq_add_neg, ofVec_rotAct_eq_conj]
    simp only [sub_mul, mul_sub, one_mul, mul_one, mul_assoc, hq1]; abel
  have hstar_norm : ‖star q‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_quat_sq, Quaternion.normSq_star, hq]
  have hq_sub : ‖q - 1‖ ≤ ‖quatLogVec q‖ := by
    rw [norm_sub_rev, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_quat_sq]
    exact normSq_one_sub_le_norm_quatLogVec_sq hq hne
  rw [← hof_norm, hconj]
  calc
    ‖((q - 1) * Quaternion.ofVec v - Quaternion.ofVec v * (q - 1)) * star q‖ ≤
        ‖(q - 1) * Quaternion.ofVec v - Quaternion.ofVec v * (q - 1)‖ * ‖star q‖ := norm_mul_le _ _
    _ ≤ (‖q - 1‖ * ‖Quaternion.ofVec v‖ + ‖Quaternion.ofVec v‖ * ‖q - 1‖) * 1 := by
        rw [hstar_norm]; gcongr
        exact (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ = 2 * ‖q - 1‖ * ‖v‖ := by rw [hof_norm]; ring
    _ ≤ 2 * ‖quatLogVec q‖ * ‖v‖ := by gcongr

private theorem inner_tr_comp_le (k_t : Fin 3 → ℝ) (w te : EuclideanSpace ℝ (Fin 3)) :
    2 * ⟪te, -diagGain k_t te + ⟪w, te⟫ • w - ‖w‖ ^ 2 • te⟫ ≤ -2 * minGain k_t * ‖te‖ ^ 2 := by
  have hcs : ⟪te, w⟫ * ⟪te, w⟫ ≤ ‖te‖ ^ 2 * ‖w‖ ^ 2 := by
    rw [← sq]
    have hsq := sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) |>.mpr
      (abs_real_inner_le_norm te w)
    rwa [sq_abs, mul_pow] at hsq
  rw [inner_sub_right, inner_add_right, inner_neg_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm te w]
  linarith [inner_diagGain_ge k_t te]

private theorem inner_tr_prop_le (k_r k_t : Fin 3 → ℝ) (w te : EuclideanSpace ℝ (Fin 3)) :
    2 * ⟪te, -diagGain k_t te + ⟪w, te⟫ • w - (1 / 2 : ℝ) • ‖w‖ ^ 2 • te⟫ ≤
      (-2 * jointMinGain k_r k_t + ‖w‖ ^ 2) * ‖te‖ ^ 2 := by
  have hcs : ⟪te, w⟫ * ⟪te, w⟫ ≤ ‖te‖ ^ 2 * ‖w‖ ^ 2 := by
    rw [← sq]
    have hsq := sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) |>.mpr
      (abs_real_inner_le_norm te w)
    rwa [sq_abs, mul_pow] at hsq
  have hm := mul_le_mul_of_nonneg_right (min_le_right (minGain k_r) (minGain k_t)) (sq_nonneg ‖te‖)
  rw [inner_sub_right, inner_add_right, inner_neg_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm te w, jointMinGain_def]
  linarith [inner_diagGain_ge k_t te]

private theorem exp_minGain_le_mul_exp_jointMinGain (k_r k_t : Fin 3 → ℝ) (hkr : ∀ i, 0 < k_r i)
    (v : EuclideanSpace ℝ (Fin 3)) {τ : ℝ} (hτ : 0 ≤ τ) :
    Real.exp (-2 * minGain k_r * τ) ≤
      Real.exp ((2 * maxGain k_r ^ 2 / minGain k_r) * ‖v‖ ^ 2) *
        Real.exp (-2 * jointMinGain k_r k_t * τ) := by
  have h1 : 1 ≤ Real.exp ((2 * maxGain k_r ^ 2 / minGain k_r) * ‖v‖ ^ 2) :=
    Real.one_le_exp (mul_nonneg (div_nonneg (by positivity) (minGain_pos hkr).le) (sq_nonneg _))
  have hm := mul_le_mul_of_nonneg_right (min_le_left (minGain k_r) (minGain k_t)) hτ
  have h2 : Real.exp (-2 * minGain k_r * τ) ≤ Real.exp (-2 * jointMinGain k_r k_t * τ) :=
    Real.exp_le_exp.mpr (by rw [jointMinGain_def]; linarith)
  have h3 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-2 * jointMinGain k_r k_t * τ)).le
  linarith

/-- Exponential Lyapunov stabilization under `compensatedControlLaw` (realizing exact printed
translation dynamics): from any non-antipodal initial state, `0 < jointMinGain k_r k_t`,
`(x_e τ).quat ≠ -1` for all `τ ≥ 0`, `d/dτ V_e ≤ -2 k_min V_e`, and
`V_e(τ) ≤ exp(-2 k_min τ) V_e(0)`. -/
theorem thm_compensated_control_exponential_stability {k_r k_t : Fin 3 → ℝ} {α β : ℝ}
    {x x_d : ℝ → AugmentedUnitQuaternion}
    (hkr : ∀ i, 0 < k_r i) (hkt : ∀ i, 0 < k_t i) (hα : 0 < α) (hβ : 0 < β)
    (hne0 : (auqError (x 0) (x_d 0)).quat ≠ -1)
    (hode : ∀ τ ≥ 0, HasDerivAt (fun s ↦ (auqError (x s) (x_d s) : AugmentedQuaternion))
      ((1 / 2 : ℝ) • ((auqError (x τ) (x_d τ) : AugmentedQuaternion) *
        compensatedControlLaw k_r k_t (auqError (x τ) (x_d τ)))) τ) :
    0 < jointMinGain k_r k_t ∧
      (∀ τ ≥ 0, (auqError (x τ) (x_d τ)).quat ≠ -1) ∧
      (∀ τ ≥ 0, ∃ dV : ℝ,
        HasDerivAt (fun s ↦ lyapunovVe α β (auqError (x s) (x_d s))) dV τ ∧
          dV ≤ -2 * jointMinGain k_r k_t * lyapunovVe α β (auqError (x τ) (x_d τ))) ∧
      ∀ τ ≥ 0, lyapunovVe α β (auqError (x τ) (x_d τ)) ≤
        Real.exp (-2 * jointMinGain k_r k_t * τ) * lyapunovVe α β (auqError (x 0) (x_d 0)) := by
  let x_e : ℝ → AugmentedUnitQuaternion := fun s ↦ auqError (x s) (x_d s)
  have hp : ∀ τ ≥ 0, HasDerivAt (fun s ↦ (x_e s).quat)
      ((1 / 2 : ℝ) • ((x_e τ).quat *
        Quaternion.ofVec (-(2 : ℝ) • diagGain k_r (quatLogVec (x_e τ).quat)))) τ := fun τ hτ ↦ by
    have hq := (hasDerivAt_aq_iff.mp (hode τ hτ)).1
    rwa [AugmentedQuaternion.smul_quat, AugmentedQuaternion.mul_quat,
      AugmentedUnitQuaternion.toAQ_quat, compensatedControlLaw_quat] at hq
  rcases attitude_non_antipodal_and_exp_decay (fun s ↦ (x_e s).normSq_eq) hkr hne0 hp with
    ⟨hne_all, _⟩
  let dtr : ℝ → EuclideanSpace ℝ (Fin 3) := fun τ ↦
    ((1 / 2 : ℝ) • ((x_e τ : AugmentedQuaternion) * compensatedControlLaw k_r k_t (x_e τ))).trans
  let V' : ℝ → ℝ := fun τ ↦
    α * ⟪quatLogVec (x_e τ).quat, -(2 : ℝ) • diagGain k_r (quatLogVec (x_e τ).quat)⟫ +
      β * (2 * ⟪(x_e τ).trans, dtr τ⟫)
  have hVd : ∀ τ ≥ 0, HasDerivAt (fun s ↦ lyapunovVe α β (x_e s)) (V' τ) τ := fun τ hτ ↦ by
    have ht : HasDerivAt (fun s ↦ (x_e s).trans) (dtr τ) τ := (hasDerivAt_aq_iff.mp (hode τ hτ)).2
    exact (((hasDerivAt_norm_quatLogVec_sq (fun s ↦ (x_e s).normSq_eq) (hne_all τ hτ)
      (hp τ hτ)).const_mul α).add
      ((hasDerivAt_norm_vec_sq ht).const_mul β)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hle : ∀ τ ≥ 0, V' τ ≤ -(2 * jointMinGain k_r k_t * lyapunovVe α β (x_e τ)) := fun τ _ ↦ by
    let θ := quatLogVec (x_e τ).quat
    let w := -(2 : ℝ) • diagGain k_r θ
    let te := (x_e τ).trans
    have hdte : dtr τ = -diagGain k_t te + ⟪w, te⟫ • w - ‖w‖ ^ 2 • te := by
      change ((1 / 2 : ℝ) •
        ((x_e τ : AugmentedQuaternion) * compensatedControlLaw k_r k_t (x_e τ))).trans = _
      rw [half_mul_trans_of_ofVec (x_e τ) _ _ (compensatedControlLaw_quat _ _ _),
        compensatedControlLaw_trans]
      dsimp [te, w, θ]
      ext i; simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply,
        smul_eq_mul]; ring
    have htr := hdte ▸ inner_tr_comp_le k_t w te
    have hatt : ⟪θ, w⟫ ≤ -2 * minGain k_r * ‖θ‖ ^ 2 := by
      dsimp [w]; rw [real_inner_smul_right]; nlinarith [inner_diagGain_ge k_r θ]
    have h1 := mul_le_mul_of_nonneg_right (min_le_left (minGain k_r) (minGain k_t))
      (mul_nonneg hα.le (sq_nonneg ‖θ‖))
    have h2 := mul_le_mul_of_nonneg_right (min_le_right (minGain k_r) (minGain k_t))
      (mul_nonneg hβ.le (sq_nonneg ‖te‖))
    change α * ⟪θ, w⟫ + β * (2 * ⟪te, dtr τ⟫) ≤
      -(2 * jointMinGain k_r k_t * (α * ‖θ‖ ^ 2 + β * ‖te‖ ^ 2))
    rw [jointMinGain_def]
    linarith [mul_le_mul_of_nonneg_left hatt hα.le, mul_le_mul_of_nonneg_left htr hβ.le]
  refine ⟨jointMinGain_pos hkr hkt, hne_all, fun τ hτ ↦ ⟨V' τ, hVd τ hτ, by linarith [hle τ hτ]⟩,
    fun τ hτ ↦ ?_⟩
  simpa [x_e, neg_mul] using exp_decay_of_hasDerivAt_le (2 * jointMinGain k_r k_t) hVd hle hτ

/-- Sharp repair of exponential stabilization for the **verbatim** proportional control law under
**true** AUQ error kinematics: for every non-antipodal initial state, `(x_e τ).quat ≠ -1` is
forward invariant and attitude, translation, `lyapunovVe α β`, and `‖(x_e τ : 𝔸) - 1‖²` all decay
exponentially at rate `exp(-2 k_min τ)` with `0 < k_min`. -/
theorem thm_prop_control_exponential_stability {k_r k_t : Fin 3 → ℝ} {α β : ℝ}
    {x x_d : ℝ → AugmentedUnitQuaternion}
    (hkr : ∀ i, 0 < k_r i) (hkt : ∀ i, 0 < k_t i) (hα : 0 < α) (hβ : 0 < β)
    (hne0 : (auqError (x 0) (x_d 0)).quat ≠ -1)
    (hode : ∀ τ ≥ 0, HasDerivAt (fun s ↦ (auqError (x s) (x_d s) : AugmentedQuaternion))
      ((1 / 2 : ℝ) • ((auqError (x τ) (x_d τ) : AugmentedQuaternion) *
        propControlLaw k_r k_t (auqError (x τ) (x_d τ)))) τ) :
    let x_e := fun s ↦ auqError (x s) (x_d s)
    let C₀ := Real.exp ((2 * maxGain k_r ^ 2 / minGain k_r) * ‖quatLogVec (x_e 0).quat‖ ^ 2)
    0 < jointMinGain k_r k_t ∧ (∀ τ ≥ 0, (x_e τ).quat ≠ -1) ∧
      (∀ τ ≥ 0, ‖quatLogVec (x_e τ).quat‖ ^ 2 ≤
        Real.exp (-2 * minGain k_r * τ) * ‖quatLogVec (x_e 0).quat‖ ^ 2) ∧
      (∀ τ ≥ 0, ‖(x_e τ).trans‖ ^ 2 ≤
        C₀ * Real.exp (-2 * jointMinGain k_r k_t * τ) * ‖(x_e 0).trans‖ ^ 2) ∧
      (∀ τ ≥ 0, lyapunovVe α β (x_e τ) ≤
        C₀ * Real.exp (-2 * jointMinGain k_r k_t * τ) * lyapunovVe α β (x_e 0)) ∧
      ∀ τ ≥ 0, ‖(x_e τ : AugmentedQuaternion) - 1‖ ^ 2 ≤
        C₀ * Real.exp (-2 * jointMinGain k_r k_t * τ) *
          (‖quatLogVec (x_e 0).quat‖ ^ 2 + ‖(x_e 0).trans‖ ^ 2) := by
  intro x_e C₀
  have hp : ∀ τ ≥ 0, HasDerivAt (fun s ↦ (x_e s).quat)
      ((1 / 2 : ℝ) • ((x_e τ).quat *
        Quaternion.ofVec (-(2 : ℝ) • diagGain k_r (quatLogVec (x_e τ).quat)))) τ := fun τ hτ ↦ by
    have hq := (hasDerivAt_aq_iff.mp (hode τ hτ)).1
    rwa [AugmentedQuaternion.smul_quat, AugmentedQuaternion.mul_quat,
      AugmentedUnitQuaternion.toAQ_quat, propControlLaw_quat] at hq
  rcases attitude_non_antipodal_and_exp_decay (fun s ↦ (x_e s).normSq_eq) hkr hne0 hp with
    ⟨hne_all, hatt_dec⟩
  set γ : ℝ := 2 * maxGain k_r ^ 2 / minGain k_r
  have hγ0 : 0 ≤ γ := div_nonneg (by positivity) (minGain_pos hkr).le
  set k_min : ℝ := jointMinGain k_r k_t
  let E : ℝ → ℝ := fun s ↦ 2 * k_min * s + γ * ‖quatLogVec (x_e s).quat‖ ^ 2
  let Φ : ℝ → ℝ := fun s ↦ Real.exp (E s) * ‖(x_e s).trans‖ ^ 2
  let dtr : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦
    ((1 / 2 : ℝ) • ((x_e s : AugmentedQuaternion) * propControlLaw k_r k_t (x_e s))).trans
  let Φ' : ℝ → ℝ := fun s ↦ Real.exp (E s) *
    ((2 * k_min + γ * ⟪quatLogVec (x_e s).quat, -(2 : ℝ) •
      diagGain k_r (quatLogVec (x_e s).quat)⟫) * ‖(x_e s).trans‖ ^ 2 + 2 * ⟪(x_e s).trans, dtr s⟫)
  have hΦd : ∀ s ≥ 0, HasDerivAt Φ (Φ' s) s := fun s hs ↦ by
    have h1 : HasDerivAt (fun u ↦ 2 * k_min * u) (2 * k_min) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * k_min)
    have hEd := (h1.add ((hasDerivAt_norm_quatLogVec_sq (fun u ↦ (x_e u).normSq_eq) (hne_all s hs)
      (hp s hs)).const_mul γ)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hexp : HasDerivAt (fun u ↦ Real.exp (E u))
        (Real.exp (E s) * (2 * k_min + γ * ⟪quatLogVec (x_e s).quat,
          -(2 : ℝ) • diagGain k_r (quatLogVec (x_e s).quat)⟫)) s :=
      (((Real.hasDerivAt_exp (E s)).scomp s hEd).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp [smul_eq_mul]; ring)
    have ht : HasDerivAt (fun u ↦ (x_e u).trans) (dtr s) s := (hasDerivAt_aq_iff.mp (hode s hs)).2
    exact ((hexp.mul (hasDerivAt_norm_vec_sq ht)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by dsimp [Φ']; ring)
  have hΦ_nonpos : ∀ s ≥ 0, Φ' s ≤ -(0 * Φ s) := fun s _ ↦ by
    let θ := quatLogVec (x_e s).quat
    let w := -(2 : ℝ) • diagGain k_r θ
    let te := (x_e s).trans
    have hdtr_eq : dtr s = -diagGain k_t te + ⟪w, te⟫ • w - (1 / 2 : ℝ) • ‖w‖ ^ 2 • te := by
      change ((1 / 2 : ℝ) •
        ((x_e s : AugmentedQuaternion) * propControlLaw k_r k_t (x_e s))).trans = _
      rw [half_mul_trans_of_ofVec (x_e s) _ _ (propControlLaw_quat _ _ _), propControlLaw_trans]
      dsimp [te, w, θ]
      ext i; simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply,
        smul_eq_mul]; ring
    have htr_le := hdtr_eq ▸ inner_tr_prop_le k_r k_t w te
    have hw_sq : ‖w‖ ^ 2 ≤ 4 * maxGain k_r ^ 2 * ‖θ‖ ^ 2 := by
      dsimp [w]; rw [norm_smul, Real.norm_eq_abs, mul_pow]
      have h := norm_diagGain_sq_le hkr θ; norm_num; linarith
    have hγ_le : γ * ⟪θ, w⟫ ≤ -‖w‖ ^ 2 := by
      have hkr_pos := minGain_pos hkr
      have h1 : (2 * γ) * (minGain k_r * ‖θ‖ ^ 2) = 4 * maxGain k_r ^ 2 * ‖θ‖ ^ 2 := by
        dsimp [γ]; field_simp [hkr_pos.ne']; ring
      have hθw : ⟪θ, w⟫ = -2 * ⟪θ, diagGain k_r θ⟫ := by dsimp [w]; rw [real_inner_smul_right]
      have h2 := mul_le_mul_of_nonneg_left (inner_diagGain_ge k_r θ) (mul_nonneg zero_le_two hγ0)
      rw [hθw]; linarith
    rw [zero_mul, neg_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by nlinarith [sq_nonneg ‖te‖])
  have htr_dec : ∀ τ ≥ 0,
      ‖(x_e τ).trans‖ ^ 2 ≤ C₀ * Real.exp (-2 * k_min * τ) * ‖(x_e 0).trans‖ ^ 2 := fun τ hτ ↦ by
    have hΦ_le : Φ τ ≤ Φ 0 := by simpa using exp_decay_of_hasDerivAt_le 0 hΦd hΦ_nonpos hτ
    have hmul := mul_le_mul_of_nonneg_left hΦ_le (Real.exp_pos (-E τ)).le
    have hleft : Real.exp (-E τ) * Φ τ = ‖(x_e τ).trans‖ ^ 2 := by
      dsimp [Φ]; rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    have hright : Real.exp (-E τ) * Φ 0 ≤
        C₀ * Real.exp (-2 * k_min * τ) * ‖(x_e 0).trans‖ ^ 2 := by
      dsimp [Φ, E, C₀]
      rw [mul_zero, zero_add, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
      nlinarith [sq_nonneg ‖quatLogVec (x_e τ).quat‖]
    linarith
  refine ⟨jointMinGain_pos hkr hkt, hne_all, hatt_dec, htr_dec, fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
  · dsimp [lyapunovVe]
    have h1 := mul_le_mul_of_nonneg_left ((hatt_dec τ hτ).trans (mul_le_mul_of_nonneg_right
      (exp_minGain_le_mul_exp_jointMinGain k_r k_t hkr (quatLogVec (x_e 0).quat) hτ)
      (sq_nonneg _))) hα.le
    linarith [mul_le_mul_of_nonneg_left (htr_dec τ hτ) hβ.le]
  · rw [AugmentedQuaternion.norm_sq_eq, AugmentedQuaternion.sub_quat,
      AugmentedQuaternion.sub_trans, AugmentedQuaternion.one_quat, AugmentedQuaternion.one_trans,
      AugmentedUnitQuaternion.toAQ_quat, AugmentedUnitQuaternion.toAQ_trans, sub_zero,
      ← neg_sub 1, Quaternion.normSq_neg]
    have hq_le := (normSq_one_sub_le_norm_quatLogVec_sq (x_e τ).normSq_eq (hne_all τ hτ)).trans
      ((hatt_dec τ hτ).trans (mul_le_mul_of_nonneg_right
        (exp_minGain_le_mul_exp_jointMinGain k_r k_t hkr (quatLogVec (x_e 0).quat) hτ)
        (sq_nonneg _)))
    linarith [htr_dec τ hτ]

/-- World-frame configuration tracking convergence `x τ → x_d τ` in `AugmentedQuaternion` under
verbatim `propControlLaw` for any target trajectory with bounded translation `‖(x_d τ).trans‖ ≤ M`.
-/
theorem thm_prop_control_tracking_convergence {k_r k_t : Fin 3 → ℝ} {M : ℝ}
    {x x_d : ℝ → AugmentedUnitQuaternion}
    (hkr : ∀ i, 0 < k_r i) (hkt : ∀ i, 0 < k_t i) (hM : 0 ≤ M)
    (hxd_bdd : ∀ τ ≥ 0, ‖(x_d τ).trans‖ ≤ M)
    (hne0 : (auqError (x 0) (x_d 0)).quat ≠ -1)
    (hode : ∀ τ ≥ 0, HasDerivAt (fun s ↦ (auqError (x s) (x_d s) : AugmentedQuaternion))
      ((1 / 2 : ℝ) • ((auqError (x τ) (x_d τ) : AugmentedQuaternion) *
        propControlLaw k_r k_t (auqError (x τ) (x_d τ)))) τ) :
    let x_e := fun s ↦ auqError (x s) (x_d s)
    let C₀ := Real.exp ((2 * maxGain k_r ^ 2 / minGain k_r) * ‖quatLogVec (x_e 0).quat‖ ^ 2)
    (∀ τ ≥ 0, ‖(x τ : AugmentedQuaternion) - (x_d τ : AugmentedQuaternion)‖ ^ 2 ≤
      C₀ * Real.exp (-2 * jointMinGain k_r k_t * τ) *
        ((1 + 8 * M ^ 2) * ‖quatLogVec (x_e 0).quat‖ ^ 2 + 2 * ‖(x_e 0).trans‖ ^ 2)) ∧
      Filter.Tendsto (fun τ ↦ (x τ : AugmentedQuaternion) - (x_d τ : AugmentedQuaternion))
        Filter.atTop (nhds 0) := by
  intro x_e C₀
  rcases thm_prop_control_exponential_stability hkr hkt zero_lt_one zero_lt_one hne0 hode with
    ⟨hk_pos, hne_all, hatt_dec, htr_dec, _, _⟩
  have hbound : ∀ τ ≥ 0, ‖(x τ : AugmentedQuaternion) - (x_d τ : AugmentedQuaternion)‖ ^ 2 ≤
      C₀ * Real.exp (-2 * jointMinGain k_r k_t * τ) *
        ((1 + 8 * M ^ 2) * ‖quatLogVec (x_e 0).quat‖ ^ 2 + 2 * ‖(x_e 0).trans‖ ^ 2) := by
    intro τ hτ
    have hx_eq : x τ = x_d τ * (x_e τ)⁻¹ := by simp [x_e, auqError_def]
    have hq_diff : (x τ).quat - (x_d τ).quat = (x_d τ).quat * (star (x_e τ).quat - 1) := by
      conv_lhs => rw [hx_eq, AugmentedUnitQuaternion.mul_quat, AugmentedUnitQuaternion.inv_quat]
      rw [mul_sub, mul_one]
    have hq_sq : Quaternion.normSq ((x τ).quat - (x_d τ).quat) ≤
        ‖quatLogVec (x_e τ).quat‖ ^ 2 := by
      rw [hq_diff, Quaternion.normSq.map_mul, (x_d τ).normSq_eq, one_mul,
        show star (x_e τ).quat - 1 = star ((x_e τ).quat - 1) by simp, Quaternion.normSq_star,
        ← neg_sub 1, Quaternion.normSq_neg]
      exact normSq_one_sub_le_norm_quatLogVec_sq (x_e τ).normSq_eq (hne_all τ hτ)
    have ht_diff : (x τ).trans - (x_d τ).trans =
        (AugmentedQuaternion.rotAct (x_e τ).quat (x_d τ).trans - (x_d τ).trans) -
          AugmentedQuaternion.rotAct (x_e τ).quat (x_e τ).trans := by
      conv_lhs => rw [hx_eq, AugmentedUnitQuaternion.mul_trans, AugmentedUnitQuaternion.inv_quat,
        AugmentedUnitQuaternion.inv_trans, AugmentedQuaternion.rotTransposeAct_star]
      abel
    have ht_norm : ‖(x τ).trans - (x_d τ).trans‖ ≤
        2 * M * ‖quatLogVec (x_e τ).quat‖ + ‖(x_e τ).trans‖ := by
      rw [ht_diff]
      have h1 := norm_rotAct_sub_self_le (x_e τ).normSq_eq (hne_all τ hτ) (x_d τ).trans
      have h2 : ‖AugmentedQuaternion.rotAct (x_e τ).quat (x_e τ).trans‖ = ‖(x_e τ).trans‖ := by
        rw [AugmentedQuaternion.rotAct_def, Quaternion.norm_rotateVec (x_e τ).normSq_eq]
      have h3 := norm_sub_le (AugmentedQuaternion.rotAct (x_e τ).quat (x_d τ).trans - (x_d τ).trans)
        (AugmentedQuaternion.rotAct (x_e τ).quat (x_e τ).trans)
      nlinarith [hxd_bdd τ hτ, norm_nonneg (quatLogVec (x_e τ).quat)]
    have ht_sq : ‖(x τ).trans - (x_d τ).trans‖ ^ 2 ≤
        8 * M ^ 2 * ‖quatLogVec (x_e τ).quat‖ ^ 2 + 2 * ‖(x_e τ).trans‖ ^ 2 := by
      have hsq := sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mpr ht_norm
      nlinarith [sq_nonneg (2 * M * ‖quatLogVec (x_e τ).quat‖ - ‖(x_e τ).trans‖)]
    have had : ‖quatLogVec (x_e τ).quat‖ ^ 2 ≤
        C₀ * Real.exp (-2 * jointMinGain k_r k_t * τ) * ‖quatLogVec (x_e 0).quat‖ ^ 2 :=
      (hatt_dec τ hτ).trans (mul_le_mul_of_nonneg_right
        (exp_minGain_le_mul_exp_jointMinGain k_r k_t hkr (quatLogVec (x_e 0).quat) hτ)
        (sq_nonneg _))
    have hatt' := mul_le_mul_of_nonneg_left had (show 0 ≤ 1 + 8 * M ^ 2 by positivity)
    have htd : ‖(x_e τ).trans‖ ^ 2 ≤
        C₀ * Real.exp (-2 * jointMinGain k_r k_t * τ) * ‖(x_e 0).trans‖ ^ 2 := htr_dec τ hτ
    rw [AugmentedQuaternion.norm_sq_eq, AugmentedQuaternion.sub_quat, AugmentedQuaternion.sub_trans,
      AugmentedUnitQuaternion.toAQ_quat, AugmentedUnitQuaternion.toAQ_quat,
      AugmentedUnitQuaternion.toAQ_trans, AugmentedUnitQuaternion.toAQ_trans]
    linarith
  refine ⟨hbound, tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  let K : ℝ := C₀ * ((1 + 8 * M ^ 2) * ‖quatLogVec (x_e 0).quat‖ ^ 2 + 2 * ‖(x_e 0).trans‖ ^ 2)
  have hexp0 : Filter.Tendsto (fun τ : ℝ ↦ Real.exp (-2 * jointMinGain k_r k_t * τ))
      Filter.atTop (nhds 0) :=
    (Real.tendsto_exp_atBot.comp (Filter.tendsto_id.const_mul_atTop_of_neg
      (show -2 * jointMinGain k_r k_t < 0 by linarith))).congr fun τ ↦ by
      simp only [Function.comp_apply, id_eq, mul_assoc]
  have hlim_sq : Filter.Tendsto (fun τ : ℝ ↦ K * Real.exp (-2 * jointMinGain k_r k_t * τ))
      Filter.atTop (nhds 0) := by simpa using hexp0.const_mul K
  have hlim_sqrt : Filter.Tendsto
      (fun τ : ℝ ↦ Real.sqrt (K * Real.exp (-2 * jointMinGain k_r k_t * τ)))
      Filter.atTop (nhds 0) :=
    ((by simpa using Real.continuous_sqrt.tendsto 0 :
      Filter.Tendsto Real.sqrt (nhds 0) (nhds 0)).comp hlim_sq).congr fun _ ↦ rfl
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim_sqrt
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with τ hτ
  rw [← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt ((hbound τ hτ).trans_eq (by dsimp [K]; ring))

private theorem coupled_axisAngle_witness_aux (c : ℝ) :
    let φ : ℝ → ℝ := fun τ ↦ (1 / 2 : ℝ) * Real.exp (-τ)
    let ψ : ℝ → ℝ := fun τ ↦ Real.exp (-τ + c * (Real.exp (-2 * τ) - 1))
    let x_e : ℝ → AugmentedUnitQuaternion := fun τ ↦
      ⟨Quaternion.axisAngleQuat stdBasis0 (φ τ), ψ τ • stdBasis1,
        Quaternion.normSq_axisAngleQuat norm_stdBasis0 (φ τ)⟩
    let x : ℝ → AugmentedUnitQuaternion := fun τ ↦ (x_e τ)⁻¹
    (x 0).quat ≠ 1 ∧ (x 0).trans ≠ 0 ∧ (x_e 0).quat ≠ -1 ∧
    ∀ τ ≥ 0, quatLogVec (x_e τ).quat = φ τ • stdBasis0 ∧
      HasDerivAt (fun s ↦ (x_e s : AugmentedQuaternion))
        ⟨(1 / 2 : ℝ) • ((x_e τ).quat * Quaternion.ofVec ((-2 * φ τ) • stdBasis0)),
          (-(1 + 8 * c * φ τ ^ 2) * ψ τ) • stdBasis1⟩ τ := by
  intro φ ψ x_e x
  have hne0 : (x_e 0).quat ≠ -1 := by
    rw [Ne, unitQuat_eq_neg_one_iff_re (x_e 0).normSq_eq]
    have hpos := Real.cos_pos_of_mem_Ioo (x := (1 / 2 : ℝ))
      ⟨by linarith [three_le_pi], by linarith [three_le_pi]⟩
    simp only [x_e, φ, neg_zero, Real.exp_zero, mul_one, Quaternion.re_axisAngleQuat]; linarith
  have hx0_q : (x 0).quat ≠ 1 := fun h1 ↦ by
    have hre := congrArg QuaternionAlgebra.re h1
    simp only [x, x_e, φ, AugmentedUnitQuaternion.inv_quat, QuaternionAlgebra.re_star,
      Quaternion.re_axisAngleQuat, neg_zero, Real.exp_zero, mul_one,
      QuaternionAlgebra.re_one] at hre
    have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [three_le_pi])
      (by norm_num : (0 : ℝ) < 1 / 2)
    rw [Real.cos_zero] at hlt; linarith
  have hx0_t : (x 0).trans ≠ 0 := fun h0 ↦ by
    have hn := congrArg norm h0
    simp only [x, AugmentedUnitQuaternion.inv_trans, norm_neg, AugmentedQuaternion.rotAct_def,
      Quaternion.norm_rotateVec (x_e 0).normSq_eq, x_e, ψ, neg_zero, mul_zero, Real.exp_zero,
      sub_self, add_zero, one_smul, norm_stdBasis1, norm_zero] at hn
    norm_num at hn
  refine ⟨hx0_q, hx0_t, hne0, fun τ hτ ↦ ⟨?_, ?_⟩⟩
  · have hexp_le : Real.exp (-τ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    exact quatLogVec_axisAngleQuat norm_stdBasis0 (by positivity)
      (by dsimp [φ]; linarith [three_le_pi])
  · have hθ_d : HasDerivAt (fun s ↦ 2 * φ s) (-2 * φ τ) τ :=
      (((Real.hasDerivAt_exp (-τ)).scomp τ (hasDerivAt_id τ).neg).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by dsimp [φ]; ring)).congr_deriv
        (by simp only [φ, smul_eq_mul]; ring)
    have hψ_d : HasDerivAt ψ (-(1 + 8 * c * φ τ ^ 2) * ψ τ) τ := by
      have he : HasDerivAt (fun s ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * τ)) τ :=
        (((Real.hasDerivAt_exp (-2 * τ)).scomp τ
          ((hasDerivAt_id τ).const_mul (-2))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp [smul_eq_mul])
      have h2 : HasDerivAt (fun s ↦ c * (Real.exp (-2 * s) - 1))
          (-2 * c * Real.exp (-2 * τ)) τ :=
        (((he.sub_const 1).const_mul c).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
      have hsum := (Real.hasDerivAt_exp (-τ + c * (Real.exp (-2 * τ) - 1))).scomp τ
        ((hasDerivAt_id τ).neg.add h2)
      refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      have hexp2 : Real.exp (-2 * τ) = (Real.exp (-τ)) ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      simp only [ψ, φ, smul_eq_mul, hexp2]; ring
    exact ((hasDerivAt_auq_axisAngle norm_stdBasis0 hθ_d
      (hψ_d.smul_const stdBasis1)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ show (x_e s : AugmentedQuaternion) = _ by
        dsimp [x_e]; rw [show 2 * φ s / 2 = φ s by ring])).congr_deriv (by
        dsimp [x_e]; rw [show 2 * φ τ / 2 = φ τ by ring])

/-- Explicit closed-form coupled 6-DOF trajectory witness `(x, x_d)` with both nontrivial initial
rotation and nontrivial initial translation satisfying all hypotheses of
`thm_prop_control_exponential_stability` and `thm_prop_control_tracking_convergence`. -/
theorem prop_control_coupled_trajectory_witness :
    ∃ (k_r k_t : Fin 3 → ℝ) (x x_d : ℝ → AugmentedUnitQuaternion),
      (∀ i, 0 < k_r i) ∧ (∀ i, 0 < k_t i) ∧
      (x 0).quat ≠ 1 ∧ (x 0).trans ≠ 0 ∧ (auqError (x 0) (x_d 0)).quat ≠ -1 ∧
      (∀ τ ≥ 0, ‖(x_d τ).trans‖ ≤ 0) ∧
      ∀ τ ≥ 0, HasDerivAt (fun s ↦ (auqError (x s) (x_d s) : AugmentedQuaternion))
        ((1 / 2 : ℝ) • ((auqError (x τ) (x_d τ) : AugmentedQuaternion) *
          propControlLaw k_r k_t (auqError (x τ) (x_d τ)))) τ := by
  let k : Fin 3 → ℝ := fun _ ↦ 1
  let φ : ℝ → ℝ := fun τ ↦ (1 / 2 : ℝ) * Real.exp (-τ)
  let ψ : ℝ → ℝ := fun τ ↦ Real.exp (-τ + (1 / 4 : ℝ) * (Real.exp (-2 * τ) - 1))
  let x_e : ℝ → AugmentedUnitQuaternion := fun τ ↦
    ⟨Quaternion.axisAngleQuat stdBasis0 (φ τ), ψ τ • stdBasis1,
      Quaternion.normSq_axisAngleQuat norm_stdBasis0 (φ τ)⟩
  let x : ℝ → AugmentedUnitQuaternion := fun τ ↦ (x_e τ)⁻¹
  let x_d : ℝ → AugmentedUnitQuaternion := fun _ ↦ 1
  have hxe : ∀ τ, auqError (x τ) (x_d τ) = x_e τ := fun _ ↦ by simp [x, x_d, auqError_def]
  rcases coupled_axisAngle_witness_aux (1 / 4 : ℝ) with ⟨hx0_q, hx0_t, hne0, htraj⟩
  refine ⟨k, k, x, x_d, fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, hx0_q, hx0_t,
    by rwa [hxe 0], fun _ _ ↦ by simp [x_d], fun τ hτ ↦ ?_⟩
  rcases htraj τ hτ with ⟨hlog, hcurve⟩
  refine (hcurve.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
    rw [hxe])).congr_deriv ?_
  rw [hxe τ]
  have hdk0 : diagGain k (φ τ • stdBasis0) = φ τ • stdBasis0 := by ext i; simp [k]
  have hdk1 : diagGain k (ψ τ • stdBasis1) = ψ τ • stdBasis1 := by ext i; simp [k]
  have h00 : ⟪stdBasis0, stdBasis0⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_stdBasis0, one_pow]
  ext1
  · simp only [AugmentedQuaternion.smul_quat, AugmentedQuaternion.mul_quat, propControlLaw_quat]
    dsimp [x_e, φ]
    rw [hlog, hdk0, smul_smul]
  · rw [half_mul_trans_of_ofVec (x_e τ) _ _ (propControlLaw_quat _ _ _), propControlLaw_trans,
      hlog, hdk0, show (x_e τ).trans = ψ τ • stdBasis1 by rfl, hdk1,
      ← real_inner_self_eq_norm_sq]
    simp only [smul_smul, real_inner_smul_left, real_inner_smul_right,
      inner_stdBasis0_stdBasis1, h00]
    ext i; simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]; ring

/-- Explicit closed-form coupled 6-DOF trajectory witness `(x, x_d)` with nontrivial initial
rotation and translation satisfying all hypotheses of
`thm_compensated_control_exponential_stability`. -/
theorem compensated_control_coupled_trajectory_witness :
    ∃ (k_r k_t : Fin 3 → ℝ) (x x_d : ℝ → AugmentedUnitQuaternion),
      (∀ i, 0 < k_r i) ∧ (∀ i, 0 < k_t i) ∧
      (x 0).quat ≠ 1 ∧ (x 0).trans ≠ 0 ∧ (auqError (x 0) (x_d 0)).quat ≠ -1 ∧
      ∀ τ ≥ 0, HasDerivAt (fun s ↦ (auqError (x s) (x_d s) : AugmentedQuaternion))
        ((1 / 2 : ℝ) • ((auqError (x τ) (x_d τ) : AugmentedQuaternion) *
          compensatedControlLaw k_r k_t (auqError (x τ) (x_d τ)))) τ := by
  let k : Fin 3 → ℝ := fun _ ↦ 1
  let φ : ℝ → ℝ := fun τ ↦ (1 / 2 : ℝ) * Real.exp (-τ)
  let ψ : ℝ → ℝ := fun τ ↦ Real.exp (-τ + (1 / 2 : ℝ) * (Real.exp (-2 * τ) - 1))
  let x_e : ℝ → AugmentedUnitQuaternion := fun τ ↦
    ⟨Quaternion.axisAngleQuat stdBasis0 (φ τ), ψ τ • stdBasis1,
      Quaternion.normSq_axisAngleQuat norm_stdBasis0 (φ τ)⟩
  let x : ℝ → AugmentedUnitQuaternion := fun τ ↦ (x_e τ)⁻¹
  let x_d : ℝ → AugmentedUnitQuaternion := fun _ ↦ 1
  have hxe : ∀ τ, auqError (x τ) (x_d τ) = x_e τ := fun _ ↦ by simp [x, x_d, auqError_def]
  rcases coupled_axisAngle_witness_aux (1 / 2 : ℝ) with ⟨hx0_q, hx0_t, hne0, htraj⟩
  refine ⟨k, k, x, x_d, fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, hx0_q, hx0_t,
    by rwa [hxe 0], fun τ hτ ↦ ?_⟩
  rcases htraj τ hτ with ⟨hlog, hcurve⟩
  refine (hcurve.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
    rw [hxe])).congr_deriv ?_
  rw [hxe τ]
  have hdk0 : diagGain k (φ τ • stdBasis0) = φ τ • stdBasis0 := by ext i; simp [k]
  have hdk1 : diagGain k (ψ τ • stdBasis1) = ψ τ • stdBasis1 := by ext i; simp [k]
  have h00 : ⟪stdBasis0, stdBasis0⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_stdBasis0, one_pow]
  ext1
  · simp only [AugmentedQuaternion.smul_quat, AugmentedQuaternion.mul_quat,
      compensatedControlLaw_quat]
    dsimp [x_e, φ]
    rw [hlog, hdk0, smul_smul]
  · rw [half_mul_trans_of_ofVec (x_e τ) _ _ (compensatedControlLaw_quat _ _ _),
      compensatedControlLaw_trans, hlog, hdk0, show (x_e τ).trans = ψ τ • stdBasis1 by rfl, hdk1,
      ← real_inner_self_eq_norm_sq]
    simp only [smul_smul, real_inner_smul_left, real_inner_smul_right,
      inner_stdBasis0_stdBasis1, h00]
    ext i; simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]; ring

end Papers.arxiv_2301_03174

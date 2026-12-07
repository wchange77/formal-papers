module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Liqun Qi, Xiangke Wang, Chunfeng Cui, "Augmented Quaternion and Augmented Unit Quaternion
   Optimization", arXiv:2301.03174 (v1), https://arxiv.org/abs/2301.03174. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Algebra.Quaternion.DualQuaternion
public import PaperLib.Algebra.Quaternion.RigidScrew
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Papers.arxiv_2301_03174.Defs

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Algebraic Theory of Augmented Quaternions and Augmented Unit Quaternions

Algebraic, real-analytic, and rigid-motion foundations of quaternions, unit dual quaternions,
augmented quaternions (`𝔸`), augmented unit quaternions (`𝔸𝕌`), and augmented vector quaternions
(`𝔸𝕍`) from `main.tex` (`arXiv:2301.03174v1`, Sections 2 and 3),
proved under standard Lean axioms:

* **Main declarations**: `quat_mul_comm_iff_cross_eq_zero`, `quat_mul_comm_iff_collinear`,
  `exists_quat_mul_ne_mul`, `quat_re_eq_zero_iff_eq_neg_star`, `re_star_mul_mul_eq_zero`,
  `re_mul_mul_star_eq_zero`, `quatLogVec`, `quatLog`,
  `mem_unitary_dualQuat_iff_normSq_and_orthogonality`, `vector_dualQuat_iff_re_eq_zero`,
  `prop_rotMatrix_mul`, `prop_rotMatrix_star`, `ofVec_rotAct_eq_conj`,
  `ofVec_rotTransposeAct_eq_conj`, `AugmentedQuaternion.instMonoid`,
  `AugmentedQuaternion.invCandidate`, `AugmentedQuaternion.isUnit_iff_isUnit_quat`,
  `AugmentedQuaternion.conjInv`, `AugmentedQuaternion.contDiff_omega_mul`,
  `AugmentedQuaternion.contDiff_omega_conjInv`, `AugmentedUnitQuaternion.instGroup`,
  `AugmentedUnitQuaternion.toAQMonoidHom`, `AugmentedUnitQuaternion.toUnitaryDualQuat`,
  `AugmentedUnitQuaternion.rigidMove`, `AugmentedUnitQuaternion.pureRot`,
  `AugmentedUnitQuaternion.pureTrans`, `AugmentedUnitQuaternion.log`,
  `AugmentedVectorQuaternion.conj_mem`.
* **Source correspondence** (`main.tex`, `arXiv:2301.03174v1`):
  Section 2 (`\label{eq:Qinverse}`, `\label{eq:orthogonality}`) and Section 3 (`\label{PropR}`,
  `\label{equ:R}`, `\label{P3.2}`, `\label{asso}`, `\label{t3.1}`, `\label{eq:Ainverse}`,
  `\label{c3.2}`, `\label{eq:AUinverse}`, `\label{thm:xoy3Dmeaning}`, `\label{ee13}`).
* **Formalization notes**:
  Section 2 writes `\tilde q = [\cos \theta, \vec l \sin \theta]` for
  `0 ≤ \theta < 2\pi` and defines `\ln \tilde q := [0, \theta \vec l]`, omitting the half-angle
  factor `1/2` used in Section 3 (line 387) and Section 4 (line 457). On `[0, 2\pi) × S²`,
  `(\theta, \vec l) \mapsto [\cos \theta, \vec l \sin \theta]` is non-injective
  (`erratum_sec2_quatLog_non_injective`), so the principal logarithm `quatLogVec` recovers
  `\varphi \vec l` only on `0 ≤ \varphi < \pi` (`\varphi = \theta / 2` for `0 ≤ \theta < 2\pi`).
-/

public section

namespace Papers.arxiv_2301_03174

open DualNumber TrivSqZeroExt
open scoped ContDiff Matrix Quaternion RealInnerProductSpace

/-- Two real quaternions commute if and only if the cross product of their vector parts vanishes. -/
theorem quat_mul_comm_iff_cross_eq_zero (p q : ℍ[ℝ]) :
    p * q = q * p ↔ WithLp.ofLp p.vecPart ⨯₃ WithLp.ofLp q.vecPart = 0 := by
  conv_lhs => rw [← Quaternion.mkVec_re_vecPart p, ← Quaternion.mkVec_re_vecPart q]
  rw [Quaternion.mkVec_mul_mkVec, Quaternion.mkVec_mul_mkVec, Quaternion.mkVec_inj,
    mul_comm p.re q.re, real_inner_comm q.vecPart p.vecPart]
  simp only [true_and]; refine ⟨fun h ↦ ?_, fun hc ↦ ?_⟩
  · have h0 := congrArg WithLp.ofLp (sub_eq_zero.mpr h)
    simp only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_zero,
      ← cross_anticomm p.vecPart.ofLp q.vecPart.ofLp] at h0
    ext i; have hi := congrFun h0 i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.zero_apply,
      smul_eq_mul] at hi ⊢; linarith
  · rw [← cross_anticomm p.vecPart.ofLp q.vecPart.ofLp, hc, neg_zero]; abel

/-- Two real quaternions commute if and only if their vector parts are collinear. -/
theorem quat_mul_comm_iff_collinear (p q : ℍ[ℝ]) :
    p * q = q * p ↔ p.vecPart = 0 ∨ q.vecPart = 0 ∨ ∃ α : ℝ, p.vecPart = α • q.vecPart := by
  rw [quat_mul_comm_iff_cross_eq_zero]; refine ⟨fun hc ↦ ?_, ?_⟩
  · by_cases hq : q.vecPart = 0
    · exact Or.inr (Or.inl hq)
    · have hq' : WithLp.ofLp q.vecPart ≠ 0 := fun h ↦ hq (WithLp.ofLp_injective 2 h)
      have hli : ¬ LinearIndependent ℝ ![WithLp.ofLp q.vecPart, WithLp.ofLp p.vecPart] := by
        rw [← crossProduct_ne_zero_iff_linearIndependent, ← cross_anticomm, hc]; simp
      rw [LinearIndependent.pair_iff' hq'] at hli; push Not at hli
      exact Or.inr (Or.inr <| hli.imp fun _ hα ↦ WithLp.ofLp_injective 2 hα.symm)
  · rintro (hp | hq | ⟨α, hα⟩)
    · simp [hp]
    · simp [hq]
    · rw [hα, WithLp.ofLp_smul, map_smul, LinearMap.smul_apply, cross_self, smul_zero]

/-- Quaternion multiplication on `ℍ[ℝ]` is non-commutative (`i * j ≠ j * i`). -/
theorem exists_quat_mul_ne_mul : ∃ p q : ℍ[ℝ], p * q ≠ q * p :=
  ⟨⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, fun h ↦ by have hk := congrArg (·.imK) h; norm_num at hk⟩

/-- A real quaternion is a vector quaternion (`q.re = 0`) if and only if `q = -star q`. -/
theorem quat_re_eq_zero_iff_eq_neg_star (q : ℍ[ℝ]) : q.re = 0 ↔ q = -star q := by
  refine ⟨fun hq ↦ by ext <;> simp [hq], fun h ↦ ?_⟩
  have hre := congrArg QuaternionAlgebra.re h
  simp only [QuaternionAlgebra.re_neg, QuaternionAlgebra.re_star] at hre; linarith

/-- Conjugation `p* q p` preserves vector quaternions (`q.re = 0`). -/
theorem re_star_mul_mul_eq_zero {q : ℍ[ℝ]} (hq : q.re = 0) (p : ℍ[ℝ]) :
    (star p * q * p).re = 0 := by
  rw [mul_assoc, QuaternionAlgebra.re_mul_comm (-1) (-1) (star p) (q * p), mul_assoc,
    Quaternion.self_mul_star, Quaternion.mul_coe_eq_smul, QuaternionAlgebra.re_smul, hq, smul_zero]

/-- Conjugation `p q p*` preserves vector quaternions (`q.re = 0`). -/
theorem re_mul_mul_star_eq_zero {q : ℍ[ℝ]} (hq : q.re = 0) (p : ℍ[ℝ]) :
    (p * q * star p).re = 0 := by simpa only [star_star] using re_star_mul_mul_eq_zero hq (star p)

/-- Vector logarithm of `q : ℍ[ℝ]`, equal to `(arccos q.re / ‖q.vecPart‖) • q.vecPart` or `0`. -/
noncomputable def quatLogVec (q : ℍ[ℝ]) : EuclideanSpace ℝ (Fin 3) :=
  if q.vecPart = 0 then 0 else (Real.arccos q.re / ‖q.vecPart‖) • q.vecPart
/-- Explicit definition of `quatLogVec`. -/
theorem quatLogVec_def (q : ℍ[ℝ]) : quatLogVec q =
    if q.vecPart = 0 then 0 else (Real.arccos q.re / ‖q.vecPart‖) • q.vecPart := by rfl
/-- Vector-quaternion logarithm `ln q = [0, quatLogVec q]` of a real quaternion `q`. -/
noncomputable def quatLog (q : ℍ[ℝ]) : ℍ[ℝ] := Quaternion.ofVec (quatLogVec q)
/-- Explicit definition of `quatLog`. -/
theorem quatLog_def (q : ℍ[ℝ]) : quatLog q = Quaternion.ofVec (quatLogVec q) := by rfl
/-- The vector logarithm of `1 : ℍ[ℝ]` vanishes. -/
@[simp, grind =] theorem quatLogVec_one : quatLogVec 1 = 0 := by simp [quatLogVec_def]
/-- The vector logarithm of `-1 : ℍ[ℝ]` vanishes at the zero-vector branch. -/
@[simp, grind =] theorem quatLogVec_neg_one : quatLogVec (-1) = 0 := by simp [quatLogVec_def]
/-- The scalar part of `quatLog q` vanishes. -/
@[simp, grind =] theorem re_quatLog (q : ℍ[ℝ]) : (quatLog q).re = 0 := by
  rw [quatLog_def, Quaternion.re_ofVec]
/-- The vector part of `quatLog q` is `quatLogVec q`. -/
@[simp, grind =] theorem vecPart_quatLog (q : ℍ[ℝ]) : (quatLog q).vecPart = quatLogVec q := by
  rw [quatLog_def, Quaternion.vecPart_ofVec]

private theorem re_sq_add_norm_vecPart_sq (q : ℍ[ℝ]) :
    q.re ^ 2 + ‖q.vecPart‖ ^ 2 = Quaternion.normSq q := by
  have h := Quaternion.normSq_mkVec q.re q.vecPart; rw [Quaternion.mkVec_re_vecPart] at h
  exact h.symm

/-- For any unit quaternion `q ≠ -1`, `‖quatLogVec q‖ = arccos q.re`. -/
theorem norm_quatLogVec_of_normSq_one_of_ne_neg_one {q : ℍ[ℝ]}
    (hq : Quaternion.normSq q = 1) (hne : q ≠ -1) : ‖quatLogVec q‖ = Real.arccos q.re := by
  have hsum : q.re ^ 2 + ‖q.vecPart‖ ^ 2 = 1 := (re_sq_add_norm_vecPart_sq q).trans hq
  rw [quatLogVec_def]; split_ifs with hv
  · rcases sq_eq_one_iff.mp (show q.re ^ 2 = 1 by rw [hv, norm_zero] at hsum; linarith) with h1 | h1
    · rw [norm_zero, h1, Real.arccos_one]
    · exact absurd
        (by rw [← Quaternion.mkVec_re_vecPart q, h1, hv]; ext <;> simp [Quaternion.mkVec_def]) hne
  · have hv_pos : 0 < ‖q.vecPart‖ := norm_pos_iff.mpr hv
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (Real.arccos_nonneg q.re) hv_pos.le), div_mul_cancel₀ _ hv_pos.ne']

/-- On `[0, π)`, `quatLogVec (axisAngleQuat l φ) = φ • l` for any unit axis `‖l‖ = 1`. -/
@[simp] theorem quatLogVec_axisAngleQuat {l : EuclideanSpace ℝ (Fin 3)} (hl : ‖l‖ = 1)
    {φ : ℝ} (hφ0 : 0 ≤ φ) (hφpi : φ < Real.pi) :
    quatLogVec (Quaternion.axisAngleQuat l φ) = φ • l := by
  rw [quatLogVec_def, Quaternion.re_axisAngleQuat, Quaternion.vecPart_axisAngleQuat]
  rcases eq_or_lt_of_le hφ0 with rfl | hφ_pos
  · simp
  · have hsin : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ_pos hφpi
    have hv_ne : Real.sin φ • l ≠ 0 := fun h ↦ hsin.ne' <| by
      simpa [norm_smul, abs_of_pos hsin, hl] using congrArg norm h
    rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hv_ne, norm_smul, Real.norm_eq_abs,
      abs_of_pos hsin, hl, mul_one, Real.arccos_cos hφ0 hφpi.le, smul_smul,
      div_mul_cancel₀ _ hsin.ne']

/-- Genuine-carrier counterexample to defining `ln (axisAngleQuat l θ) = [0, θ • l]` on
`0 ≤ θ < 2π`: `(3π / 2, e₀)` and `(π / 2, -e₀)` induce the same unit quaternion while
`(3π / 2) • e₀ ≠ (π / 2) • (-e₀)` and `quatLogVec` yields `(π / 2) • (-e₀)`. -/
theorem erratum_sec2_quatLog_non_injective :
    ∃ (l₁ l₂ : EuclideanSpace ℝ (Fin 3)) (θ₁ θ₂ : ℝ),
      ‖l₁‖ = 1 ∧ ‖l₂‖ = 1 ∧ 0 ≤ θ₁ ∧ θ₁ < 2 * Real.pi ∧ 0 ≤ θ₂ ∧ θ₂ < 2 * Real.pi ∧
      Quaternion.axisAngleQuat l₁ θ₁ = Quaternion.axisAngleQuat l₂ θ₂ ∧
      θ₁ • l₁ ≠ θ₂ • l₂ ∧
      quatLogVec (Quaternion.axisAngleQuat l₁ θ₁) ≠ θ₁ • l₁ := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  have he₀ : ‖e₀‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← real_inner_self_eq_norm_sq,
      PiLp.inner_apply, Fin.sum_univ_three]
    simp [e₀]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  refine ⟨e₀, -e₀, 3 * Real.pi / 2, Real.pi / 2, he₀, by simpa using he₀,
    by linarith, by linarith, by linarith, by linarith, ?_, ?_, ?_⟩
  · have hcos : Real.cos (3 * Real.pi / 2) = Real.cos (Real.pi / 2) := by
      rw [show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
        Real.cos_pi_div_two, neg_zero]
    have hsin : Real.sin (3 * Real.pi / 2) = -Real.sin (Real.pi / 2) := by
      rw [show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi]
    rw [Quaternion.axisAngleQuat_def, Quaternion.axisAngleQuat_def, hcos, hsin, neg_smul, smul_neg]
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    have he00 : e₀ 0 = 1 := by rfl
    simp only [PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, he00, mul_one, mul_neg] at h0
    linarith
  · rw [show Quaternion.axisAngleQuat e₀ (3 * Real.pi / 2) =
        Quaternion.axisAngleQuat (-e₀) (Real.pi / 2) by
      have hcos : Real.cos (3 * Real.pi / 2) = Real.cos (Real.pi / 2) := by
        rw [show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
          Real.cos_pi_div_two, neg_zero]
      have hsin : Real.sin (3 * Real.pi / 2) = -Real.sin (Real.pi / 2) := by
        rw [show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi]
      rw [Quaternion.axisAngleQuat_def, Quaternion.axisAngleQuat_def, hcos, hsin, neg_smul,
        smul_neg]]
    rw [quatLogVec_axisAngleQuat (by simpa using he₀) (by linarith) (by linarith)]
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    have he00 : e₀ 0 = 1 := by rfl
    simp only [PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, he00, mul_one, mul_neg] at h0
    linarith

/-- Exponential recovery of a non-scalar unit quaternion `q` from `quatLogVec q`. -/
theorem axisAngleQuat_quatLogVec {q : ℍ[ℝ]} (hq : Quaternion.normSq q = 1) (hv : q.vecPart ≠ 0) :
    Quaternion.axisAngleQuat (‖quatLogVec q‖⁻¹ • quatLogVec q) ‖quatLogVec q‖ = q := by
  have hsum : q.re ^ 2 + ‖q.vecPart‖ ^ 2 = 1 := (re_sq_add_norm_vecPart_sq q).trans hq
  have hne : q ≠ -1 := fun h ↦ hv (by simp [h])
  have hv_pos : 0 < ‖q.vecPart‖ := norm_pos_iff.mpr hv
  have hre_le : q.re ≤ 1 := by nlinarith [sq_nonneg ‖q.vecPart‖]
  have harccos : 0 < Real.arccos q.re := Real.arccos_pos.mpr <| lt_of_le_of_ne hre_le fun h1 ↦
    hv_pos.ne' (sq_eq_zero_iff.mp (by rw [h1] at hsum; linarith))
  rw [Quaternion.axisAngleQuat_def, norm_quatLogVec_of_normSq_one_of_ne_neg_one hq hne,
    Real.cos_arccos (by nlinarith [sq_nonneg ‖q.vecPart‖]) hre_le, Real.sin_arccos,
    show 1 - q.re ^ 2 = ‖q.vecPart‖ ^ 2 by linarith, Real.sqrt_sq hv_pos.le, quatLogVec_def,
    ite_eq_right_iff.mpr fun h ↦ absurd h hv, smul_smul, smul_smul, show ‖q.vecPart‖ *
      (Real.arccos q.re)⁻¹ * (Real.arccos q.re / ‖q.vecPart‖) = 1 by
      field_simp [harccos.ne', hv_pos.ne'], one_smul, Quaternion.mkVec_re_vecPart]

/-- Unit dual quaternion orthogonality criterion `normSq q_std = 1` and
`q_std * star q_dual + q_dual * star q_std = 0`. -/
theorem mem_unitary_dualQuat_iff_normSq_and_orthogonality (q : ℍ[ℝ[ε]]) :
    q ∈ unitary ℍ[ℝ[ε]] ↔ Quaternion.normSq (Quaternion.dualNumberEquiv q).fst = 1 ∧
      (Quaternion.dualNumberEquiv q).fst * star (Quaternion.dualNumberEquiv q).snd +
        (Quaternion.dualNumberEquiv q).snd * star (Quaternion.dualNumberEquiv q).fst = 0 := by
  rw [Quaternion.mem_unitary_dualNumber_iff]; refine and_congr_right fun _ ↦ ?_
  rw [show (Quaternion.dualNumberEquiv q).snd * star (Quaternion.dualNumberEquiv q).fst =
      star ((Quaternion.dualNumberEquiv q).fst * star (Quaternion.dualNumberEquiv q).snd) by simp,
    QuaternionAlgebra.self_add_star_eq_reducedTrace, QuaternionAlgebra.reducedTrace_zero_middle]
  exact ⟨fun h2 ↦ by rw [h2, QuaternionAlgebra.coe_zero], congrArg QuaternionAlgebra.re⟩

/-- A dual quaternion is a vector dual quaternion (both standard and dual parts are vector
quaternions) if and only if its scalar part vanishes in `ℍ[ℝ[ε]]`. -/
theorem vector_dualQuat_iff_re_eq_zero (q : ℍ[ℝ[ε]]) :
    (Quaternion.dualNumberEquiv q).fst.re = 0 ∧ (Quaternion.dualNumberEquiv q).snd.re = 0 ↔
      q.re = 0 := by
  rw [TrivSqZeroExt.ext_iff]
  simp

/-- Pure-quaternion conjugation formula `[0, R(q) t] = q * [0, t] * q*`. -/
theorem ofVec_rotAct_eq_conj (q : ℍ[ℝ]) (t : EuclideanSpace ℝ (Fin 3)) :
    Quaternion.ofVec (AugmentedQuaternion.rotAct q t) = q * Quaternion.ofVec t * star q := by
  rw [AugmentedQuaternion.rotAct_def, Quaternion.ofVec_rotateVec]
/-- Transpose pure-quaternion conjugation formula `q* * [0, t] * q = [0, R(q)ᵀ t]`. -/
theorem ofVec_rotTransposeAct_eq_conj (q : ℍ[ℝ]) (t : EuclideanSpace ℝ (Fin 3)) :
    star q * Quaternion.ofVec t * q = Quaternion.ofVec (AugmentedQuaternion.rotTransposeAct q t) :=
  by rw [AugmentedQuaternion.rotTransposeAct_def, Quaternion.ofVec_rotateVec, star_star]
/-- Multiplicativity `R(p * q) = R(p) * R(q)` of the quaternion rotation matrix. -/
theorem prop_rotMatrix_mul (p q : ℍ[ℝ]) :
    Quaternion.rotMatrix (p * q) = Quaternion.rotMatrix p * Quaternion.rotMatrix q :=
  Quaternion.rotMatrix_mul p q
/-- Conjugation-transpose law `R(q*) = R(q)ᵀ` of the quaternion rotation matrix. -/
theorem prop_rotMatrix_star (q : ℍ[ℝ]) :
    Quaternion.rotMatrix (star q) = (Quaternion.rotMatrix q)ᵀ := Quaternion.rotMatrix_star q

namespace AugmentedQuaternion

/-- Associativity `(x * y) * z = x * (y * z)` of augmented quaternion multiplication. -/
protected theorem mul_assoc (x y z : AugmentedQuaternion) : (x * y) * z = x * (y * z) := by
  ext1
  · exact _root_.mul_assoc x.quat y.quat z.quat
  · simp only [mul_trans, mul_quat, rotTransposeAct_add, rotTransposeAct_mul, add_assoc]
/-- Left identity law `1 * x = x` on `AugmentedQuaternion`. -/
protected theorem one_mul (x : AugmentedQuaternion) : 1 * x = x := by ext1 <;> simp
/-- Right identity law `x * 1 = x` on `AugmentedQuaternion`. -/
protected theorem mul_one (x : AugmentedQuaternion) : x * 1 = x := by ext1 <;> simp

/-- Multiplicative monoid structure on `AugmentedQuaternion`. -/
noncomputable instance instMonoid : Monoid AugmentedQuaternion where
  mul_assoc := AugmentedQuaternion.mul_assoc
  one_mul := AugmentedQuaternion.one_mul
  mul_one := AugmentedQuaternion.mul_one

/-- Augmented quaternion multiplication is non-commutative. -/
theorem exists_mul_ne_mul : ∃ x y : AugmentedQuaternion, x * y ≠ y * x :=
  let ⟨p, q, hpq⟩ := exists_quat_mul_ne_mul
  ⟨⟨p, 0⟩, ⟨q, 0⟩, fun h ↦ hpq (congrArg AugmentedQuaternion.quat h)⟩


/-- Explicit inverse candidate `[p⁻¹, -|p|⁻⁴ • R(p) t]` of an augmented quaternion `x = [p, t]`. -/
noncomputable def invCandidate (x : AugmentedQuaternion) : AugmentedQuaternion :=
  ⟨x.quat⁻¹, -(Quaternion.normSq x.quat ^ 2)⁻¹ • rotAct x.quat x.trans⟩
/-- Explicit definition of `AugmentedQuaternion.invCandidate`. -/
theorem invCandidate_def (x : AugmentedQuaternion) :
    invCandidate x = ⟨x.quat⁻¹, -(Quaternion.normSq x.quat ^ 2)⁻¹ • rotAct x.quat x.trans⟩ := by rfl
/-- Quaternion component `p⁻¹` of `x.invCandidate`. -/
@[simp, grind =] theorem invCandidate_quat (x : AugmentedQuaternion) :
    x.invCandidate.quat = x.quat⁻¹ := by rw [invCandidate_def]
/-- Translation component `-|p|⁻⁴ • R(p) t` of `x.invCandidate`. -/
@[simp, grind =] theorem invCandidate_trans (x : AugmentedQuaternion) :
    x.invCandidate.trans = -(Quaternion.normSq x.quat ^ 2)⁻¹ • rotAct x.quat x.trans := by
  rw [invCandidate_def]

/-- Right inverse identity `x * x.invCandidate = 1` when `x.quat ≠ 0`. -/
theorem mul_invCandidate {x : AugmentedQuaternion} (hx : x.quat ≠ 0) : x * x.invCandidate = 1 := by
  have hinv : rotTransposeAct x.quat⁻¹ x.trans =
      (Quaternion.normSq x.quat ^ 2)⁻¹ • rotAct x.quat x.trans := by
    rw [Quaternion.inv_def, rotTransposeAct_def, QuaternionAlgebra.star_smul, star_star,
      ← rotAct_def, ← Quaternion.coe_mul_eq_smul, rotAct_mul, rotAct_coe, inv_pow]
  ext1 <;> simp [mul_inv_cancel₀ hx, hinv]

/-- Left inverse identity `x.invCandidate * x = 1` when `x.quat ≠ 0`. -/
theorem invCandidate_mul {x : AugmentedQuaternion} (hx : x.quat ≠ 0) : x.invCandidate * x = 1 := by
  have hns : Quaternion.normSq x.quat ^ 2 ≠ 0 := pow_ne_zero 2 (mt Quaternion.normSq_eq_zero.mp hx)
  ext1
  · simp [inv_mul_cancel₀ hx]
  · simp only [mul_trans, invCandidate_trans, neg_smul, rotTransposeAct_neg, rotTransposeAct_smul,
      rotTransposeAct_rotAct, smul_smul, inv_mul_cancel₀ hns, one_smul, add_neg_cancel, one_trans]

/-- Explicit unit in `AugmentedQuaternionˣ` constructed from `hx : x.quat ≠ 0`. -/
noncomputable def unitOfQuatNeZero {x : AugmentedQuaternion} (hx : x.quat ≠ 0) :
    AugmentedQuaternionˣ := ⟨x, x.invCandidate, mul_invCandidate hx, invCandidate_mul hx⟩
/-- Underlying value of `unitOfQuatNeZero hx` is `x`. -/
@[simp, grind =] theorem val_unitOfQuatNeZero {x : AugmentedQuaternion} (hx : x.quat ≠ 0) :
    (unitOfQuatNeZero hx : AugmentedQuaternion) = x := by rfl
/-- Underlying inverse of `unitOfQuatNeZero hx` is `x.invCandidate`. -/
theorem val_inv_unitOfQuatNeZero {x : AugmentedQuaternion} (hx : x.quat ≠ 0) :
    (↑(unitOfQuatNeZero hx)⁻¹ : AugmentedQuaternion) = x.invCandidate := by rfl

/-- An augmented quaternion `x` is invertible iff its quaternion part `x.quat` is invertible. -/
theorem isUnit_iff_isUnit_quat (x : AugmentedQuaternion) : IsUnit x ↔ IsUnit x.quat :=
  ⟨fun ⟨u, hu⟩ ↦ hu ▸ ⟨⟨u.val.quat, u.inv.quat, congrArg quat u.val_inv, congrArg quat u.inv_val⟩,
    rfl⟩, fun hq ↦ ⟨unitOfQuatNeZero hq.ne_zero, rfl⟩⟩
/-- An augmented quaternion `x` is invertible if and only if `x.quat ≠ 0`. -/
theorem isUnit_iff_quat_ne_zero (x : AugmentedQuaternion) : IsUnit x ↔ x.quat ≠ 0 := by
  rw [isUnit_iff_isUnit_quat, isUnit_iff_ne_zero]
/-- An augmented quaternion `x` is invertible if and only if `0 < Quaternion.normSq x.quat`. -/
theorem isUnit_iff_normSq_pos (x : AugmentedQuaternion) :
    IsUnit x ↔ 0 < Quaternion.normSq x.quat := by
  rw [isUnit_iff_quat_ne_zero]; refine ⟨fun hx ↦ lt_of_le_of_ne Quaternion.normSq_nonneg
    (Ne.symm (mt Quaternion.normSq_eq_zero.mp hx)), fun hpos h0 ↦ ?_⟩
  rw [h0, map_zero] at hpos; exact lt_irrefl 0 hpos

/-- Uniqueness and exact characterization of the two-sided inverse in `AugmentedQuaternion`. -/
theorem mul_eq_one_and_eq_invCandidate_iff (x y : AugmentedQuaternion) :
    y * x = 1 ∧ x * y = 1 ↔ x.quat ≠ 0 ∧ y = x.invCandidate := by
  refine ⟨fun ⟨hyx, hxy⟩ ↦ ?_, fun ⟨hx, hy⟩ ↦ hy ▸ ⟨invCandidate_mul hx, mul_invCandidate hx⟩⟩
  have hx : x.quat ≠ 0 := fun h0 ↦ by have h1 := congrArg quat hxy; simp [h0] at h1
  exact ⟨hx, by rw [← AugmentedQuaternion.mul_one y, ← mul_invCandidate hx,
    ← AugmentedQuaternion.mul_assoc, hyx, AugmentedQuaternion.one_mul]⟩

/-- For any unit `u : AugmentedQuaternionˣ`, its inverse equals `u.val.invCandidate`. -/
@[simp, grind =] theorem val_inv_eq_invCandidate (u : AugmentedQuaternionˣ) :
    (↑u⁻¹ : AugmentedQuaternion) = u.val.invCandidate :=
  ((mul_eq_one_and_eq_invCandidate_iff u.val u.inv).mp ⟨u.inv_val, u.val_inv⟩).2

/-- Conjugate-inverse polynomial map `x ↦ [p*, -R(p) t]` on `AugmentedQuaternion`. -/
noncomputable def conjInv (x : AugmentedQuaternion) : AugmentedQuaternion :=
  ⟨star x.quat, -rotAct x.quat x.trans⟩
/-- Explicit definition of `AugmentedQuaternion.conjInv`. -/
theorem conjInv_def (x : AugmentedQuaternion) : conjInv x = ⟨star x.quat, -rotAct x.quat x.trans⟩ :=
  by rfl
/-- Quaternion component `star x.quat` of `x.conjInv`. -/
@[simp, grind =] theorem conjInv_quat (x : AugmentedQuaternion) : x.conjInv.quat = star x.quat := by
  rw [conjInv_def]
/-- Translation component `-R(x.quat) x.trans` of `x.conjInv`. -/
@[simp, grind =] theorem conjInv_trans (x : AugmentedQuaternion) :
    x.conjInv.trans = -rotAct x.quat x.trans := by rw [conjInv_def]

private noncomputable def cleFinSeven : AugmentedQuaternion ≃L[ℝ] (Fin 7 → ℝ) :=
  have : FiniteDimensional ℝ AugmentedQuaternion :=
    FiniteDimensional.of_finrank_pos (by rw [finrank_eq_seven]; norm_num)
  linearEquivFinSeven.toContinuousLinearEquiv

private theorem contDiff_coord (i : Fin 7) :
    ContDiff ℝ ω (fun x : AugmentedQuaternion ↦ linearEquivFinSeven x i) :=
  (ContinuousLinearMap.proj (R := ℝ) i).contDiff.comp cleFinSeven.contDiff

private theorem contDiff_parts {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → AugmentedQuaternion} (hf : ContDiff ℝ ω f) :
    ContDiff ℝ ω (fun x ↦ (f x).quat.re) ∧ ContDiff ℝ ω (fun x ↦ (f x).quat.imI) ∧
      ContDiff ℝ ω (fun x ↦ (f x).quat.imJ) ∧ ContDiff ℝ ω (fun x ↦ (f x).quat.imK) ∧
      ∀ k : Fin 3, ContDiff ℝ ω (fun x ↦ (f x).trans k) :=
  ⟨(contDiff_coord 0).comp hf, (contDiff_coord 1).comp hf, (contDiff_coord 2).comp hf,
    (contDiff_coord 3).comp hf, fun k ↦ by
      fin_cases k; exacts [(contDiff_coord 4).comp hf, (contDiff_coord 5).comp hf,
        (contDiff_coord 6).comp hf]⟩

private theorem contDiff_rotAct_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : E → ℍ[ℝ]} {t : E → EuclideanSpace ℝ (Fin 3)}
    (hre : ContDiff ℝ ω (fun x ↦ (q x).re)) (hI : ContDiff ℝ ω (fun x ↦ (q x).imI))
    (hJ : ContDiff ℝ ω (fun x ↦ (q x).imJ)) (hK : ContDiff ℝ ω (fun x ↦ (q x).imK))
    (ht : ∀ k : Fin 3, ContDiff ℝ ω (fun x ↦ t x k)) (i : Fin 3) :
    ContDiff ℝ ω (fun x ↦ rotAct (q x) (t x) i) := by
  have f0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
  have f1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
  have f2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
  have hR : ∀ j : Fin 3, ContDiff ℝ ω (fun x ↦ Quaternion.rotMatrix (q x) i j) := fun j ↦ by
    fin_cases i <;> fin_cases j
    exacts [by simp_rw [f0, Quaternion.rotMatrix_zero_zero]; fun_prop,
      by simp_rw [f0, f1, Quaternion.rotMatrix_zero_one]; fun_prop,
      by simp_rw [f0, f2, Quaternion.rotMatrix_zero_two]; fun_prop,
      by simp_rw [f1, f0, Quaternion.rotMatrix_one_zero]; fun_prop,
      by simp_rw [f1, Quaternion.rotMatrix_one_one]; fun_prop,
      by simp_rw [f1, f2, Quaternion.rotMatrix_one_two]; fun_prop,
      by simp_rw [f2, f0, Quaternion.rotMatrix_two_zero]; fun_prop,
      by simp_rw [f2, f1, Quaternion.rotMatrix_two_one]; fun_prop,
      by simp_rw [f2, Quaternion.rotMatrix_two_two]; fun_prop]
  rw [show (fun x ↦ rotAct (q x) (t x) i) = fun x ↦ Quaternion.rotMatrix (q x) i 0 * t x 0 +
      Quaternion.rotMatrix (q x) i 1 * t x 1 + Quaternion.rotMatrix (q x) i 2 * t x 2 by
    ext x; rw [ofLp_rotAct, Matrix.mulVec, dotProduct, Fin.sum_univ_three]]
  exact (((hR 0).mul (ht 0)).add ((hR 1).mul (ht 1))).add ((hR 2).mul (ht 2))

/-- Multiplication `(x, y) ↦ x * y` on `AugmentedQuaternion` is real-analytic (`ContDiff ℝ ω`). -/
theorem contDiff_omega_mul :
    ContDiff ℝ ω (fun p : AugmentedQuaternion × AugmentedQuaternion ↦ p.1 * p.2) := by
  let P := AugmentedQuaternion × AugmentedQuaternion
  rcases contDiff_parts (contDiff_fst (E := AugmentedQuaternion) (F := AugmentedQuaternion)) with
    ⟨h1re, h1I, h1J, h1K, h1t⟩
  rcases contDiff_parts (contDiff_snd (E := AugmentedQuaternion) (F := AugmentedQuaternion)) with
    ⟨h2re, h2I, h2J, h2K, h2t⟩
  have hrot : ∀ j : Fin 3, ContDiff ℝ ω (fun p : P ↦ rotTransposeAct p.2.quat p.1.trans j) :=
    fun j ↦ by
      simp only [← rotAct_star]
      exact contDiff_rotAct_apply
        (by simpa only [QuaternionAlgebra.re_star, zero_mul, add_zero] using h2re)
        h2I.neg h2J.neg h2K.neg h1t j
  rw [← cleFinSeven.comp_contDiff_iff, contDiff_pi]; intro i
  change ContDiff ℝ ω (fun p : P ↦ linearEquivFinSeven (p.1 * p.2) i); fin_cases i
  exacts [by change ContDiff ℝ ω (fun p : P ↦ (p.1 * p.2).quat.re)
             simp only [mul_quat, QuaternionAlgebra.re_mul, zero_mul, add_zero]; fun_prop,
    by change ContDiff ℝ ω (fun p : P ↦ (p.1 * p.2).quat.imI)
       simp only [mul_quat, QuaternionAlgebra.imI_mul, zero_mul, add_zero]; fun_prop,
    by change ContDiff ℝ ω (fun p : P ↦ (p.1 * p.2).quat.imJ)
       simp only [mul_quat, QuaternionAlgebra.imJ_mul]; fun_prop,
    by change ContDiff ℝ ω (fun p : P ↦ (p.1 * p.2).quat.imK)
       simp only [mul_quat, QuaternionAlgebra.imK_mul]; fun_prop,
    (h2t 0).add (hrot 0), (h2t 1).add (hrot 1), (h2t 2).add (hrot 2)]

/-- Multiplication `(x, y) ↦ x * y` on `AugmentedQuaternion` is smooth (`ContDiff ℝ ∞`). -/
theorem contDiff_infty_mul :
    ContDiff ℝ ∞ (fun p : AugmentedQuaternion × AugmentedQuaternion ↦ p.1 * p.2) :=
  contDiff_omega_mul.of_le le_top

/-- The conjugate-inverse map `conjInv` on `AugmentedQuaternion` is real-analytic. -/
theorem contDiff_omega_conjInv : ContDiff ℝ ω conjInv := by
  rcases contDiff_parts (contDiff_fun_id (E := AugmentedQuaternion)) with ⟨hre, hI, hJ, hK, ht⟩
  have hrot := contDiff_rotAct_apply hre hI hJ hK ht
  rw [← cleFinSeven.comp_contDiff_iff, contDiff_pi]; intro i
  change ContDiff ℝ ω (fun x : AugmentedQuaternion ↦ linearEquivFinSeven x.conjInv i)
  simp only [conjInv_def]; fin_cases i
  exacts [by change ContDiff ℝ ω (fun x : AugmentedQuaternion ↦ (star x.quat).re)
             simpa only [QuaternionAlgebra.re_star, zero_mul, add_zero] using hre,
    hI.neg, hJ.neg, hK.neg, (hrot 0).neg, (hrot 1).neg, (hrot 2).neg]

/-- The conjugate-inverse map `conjInv` on `AugmentedQuaternion` is smooth (`ContDiff ℝ ∞`). -/
theorem contDiff_infty_conjInv : ContDiff ℝ ∞ conjInv := contDiff_omega_conjInv.of_le le_top

end AugmentedQuaternion

namespace AugmentedUnitQuaternion

/-- Identity element `1 = [1, 0]` of `AugmentedUnitQuaternion`. -/
instance instOne : One AugmentedUnitQuaternion := ⟨⟨1, 0, Quaternion.normSq.map_one⟩⟩
/-- Multiplication `x * y = [p * q, u + R(q)ᵀ t]` on `AugmentedUnitQuaternion`. -/
noncomputable instance instMul : Mul AugmentedUnitQuaternion :=
  ⟨fun x y ↦ ⟨x.quat * y.quat, y.trans + AugmentedQuaternion.rotTransposeAct y.quat x.trans,
    by rw [Quaternion.normSq.map_mul, x.normSq_eq, y.normSq_eq, mul_one]⟩⟩
/-- Inverse `x⁻¹ = [p*, -R(p) t]` on `AugmentedUnitQuaternion`. -/
noncomputable instance instInv : Inv AugmentedUnitQuaternion :=
  ⟨fun x ↦ ⟨star x.quat, -AugmentedQuaternion.rotAct x.quat x.trans,
    by rw [Quaternion.normSq_star, x.normSq_eq]⟩⟩
/-- Division `x / y = x * y⁻¹` on `AugmentedUnitQuaternion`. -/
noncomputable instance instDiv : Div AugmentedUnitQuaternion := ⟨fun x y ↦ x * y⁻¹⟩

/-- Explicit formula for `1 : AugmentedUnitQuaternion`. -/
theorem one_def : (1 : AugmentedUnitQuaternion) = ⟨1, 0, Quaternion.normSq.map_one⟩ := by rfl
/-- Explicit formula for `x * y` on `AugmentedUnitQuaternion`. -/
theorem mul_def (x y : AugmentedUnitQuaternion) :
    x * y = ⟨x.quat * y.quat, y.trans + AugmentedQuaternion.rotTransposeAct y.quat x.trans,
      by rw [Quaternion.normSq.map_mul, x.normSq_eq, y.normSq_eq, mul_one]⟩ := by rfl
/-- Explicit formula for `x⁻¹` on `AugmentedUnitQuaternion`. -/
theorem inv_def (x : AugmentedUnitQuaternion) :
    x⁻¹ = ⟨star x.quat, -AugmentedQuaternion.rotAct x.quat x.trans,
      by rw [Quaternion.normSq_star, x.normSq_eq]⟩ := by rfl

/-- Quaternion component of `1 : AugmentedUnitQuaternion`. -/
@[simp, grind =] theorem one_quat : (1 : AugmentedUnitQuaternion).quat = 1 := by rw [one_def]
/-- Translation component of `1 : AugmentedUnitQuaternion`. -/
@[simp, grind =] theorem one_trans : (1 : AugmentedUnitQuaternion).trans = 0 := by rw [one_def]
/-- Quaternion component of `x * y` in `AugmentedUnitQuaternion`. -/
@[simp, grind =] theorem mul_quat (x y : AugmentedUnitQuaternion) :
    (x * y).quat = x.quat * y.quat := by rw [mul_def]
/-- Translation component of `x * y` in `AugmentedUnitQuaternion`. -/
@[simp, grind =] theorem mul_trans (x y : AugmentedUnitQuaternion) :
    (x * y).trans = y.trans + AugmentedQuaternion.rotTransposeAct y.quat x.trans := by rw [mul_def]
/-- Quaternion component `star x.quat` of `x⁻¹` in `AugmentedUnitQuaternion`. -/
@[simp, grind =] theorem inv_quat (x : AugmentedUnitQuaternion) : x⁻¹.quat = star x.quat := by
  rw [inv_def]
/-- Translation component `-R(x.quat) x.trans` of `x⁻¹` in `AugmentedUnitQuaternion`. -/
@[simp, grind =] theorem inv_trans (x : AugmentedUnitQuaternion) :
    x⁻¹.trans = -AugmentedQuaternion.rotAct x.quat x.trans := by rw [inv_def]

/-- Coercion to `AugmentedQuaternion` preserves `1`. -/
@[simp, grind =] theorem toAQ_one : ((1 : AugmentedUnitQuaternion) : AugmentedQuaternion) = 1 := by
  ext1 <;> simp
/-- Coercion to `AugmentedQuaternion` preserves multiplication. -/
@[simp, grind =] theorem toAQ_mul (x y : AugmentedUnitQuaternion) :
    ((x * y : AugmentedUnitQuaternion) : AugmentedQuaternion) =
      (x : AugmentedQuaternion) * (y : AugmentedQuaternion) := by ext1 <;> simp
/-- Coercion of `x⁻¹` to `AugmentedQuaternion` equals `conjInv x`. -/
@[simp, grind =] theorem toAQ_inv (x : AugmentedUnitQuaternion) :
    ((x⁻¹ : AugmentedUnitQuaternion) : AugmentedQuaternion) =
      (x : AugmentedQuaternion).conjInv := by ext1 <;> simp
/-- On `AugmentedUnitQuaternion`, `x⁻¹` agrees with `invCandidate` in `AugmentedQuaternion`. -/
theorem toAQ_inv_eq_invCandidate (x : AugmentedUnitQuaternion) :
    ((x⁻¹ : AugmentedUnitQuaternion) : AugmentedQuaternion) =
      (x : AugmentedQuaternion).invCandidate := by ext1 <;> simp [Quaternion.inv_def, x.normSq_eq]

/-- Group structure on `AugmentedUnitQuaternion`. -/
noncomputable instance instGroup : Group AugmentedUnitQuaternion where
  mul_assoc x y z := toAQ_injective (by simp [AugmentedQuaternion.mul_assoc])
  one_mul x := toAQ_injective (by simp)
  mul_one x := toAQ_injective (by simp)
  div_eq_mul_inv _ _ := rfl
  inv_mul_cancel x := toAQ_injective <| by
    have hx : (x : AugmentedQuaternion).quat ≠ 0 := fun h0 ↦ by
      have hn := x.normSq_eq; rw [toAQ_quat] at h0; rw [h0, map_zero] at hn; norm_num at hn
    rw [toAQ_mul, toAQ_inv_eq_invCandidate, toAQ_one, AugmentedQuaternion.invCandidate_mul hx]

/-- Coercion `toAQ` packaged as a monoid homomorphism into `AugmentedQuaternion`. -/
def toAQMonoidHom : AugmentedUnitQuaternion →* AugmentedQuaternion := ⟨⟨toAQ, toAQ_one⟩, toAQ_mul⟩
/-- Evaluation formula for `AugmentedUnitQuaternion.toAQMonoidHom`. -/
@[simp, grind =] theorem toAQMonoidHom_apply (x : AugmentedUnitQuaternion) :
    toAQMonoidHom x = (x : AugmentedQuaternion) := by rfl

/-- Explicit group isomorphism `x = [p, t] ↦ [p; (1 / 2) p t]` onto `unitary ℍ[ℝ[ε]]`. -/
noncomputable def toUnitaryDualQuat : AugmentedUnitQuaternion ≃* unitary ℍ[ℝ[ε]] where
  toFun x := ⟨Quaternion.dualNumberEquiv.symm
      (inl x.quat + inr ((1 / 2 : ℝ) • (x.quat * Quaternion.ofVec x.trans))), by
    rw [mem_unitary_dualQuat_iff_normSq_and_orthogonality, AlgEquiv.apply_symm_apply]
    simp only [fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl, snd_inr, zero_add]
    exact ⟨x.normSq_eq, by rw [QuaternionAlgebra.star_smul, star_mul, Quaternion.star_ofVec,
      neg_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_neg, mul_assoc, smul_neg,
      neg_add_cancel]⟩⟩
  invFun q := ⟨(Quaternion.dualNumberEquiv q.val).fst,
    (2 : ℝ) • (star (Quaternion.dualNumberEquiv q.val).fst *
      (Quaternion.dualNumberEquiv q.val).snd).vecPart,
    ((mem_unitary_dualQuat_iff_normSq_and_orthogonality q.val).mp q.prop).1⟩
  left_inv x := by
    have hp1 : star x.quat * x.quat = 1 := by
      rw [Quaternion.star_mul_self, x.normSq_eq, Quaternion.coe_one]
    ext1 <;> dsimp only <;> rw [AlgEquiv.apply_symm_apply]
    · simp
    · simp only [fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl, snd_inr, zero_add,
        Algebra.mul_smul_comm, ← mul_assoc, hp1, one_mul, Quaternion.vecPart_smul,
        Quaternion.vecPart_ofVec, smul_smul]; norm_num
  right_inv q := by
    apply Subtype.ext; apply Quaternion.dualNumberEquiv.injective
    rcases (mem_unitary_dualQuat_iff_normSq_and_orthogonality q.val).mp q.prop with ⟨hq1, horth⟩
    let p := (Quaternion.dualNumberEquiv q.val).fst
    let d := (Quaternion.dualNumberEquiv q.val).snd
    have hre0 : (star p * d).re = 0 := by
      have hcomm := QuaternionAlgebra.re_mul_comm (-1) (-1) (star p) d
      have horth_re := congrArg QuaternionAlgebra.re horth
      rw [show p * star d = star (d * star p) by simp] at horth_re
      simp only [QuaternionAlgebra.re_add, QuaternionAlgebra.re_star, QuaternionAlgebra.re_zero,
        zero_mul, add_zero] at horth_re; linarith
    have hof : Quaternion.ofVec (star p * d).vecPart = star p * d := (Quaternion.ofVec_def _).trans
      ((congrArg (Quaternion.mkVec · (star p * d).vecPart) hre0.symm).trans
        (Quaternion.mkVec_re_vecPart _))
    rw [AlgEquiv.apply_symm_apply]; ext1
    · simp
    · simp only [snd_add, snd_inl, snd_inr, zero_add, Quaternion.ofVec_smul,
        Algebra.mul_smul_comm, smul_smul]
      rw [show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
      change p * Quaternion.ofVec (star p * d).vecPart = d
      rw [hof, ← mul_assoc, Quaternion.self_mul_star, hq1, Quaternion.coe_one, one_mul]
  map_mul' x y := by
    apply Subtype.ext; apply Quaternion.dualNumberEquiv.injective
    have hy1 : y.quat * star y.quat = 1 := by
      rw [Quaternion.self_mul_star, y.normSq_eq, Quaternion.coe_one]
    have hval : ∀ a b : unitary ℍ[ℝ[ε]], (a * b).val = a.val * b.val := fun _ _ ↦ rfl
    rw [hval, map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply,
      AlgEquiv.apply_symm_apply]; ext1
    · simp
    · simp only [DualNumber.snd_mul, fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl,
        snd_inr, zero_add, mul_quat, mul_trans, Quaternion.ofVec_add,
        ← ofVec_rotTransposeAct_eq_conj, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_add]
      congr 1; rw [mul_add]; simp only [mul_assoc]
      rw [show y.quat * (star y.quat * (Quaternion.ofVec x.trans * y.quat)) =
        (y.quat * star y.quat) * (Quaternion.ofVec x.trans * y.quat) by rw [mul_assoc], hy1,
        one_mul]

/-- Explicit forward formula for `AugmentedUnitQuaternion.toUnitaryDualQuat`. -/
theorem toUnitaryDualQuat_val_def (x : AugmentedUnitQuaternion) :
    (toUnitaryDualQuat x : ℍ[ℝ[ε]]) = Quaternion.dualNumberEquiv.symm
      (inl x.quat + inr ((1 / 2 : ℝ) • (x.quat * Quaternion.ofVec x.trans))) := by rfl
/-- Dual-number expansion `[p; (1 / 2) p t]` of `toUnitaryDualQuat x`. -/
theorem dualNumberEquiv_toUnitaryDualQuat (x : AugmentedUnitQuaternion) :
    Quaternion.dualNumberEquiv (toUnitaryDualQuat x).val =
      inl x.quat + inr ((1 / 2 : ℝ) • (x.quat * Quaternion.ofVec x.trans)) := by
  rw [toUnitaryDualQuat_val_def, AlgEquiv.apply_symm_apply]
/-- Standard quaternion part `x.quat` of `toUnitaryDualQuat x`. -/
@[simp, grind =] theorem fst_dualNumberEquiv_toUnitaryDualQuat (x : AugmentedUnitQuaternion) :
    (Quaternion.dualNumberEquiv (toUnitaryDualQuat x).val).fst = x.quat := by
  simp [dualNumberEquiv_toUnitaryDualQuat]
/-- Dual quaternion part `(1 / 2) • (x.quat * ofVec x.trans)` of `toUnitaryDualQuat x`. -/
@[simp, grind =] theorem snd_dualNumberEquiv_toUnitaryDualQuat (x : AugmentedUnitQuaternion) :
    (Quaternion.dualNumberEquiv (toUnitaryDualQuat x).val).snd =
      (1 / 2 : ℝ) • (x.quat * Quaternion.ofVec x.trans) := by
  simp [dualNumberEquiv_toUnitaryDualQuat]
/-- Quaternion part of `toUnitaryDualQuat.symm q`. -/
@[simp, grind =] theorem quat_toUnitaryDualQuat_symm (q : unitary ℍ[ℝ[ε]]) :
    (toUnitaryDualQuat.symm q).quat = (Quaternion.dualNumberEquiv q.val).fst := by rfl
/-- Translation part of `toUnitaryDualQuat.symm q`. -/
@[simp, grind =] theorem trans_toUnitaryDualQuat_symm (q : unitary ℍ[ℝ[ε]]) :
    (toUnitaryDualQuat.symm q).trans = (2 : ℝ) • (star (Quaternion.dualNumberEquiv q.val).fst *
      (Quaternion.dualNumberEquiv q.val).snd).vecPart := by rfl

private noncomputable def rotLIE (x : AugmentedUnitQuaternion) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearIsometryEquiv.ofBounds
    ⟨⟨⟨AugmentedQuaternion.rotAct x.quat, AugmentedQuaternion.rotAct_add x.quat⟩,
        fun c v ↦ AugmentedQuaternion.rotAct_smul x.quat c v⟩,
      AugmentedQuaternion.rotTransposeAct x.quat,
      AugmentedQuaternion.rotTransposeAct_rotAct_of_normSq_eq_one x.normSq_eq,
      AugmentedQuaternion.rotAct_rotTransposeAct_of_normSq_eq_one x.normSq_eq⟩
    (fun v ↦ by rw [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      AugmentedQuaternion.rotAct_def, Quaternion.norm_rotateVec x.normSq_eq])
    (fun v ↦ by rw [LinearEquiv.coe_symm_mk, AugmentedQuaternion.rotTransposeAct_def,
      Quaternion.norm_rotateVec ((Quaternion.normSq_star x.quat).trans x.normSq_eq)])

@[simp] private theorem rotLIE_apply (x : AugmentedUnitQuaternion) (v : EuclideanSpace ℝ (Fin 3)) :
    rotLIE x v = AugmentedQuaternion.rotAct x.quat v := rfl

/-- Rigid 3D Euclidean movement action `v ↦ R(p) (v + t)` of `x = [p, t] ∈ 𝔸𝕌`. -/
noncomputable def rigidMove :
    AugmentedUnitQuaternion →* (EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3)) where
  toFun x := (AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 3)) x.trans).trans
    (rotLIE x).toAffineIsometryEquiv
  map_one' := by apply AffineIsometryEquiv.ext; intro v; simp
  map_mul' x y := by
    apply AffineIsometryEquiv.ext; intro v
    simp only [AffineIsometryEquiv.coe_trans, AffineIsometryEquiv.coe_mul, Function.comp_apply,
      AffineIsometryEquiv.coe_constVAdd, LinearIsometryEquiv.coe_toAffineIsometryEquiv,
      rotLIE_apply, vadd_eq_add, mul_quat, mul_trans, AugmentedQuaternion.rotAct_mul,
      AugmentedQuaternion.rotAct_add,
      AugmentedQuaternion.rotAct_rotTransposeAct_of_normSq_eq_one y.normSq_eq]; abel_nf
/-- Evaluation formula `(rigidMove x) v = R(x.quat) (v + x.trans)` on `ℝ³`. -/
@[simp, grind =] theorem rigidMove_apply (x : AugmentedUnitQuaternion)
    (v : EuclideanSpace ℝ (Fin 3)) :
    rigidMove x v = AugmentedQuaternion.rotAct x.quat (v + x.trans) := by
  change AugmentedQuaternion.rotAct x.quat (x.trans + v) = _; rw [add_comm]
/-- Combined 3D rigid movement theorem: `(x * y)` represents `y` succeeded by `x`. -/
theorem rigidMove_mul_apply (x y : AugmentedUnitQuaternion) (v : EuclideanSpace ℝ (Fin 3)) :
    rigidMove (x * y) v = rigidMove x (rigidMove y v) := by
  rw [map_mul, AffineIsometryEquiv.coe_mul, Function.comp_apply]

/-- Canonical pure-quaternion embedding `v ↦ ⟨ofVec v, re_ofVec v⟩` into `ker reₗ`. -/
noncomputable def pureQuatOfVec (v : EuclideanSpace ℝ (Fin 3)) :
    LinearMap.ker (QuaternionAlgebra.reₗ (-1 : ℝ) 0 (-1)) :=
  ⟨Quaternion.ofVec v, Quaternion.re_ofVec v⟩
/-- Underlying quaternion value of `pureQuatOfVec v`. -/
@[simp, grind =] theorem coe_pureQuatOfVec (v : EuclideanSpace ℝ (Fin 3)) :
    (pureQuatOfVec v : ℍ[ℝ]) = Quaternion.ofVec v := by rfl

/-- Unitary dual quaternion in `unitary ℍ[ℝ[ε],inl (-1),0,inl (-1)]` induced by `x ∈ 𝔸𝕌`. -/
noncomputable def toUnitaryDualQuatTwoParams (x : AugmentedUnitQuaternion) :
    unitary ℍ[ℝ[ε],inl (-1 : ℝ),0,inl (-1 : ℝ)] :=
  ⟨(QuaternionAlgebra.dualNumberEquivTwoParams (-1 : ℝ) (-1)).symm
      (Quaternion.dualNumberEquiv (toUnitaryDualQuat x).val), by
    rw [QuaternionAlgebra.mem_unitary_dualQuaternionTwoParams_iff, AlgEquiv.apply_symm_apply,
      fst_dualNumberEquiv_toUnitaryDualQuat, snd_dualNumberEquiv_toUnitaryDualQuat]
    refine ⟨(QuaternionAlgebra.mem_unitary_iff_normForm_eq_one (-1) 0 (-1) _).mpr
      ((Quaternion.normSq_eq_normForm x.quat).symm.trans x.normSq_eq), ?_⟩
    rw [QuaternionAlgebra.polar_normForm_eq_reducedTrace_mul_star,
      QuaternionAlgebra.reducedTrace_zero_middle, QuaternionAlgebra.star_smul, star_mul,
      Quaternion.star_ofVec, neg_mul, Algebra.mul_smul_comm, mul_neg, ← mul_assoc, smul_neg,
      QuaternionAlgebra.re_neg, QuaternionAlgebra.re_smul,
      re_mul_mul_star_eq_zero (Quaternion.re_ofVec x.trans), smul_zero, neg_zero, mul_zero]⟩

/-- Exact agreement between `rigidMove x` on `ℝ³` and `QuaternionAlgebra.screwAct` on `ker reₗ`. -/
theorem screwAct_toUnitaryDualQuatTwoParams (x : AugmentedUnitQuaternion)
    (v : EuclideanSpace ℝ (Fin 3)) :
    QuaternionAlgebra.screwAct (-1 : ℝ) (-1) (toUnitaryDualQuatTwoParams x) (pureQuatOfVec v) =
      pureQuatOfVec (rigidMove x v) := by
  apply Subtype.ext
  have hd := (QuaternionAlgebra.dualNumberEquivTwoParams (-1 : ℝ) (-1)).apply_symm_apply
    (Quaternion.dualNumberEquiv (toUnitaryDualQuat x).val)
  change (QuaternionAlgebra.screwAct (-1 : ℝ) (-1) (toUnitaryDualQuatTwoParams x)
    (pureQuatOfVec v) : ℍ[ℝ]) = Quaternion.ofVec (rigidMove x v)
  rw [QuaternionAlgebra.coe_screwAct, QuaternionAlgebra.coe_screwTranslation,
    show QuaternionAlgebra.dualNumberEquivTwoParams (-1 : ℝ) (-1)
      (toUnitaryDualQuatTwoParams x).val =
      Quaternion.dualNumberEquiv (toUnitaryDualQuat x).val from hd,
    fst_dualNumberEquiv_toUnitaryDualQuat, snd_dualNumberEquiv_toUnitaryDualQuat,
    coe_pureQuatOfVec, rigidMove_apply, AugmentedQuaternion.rotAct_add, Quaternion.ofVec_add,
    ofVec_rotAct_eq_conj, ofVec_rotAct_eq_conj]
  congr 1; rw [QuaternionAlgebra.star_smul, star_mul, Quaternion.star_ofVec, neg_mul,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_assoc, mul_neg, smul_neg, sub_neg_eq_add,
    ← add_smul]; norm_num

/-- Pure rotation `[p, 0] ∈ 𝔸𝕌` associated to a unit quaternion `p`. -/
def pureRot (p : ℍ[ℝ]) (hp : Quaternion.normSq p = 1) : AugmentedUnitQuaternion := ⟨p, 0, hp⟩
/-- Explicit definition of `AugmentedUnitQuaternion.pureRot`. -/
theorem pureRot_def (p : ℍ[ℝ]) (hp : Quaternion.normSq p = 1) : pureRot p hp = ⟨p, 0, hp⟩ := by rfl
/-- Quaternion part of `pureRot p hp`. -/
@[simp, grind =] theorem pureRot_quat (p : ℍ[ℝ]) (hp : Quaternion.normSq p = 1) :
    (pureRot p hp).quat = p := by rw [pureRot_def]
/-- Translation part of `pureRot p hp` is `0`. -/
@[simp, grind =] theorem pureRot_trans (p : ℍ[ℝ]) (hp : Quaternion.normSq p = 1) :
    (pureRot p hp).trans = 0 := by rw [pureRot_def]

/-- Pure translation `[1, t] ∈ 𝔸𝕌` associated to a 3D translation vector `t`. -/
def pureTrans (t : EuclideanSpace ℝ (Fin 3)) : AugmentedUnitQuaternion :=
  ⟨1, t, Quaternion.normSq.map_one⟩
/-- Explicit definition of `AugmentedUnitQuaternion.pureTrans`. -/
theorem pureTrans_def (t : EuclideanSpace ℝ (Fin 3)) :
    pureTrans t = ⟨1, t, Quaternion.normSq.map_one⟩ := by rfl
/-- Quaternion part of `pureTrans t` is `1`. -/
@[simp, grind =] theorem pureTrans_quat (t : EuclideanSpace ℝ (Fin 3)) :
    (pureTrans t).quat = 1 := by rw [pureTrans_def]
/-- Translation part of `pureTrans t`. -/
@[simp, grind =] theorem pureTrans_trans (t : EuclideanSpace ℝ (Fin 3)) :
    (pureTrans t).trans = t := by rw [pureTrans_def]
/-- Decomposition `x = [p, 0] * [1, t]` into a pure translation followed by a pure rotation. -/
theorem eq_pureRot_mul_pureTrans (x : AugmentedUnitQuaternion) :
    x = pureRot x.quat x.normSq_eq * pureTrans x.trans := by ext1 <;> simp
/-- Decomposition `x⁻¹ = [1, -t] * [p*, 0]` into pure inverse rotation then translation. -/
theorem inv_eq_pureTrans_neg_mul_pureRot_star (x : AugmentedUnitQuaternion) :
    x⁻¹ = pureTrans (-x.trans) *
      pureRot (star x.quat) ((Quaternion.normSq_star x.quat).trans x.normSq_eq) := by ext1 <;> simp

end AugmentedUnitQuaternion

namespace AugmentedVectorQuaternion

/-- `AugmentedVectorQuaternion` (`𝔸𝕍`) is closed under conjugation by units `u : 𝔸ˣ`. -/
theorem conj_mem (u : AugmentedQuaternionˣ) {y : AugmentedQuaternion}
    (hy : y ∈ AugmentedVectorQuaternion) : u.val * y * u.inv ∈ AugmentedVectorQuaternion := by
  rw [mem_iff] at hy ⊢; simp only [AugmentedQuaternion.mul_quat]
  have hinv : u.inv = u.val.invCandidate := AugmentedQuaternion.val_inv_eq_invCandidate u
  rw [hinv, AugmentedQuaternion.invCandidate_quat, Quaternion.inv_def, Algebra.mul_smul_comm,
    QuaternionAlgebra.re_smul, re_mul_mul_star_eq_zero hy, smul_zero]

/-- Conjugation `(x : 𝔸) * y * (x⁻¹ : 𝔸)` by `x ∈ 𝔸𝕌` preserves `AugmentedVectorQuaternion`. -/
theorem conj_auq_mem (x : AugmentedUnitQuaternion) {y : AugmentedQuaternion}
    (hy : y ∈ AugmentedVectorQuaternion) :
    (x : AugmentedQuaternion) * y * (x⁻¹ : AugmentedUnitQuaternion) ∈
      AugmentedVectorQuaternion := by
  have hx : (x : AugmentedQuaternion).quat ≠ 0 := fun h0 ↦ by
    have hn := x.normSq_eq; rw [AugmentedUnitQuaternion.toAQ_quat] at h0
    rw [h0, map_zero] at hn; norm_num at hn
  rw [AugmentedUnitQuaternion.toAQ_inv_eq_invCandidate]
  exact conj_mem (AugmentedQuaternion.unitOfQuatNeZero hx) hy

end AugmentedVectorQuaternion

namespace AugmentedUnitQuaternion

/-- Logarithm `ln x = [0, quatLogVec p, (1 / 2) t] ∈ 𝔸𝕍` of `x = [p, t] ∈ 𝔸𝕌`. -/
noncomputable def log (x : AugmentedUnitQuaternion) : AugmentedVectorQuaternion :=
  AugmentedVectorQuaternion.mk (quatLogVec x.quat) ((1 / 2 : ℝ) • x.trans)
/-- Explicit definition of `AugmentedUnitQuaternion.log`. -/
theorem log_def (x : AugmentedUnitQuaternion) :
    log x = AugmentedVectorQuaternion.mk (quatLogVec x.quat) ((1 / 2 : ℝ) • x.trans) := by rfl
/-- Underlying `AugmentedQuaternion` value of `x.log`. -/
theorem coe_log (x : AugmentedUnitQuaternion) :
    ((log x : AugmentedVectorQuaternion) : AugmentedQuaternion) =
      AugmentedQuaternion.ofParts 0 (quatLogVec x.quat) ((1 / 2 : ℝ) • x.trans) := by
  rw [log_def, AugmentedVectorQuaternion.coe_mk]
/-- Quaternion part `quatLog x.quat` of `(x.log : AugmentedQuaternion)`. -/
@[simp, grind =] theorem quat_coe_log (x : AugmentedUnitQuaternion) :
    ((log x : AugmentedVectorQuaternion) : AugmentedQuaternion).quat = quatLog x.quat := by
  rw [coe_log, AugmentedQuaternion.ofParts_quat, quatLog_def, Quaternion.ofVec_def]
/-- Translation part `(1 / 2) • x.trans` of `(x.log : AugmentedQuaternion)`. -/
@[simp, grind =] theorem trans_coe_log (x : AugmentedUnitQuaternion) :
    ((log x : AugmentedVectorQuaternion) : AugmentedQuaternion).trans = (1 / 2 : ℝ) • x.trans := by
  rw [coe_log, AugmentedQuaternion.ofParts_trans]
/-- Axis–angle evaluation `ln [cos (θ / 2), sin (θ / 2) l, t] = [0, (θ / 2) l, (1 / 2) t]`. -/
@[simp] theorem log_axisAngle {l t : EuclideanSpace ℝ (Fin 3)} (hl : ‖l‖ = 1)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ2pi : θ < 2 * Real.pi) :
    log ⟨Quaternion.axisAngleQuat l (θ / 2), t, Quaternion.normSq_axisAngleQuat hl (θ / 2)⟩ =
      AugmentedVectorQuaternion.mk ((θ / 2) • l) ((1 / 2 : ℝ) • t) := by
  rw [log_def]; congr 1; exact quatLogVec_axisAngleQuat hl (by linarith) (by linarith)

end AugmentedUnitQuaternion

end Papers.arxiv_2301_03174

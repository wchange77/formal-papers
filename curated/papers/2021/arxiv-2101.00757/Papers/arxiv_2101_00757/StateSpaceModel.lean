module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yarong Luo, Jianlang Hu, Chi Guo, "Kalman
   Filter from the Mutual Information Perspective", arXiv:2101.00757 (v1),
   https://arxiv.org/abs/2101.00757. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.GaussianSum
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2101_00757.SchurAndJoseph
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Discrete-Time Linear Gaussian State-Space Model and Joseph Error Covariance

This module formalizes the stochastic discrete-time linear state-space dynamics, uncorrelated
zero-mean Gaussian process and measurement noise assumptions, joint state-measurement Gaussian
law, and Joseph-form state estimation error covariance from Luo, Hu, and Guo, *Kalman Filter from
the Mutual Information Perspective* (`arXiv:2101.00757v1`, Section 2, equations
`(\ref{discrete_KF1})`–`(\ref{joint_PDF})`).

## Main declarations

* `noise_integral_eq_zero`, `noise_covMatrix_eq`, `noise_uncorrelated_of_indepFun`: zero-mean,
  covariance, and cross-uncorrelatedness of independent Gaussian noise vectors
  (`(\ref{discrete_noise_1})`–`(\ref{discrete_noise_3})`).
* `stateNext`, `hasLaw_stateNext`, `covMatrix_map_stateNext`: discrete-time state transition
  `X_k = Φ X_{k-1} + Γ W_{k-1}` and its propagated Gaussian law (`(\ref{discrete_KF1})`).
* `measurementVec`, `jointStateMeasurementCov`, `jointStateMeasurementMean`,
  `jointStateMeasurementGaussian`, `hasLaw_jointStateMeasurement`: linear measurement equation
  `Z_k = H X_k + V_k` and joint Gaussian law (`(\ref{discrete_KF2})`, `(\ref{joint_PDF})`).
* `josephCov_at_kalmanGain_eq_gaussianCondCov`: identification of
  `josephCov P H R (kalmanGain P H R)` with `Matrix.gaussianCondCov`.
* `innovationVec`, `stateEstimateUpdate`, `stateEstimationError`, `hasLaw_stateEstimationError`,
  `covMatrix_map_stateEstimationError`: linear measurement update (`(\ref{estimation_correction1})`)
  and exact Joseph-form covariance of the state estimation error (`(\ref{estimation_correction5})`).

## Source correspondence

* Equations `(\ref{discrete_KF1})`, `(\ref{discrete_KF2})`, `(\ref{discrete_noise_1})`,
  `(\ref{discrete_noise_2})`, `(\ref{discrete_noise_3})`, `(\ref{estimation_correction1})`,
  `(\ref{estimation_correction5})`, and `(\ref{joint_PDF})` in
  `ref.tex`.
-/

public section

open Matrix MeasureTheory ProbabilityTheory
open scoped MatrixOrder

namespace Papers.arxiv_2101_00757

private lemma hasLaw_comp_measurable {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {Prob : Measure Ω} {X : Ω → α} {μ : Measure α}
    (hX : HasLaw X μ Prob) {f : α → β} (hf : Measurable f) :
    HasLaw (fun ω ↦ f (X ω)) (μ.map f) Prob where
  aemeasurable := hf.comp_aemeasurable hX.aemeasurable
  map_eq := by
    change Prob.map (f ∘ X) = μ.map f
    rw [← AEMeasurable.map_map_of_aemeasurable hf.aemeasurable hX.aemeasurable, hX.map_eq]

section NoiseAndDynamics

variable {Ω : Type*} [MeasurableSpace Ω] {Prob : Measure Ω}

/-- A zero-mean Gaussian noise vector with covariance `Q` has Bochner expectation `0`
(`(\ref{discrete_noise_1})`, `(\ref{discrete_noise_2})`). -/
theorem noise_integral_eq_zero {ν : Type*} [Fintype ν] [DecidableEq ν]
    {W : Ω → EuclideanSpace ℝ ν} {Q : Matrix ν ν ℝ}
    (hW : HasLaw W (ProbabilityTheory.multivariateGaussian 0 Q) Prob) :
    ∫ ω, W ω ∂Prob = 0 :=
  TauCeti.Probability.integral_of_hasLaw_multivariateGaussian hW

/-- A zero-mean Gaussian noise vector with positive semidefinite covariance `Q` has law covariance
matrix `Q` (`(\ref{discrete_noise_1})`, `(\ref{discrete_noise_2})`). -/
theorem noise_covMatrix_eq {ν : Type*} [Fintype ν] [DecidableEq ν]
    {W : Ω → EuclideanSpace ℝ ν} {Q : Matrix ν ν ℝ} (hQ : Q.PosSemidef)
    (hW : HasLaw W (ProbabilityTheory.multivariateGaussian 0 Q) Prob) :
    TauCeti.covMatrix (Prob.map W) = Q := by
  rw [hW.map_eq, TauCeti.Probability.covMatrix_multivariateGaussian 0 hQ]

/-- Independent zero-mean Gaussian process and measurement noise vectors have zero coordinatewise
cross-covariance (`(\ref{discrete_noise_3})`). -/
theorem noise_uncorrelated_of_indepFun
    {ν κ : Type*} [Fintype ν] [Fintype κ] [DecidableEq ν] [DecidableEq κ]
    {W : Ω → EuclideanSpace ℝ ν} {V : Ω → EuclideanSpace ℝ κ}
    {Q : Matrix ν ν ℝ} {R : Matrix κ κ ℝ}
    (hW : HasLaw W (ProbabilityTheory.multivariateGaussian 0 Q) Prob)
    (hV : HasLaw V (ProbabilityTheory.multivariateGaussian 0 R) Prob)
    (hWV : IndepFun W V Prob) (i : ν) (j : κ) :
    cov[fun ω ↦ W ω i, fun ω ↦ V ω j; Prob] = 0 := by
  have hind : IndepFun (fun ω ↦ W ω i) (fun ω ↦ V ω j) Prob :=
    hWV.comp (by fun_prop : Measurable fun x : EuclideanSpace ℝ ν ↦ x i)
      (by fun_prop : Measurable fun y : EuclideanSpace ℝ κ ↦ y j)
  have hWi : MemLp (fun ω ↦ W ω i) 2 Prob := by
    have h1 : MemLp (fun x : EuclideanSpace ℝ ν ↦ x i) 2 (Prob.map W) := by
      rw [hW.map_eq]
      exact (EuclideanSpace.proj i : EuclideanSpace ℝ ν →L[ℝ] ℝ).lipschitzWith.comp_memLp (by simp)
        (IsGaussian.memLp_id (μ := ProbabilityTheory.multivariateGaussian 0 Q) 2 (by norm_num))
    exact h1.comp_of_map (by fun_prop)
  have hVj : MemLp (fun ω ↦ V ω j) 2 Prob := by
    have h2 : MemLp (fun y : EuclideanSpace ℝ κ ↦ y j) 2 (Prob.map V) := by
      rw [hV.map_eq]
      exact (EuclideanSpace.proj j : EuclideanSpace ℝ κ →L[ℝ] ℝ).lipschitzWith.comp_memLp (by simp)
        (IsGaussian.memLp_id (μ := ProbabilityTheory.multivariateGaussian 0 R) 2 (by norm_num))
    exact h2.comp_of_map (by fun_prop)
  exact hind.covariance_eq_zero hWi hVj

/-- White-noise Kronecker covariance structure `𝔼[W_k W_jᵀ] = Q_k δ_{kj}` for a sequence of
independent zero-mean Gaussian noise vectors (`(\ref{discrete_noise_1})`,
`(\ref{discrete_noise_2})`). -/
theorem noise_autocov_kronecker
    {ν : Type*} [Fintype ν] [DecidableEq ν]
    {W : ℕ → Ω → EuclideanSpace ℝ ν} {Q : ℕ → Matrix ν ν ℝ}
    (hQ : ∀ k, (Q k).PosSemidef)
    (hW : ∀ k, HasLaw (W k) (ProbabilityTheory.multivariateGaussian 0 (Q k)) Prob)
    (hind : iIndepFun W Prob) (k j : ℕ) (i i' : ν) :
    cov[fun ω ↦ W k ω i, fun ω ↦ W j ω i'; Prob] = if k = j then Q k i i' else 0 := by
  split_ifs with hkj
  · subst hkj
    have hcov := noise_covMatrix_eq (hQ k) (hW k)
    have h_eq : TauCeti.covMatrix (Prob.map (W k)) i i' =
        cov[fun z : EuclideanSpace ℝ ν ↦ z i, fun z : EuclideanSpace ℝ ν ↦ z i';
          Prob.map (W k)] :=
      TauCeti.covMatrix_apply (Prob.map (W k)) i i'
    have h_map : cov[fun z : EuclideanSpace ℝ ν ↦ z i, fun z : EuclideanSpace ℝ ν ↦ z i';
        Prob.map (W k)] = cov[fun ω ↦ W k ω i, fun ω ↦ W k ω i'; Prob] :=
      covariance_map (by fun_prop) (by fun_prop) (hW k).aemeasurable
    rw [← hcov, h_eq, h_map]
  · exact noise_uncorrelated_of_indepFun (hW k) (hW j) (hind.indepFun hkj) i i'

/-- One-step discrete-time state transition `X_k = Φ X_{k-1} + Γ W_{k-1}`
(`(\ref{discrete_KF1})`). -/
noncomputable def stateNext {ι ν : Type*} [Fintype ι] [Fintype ν] [DecidableEq ι] [DecidableEq ν]
    (Φ : Matrix ι ι ℝ) (Γ : Matrix ι ν ℝ)
    (X_prev : Ω → EuclideanSpace ℝ ι) (W : Ω → EuclideanSpace ℝ ν) (ω : Ω) :
    EuclideanSpace ℝ ι :=
  Φ.toEuclideanLin (X_prev ω) + Γ.toEuclideanLin (W ω)

omit [MeasurableSpace Ω] in
lemma stateNext_def {ι ν : Type*} [Fintype ι] [Fintype ν] [DecidableEq ι] [DecidableEq ν]
    (Φ : Matrix ι ι ℝ) (Γ : Matrix ι ν ℝ)
    (X_prev : Ω → EuclideanSpace ℝ ι) (W : Ω → EuclideanSpace ℝ ν) (ω : Ω) :
    stateNext Φ Γ X_prev W ω = Φ.toEuclideanLin (X_prev ω) + Γ.toEuclideanLin (W ω) := by
  unfold stateNext; rfl

/-- Gaussian state propagation (`(\ref{discrete_KF1})`): if `X_{k-1} ~ 𝒩(x_prev, Sprev)` and
`W_{k-1} ~ 𝒩(0, Q)` are independent, then `X_k = Φ X_{k-1} + Γ W_{k-1}` has law
`𝒩(Φ x_prev, Φ Sprev Φᵀ + Γ Q Γᵀ)`. -/
theorem hasLaw_stateNext {ι ν : Type*} [Fintype ι] [Fintype ν] [DecidableEq ι] [DecidableEq ν]
    (Φ : Matrix ι ι ℝ) (Γ : Matrix ι ν ℝ)
    {X_prev : Ω → EuclideanSpace ℝ ι} {W : Ω → EuclideanSpace ℝ ν}
    {x_prev : EuclideanSpace ℝ ι} {Sprev : Matrix ι ι ℝ} {Q : Matrix ν ν ℝ}
    (hSprev : Sprev.PosSemidef) (hQ : Q.PosSemidef)
    (hX : HasLaw X_prev (ProbabilityTheory.multivariateGaussian x_prev Sprev) Prob)
    (hW : HasLaw W (ProbabilityTheory.multivariateGaussian 0 Q) Prob)
    (hXW : IndepFun X_prev W Prob) :
    HasLaw (stateNext Φ Γ X_prev W)
      (ProbabilityTheory.multivariateGaussian (Φ.toEuclideanLin x_prev)
        (statePredictionCov Φ Sprev Γ Q)) Prob := by
  have h1 : HasLaw (fun ω ↦ Φ.toEuclideanLin (X_prev ω))
      (ProbabilityTheory.multivariateGaussian (Φ.toEuclideanLin x_prev) (Φ * Sprev * Φᵀ)) Prob := by
    have hm := hasLaw_comp_measurable hX
      (Φ.toEuclideanLin.continuous_of_finiteDimensional.measurable.add_const 0)
    rw [TauCeti.Probability.map_affine_multivariateGaussian x_prev hSprev Φ 0] at hm
    simpa only [add_zero] using hm
  have h2 : HasLaw (fun ω ↦ Γ.toEuclideanLin (W ω))
      (ProbabilityTheory.multivariateGaussian 0 (Γ * Q * Γᵀ)) Prob := by
    have hm := hasLaw_comp_measurable hW
      (Γ.toEuclideanLin.continuous_of_finiteDimensional.measurable.add_const 0)
    rw [TauCeti.Probability.map_affine_multivariateGaussian 0 hQ Γ 0] at hm
    simpa only [map_zero, add_zero] using hm
  have hind : IndepFun (fun ω ↦ Φ.toEuclideanLin (X_prev ω))
      (fun ω ↦ Γ.toEuclideanLin (W ω)) Prob :=
    hXW.comp (Φ.toEuclideanLin.continuous_of_finiteDimensional.measurable)
      (Γ.toEuclideanLin.continuous_of_finiteDimensional.measurable)
  have hsum := hind.hasLaw_add_multivariateGaussian h1 h2
    (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hSprev.mul_mul_conjTranspose_same Φ)
    (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hQ.mul_mul_conjTranspose_same Γ)
  have hfun : ((fun ω ↦ Φ.toEuclideanLin (X_prev ω)) + fun ω ↦ Γ.toEuclideanLin (W ω)) =
      stateNext Φ Γ X_prev W := by
    ext ω i; rfl
  rw [hfun, add_zero, ← statePredictionCov_def] at hsum
  exact hsum

/-- The propagated covariance matrix of `stateNext Φ Γ X_prev W` equals
`statePredictionCov Φ Sprev Γ Q` (`(\ref{discrete_KF1})`). -/
theorem covMatrix_map_stateNext {ι ν : Type*} [Fintype ι] [Fintype ν]
    [DecidableEq ι] [DecidableEq ν]
    (Φ : Matrix ι ι ℝ) (Γ : Matrix ι ν ℝ)
    {X_prev : Ω → EuclideanSpace ℝ ι} {W : Ω → EuclideanSpace ℝ ν}
    {x_prev : EuclideanSpace ℝ ι} {Sprev : Matrix ι ι ℝ} {Q : Matrix ν ν ℝ}
    (hSprev : Sprev.PosSemidef) (hQ : Q.PosSemidef)
    (hX : HasLaw X_prev (ProbabilityTheory.multivariateGaussian x_prev Sprev) Prob)
    (hW : HasLaw W (ProbabilityTheory.multivariateGaussian 0 Q) Prob)
    (hXW : IndepFun X_prev W Prob) :
    TauCeti.covMatrix (Prob.map (stateNext Φ Γ X_prev W)) = statePredictionCov Φ Sprev Γ Q := by
  have hlaw := hasLaw_stateNext Φ Γ hSprev hQ hX hW hXW
  have h1 : (Φ * Sprev * Φᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hSprev.mul_mul_conjTranspose_same Φ
  have h2 : (Γ * Q * Γᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hQ.mul_mul_conjTranspose_same Γ
  have hpsd : (statePredictionCov Φ Sprev Γ Q).PosSemidef := by
    rw [statePredictionCov_def]
    exact h1.add h2
  rw [hlaw.map_eq, TauCeti.Probability.covMatrix_multivariateGaussian _ hpsd]

end NoiseAndDynamics

section JointStateMeasurement

/-- Joint covariance matrix `[[P, P Hᵀ], [H P, H P Hᵀ + R]]` of the predicted state `X_k` and
measurement `Z_k = H X_k + V_k` (`(\ref{discrete_KF2})`, `(\ref{joint_PDF})`). -/
def jointStateMeasurementCov {ι κ : Type*} [Fintype ι] (P : Matrix ι ι ℝ)
    (H : Matrix κ ι ℝ) (R : Matrix κ κ ℝ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
  Matrix.fromBlocks P (P * Hᵀ) (H * P) (innovationCov P H R)

lemma jointStateMeasurementCov_def {ι κ : Type*} [Fintype ι] (P : Matrix ι ι ℝ)
    (H : Matrix κ ι ℝ) (R : Matrix κ κ ℝ) :
    jointStateMeasurementCov P H R =
      Matrix.fromBlocks P (P * Hᵀ) (H * P) (innovationCov P H R) := by
  unfold jointStateMeasurementCov; rfl

/-- When `P` and `R` are positive definite, the joint state-measurement covariance matrix
`jointStateMeasurementCov P H R` is strictly positive definite. -/
theorem jointStateMeasurementCov_posDef {ι κ : Type*} [Fintype ι] [Finite κ]
    {P : Matrix ι ι ℝ} {H : Matrix κ ι ℝ} {R : Matrix κ κ ℝ}
    (hP : P.PosDef) (hR : R.PosDef) :
    (jointStateMeasurementCov P H R).PosDef := by
  have := Fintype.ofFinite κ
  have hP_symm : Pᵀ = P := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hP.isHermitian.eq
  have hR_symm : Rᵀ = R := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hR.isHermitian.eq
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun w hw ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      jointStateMeasurementCov_def, Matrix.fromBlocks_transpose, innovationCov_def]
    simp [Matrix.transpose_mul, hP_symm, hR_symm, Matrix.mul_assoc]
  · simp only [star_trivial]
    let u : ι → ℝ := w ∘ Sum.inl
    let v : κ → ℝ := w ∘ Sum.inr
    have hw_eq : Sum.elim u v = w := by
      ext z; cases z <;> rfl
    rw [← hw_eq, jointStateMeasurementCov_def, Matrix.fromBlocks_mulVec]
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Sum.elim_comp_inl, Sum.elim_comp_inr]
    have hsplit : (∑ i, u i * (P *ᵥ u + (P * Hᵀ) *ᵥ v) i) +
        (∑ j, v j * ((H * P) *ᵥ u + innovationCov P H R *ᵥ v) j) =
        (u + Hᵀ *ᵥ v) ⬝ᵥ (P *ᵥ (u + Hᵀ *ᵥ v)) + v ⬝ᵥ (R *ᵥ v) := by
      have hterm1 : ∑ i, u i * (P *ᵥ u + (P * Hᵀ) *ᵥ v) i =
          u ⬝ᵥ (P *ᵥ u) + u ⬝ᵥ (P *ᵥ (Hᵀ *ᵥ v)) := by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, dotProduct, Matrix.mulVec_mulVec]
      have hterm2 : ∑ j, v j * ((H * P) *ᵥ u + innovationCov P H R *ᵥ v) j =
          (Hᵀ *ᵥ v) ⬝ᵥ (P *ᵥ u) + (Hᵀ *ᵥ v) ⬝ᵥ (P *ᵥ (Hᵀ *ᵥ v)) + v ⬝ᵥ (R *ᵥ v) := by
        simp only [innovationCov_def, Matrix.add_mulVec, Pi.add_apply, mul_add,
          Finset.sum_add_distrib]
        have ha : ∑ j, v j * ((H * P) *ᵥ u) j = (Hᵀ *ᵥ v) ⬝ᵥ (P *ᵥ u) := by
          change v ⬝ᵥ ((H * P) *ᵥ u) = (Hᵀ *ᵥ v) ⬝ᵥ (P *ᵥ u)
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        have hb : ∑ j, v j * ((H * P * Hᵀ) *ᵥ v) j = (Hᵀ *ᵥ v) ⬝ᵥ (P *ᵥ (Hᵀ *ᵥ v)) := by
          change v ⬝ᵥ ((H * P * Hᵀ) *ᵥ v) = (Hᵀ *ᵥ v) ⬝ᵥ (P *ᵥ (Hᵀ *ᵥ v))
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
            ← Matrix.mulVec_transpose]
        rw [ha, hb, add_assoc]
        rfl
      rw [hterm1, hterm2]
      simp only [dotProduct, Pi.add_apply, Matrix.mulVec_add, add_mul, mul_add,
        Finset.sum_add_distrib]
      ring
    rw [hsplit]
    have hqP : 0 ≤ (u + Hᵀ *ᵥ v) ⬝ᵥ (P *ᵥ (u + Hᵀ *ᵥ v)) := by
      simpa using hP.posSemidef.re_dotProduct_nonneg (u + Hᵀ *ᵥ v)
    have hqR : 0 ≤ v ⬝ᵥ (R *ᵥ v) := by
      simpa using hR.posSemidef.re_dotProduct_nonneg v
    by_cases hv : v = 0
    · have hu : u ≠ 0 := by
        intro hu0
        apply hw
        ext z; cases z with
        | inl i => exact congrFun hu0 i
        | inr j => exact congrFun hv j
      have hpos := hP.dotProduct_mulVec_pos (x := u + Hᵀ *ᵥ v) (by simpa [hv] using hu)
      simp only [star_trivial] at hpos
      linarith
    · have hpos := hR.dotProduct_mulVec_pos hv
      simp only [star_trivial] at hpos
      linarith

/-- Joint mean vector `[x_pred; H x_pred]` of `(X_k, Z_k)` (`(\ref{joint_PDF})`). -/
noncomputable def jointStateMeasurementMean {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι]
    (x_pred : EuclideanSpace ℝ ι) (H : Matrix κ ι ℝ) : EuclideanSpace ℝ (ι ⊕ κ) :=
  EuclideanSpace.sumEquivProd.symm (x_pred, H.toEuclideanLin x_pred)

lemma jointStateMeasurementMean_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι]
    (x_pred : EuclideanSpace ℝ ι) (H : Matrix κ ι ℝ) :
    jointStateMeasurementMean x_pred H =
      EuclideanSpace.sumEquivProd.symm (x_pred, H.toEuclideanLin x_pred) := by
  unfold jointStateMeasurementMean; rfl

/-- Joint multivariate Gaussian distribution of `(X_k, Z_k)` on `EuclideanSpace ℝ (ι ⊕ κ)`
(`ProbabilityTheory.multivariateGaussian`, `(\ref{joint_PDF})`). -/
noncomputable def jointStateMeasurementGaussian {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (x_pred : EuclideanSpace ℝ ι)
    (P : Matrix ι ι ℝ) (H : Matrix κ ι ℝ) (R : Matrix κ κ ℝ) :
    Measure (EuclideanSpace ℝ (ι ⊕ κ)) :=
  ProbabilityTheory.multivariateGaussian
    (jointStateMeasurementMean x_pred H)
    (jointStateMeasurementCov P H R)

lemma jointStateMeasurementGaussian_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (x_pred : EuclideanSpace ℝ ι)
    (P : Matrix ι ι ℝ) (H : Matrix κ ι ℝ) (R : Matrix κ κ ℝ) :
    jointStateMeasurementGaussian x_pred P H R =
      ProbabilityTheory.multivariateGaussian
        (jointStateMeasurementMean x_pred H)
        (jointStateMeasurementCov P H R) := by
  unfold jointStateMeasurementGaussian; rfl

/-- `jointStateMeasurementGaussian` is a probability measure. -/
instance isProbabilityMeasure_jointStateMeasurementGaussian {ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq ι] [DecidableEq κ] (x_pred : EuclideanSpace ℝ ι)
    (P : Matrix ι ι ℝ) (H : Matrix κ ι ℝ) (R : Matrix κ κ ℝ) :
    IsProbabilityMeasure (jointStateMeasurementGaussian x_pred P H R) := by
  rw [jointStateMeasurementGaussian_def]
  infer_instance

/-- Identification of the optimal Joseph posterior covariance with the Gaussian conditional
covariance `Matrix.gaussianCondCov` of `(X_k, Z_k)` given `Z_k`. -/
theorem josephCov_at_kalmanGain_eq_gaussianCondCov {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {P : Matrix ι ι ℝ} {H : Matrix κ ι ℝ}
    {R : Matrix κ κ ℝ} (hP : P.PosDef) (hR : R.PosDef) :
    josephCov P H R (kalmanGain P H R) =
      (jointStateMeasurementCov P H R).gaussianCondCov := by
  have hS : ((jointStateMeasurementCov P H R).submatrix Sum.inr Sum.inr).PosDef := by
    have hsub : (jointStateMeasurementCov P H R).submatrix Sum.inr Sum.inr =
        innovationCov P H R := by
      ext i j; rfl
    rw [hsub]
    exact innovationCov_posDef (H := H) hP hR
  rw [Matrix.gaussianCondCov_of_posDef hS, josephCov_at_kalmanGain_eq_schur hP hR,
    schurComplement₂₂_def]
  have h11 : (jointStateMeasurementCov P H R).submatrix Sum.inl Sum.inl = P := by ext i j; rfl
  have h12 : (jointStateMeasurementCov P H R).submatrix Sum.inl Sum.inr = P * Hᵀ := by ext i j; rfl
  have h21 : (jointStateMeasurementCov P H R).submatrix Sum.inr Sum.inl = H * P := by ext i j; rfl
  have h22 : (jointStateMeasurementCov P H R).submatrix Sum.inr Sum.inr = innovationCov P H R := by
    ext i j; rfl
  rw [h11, h12, h21, h22]

private lemma posSemidef_fromBlocks_zero {ι κ : Type*} [Finite ι] [Finite κ]
    {S₁ : Matrix ι ι ℝ} {S₂ : Matrix κ κ ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) :
    (Matrix.fromBlocks S₁ 0 0 S₂).PosSemidef := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun w ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.fromBlocks_transpose]
    have h1 : S₁ᵀ = S₁ := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS₁.isHermitian.eq
    have h2 : S₂ᵀ = S₂ := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS₂.isHermitian.eq
    simp [h1, h2]
  · simp only [star_trivial]
    let u : ι → ℝ := w ∘ Sum.inl
    let v : κ → ℝ := w ∘ Sum.inr
    have hw : Sum.elim u v = w := by ext z; cases z <;> rfl
    rw [← hw, Matrix.fromBlocks_mulVec]
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero, zero_add]
    have h1 : 0 ≤ u ⬝ᵥ (S₁ *ᵥ u) := by simpa using hS₁.re_dotProduct_nonneg u
    have h2 : 0 ≤ v ⬝ᵥ (S₂ *ᵥ v) := by simpa using hS₂.re_dotProduct_nonneg v
    exact add_nonneg h1 h2

private lemma hasLaw_sumEquivProd_symm_of_indepFun {Ω ι κ : Type*} [MeasurableSpace Ω]
    {Prob : Measure Ω} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {X : Ω → EuclideanSpace ℝ ι} {Y : Ω → EuclideanSpace ℝ κ}
    {m₁ : EuclideanSpace ℝ ι} {m₂ : EuclideanSpace ℝ κ}
    {S₁ : Matrix ι ι ℝ} {S₂ : Matrix κ κ ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    (hX : HasLaw X (ProbabilityTheory.multivariateGaussian m₁ S₁) Prob)
    (hY : HasLaw Y (ProbabilityTheory.multivariateGaussian m₂ S₂) Prob)
    (hXY : IndepFun X Y Prob) :
    HasLaw (fun ω ↦ EuclideanSpace.sumEquivProd.symm (X ω, Y ω))
      (ProbabilityTheory.multivariateGaussian
        (EuclideanSpace.sumEquivProd.symm (m₁, m₂))
        (Matrix.fromBlocks S₁ 0 0 S₂)) Prob := by
  let : IsProbabilityMeasure Prob := hX.isProbabilityMeasure
  let m : EuclideanSpace ℝ (ι ⊕ κ) := EuclideanSpace.sumEquivProd.symm (m₁, m₂)
  let S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := Matrix.fromBlocks S₁ 0 0 S₂
  have hS : S.PosSemidef := posSemidef_fromBlocks_zero hS₁ hS₂
  let μ : Measure (EuclideanSpace ℝ (ι ⊕ κ)) := ProbabilityTheory.multivariateGaussian m S
  have hind_μ : IndepFun (fun x : EuclideanSpace ℝ (ι ⊕ κ) ↦ (EuclideanSpace.sumEquivProd x).1)
      (fun x : EuclideanSpace ℝ (ι ⊕ κ) ↦ (EuclideanSpace.sumEquivProd x).2) μ :=
    (TauCeti.Probability.indepFun_sumEquivProd_multivariateGaussian_iff m hS).mpr rfl
  have hlaw1 : HasLaw (fun x : EuclideanSpace ℝ (ι ⊕ κ) ↦ (EuclideanSpace.sumEquivProd x).1)
      (ProbabilityTheory.multivariateGaussian m₁ S₁) μ := by
    have hc := TauCeti.Probability.map_comp_multivariateGaussian m hS (Sum.inl : ι → ι ⊕ κ)
    refine ⟨by fun_prop, ?_⟩
    have hm1 : (WithLp.toLp 2 fun k : ι ↦ m.ofLp (Sum.inl k)) = m₁ := by ext i; rfl
    have hS1 : S.submatrix Sum.inl Sum.inl = S₁ := by ext i j; rfl
    rw [hm1, hS1] at hc
    exact hc
  have hlaw2 : HasLaw (fun x : EuclideanSpace ℝ (ι ⊕ κ) ↦ (EuclideanSpace.sumEquivProd x).2)
      (ProbabilityTheory.multivariateGaussian m₂ S₂) μ := by
    have hc := TauCeti.Probability.map_comp_multivariateGaussian m hS (Sum.inr : κ → ι ⊕ κ)
    refine ⟨by fun_prop, ?_⟩
    have hm2 : (WithLp.toLp 2 fun k : κ ↦ m.ofLp (Sum.inr k)) = m₂ := by ext j; rfl
    have hS2 : S.submatrix Sum.inr Sum.inr = S₂ := by ext i j; rfl
    rw [hm2, hS2] at hc
    exact hc
  have hprod_μ : μ.map EuclideanSpace.sumEquivProd =
      (ProbabilityTheory.multivariateGaussian m₁ S₁).prod
        (ProbabilityTheory.multivariateGaussian m₂ S₂) :=
    (hind_μ.hasLaw_prod hlaw1 hlaw2).map_eq
  have hcomp_μ : (μ.map EuclideanSpace.sumEquivProd).map EuclideanSpace.sumEquivProd.symm = μ := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    simp
  have hlaw_pair := hasLaw_comp_measurable (hXY.hasLaw_prod hX hY)
    EuclideanSpace.sumEquivProd.symm.continuous.measurable
  rwa [← hprod_μ, hcomp_μ] at hlaw_pair

/-- Discrete-time linear measurement model `Z_k = H X_k + V_k` (`(\ref{discrete_KF2})`). -/
noncomputable def measurementVec {Ω ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix κ ι ℝ) (X : Ω → EuclideanSpace ℝ ι) (V : Ω → EuclideanSpace ℝ κ) (ω : Ω) :
    EuclideanSpace ℝ κ :=
  H.toEuclideanLin (X ω) + V ω

lemma measurementVec_def {Ω ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix κ ι ℝ) (X : Ω → EuclideanSpace ℝ ι) (V : Ω → EuclideanSpace ℝ κ) (ω : Ω) :
    measurementVec H X V ω = H.toEuclideanLin (X ω) + V ω := by
  unfold measurementVec; rfl

/-- Joint Gaussian law of `(X_k, Z_k)` (`(\ref{discrete_KF2})`, `(\ref{joint_PDF})`): when
`X_k ~ 𝒩(x_pred, P)` and `V_k ~ 𝒩(0, R)` are independent, `(X_k, H X_k + V_k)` has law
`jointStateMeasurementGaussian x_pred P H R`. -/
theorem hasLaw_jointStateMeasurement {Ω ι κ : Type*} [MeasurableSpace Ω] {Prob : Measure Ω}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {x_pred : EuclideanSpace ℝ ι} {P : Matrix ι ι ℝ} (H : Matrix κ ι ℝ) {R : Matrix κ κ ℝ}
    {X : Ω → EuclideanSpace ℝ ι} {V : Ω → EuclideanSpace ℝ κ}
    (hP : P.PosSemidef) (hR : R.PosSemidef)
    (hX : HasLaw X (ProbabilityTheory.multivariateGaussian x_pred P) Prob)
    (hV : HasLaw V (ProbabilityTheory.multivariateGaussian 0 R) Prob)
    (hXV : IndepFun X V Prob) :
    HasLaw (fun ω ↦ EuclideanSpace.sumEquivProd.symm (X ω, measurementVec H X V ω))
      (jointStateMeasurementGaussian x_pred P H R) Prob := by
  let L : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := Matrix.fromBlocks 1 0 H 1
  have hbase := hasLaw_sumEquivProd_symm_of_indepFun hP hR hX hV hXV
  have haff := TauCeti.Probability.map_affine_multivariateGaussian
    (EuclideanSpace.sumEquivProd.symm (x_pred, 0))
    (posSemidef_fromBlocks_zero hP hR) L 0
  have hmap := hasLaw_comp_measurable hbase
    (L.toEuclideanLin.continuous_of_finiteDimensional.measurable.add_const 0)
  rw [haff] at hmap
  have hL_act : ∀ (u : EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ κ),
      L.toEuclideanLin (EuclideanSpace.sumEquivProd.symm (u, v)) =
        EuclideanSpace.sumEquivProd.symm (u, H.toEuclideanLin u + v) := by
    intro u v
    ext z
    rcases z with i | j
    · simp [L, Matrix.fromBlocks_mulVec, Matrix.one_mulVec]
    · simp [L, Matrix.fromBlocks_mulVec, Matrix.one_mulVec]
      rfl
  have hfun : (fun ω ↦ L.toEuclideanLin (EuclideanSpace.sumEquivProd.symm (X ω, V ω)) + 0) =
      fun ω ↦ EuclideanSpace.sumEquivProd.symm (X ω, measurementVec H X V ω) := by
    ext ω i
    simp only [add_zero, hL_act, measurementVec_def]
  have hmean : L.toEuclideanLin (EuclideanSpace.sumEquivProd.symm (x_pred, 0)) + 0 =
      jointStateMeasurementMean x_pred H := by
    rw [add_zero, hL_act, add_zero, jointStateMeasurementMean_def]
  have hcov : L * Matrix.fromBlocks P 0 0 R * Lᵀ = jointStateMeasurementCov P H R := by
    rw [jointStateMeasurementCov_def, innovationCov_def]
    ext z w
    rcases z with i | j <;> rcases w with i' | j' <;>
      simp [L, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.mul_assoc]
  rw [hfun, hmean, hcov, ← jointStateMeasurementGaussian_def] at hmap
  exact hmap

end JointStateMeasurement

section MeasurementUpdateAndError

/-- Measurement one-step prediction innovation `\tilde{Z}_{k|k-1} = Z_k - H \hat{X}_{k|k-1}`
(`(\ref{estimation_correction1})`). -/
noncomputable def innovationVec {Ω ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix κ ι ℝ) (Z : Ω → EuclideanSpace ℝ κ) (x_hat_pred : EuclideanSpace ℝ ι) (ω : Ω) :
    EuclideanSpace ℝ κ :=
  Z ω - H.toEuclideanLin x_hat_pred

lemma innovationVec_def {Ω ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix κ ι ℝ) (Z : Ω → EuclideanSpace ℝ κ) (x_hat_pred : EuclideanSpace ℝ ι) (ω : Ω) :
    innovationVec H Z x_hat_pred ω = Z ω - H.toEuclideanLin x_hat_pred := by
  unfold innovationVec; rfl

/-- Linear measurement update `\hat{X}_k = \hat{X}_{k|k-1} + K_k \tilde{Z}_{k|k-1}`
(`(\ref{estimation_correction1})`). -/
noncomputable def stateEstimateUpdate {Ω ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (K : Matrix ι κ ℝ) (x_hat_pred : EuclideanSpace ℝ ι)
    (Z_tilde : Ω → EuclideanSpace ℝ κ) (ω : Ω) :
    EuclideanSpace ℝ ι :=
  x_hat_pred + K.toEuclideanLin (Z_tilde ω)

lemma stateEstimateUpdate_def {Ω ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (K : Matrix ι κ ℝ) (x_hat_pred : EuclideanSpace ℝ ι)
    (Z_tilde : Ω → EuclideanSpace ℝ κ) (ω : Ω) :
    stateEstimateUpdate K x_hat_pred Z_tilde ω = x_hat_pred + K.toEuclideanLin (Z_tilde ω) := by
  unfold stateEstimateUpdate; rfl

/-- A posteriori state estimation error `X_k - \hat{X}_k(K)` under unbiased a priori prediction
`x_pred` and measurement `Z_k = H X_k + V_k` (`(\ref{estimation_correction1})`,
`(\ref{estimation_correction5})`). -/
noncomputable def stateEstimationError {Ω ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (H : Matrix κ ι ℝ) (K : Matrix ι κ ℝ) (x_pred : EuclideanSpace ℝ ι)
    (X : Ω → EuclideanSpace ℝ ι) (V : Ω → EuclideanSpace ℝ κ) (ω : Ω) :
    EuclideanSpace ℝ ι :=
  X ω - stateEstimateUpdate K x_pred (innovationVec H (measurementVec H X V) x_pred) ω

lemma stateEstimationError_eq {Ω ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (H : Matrix κ ι ℝ) (K : Matrix ι κ ℝ) (x_pred : EuclideanSpace ℝ ι)
    (X : Ω → EuclideanSpace ℝ ι) (V : Ω → EuclideanSpace ℝ κ) (ω : Ω) :
    stateEstimationError H K x_pred X V ω =
      ((1 - K * H).toEuclideanLin (X ω) + (-K).toEuclideanLin (V ω)) -
        (1 - K * H).toEuclideanLin x_pred := by
  unfold stateEstimationError
  rw [stateEstimateUpdate_def, innovationVec_def, measurementVec_def]
  have h1 : (1 - K * H).toEuclideanLin (X ω) = X ω - K.toEuclideanLin (H.toEuclideanLin (X ω)) := by
    ext i
    simp [Matrix.mulVec_mulVec]
  have h2 : (1 - K * H).toEuclideanLin x_pred =
      x_pred - K.toEuclideanLin (H.toEuclideanLin x_pred) := by
    ext i
    simp [Matrix.mulVec_mulVec]
  have h3 : (-K).toEuclideanLin (V ω) = -K.toEuclideanLin (V ω) := by
    ext i
    simp
  rw [h1, h2, h3, map_sub, map_add]
  abel

/-- Gaussian law of the a posteriori state estimation error (`(\ref{estimation_correction5})`):
for any gain `K`, `X_k - \hat{X}_k(K) ~ 𝒩(0, josephCov P H R K)`. -/
theorem hasLaw_stateEstimationError {Ω ι κ : Type*} [MeasurableSpace Ω] {Prob : Measure Ω}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {x_pred : EuclideanSpace ℝ ι} {P : Matrix ι ι ℝ} (H : Matrix κ ι ℝ)
    {R : Matrix κ κ ℝ} (K : Matrix ι κ ℝ)
    {X : Ω → EuclideanSpace ℝ ι} {V : Ω → EuclideanSpace ℝ κ}
    (hP : P.PosSemidef) (hR : R.PosSemidef)
    (hX : HasLaw X (ProbabilityTheory.multivariateGaussian x_pred P) Prob)
    (hV : HasLaw V (ProbabilityTheory.multivariateGaussian 0 R) Prob)
    (hXV : IndepFun X V Prob) :
    HasLaw (stateEstimationError H K x_pred X V)
      (ProbabilityTheory.multivariateGaussian 0 (josephCov P H R K)) Prob := by
  let A : Matrix ι ι ℝ := 1 - K * H
  let c : EuclideanSpace ℝ ι := -(A.toEuclideanLin x_pred)
  have h1 : HasLaw (fun ω ↦ A.toEuclideanLin (X ω))
      (ProbabilityTheory.multivariateGaussian (A.toEuclideanLin x_pred) (A * P * Aᵀ)) Prob := by
    have hm := hasLaw_comp_measurable hX
      (A.toEuclideanLin.continuous_of_finiteDimensional.measurable.add_const 0)
    rw [TauCeti.Probability.map_affine_multivariateGaussian x_pred hP A 0] at hm
    simpa only [add_zero] using hm
  have h2 : HasLaw (fun ω ↦ (-K).toEuclideanLin (V ω))
      (ProbabilityTheory.multivariateGaussian 0 (K * R * Kᵀ)) Prob := by
    have hm := hasLaw_comp_measurable hV
      ((-K).toEuclideanLin.continuous_of_finiteDimensional.measurable.add_const 0)
    rw [TauCeti.Probability.map_affine_multivariateGaussian 0 hR (-K) 0] at hm
    simpa only [map_zero, add_zero, Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg,
      neg_neg] using hm
  have hind : IndepFun (fun ω ↦ A.toEuclideanLin (X ω))
      (fun ω ↦ (-K).toEuclideanLin (V ω)) Prob :=
    hXV.comp (A.toEuclideanLin.continuous_of_finiteDimensional.measurable)
      ((-K).toEuclideanLin.continuous_of_finiteDimensional.measurable)
  have hsum := hind.hasLaw_add_multivariateGaussian h1 h2
    (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hP.mul_mul_conjTranspose_same A)
    (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hR.mul_mul_conjTranspose_same K)
  have hshift := hasLaw_comp_measurable hsum
    ((1 : Matrix ι ι ℝ).toEuclideanLin.continuous_of_finiteDimensional.measurable.add_const c)
  rw [TauCeti.Probability.map_affine_multivariateGaussian
    (A.toEuclideanLin x_pred + 0)
    (by simpa [A, josephCov_def] using josephCov_posSemidef hP hR K) 1 c] at hshift
  have hfun : (fun ω ↦ (1 : Matrix ι ι ℝ).toEuclideanLin
      (((fun ω' ↦ A.toEuclideanLin (X ω')) + fun ω' ↦ (-K).toEuclideanLin (V ω')) ω) + c) =
      stateEstimationError H K x_pred X V := by
    ext ω i
    simp only [Pi.add_apply, stateEstimationError_eq]
    simp [A, c, sub_eq_add_neg]
  have hmean : (1 : Matrix ι ι ℝ).toEuclideanLin (A.toEuclideanLin x_pred + 0) + c = 0 := by
    simp [c]
  have hcov : (1 : Matrix ι ι ℝ) * (A * P * Aᵀ + K * R * Kᵀ) * (1 : Matrix ι ι ℝ)ᵀ =
      josephCov P H R K := by
    simp [A, josephCov_def]
  rw [hfun, hmean, hcov] at hshift
  exact hshift

/-- Unbiasedness of the linear Kalman state estimator for every gain `K`:
`𝔼[X_k - \hat{X}_k(K)] = 0`. -/
theorem integral_stateEstimationError_eq_zero {Ω ι κ : Type*} [MeasurableSpace Ω]
    {Prob : Measure Ω} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {x_pred : EuclideanSpace ℝ ι} {P : Matrix ι ι ℝ} (H : Matrix κ ι ℝ)
    {R : Matrix κ κ ℝ} (K : Matrix ι κ ℝ)
    {X : Ω → EuclideanSpace ℝ ι} {V : Ω → EuclideanSpace ℝ κ}
    (hP : P.PosSemidef) (hR : R.PosSemidef)
    (hX : HasLaw X (ProbabilityTheory.multivariateGaussian x_pred P) Prob)
    (hV : HasLaw V (ProbabilityTheory.multivariateGaussian 0 R) Prob)
    (hXV : IndepFun X V Prob) :
    ∫ ω, stateEstimationError H K x_pred X V ω ∂Prob = 0 :=
  TauCeti.Probability.integral_of_hasLaw_multivariateGaussian
    (hasLaw_stateEstimationError H K hP hR hX hV hXV)

/-- Joseph-form MSE covariance theorem (`(\ref{estimation_correction5})`): the covariance matrix of
the a posteriori state estimation error `X_k - \hat{X}_k(K)` equals `josephCov P H R K`. -/
theorem covMatrix_map_stateEstimationError {Ω ι κ : Type*} [MeasurableSpace Ω]
    {Prob : Measure Ω} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {x_pred : EuclideanSpace ℝ ι} {P : Matrix ι ι ℝ} (H : Matrix κ ι ℝ)
    {R : Matrix κ κ ℝ} (K : Matrix ι κ ℝ)
    {X : Ω → EuclideanSpace ℝ ι} {V : Ω → EuclideanSpace ℝ κ}
    (hP : P.PosSemidef) (hR : R.PosSemidef)
    (hX : HasLaw X (ProbabilityTheory.multivariateGaussian x_pred P) Prob)
    (hV : HasLaw V (ProbabilityTheory.multivariateGaussian 0 R) Prob)
    (hXV : IndepFun X V Prob) :
    TauCeti.covMatrix (Prob.map (stateEstimationError H K x_pred X V)) = josephCov P H R K := by
  have hlaw := hasLaw_stateEstimationError H K hP hR hX hV hXV
  rw [hlaw.map_eq,
    TauCeti.Probability.covMatrix_multivariateGaussian 0 (josephCov_posSemidef hP hR K)]

end MeasurementUpdateAndError

end Papers.arxiv_2101_00757

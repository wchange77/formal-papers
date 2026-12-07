module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Kullberg, Martin A. Skoglund,
   Isaac Skog, and Gustaf Hendeby, "Dynamically Iterated Filters: A unified framework for
   improved iterated filtering via smoothing", arXiv:2404.15359 (2024-04-17),
   https://arxiv.org/abs/2404.15359v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_15359.AnalyticalLinearization
public import Papers.arxiv_2404_15359.MatrixIdentities
public import Papers.arxiv_2404_15359.StateSpaceModel
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# Exact Affine Gaussian Kalman Filter and RTS Smoother Distributions

Formalization of the affine Gaussian Kalman filter and Rauch–Tung–Striebel (RTS) smoother laws
(`alg:kalmansmoother`) from Kullberg, Skoglund, Skog, and Hendeby, *Dynamically Iterated Filters: A
unified framework for improved iterated filtering via smoothing* (`arXiv:2404.15359`):

1. **Affine time update (`eq:timeupdate`)**: mean `kfTimeUpdateMean`, covariance
   `kfTimeUpdateCov`, positive (semi)definiteness, and Chapman–Kolmogorov Gaussian pushforward law
   `affine_timeUpdate_law`.
2. **Affine measurement update (`eq:measupdate`)**: mean `kfMeasUpdateMean` and exact regular
   conditional distribution `affine_measUpdate_condDistrib`.
3. **Affine two-step RTS smoothing posterior (`eq:smoothstep`)**: joint conditional Gaussian law
   `affine_twoStep_rts_condDistrib` of `(x_{k-1}, x_k)` given `y_k`, matching
   `rtsSmoothMean` and `(jointTwoStepPrecision P₀ Qtilde Rtilde A_f A_h)⁻¹`.

## Main declarations

* `Papers.arxiv_2404_15359.kfTimeUpdateMean`,
  `Papers.arxiv_2404_15359.kfTimeUpdateCov`,
  `Papers.arxiv_2404_15359.posSemidef_kfTimeUpdateCov`,
  `Papers.arxiv_2404_15359.posDef_kfTimeUpdateCov`,
  `Papers.arxiv_2404_15359.kfMeasUpdateMean`.
* `Papers.arxiv_2404_15359.affine_timeUpdate_law`,
  `Papers.arxiv_2404_15359.affine_measUpdate_condDistrib`,
  `Papers.arxiv_2404_15359.affine_twoStep_rts_condDistrib`.

## Source correspondence

* `sections/kalmansmoother.tex`:
  , , ,
  .
* `sections/problem.tex`:
  , .

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_15359

open MeasureTheory ProbabilityTheory Real
open scoped Matrix MatrixOrder RealInnerProductSpace Papers.arxiv_2404_15359

section AffineKalmanOperators

section TimeUpdateMean

variable {nx : Type*} [Fintype nx] [DecidableEq nx]

/-- Kalman time-update mean `A_f * xhat + b_f`. -/
noncomputable def kfTimeUpdateMean
    (A_f : Matrix nx nx ℝ) (b_f xhat : EuclideanSpace ℝ nx) : EuclideanSpace ℝ nx :=
  A_f.toEuclideanLin xhat + b_f

/-- Definitional unfolding of `kfTimeUpdateMean`. -/
lemma kfTimeUpdateMean_def
    (A_f : Matrix nx nx ℝ) (b_f xhat : EuclideanSpace ℝ nx) :
    kfTimeUpdateMean A_f b_f xhat = A_f.toEuclideanLin xhat + b_f := rfl

/-- Coordinate `i` of `kfTimeUpdateMean`. -/
@[simp, grind =]
lemma kfTimeUpdateMean_apply
    (A_f : Matrix nx nx ℝ) (b_f xhat : EuclideanSpace ℝ nx) (i : nx) :
    kfTimeUpdateMean A_f b_f xhat i = A_f.toEuclideanLin xhat i + b_f i := rfl

end TimeUpdateMean

section TimeUpdateCov

variable {nx : Type*} [Fintype nx]

/-- Kalman time-update covariance `A_f * P * A_fᵀ + Q`. -/
def kfTimeUpdateCov (A_f Q P : Matrix nx nx ℝ) : Matrix nx nx ℝ :=
  A_f * P * A_fᵀ + Q

/-- Definitional unfolding of `kfTimeUpdateCov`. -/
lemma kfTimeUpdateCov_def (A_f Q P : Matrix nx nx ℝ) :
    kfTimeUpdateCov A_f Q P = A_f * P * A_fᵀ + Q := rfl

/-- Entry `(i, j)` of `kfTimeUpdateCov`. -/
@[simp, grind =]
lemma kfTimeUpdateCov_apply (A_f Q P : Matrix nx nx ℝ) (i j : nx) :
    kfTimeUpdateCov A_f Q P i j = (A_f * P * A_fᵀ + Q) i j := rfl

/-- `kfTimeUpdateCov A_f Q P` coincides with `kalmanTimeUpdateCov A_f 1 Q P`. -/
lemma kfTimeUpdateCov_eq_kalmanTimeUpdateCov [DecidableEq nx] (A_f Q P : Matrix nx nx ℝ) :
    kfTimeUpdateCov A_f Q P = kalmanTimeUpdateCov A_f 1 Q P := by
  rw [kfTimeUpdateCov_def, kalmanTimeUpdateCov_def, Matrix.transpose_one, Matrix.mul_one,
    Matrix.one_mul]

/-- Positive semidefiniteness of `kfTimeUpdateCov` when `P.PosSemidef` and `Q.PosSemidef`. -/
theorem posSemidef_kfTimeUpdateCov (A_f : Matrix nx nx ℝ) {Q P : Matrix nx nx ℝ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) : (kfTimeUpdateCov A_f Q P).PosSemidef := by
  classical
  rw [kfTimeUpdateCov_eq_kalmanTimeUpdateCov]
  exact posSemidef_kalmanTimeUpdateCov A_f 1 hP hQ

/-- Positive definiteness of `kfTimeUpdateCov` when `P.PosSemidef` and `Q.PosDef`. -/
theorem posDef_kfTimeUpdateCov (A_f : Matrix nx nx ℝ) {Q P : Matrix nx nx ℝ}
    (hP : P.PosSemidef) (hQ : Q.PosDef) : (kfTimeUpdateCov A_f Q P).PosDef := by
  rw [kfTimeUpdateCov_def]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hQ.posSemidef_add (hP.mul_mul_conjTranspose_same A_f)

end TimeUpdateCov

section MeasUpdateMean

variable {nx ny : Type*} [Fintype nx] [DecidableEq nx] [Fintype ny] [DecidableEq ny]

/-- Kalman measurement-update mean `xpred + K * (y - A_h * xpred - b_h)`. -/
noncomputable def kfMeasUpdateMean
    (A_h : Matrix ny nx ℝ) (b_h y : EuclideanSpace ℝ ny)
    (xpred : EuclideanSpace ℝ nx) (K : Matrix nx ny ℝ) : EuclideanSpace ℝ nx :=
  xpred + K.toEuclideanLin (y - A_h.toEuclideanLin xpred - b_h)

/-- Definitional unfolding of `kfMeasUpdateMean`. -/
lemma kfMeasUpdateMean_def
    (A_h : Matrix ny nx ℝ) (b_h y : EuclideanSpace ℝ ny)
    (xpred : EuclideanSpace ℝ nx) (K : Matrix nx ny ℝ) :
    kfMeasUpdateMean A_h b_h y xpred K =
      xpred + K.toEuclideanLin (y - A_h.toEuclideanLin xpred - b_h) := rfl

/-- Coordinate `i` of `kfMeasUpdateMean`. -/
@[simp, grind =]
lemma kfMeasUpdateMean_apply
    (A_h : Matrix ny nx ℝ) (b_h y : EuclideanSpace ℝ ny)
    (xpred : EuclideanSpace ℝ nx) (K : Matrix nx ny ℝ) (i : nx) :
    kfMeasUpdateMean A_h b_h y xpred K i =
      xpred i + K.toEuclideanLin (y - A_h.toEuclideanLin xpred - b_h) i := rfl

end MeasUpdateMean

end AffineKalmanOperators

section AffineGaussianDistributions

private lemma sumEquivProd_fst_apply {α β : Type*} [Fintype α] [Fintype β]
    (z : EuclideanSpace ℝ (α ⊕ β)) (i : α) :
    (EuclideanSpace.sumEquivProd z).1 i = z (Sum.inl i) := rfl

private lemma sumEquivProd_snd_apply {α β : Type*} [Fintype α] [Fintype β]
    (z : EuclideanSpace ℝ (α ⊕ β)) (j : β) :
    (EuclideanSpace.sumEquivProd z).2 j = z (Sum.inr j) := rfl

private lemma sumEquivProd_symm_inl {α β : Type*} [Fintype α] [Fintype β]
    (a : EuclideanSpace ℝ α) (b : EuclideanSpace ℝ β) (i : α) :
    (EuclideanSpace.sumEquivProd.symm (a, b)) (Sum.inl i) = a i := by
  simp [EuclideanSpace.sumEquivProd]

private lemma sumEquivProd_symm_inr {α β : Type*} [Fintype α] [Fintype β]
    (a : EuclideanSpace ℝ α) (b : EuclideanSpace ℝ β) (j : β) :
    (EuclideanSpace.sumEquivProd.symm (a, b)) (Sum.inr j) = b j := by
  simp [EuclideanSpace.sumEquivProd]

private lemma fromBlocks_diag_posSemidef {α β : Type*} [Finite α] [Finite β]
    {A : Matrix α α ℝ} {B : Matrix β β ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (Matrix.fromBlocks A (0 : Matrix α β ℝ) (0 : Matrix β α ℝ) B).PosSemidef := by
  cases nonempty_fintype α
  cases nonempty_fintype β
  classical
  have hsym : (Matrix.fromBlocks A (0 : Matrix α β ℝ) (0 : Matrix β α ℝ) B).IsSymm :=
    Matrix.IsSymm.fromBlocks hA.isHermitian.isSymm (by simp) hB.isHermitian.isSymm
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr hsym) fun v ↦ ?_
  have h1 : 0 ≤ (v ∘ Sum.inl) ⬝ᵥ (A *ᵥ (v ∘ Sum.inl)) := by
    simpa [star_trivial] using hA.dotProduct_mulVec_nonneg (v ∘ Sum.inl)
  have h2 : 0 ≤ (v ∘ Sum.inr) ⬝ᵥ (B *ᵥ (v ∘ Sum.inr)) := by
    simpa [star_trivial] using hB.dotProduct_mulVec_nonneg (v ∘ Sum.inr)
  have hquad : star v ⬝ᵥ (Matrix.fromBlocks A 0 0 B *ᵥ v) =
      (v ∘ Sum.inl) ⬝ᵥ (A *ᵥ (v ∘ Sum.inl)) + (v ∘ Sum.inr) ⬝ᵥ (B *ᵥ (v ∘ Sum.inr)) := by
    rw [Matrix.fromBlocks_mulVec, star_trivial]
    simp [dotProduct, Fintype.sum_sum_type]
  rw [hquad]
  exact add_nonneg h1 h2

private lemma prod_multivariateGaussian_eq_map_sumEquivProd
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (m₁ : EuclideanSpace ℝ α) {S₁ : Matrix α α ℝ} (hS₁ : S₁.PosSemidef)
    (m₂ : EuclideanSpace ℝ β) {S₂ : Matrix β β ℝ} (hS₂ : S₂.PosSemidef) :
    (multivariateGaussian m₁ S₁).prod (multivariateGaussian m₂ S₂) =
      (multivariateGaussian (EuclideanSpace.sumEquivProd.symm (m₁, m₂))
        (Matrix.fromBlocks S₁ 0 0 S₂)).map EuclideanSpace.sumEquivProd := by
  let m := EuclideanSpace.sumEquivProd.symm (m₁, m₂)
  let S : Matrix (α ⊕ β) (α ⊕ β) ℝ := Matrix.fromBlocks S₁ 0 0 S₂
  have hS : S.PosSemidef := fromBlocks_diag_posSemidef hS₁ hS₂
  have hl1 : ∀ x : EuclideanSpace ℝ (α ⊕ β),
      (Matrix.fromCols (1 : Matrix α α ℝ) (0 : Matrix α β ℝ)).toEuclideanLin x + 0 =
        (EuclideanSpace.sumEquivProd x).1 := fun x ↦ by
    ext i
    rw [add_zero, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.fromCols_mulVec]
    simp only [Matrix.one_mulVec, Matrix.zero_mulVec, add_zero]
    rfl
  have hl2 : ∀ x : EuclideanSpace ℝ (α ⊕ β),
      (Matrix.fromCols (0 : Matrix β α ℝ) (1 : Matrix β β ℝ)).toEuclideanLin x + 0 =
        (EuclideanSpace.sumEquivProd x).2 := fun x ↦ by
    ext j
    rw [add_zero, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.fromCols_mulVec]
    simp only [Matrix.zero_mulVec, Matrix.one_mulVec, zero_add]
    rfl
  have h1 : HasLaw (fun x ↦ (EuclideanSpace.sumEquivProd x).1)
      (multivariateGaussian m₁ S₁) (multivariateGaussian m S) := by
    refine ⟨by fun_prop, ?_⟩
    have hm := TauCeti.Probability.map_affine_multivariateGaussian m hS
      (Matrix.fromCols (1 : Matrix α α ℝ) (0 : Matrix α β ℝ)) 0
    have hmeq : (fun x ↦ (Matrix.fromCols (1 : Matrix α α ℝ) (0 : Matrix α β ℝ)).toEuclideanLin x +
        0) = fun x ↦ (EuclideanSpace.sumEquivProd x).1 := funext hl1
    rw [hmeq] at hm
    rw [hm]
    congr 1
    · ext i; simp [Matrix.toLpLin_apply, Matrix.fromCols_mulVec, m]
    · simp [S, Matrix.fromCols_mul_fromBlocks, Matrix.transpose_fromCols,
        Matrix.fromCols_mul_fromRows]
  have h2 : HasLaw (fun x ↦ (EuclideanSpace.sumEquivProd x).2)
      (multivariateGaussian m₂ S₂) (multivariateGaussian m S) := by
    refine ⟨by fun_prop, ?_⟩
    have hm := TauCeti.Probability.map_affine_multivariateGaussian m hS
      (Matrix.fromCols (0 : Matrix β α ℝ) (1 : Matrix β β ℝ)) 0
    have hmeq : (fun x ↦ (Matrix.fromCols (0 : Matrix β α ℝ) (1 : Matrix β β ℝ)).toEuclideanLin x +
        0) = fun x ↦ (EuclideanSpace.sumEquivProd x).2 := funext hl2
    rw [hmeq] at hm
    rw [hm]
    congr 1
    · ext j; simp [Matrix.toLpLin_apply, Matrix.fromCols_mulVec, m]
    · simp [S, Matrix.fromCols_mul_fromBlocks, Matrix.transpose_fromCols,
        Matrix.fromCols_mul_fromRows]
  have hind : IndepFun (fun x ↦ (EuclideanSpace.sumEquivProd x).1)
      (fun x ↦ (EuclideanSpace.sumEquivProd x).2) (multivariateGaussian m S) :=
    (TauCeti.Probability.indepFun_sumEquivProd_multivariateGaussian_iff m hS).mpr (by ext i j; rfl)
  exact (hind.hasLaw_prod h1 h2).map_eq.symm

section TimeUpdateLaw

variable {nx : Type*} [Fintype nx] [DecidableEq nx]

/-- **Exact affine time-update law**: for an
affine transition `f x = A_f x + b_f` and noise covariance `Qtilde succeq 0`, propagating a Gaussian
prior `N(xhat, P)` (`P succeq 0`) yields `N(A_f xhat + b_f, A_f P A_fᵀ + Qtilde)`. -/
theorem affine_timeUpdate_law
    (A_f : Matrix nx nx ℝ) (b_f xhat : EuclideanSpace ℝ nx)
    {P Qtilde : Matrix nx nx ℝ} (hP : P.PosSemidef) (hQ : Qtilde.PosSemidef)
    (hf_meas : Measurable (fun x : EuclideanSpace ℝ nx ↦ A_f.toEuclideanLin x + b_f)) :
    ssmChapmanPred (multivariateGaussian xhat P)
        (fun x ↦ A_f.toEuclideanLin x + b_f) hf_meas Qtilde =
      multivariateGaussian (kfTimeUpdateMean A_f b_f xhat) (kfTimeUpdateCov A_f Qtilde P) := by
  have hmap_snd : ssmChapmanPred (multivariateGaussian xhat P)
        (fun x ↦ A_f.toEuclideanLin x + b_f) hf_meas Qtilde =
      ((multivariateGaussian xhat P) ⊗ₘ
        ssmTransitionKernel (fun x ↦ A_f.toEuclideanLin x + b_f) hf_meas Qtilde).map Prod.snd := by
    ext s hs
    rw [Measure.map_apply measurable_snd hs, Measure.compProd_apply (measurable_snd hs),
      ssmChapmanPred_apply _ _ _ _ hs]
    rfl
  rw [hmap_snd, ssmCompProd_transition_eq_map_prod,
    prod_multivariateGaussian_eq_map_sumEquivProd xhat hP 0 hQ,
    Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  let L : Matrix nx (nx ⊕ nx) ℝ := Matrix.fromCols A_f 1
  have hfun : (fun z : EuclideanSpace ℝ (nx ⊕ nx) ↦
        ((fun p : EuclideanSpace ℝ nx × EuclideanSpace ℝ nx ↦
            (p.1, A_f.toEuclideanLin p.1 + b_f + p.2))
          (EuclideanSpace.sumEquivProd z)).2) =
      fun z ↦ L.toEuclideanLin z + b_f := by
    ext z i
    simp only [Matrix.toLpLin_apply, L, Matrix.fromCols_mulVec, Matrix.one_mulVec]
    change (A_f *ᵥ (EuclideanSpace.sumEquivProd z).1.ofLp) i + b_f i +
        (EuclideanSpace.sumEquivProd z).2 i =
      (A_f *ᵥ (z.ofLp ∘ Sum.inl) + (z.ofLp ∘ Sum.inr)) i + b_f i
    have h1 : (EuclideanSpace.sumEquivProd z).1.ofLp = z.ofLp ∘ Sum.inl := rfl
    have h2 : (EuclideanSpace.sumEquivProd z).2 i = (z.ofLp ∘ Sum.inr) i := rfl
    rw [h1, h2, Pi.add_apply]
    ring
  change Measure.map (fun z : EuclideanSpace ℝ (nx ⊕ nx) ↦
      ((fun p : EuclideanSpace ℝ nx × EuclideanSpace ℝ nx ↦
          (p.1, A_f.toEuclideanLin p.1 + b_f + p.2))
        (EuclideanSpace.sumEquivProd z)).2) _ = _
  rw [hfun, TauCeti.Probability.map_affine_multivariateGaussian
    (EuclideanSpace.sumEquivProd.symm (xhat, 0)) (fromBlocks_diag_posSemidef hP hQ) L b_f]
  congr 1
  · ext i
    dsimp only [L]
    rw [kfTimeUpdateMean_def, Matrix.toLpLin_apply, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
      WithLp.ofLp_toLp, Matrix.fromCols_mulVec, Matrix.one_mulVec]
    have h1 : (EuclideanSpace.sumEquivProd.symm (xhat, (0 : EuclideanSpace ℝ nx))).ofLp ∘
        Sum.inl = xhat.ofLp := funext fun j ↦ sumEquivProd_symm_inl xhat 0 j
    have h2 : (EuclideanSpace.sumEquivProd.symm (xhat, (0 : EuclideanSpace ℝ nx))).ofLp ∘
        Sum.inr = 0 := funext fun j ↦ sumEquivProd_symm_inr xhat 0 j
    rw [h1, h2, add_zero]
  · rw [kfTimeUpdateCov_def]
    simp [L, Matrix.fromCols_mul_fromBlocks, Matrix.transpose_fromCols,
      Matrix.fromCols_mul_fromRows]

end TimeUpdateLaw

section MeasAndSmoothingLaws

variable {nx ny : Type*} [Fintype nx] [DecidableEq nx] [Fintype ny] [DecidableEq ny]

/-- **Exact affine measurement-update posterior**: for an affine Gaussian model `y = A_h x + b_h
+ e`
with `x ~ N(xpred, Ppred)` (`Ppred succeq 0`) and independent `e ~ N(0, Rtilde)` (`Rtilde ≻ 0`), the
regular conditional distribution of `x` given `y` is almost everywhere the Kalman measurement-update
Gaussian `N(xpred + K (y - A_h xpred - b_h), (I - K A_h) Ppred)`. -/
theorem affine_measUpdate_condDistrib
    (A_h : Matrix ny nx ℝ) (b_h : EuclideanSpace ℝ ny) (xpred : EuclideanSpace ℝ nx)
    {Ppred : Matrix nx nx ℝ} {Rtilde : Matrix ny ny ℝ}
    (hP : Ppred.PosSemidef) (hR : Rtilde.PosDef) :
    let μJoint := (multivariateGaussian xpred Ppred).prod (multivariateGaussian 0 Rtilde)
    let X : EuclideanSpace ℝ nx × EuclideanSpace ℝ ny → EuclideanSpace ℝ nx := fun p ↦ p.1
    let Y : EuclideanSpace ℝ nx × EuclideanSpace ℝ ny → EuclideanSpace ℝ ny :=
      fun p ↦ A_h.toEuclideanLin p.1 + b_h + p.2
    condDistrib X Y μJoint =ᵐ[μJoint.map Y] fun y ↦
      multivariateGaussian (kfMeasUpdateMean A_h b_h y xpred (kalmanFilterGain A_h Rtilde Ppred))
        (kalmanMeasUpdateCov A_h Rtilde Ppred) := by
  dsimp only
  let M : Matrix (nx ⊕ ny) (nx ⊕ ny) ℝ := Matrix.fromBlocks 1 0 A_h 1
  let b : EuclideanSpace ℝ (nx ⊕ ny) := EuclideanSpace.sumEquivProd.symm (0, b_h)
  let mJoint : EuclideanSpace ℝ (nx ⊕ ny) := M.toEuclideanLin
    (EuclideanSpace.sumEquivProd.symm (xpred, 0)) + b
  let SJoint : Matrix (nx ⊕ ny) (nx ⊕ ny) ℝ :=
    M * Matrix.fromBlocks Ppred 0 0 Rtilde * Mᵀ
  have hSBase : (Matrix.fromBlocks Ppred (0 : Matrix nx ny ℝ) 0 Rtilde).PosSemidef :=
    fromBlocks_diag_posSemidef hP hR.posSemidef
  have hSJoint : SJoint.PosSemidef := by
    simpa [SJoint, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hSBase.mul_mul_conjTranspose_same M
  have hLaw : HasLaw (fun p : EuclideanSpace ℝ nx × EuclideanSpace ℝ ny ↦
        EuclideanSpace.sumEquivProd.symm (p.1, A_h.toEuclideanLin p.1 + b_h + p.2))
      (multivariateGaussian mJoint SJoint)
      ((multivariateGaussian xpred Ppred).prod (multivariateGaussian 0 Rtilde)) := by
    refine ⟨by fun_prop, ?_⟩
    rw [prod_multivariateGaussian_eq_map_sumEquivProd xpred hP 0 hR.posSemidef,
      Measure.map_map (by fun_prop) (by fun_prop)]
    have haff : ((fun p : EuclideanSpace ℝ nx × EuclideanSpace ℝ ny ↦
          EuclideanSpace.sumEquivProd.symm (p.1, A_h.toEuclideanLin p.1 + b_h + p.2)) ∘
        EuclideanSpace.sumEquivProd) =
        fun z ↦ M.toEuclideanLin z + b := by
      ext z (i | j)
      · simp only [Function.comp_apply, sumEquivProd_symm_inl, Matrix.toLpLin_apply, M, b,
          Matrix.fromBlocks_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec]
        change (EuclideanSpace.sumEquivProd z).1 i =
          ((z.ofLp ∘ Sum.inl) i + 0) + (0 : EuclideanSpace ℝ nx) i
        simp
      · simp only [Function.comp_apply, sumEquivProd_symm_inr, Matrix.toLpLin_apply, M, b,
          Matrix.fromBlocks_mulVec, Matrix.one_mulVec]
        change (A_h.toEuclideanLin (EuclideanSpace.sumEquivProd z).1) j + b_h j +
            (EuclideanSpace.sumEquivProd z).2 j =
          (A_h *ᵥ (z.ofLp ∘ Sum.inl) + (z.ofLp ∘ Sum.inr)) j + b_h j
        have h1 : (A_h.toEuclideanLin (EuclideanSpace.sumEquivProd z).1) j =
            (A_h *ᵥ (z.ofLp ∘ Sum.inl)) j := rfl
        have h2 : (EuclideanSpace.sumEquivProd z).2 j = (z.ofLp ∘ Sum.inr) j := rfl
        rw [h1, h2, Pi.add_apply]
        ring
    rw [haff]
    exact TauCeti.Probability.map_affine_multivariateGaussian _ hSBase M b
  have hcond := TauCeti.Probability.condDistrib_multivariateGaussian _ mJoint hLaw hSJoint
  simp only [ContinuousLinearEquiv.apply_symm_apply] at hcond
  have hSJoint_blocks : SJoint =
      Matrix.fromBlocks Ppred (Ppred * A_hᵀ) (A_h * Ppred) (A_h * Ppred * A_hᵀ + Rtilde) := by
    dsimp only [SJoint, M]
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [Matrix.mul_assoc]
  have hS₂₂_eq : SJoint.submatrix Sum.inr Sum.inr = A_h * Ppred * A_hᵀ + Rtilde := by
    rw [hSJoint_blocks]; rfl
  have hS₂₂_pos : (SJoint.submatrix Sum.inr Sum.inr).PosDef := by
    rw [hS₂₂_eq]
    simpa [kalmanInnovCov_def] using posDef_kalmanInnovCov A_h hP hR
  have hS₁₂_eq : SJoint.submatrix Sum.inl Sum.inr = Ppred * A_hᵀ := by
    rw [hSJoint_blocks]; rfl
  have hS₂₁_eq : SJoint.submatrix Sum.inr Sum.inl = A_h * Ppred := by
    rw [hSJoint_blocks]; rfl
  have hS₁₁_eq : SJoint.submatrix Sum.inl Sum.inl = Ppred := by
    rw [hSJoint_blocks]; rfl
  have hm₁_eq : (EuclideanSpace.sumEquivProd mJoint).1 = xpred := by
    ext i
    simp [mJoint, M, b, Matrix.toLpLin_apply, Matrix.fromBlocks_mulVec]
  have hm₂_eq : (EuclideanSpace.sumEquivProd mJoint).2 = A_h.toEuclideanLin xpred + b_h := by
    ext j
    simp [mJoint, M, b, Matrix.toLpLin_apply, Matrix.fromBlocks_mulVec]
    rfl
  have hkern : ∀ y : EuclideanSpace ℝ ny,
      mJoint.gaussianCondKernel SJoint y =
        multivariateGaussian
          (kfMeasUpdateMean A_h b_h y xpred (kalmanFilterGain A_h Rtilde Ppred))
          (kalmanMeasUpdateCov A_h Rtilde Ppred) := fun y ↦ by
    rw [EuclideanSpace.gaussianCondKernel_apply,
      EuclideanSpace.gaussianCondMean_of_posDef mJoint hS₂₂_pos y,
      Matrix.gaussianCondCov_of_posDef hS₂₂_pos,
      hm₁_eq, hm₂_eq, hS₁₁_eq, hS₁₂_eq, hS₂₁_eq, hS₂₂_eq]
    congr 1
    · rw [kfMeasUpdateMean_def, kalmanFilterGain_def]
      congr 2
      abel
    · rw [kalmanMeasUpdateCov_eq_sub, kalmanFilterGain_def]
      simp only [Matrix.mul_assoc]
  filter_upwards [hcond] with y hy
  rw [hy, hkern y]

/-- **Exact two-step affine RTS smoothing posterior**: for an affine Gaussian two-step model
`(x_{k-1}, x_k, y_k)` with
`x_{k-1} ~ N(x₀, P₀)` (`P₀ ≻ 0`), `x_k = A_f x_{k-1} + b_f + w` (`w ~ N(0, Qtilde)`,
`Qtilde ≻ 0`), and `y_k = A_h x_k + b_h + e` (`e ~ N(0, Rtilde)`, `Rtilde ≻ 0`), the conditional
distribution of `(x_{k-1}, x_k)` given `y_k` is almost everywhere the multivariate Gaussian with
mean `(xSmooth, xFilt)` and covariance `(jointTwoStepPrecision P₀ Qtilde Rtilde A_f A_h)⁻¹`. -/
theorem affine_twoStep_rts_condDistrib
    (A_f : Matrix nx nx ℝ) (A_h : Matrix ny nx ℝ)
    (x₀ b_f : EuclideanSpace ℝ nx) (b_h : EuclideanSpace ℝ ny)
    {P₀ Qtilde : Matrix nx nx ℝ} {Rtilde : Matrix ny ny ℝ}
    (hP₀ : P₀.PosDef) (hQ : Qtilde.PosDef) (hR : Rtilde.PosDef) :
    let μNoise := (multivariateGaussian 0 Qtilde).prod (multivariateGaussian 0 Rtilde)
    let μBase := (multivariateGaussian x₀ P₀).prod μNoise
    let Xpair : EuclideanSpace ℝ nx × (EuclideanSpace ℝ nx × EuclideanSpace ℝ ny) →
        EuclideanSpace ℝ (nx ⊕ nx) :=
      fun p ↦ EuclideanSpace.sumEquivProd.symm (p.1, A_f.toEuclideanLin p.1 + b_f + p.2.1)
    let Y : EuclideanSpace ℝ nx × (EuclideanSpace ℝ nx × EuclideanSpace ℝ ny) →
        EuclideanSpace ℝ ny :=
      fun p ↦ A_h.toEuclideanLin (A_f.toEuclideanLin p.1 + b_f + p.2.1) + b_h + p.2.2
    let Ppred := kalmanTimeUpdateCov A_f 1 Qtilde P₀
    let G := rtsSmoothingGain A_f Qtilde P₀
    let xPred := A_f.toEuclideanLin x₀ + b_f
    condDistrib Xpair Y μBase =ᵐ[μBase.map Y] fun y ↦
      let xFilt := kfMeasUpdateMean A_h b_h y xPred (kalmanFilterGain A_h Rtilde Ppred)
      let xSmooth := rtsSmoothMean x₀ xPred xFilt G
      multivariateGaussian (EuclideanSpace.sumEquivProd.symm (xSmooth, xFilt))
        (jointTwoStepPrecision P₀ Qtilde Rtilde A_f A_h)⁻¹ := by
  dsimp only
  let SBase : Matrix (nx ⊕ (nx ⊕ ny)) (nx ⊕ (nx ⊕ ny)) ℝ :=
    Matrix.fromBlocks P₀ 0 0 (Matrix.fromBlocks Qtilde 0 0 Rtilde)
  let mBase : EuclideanSpace ℝ (nx ⊕ (nx ⊕ ny)) :=
    EuclideanSpace.sumEquivProd.symm (x₀, EuclideanSpace.sumEquivProd.symm (0, 0))
  have hSBase : SBase.PosSemidef :=
    fromBlocks_diag_posSemidef hP₀.posSemidef
      (fromBlocks_diag_posSemidef hQ.posSemidef hR.posSemidef)
  let M_lin : Matrix ((nx ⊕ nx) ⊕ ny) (nx ⊕ (nx ⊕ ny)) ℝ :=
    Matrix.of fun r c ↦ match r, c with
      | Sum.inl (Sum.inl i), Sum.inl j => (1 : Matrix nx nx ℝ) i j
      | Sum.inl (Sum.inl _), Sum.inr _ => 0
      | Sum.inl (Sum.inr i), Sum.inl j => A_f i j
      | Sum.inl (Sum.inr i), Sum.inr (Sum.inl j) => (1 : Matrix nx nx ℝ) i j
      | Sum.inl (Sum.inr _), Sum.inr (Sum.inr _) => 0
      | Sum.inr i, Sum.inl j => (A_h * A_f) i j
      | Sum.inr i, Sum.inr (Sum.inl j) => A_h i j
      | Sum.inr i, Sum.inr (Sum.inr j) => (1 : Matrix ny ny ℝ) i j
  let bShift : EuclideanSpace ℝ ((nx ⊕ nx) ⊕ ny) :=
    EuclideanSpace.sumEquivProd.symm
      (EuclideanSpace.sumEquivProd.symm (0, b_f), A_h.toEuclideanLin b_f + b_h)
  let mJoint : EuclideanSpace ℝ ((nx ⊕ nx) ⊕ ny) := M_lin.toEuclideanLin mBase + bShift
  let SJoint : Matrix ((nx ⊕ nx) ⊕ ny) ((nx ⊕ nx) ⊕ ny) ℝ := M_lin * SBase * M_linᵀ
  have hSJoint : SJoint.PosSemidef := by
    simpa [SJoint, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hSBase.mul_mul_conjTranspose_same M_lin
  let Xpair : EuclideanSpace ℝ nx × (EuclideanSpace ℝ nx × EuclideanSpace ℝ ny) →
      EuclideanSpace ℝ (nx ⊕ nx) :=
    fun p ↦ EuclideanSpace.sumEquivProd.symm (p.1, A_f.toEuclideanLin p.1 + b_f + p.2.1)
  let Y : EuclideanSpace ℝ nx × (EuclideanSpace ℝ nx × EuclideanSpace ℝ ny) →
      EuclideanSpace ℝ ny :=
    fun p ↦ A_h.toEuclideanLin (A_f.toEuclideanLin p.1 + b_f + p.2.1) + b_h + p.2.2
  have hμBase : ((multivariateGaussian x₀ P₀).prod
        ((multivariateGaussian 0 Qtilde).prod (multivariateGaussian 0 Rtilde))) =
      (multivariateGaussian mBase SBase).map
        (fun z : EuclideanSpace ℝ (nx ⊕ (nx ⊕ ny)) ↦
          ((EuclideanSpace.sumEquivProd z).1,
            EuclideanSpace.sumEquivProd (EuclideanSpace.sumEquivProd z).2)) := by
    rw [prod_multivariateGaussian_eq_map_sumEquivProd 0 hQ.posSemidef 0 hR.posSemidef]
    conv_lhs => arg 1; rw [← Measure.map_id (μ := multivariateGaussian x₀ P₀)]
    rw [Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      prod_multivariateGaussian_eq_map_sumEquivProd x₀ hP₀.posSemidef _
        (fromBlocks_diag_posSemidef hQ.posSemidef hR.posSemidef),
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have hLaw : HasLaw (fun p : EuclideanSpace ℝ nx × (EuclideanSpace ℝ nx × EuclideanSpace ℝ ny) ↦
        EuclideanSpace.sumEquivProd.symm (Xpair p, Y p))
      (multivariateGaussian mJoint SJoint)
      ((multivariateGaussian x₀ P₀).prod
        ((multivariateGaussian 0 Qtilde).prod (multivariateGaussian 0 Rtilde))) := by
    refine ⟨by fun_prop, ?_⟩
    rw [hμBase, Measure.map_map (by fun_prop) (by fun_prop)]
    have haff : ((fun p ↦ EuclideanSpace.sumEquivProd.symm (Xpair p, Y p)) ∘
        fun z : EuclideanSpace ℝ (nx ⊕ (nx ⊕ ny)) ↦
          ((EuclideanSpace.sumEquivProd z).1,
            EuclideanSpace.sumEquivProd (EuclideanSpace.sumEquivProd z).2)) =
        fun z ↦ M_lin.toEuclideanLin z + bShift := by
      ext z (r | r)
      · rcases r with i | i
        · simp only [Function.comp_apply, sumEquivProd_symm_inl, Xpair, Matrix.toLpLin_apply,
            M_lin, bShift]
          change (EuclideanSpace.sumEquivProd z).1 i =
            (M_lin *ᵥ z.ofLp) (Sum.inl (Sum.inl i)) + (0 : EuclideanSpace ℝ nx) i
          simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
            Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_const_zero, add_zero, M_lin]
          simp
        · simp only [Function.comp_apply, sumEquivProd_symm_inl, sumEquivProd_symm_inr, Xpair,
            Matrix.toLpLin_apply, M_lin, bShift]
          change (A_f *ᵥ (EuclideanSpace.sumEquivProd z).1.ofLp) i + b_f i +
              (EuclideanSpace.sumEquivProd (EuclideanSpace.sumEquivProd z).2).1 i =
            (M_lin *ᵥ z.ofLp) (Sum.inl (Sum.inr i)) + b_f i
          simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
            Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_const_zero, add_zero, M_lin]
          have h1 : (EuclideanSpace.sumEquivProd z).1.ofLp = z.ofLp ∘ Sum.inl := rfl
          have h2 : (EuclideanSpace.sumEquivProd (EuclideanSpace.sumEquivProd z).2).1.ofLp i =
              z.ofLp (Sum.inr (Sum.inl i)) := rfl
          rw [h1, h2]
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Function.comp_apply]
          ring
      · simp only [Function.comp_apply, sumEquivProd_symm_inr, Y, Matrix.toLpLin_apply,
          M_lin, bShift]
        change (A_h *ᵥ ((A_f *ᵥ (EuclideanSpace.sumEquivProd z).1.ofLp) + b_f.ofLp +
              (EuclideanSpace.sumEquivProd (EuclideanSpace.sumEquivProd z).2).1.ofLp)) r +
            b_h r + (EuclideanSpace.sumEquivProd (EuclideanSpace.sumEquivProd z).2).2 r =
          (M_lin *ᵥ z.ofLp) (Sum.inr r) + ((A_h *ᵥ b_f.ofLp) r + b_h r)
        have hAh : (A_h *ᵥ ((A_f *ᵥ (EuclideanSpace.sumEquivProd z).1.ofLp) + b_f.ofLp +
              (EuclideanSpace.sumEquivProd (EuclideanSpace.sumEquivProd z).2).1.ofLp)) r =
            ((A_h * A_f) *ᵥ (z.ofLp ∘ Sum.inl)) r + (A_h *ᵥ b_f.ofLp) r +
              (A_h *ᵥ (z.ofLp ∘ Sum.inr ∘ Sum.inl)) r := by
          have h1 : (EuclideanSpace.sumEquivProd z).1.ofLp = z.ofLp ∘ Sum.inl := rfl
          have h2 : (EuclideanSpace.sumEquivProd (EuclideanSpace.sumEquivProd z).2).1.ofLp =
              z.ofLp ∘ Sum.inr ∘ Sum.inl := rfl
          rw [h1, h2, Matrix.mulVec_add, Matrix.mulVec_add, ← Matrix.mulVec_mulVec,
            Pi.add_apply, Pi.add_apply]
        rw [hAh]
        simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
          Matrix.one_apply, ite_mul, one_mul, zero_mul, M_lin]
        have h3 : (EuclideanSpace.sumEquivProd (EuclideanSpace.sumEquivProd z).2).2 r =
            z.ofLp (Sum.inr (Sum.inr r)) := rfl
        rw [h3]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Function.comp_apply]
        ring
    rw [haff]
    exact TauCeti.Probability.map_affine_multivariateGaussian mBase hSBase M_lin bShift
  have hcond := TauCeti.Probability.condDistrib_multivariateGaussian _ mJoint hLaw hSJoint
  simp only [ContinuousLinearEquiv.apply_symm_apply] at hcond
  let Ppred : Matrix nx nx ℝ := kalmanTimeUpdateCov A_f 1 Qtilde P₀
  let G : Matrix nx nx ℝ := rtsSmoothingGain A_f Qtilde P₀
  let K : Matrix nx ny ℝ := kalmanFilterGain A_h Rtilde Ppred
  let Pfilt : Matrix nx nx ℝ := kalmanMeasUpdateCov A_h Rtilde Ppred
  let Psmooth : Matrix nx nx ℝ := rtsSmoothCov P₀ Ppred Pfilt G
  have hPpred_eq : Ppred = A_f * P₀ * A_fᵀ + Qtilde := by
    dsimp only [Ppred]
    rw [kalmanTimeUpdateCov_def, Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul]
  have hPpred_pos : Ppred.PosDef := by
    rw [hPpred_eq]
    exact posDef_kfTimeUpdateCov A_f hP₀.posSemidef hQ
  have hMSBase : ∀ (r : (nx ⊕ nx) ⊕ ny) (c : nx ⊕ (nx ⊕ ny)),
      (M_lin * SBase) r c = match r, c with
        | Sum.inl (Sum.inl i), Sum.inl j => P₀ i j
        | Sum.inl (Sum.inl _), Sum.inr _ => 0
        | Sum.inl (Sum.inr i), Sum.inl j => (A_f * P₀) i j
        | Sum.inl (Sum.inr i), Sum.inr (Sum.inl j) => Qtilde i j
        | Sum.inl (Sum.inr _), Sum.inr (Sum.inr _) => 0
        | Sum.inr i, Sum.inl j => (A_h * A_f * P₀) i j
        | Sum.inr i, Sum.inr (Sum.inl j) => (A_h * Qtilde) i j
        | Sum.inr i, Sum.inr (Sum.inr j) => Rtilde i j := by
    intro r c
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
    rcases r with (i | i) | i <;> rcases c with j | (j | j) <;>
      simp [M_lin, SBase, Matrix.mul_apply, Matrix.one_apply]
  have hSJoint_eq : ∀ r s : (nx ⊕ nx) ⊕ ny,
      SJoint r s = match r, s with
        | Sum.inl (Sum.inl i), Sum.inl (Sum.inl j) => P₀ i j
        | Sum.inl (Sum.inl i), Sum.inl (Sum.inr j) => (P₀ * A_fᵀ) i j
        | Sum.inl (Sum.inl i), Sum.inr j => (P₀ * A_fᵀ * A_hᵀ) i j
        | Sum.inl (Sum.inr i), Sum.inl (Sum.inl j) => (A_f * P₀) i j
        | Sum.inl (Sum.inr i), Sum.inl (Sum.inr j) => Ppred i j
        | Sum.inl (Sum.inr i), Sum.inr j => (Ppred * A_hᵀ) i j
        | Sum.inr i, Sum.inl (Sum.inl j) => (A_h * A_f * P₀) i j
        | Sum.inr i, Sum.inl (Sum.inr j) => (A_h * Ppred) i j
        | Sum.inr i, Sum.inr j => (A_h * Ppred * A_hᵀ + Rtilde) i j := by
    intro r s
    change (M_lin * SBase * M_linᵀ) r s = _
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp_rw [hMSBase]
    rcases r with (i | i) | i <;> rcases s with (j | j) | j <;>
      simp only [M_lin, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply, mul_ite,
        mul_one, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add, hPpred_eq]
    · simp
    · simp [Matrix.mul_apply]
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul,
        ite_self, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    · simp
    · simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul,
        add_comm]
      exact congrArg₂ (· + ·) (by simp) rfl
    · simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.transpose_apply, Finset.sum_mul,
        Finset.mul_sum, add_mul, Finset.sum_add_distrib, ite_self, Finset.sum_const_zero,
        add_zero]
      refine congrArg₂ (· + ·) ?_ rfl
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦
        Finset.sum_congr rfl fun k₃ _ ↦ by ring
    · simp [Matrix.mul_apply, Finset.sum_mul]
    · simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.transpose_apply, Finset.sum_mul,
        Finset.mul_sum, mul_add, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
      refine congrArg₂ (· + ·) ?_ rfl
      calc ∑ x, ∑ x₁, ∑ i₁, A_h i i₁ * A_f i₁ x₁ * P₀ x₁ x * A_f j x
          = ∑ x, ∑ i₁, ∑ x₁, A_h i i₁ * A_f i₁ x₁ * P₀ x₁ x * A_f j x :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ i₁, ∑ x, ∑ x₁, A_h i i₁ * A_f i₁ x₁ * P₀ x₁ x * A_f j x := Finset.sum_comm
        _ = ∑ i₁, ∑ x, ∑ x₁, A_h i i₁ * (A_f i₁ x₁ * P₀ x₁ x * A_f j x) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
                Finset.sum_congr rfl fun _ _ ↦ by ring
    · simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.transpose_apply, Finset.sum_mul,
        Finset.mul_sum, Matrix.add_mul, Matrix.mul_add, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte, add_assoc]
      refine congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) rfl rfl)
      calc ∑ x, ∑ x₁, ∑ x₂, ∑ i₁, A_h i i₁ * A_f i₁ x₂ * P₀ x₂ x * (A_h j x₁ * A_f x₁ x)
          = ∑ x₁, ∑ x, ∑ x₂, ∑ i₁, A_h i i₁ * A_f i₁ x₂ * P₀ x₂ x * (A_h j x₁ * A_f x₁ x) :=
              Finset.sum_comm
        _ = ∑ x₁, ∑ x, ∑ i₁, ∑ x₂, A_h i i₁ * A_f i₁ x₂ * P₀ x₂ x * (A_h j x₁ * A_f x₁ x) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ x₁, ∑ i₁, ∑ x, ∑ x₂, A_h i i₁ * A_f i₁ x₂ * P₀ x₂ x * (A_h j x₁ * A_f x₁ x) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ x₁, ∑ i₁, ∑ x, ∑ x₂, A_h i i₁ * (A_f i₁ x₂ * P₀ x₂ x * A_f x₁ x) * A_h j x₁ :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hS₂₂_eq : SJoint.submatrix Sum.inr Sum.inr = A_h * Ppred * A_hᵀ + Rtilde := by
    ext i j; exact hSJoint_eq (Sum.inr i) (Sum.inr j)
  have hS₂₂_pos : (SJoint.submatrix Sum.inr Sum.inr).PosDef := by
    rw [hS₂₂_eq]
    simpa [kalmanInnovCov_def] using posDef_kalmanInnovCov A_h hPpred_pos.posSemidef hR
  have hGPpred : G * Ppred = P₀ * A_fᵀ := by
    have hinv : Ppred⁻¹ * Ppred = 1 :=
      Matrix.nonsing_inv_mul Ppred ((Matrix.isUnit_iff_isUnit_det _).mp hPpred_pos.isUnit)
    calc G * Ppred = P₀ * A_fᵀ * Ppred⁻¹ * Ppred := by
          dsimp only [G]
          rw [rtsSmoothingGain_def, ← hPpred_eq]
      _ = P₀ * A_fᵀ * (Ppred⁻¹ * Ppred) := by rw [Matrix.mul_assoc]
      _ = P₀ * A_fᵀ := by rw [hinv, Matrix.mul_one]
  have hPpredGT : Ppred * Gᵀ = A_f * P₀ := by
    have h := congrArg Matrix.transpose hGPpred
    simpa [Matrix.transpose_mul, Matrix.transpose_transpose,
      hPpred_pos.isHermitian.isSymm.eq, hP₀.isHermitian.isSymm.eq] using h
  have hS₁₂_inv : SJoint.submatrix Sum.inl Sum.inr * (SJoint.submatrix Sum.inr Sum.inr)⁻¹ =
      Matrix.fromRows (G * K) K := by
    ext (i | i) j
    · rw [Matrix.mul_apply, hS₂₂_eq]
      change ∑ l, SJoint (Sum.inl (Sum.inl i)) (Sum.inr l) *
          (A_h * Ppred * A_hᵀ + Rtilde)⁻¹ l j = (G * K) i j
      simp_rw [hSJoint_eq]
      change ((P₀ * A_fᵀ * A_hᵀ) * (A_h * Ppred * A_hᵀ + Rtilde)⁻¹) i j = _
      rw [← hGPpred, Matrix.mul_assoc G Ppred A_hᵀ, Matrix.mul_assoc G (Ppred * A_hᵀ)]
      rfl
    · rw [Matrix.mul_apply, hS₂₂_eq]
      change ∑ l, SJoint (Sum.inl (Sum.inr i)) (Sum.inr l) *
          (A_h * Ppred * A_hᵀ + Rtilde)⁻¹ l j = K i j
      simp_rw [hSJoint_eq]
      rfl
  have hMmBase : ∀ r : (nx ⊕ nx) ⊕ ny, (M_lin *ᵥ mBase.ofLp) r = match r with
      | Sum.inl (Sum.inl i) => x₀ i
      | Sum.inl (Sum.inr i) => (A_f.toEuclideanLin x₀) i
      | Sum.inr j => (A_h.toEuclideanLin (A_f.toEuclideanLin x₀)) j := by
    have h1 : ∀ j, mBase (Sum.inl j) = x₀ j := fun j ↦ sumEquivProd_symm_inl _ _ j
    have h2 : ∀ j, mBase (Sum.inr (Sum.inl j)) = 0 := fun j ↦ by simp [mBase]
    have h3 : ∀ j, mBase (Sum.inr (Sum.inr j)) = 0 := fun j ↦ by simp [mBase]
    intro r
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, M_lin, Matrix.of_apply]
    rcases r with (i | i) | i
    · simp [Matrix.one_apply, h1]
    · simp [Matrix.one_apply, h1, h2, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    · simp only [Matrix.one_apply, h1, h2, h3, mul_zero, Finset.sum_const_zero, add_zero]
      change ((A_h * A_f) *ᵥ x₀.ofLp) i = (A_h.toEuclideanLin (A_f.toEuclideanLin x₀)) i
      simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, ← Matrix.mulVec_mulVec]
  have hm₁_eq : (EuclideanSpace.sumEquivProd mJoint).1 =
      EuclideanSpace.sumEquivProd.symm (x₀, A_f.toEuclideanLin x₀ + b_f) := by
    ext (i | i)
    · have hb : bShift (Sum.inl (Sum.inl i)) = 0 := by simp [bShift]
      rw [sumEquivProd_fst_apply, sumEquivProd_symm_inl]
      change (M_lin *ᵥ mBase.ofLp) (Sum.inl (Sum.inl i)) + bShift (Sum.inl (Sum.inl i)) = x₀ i
      rw [hMmBase, hb, add_zero]
    · have hb : bShift (Sum.inl (Sum.inr i)) = b_f i := by simp [bShift]
      rw [sumEquivProd_fst_apply, sumEquivProd_symm_inr]
      change (M_lin *ᵥ mBase.ofLp) (Sum.inl (Sum.inr i)) + bShift (Sum.inl (Sum.inr i)) =
        (A_f.toEuclideanLin x₀ + b_f) i
      rw [hMmBase, hb]
      rfl
  have hm₂_eq : (EuclideanSpace.sumEquivProd mJoint).2 =
      A_h.toEuclideanLin (A_f.toEuclideanLin x₀ + b_f) + b_h := by
    ext j
    have hb : bShift (Sum.inr j) = (A_h.toEuclideanLin b_f + b_h) j := by simp [bShift]
    rw [sumEquivProd_snd_apply]
    change (M_lin *ᵥ mBase.ofLp) (Sum.inr j) + bShift (Sum.inr j) =
      (A_h.toEuclideanLin (A_f.toEuclideanLin x₀ + b_f) + b_h) j
    rw [hMmBase, hb, map_add]
    change (A_h.toEuclideanLin (A_f.toEuclideanLin x₀)) j +
        (A_h.toEuclideanLin b_f j + b_h j) =
      (A_h.toEuclideanLin (A_f.toEuclideanLin x₀)) j +
        A_h.toEuclideanLin b_f j + b_h j
    ring
  have hcov_eq : SJoint.gaussianCondCov = (jointTwoStepPrecision P₀ Qtilde Rtilde A_f A_h)⁻¹ := by
    rw [Matrix.gaussianCondCov_of_posDef hS₂₂_pos, hS₁₂_inv,
      inv_jointTwoStepPrecision_eq_fromBlocks A_f A_h hP₀ hQ hR]
    ext (i | i) (j | j)
    · change SJoint (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl j)) -
          (Matrix.fromRows (G * K) K * SJoint.submatrix Sum.inr Sum.inl)
            (Sum.inl i) (Sum.inl j) = Psmooth i j
      rw [hSJoint_eq, Matrix.mul_apply]
      have hrow : ∑ k : ny, (Matrix.fromRows (G * K) K) (Sum.inl i) k *
          SJoint.submatrix Sum.inr Sum.inl k (Sum.inl j) =
          (G * (K * A_h * Ppred) * Gᵀ) i j := by
        have hsub : ∀ k : ny, SJoint.submatrix Sum.inr Sum.inl k (Sum.inl j) =
            (A_h * A_f * P₀) k j := fun k ↦ hSJoint_eq (Sum.inr k) (Sum.inl (Sum.inl j))
        simp only [Matrix.fromRows_apply_inl, hsub]
        calc ∑ k : ny, (G * K) i k * (A_h * A_f * P₀) k j
            = ((G * K) * (A_h * A_f * P₀)) i j := by rw [← Matrix.mul_apply]
          _ = (G * (K * A_h * Ppred) * Gᵀ) i j := by
              rw [Matrix.mul_assoc A_h A_f P₀, ← hPpredGT]
              simp only [Matrix.mul_assoc]
      rw [hrow, ← Matrix.sub_apply]
      have hquad : K * A_h * Ppred = Ppred - Pfilt := by
        dsimp only [Pfilt]
        rw [kalmanMeasUpdateCov_eq_sub]
        abel
      rw [hquad]
      dsimp only [Psmooth]
      rw [rtsSmoothCov_def]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, Matrix.add_apply]
      ring
    · change SJoint (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr j)) -
          (Matrix.fromRows (G * K) K * SJoint.submatrix Sum.inr Sum.inl)
            (Sum.inl i) (Sum.inr j) = (G * Pfilt) i j
      rw [hSJoint_eq, Matrix.mul_apply]
      have hrow : ∑ k : ny, (Matrix.fromRows (G * K) K) (Sum.inl i) k *
          SJoint.submatrix Sum.inr Sum.inl k (Sum.inr j) =
          (G * K * A_h * Ppred) i j := by
        have hsub : ∀ k : ny, SJoint.submatrix Sum.inr Sum.inl k (Sum.inr j) =
            (A_h * Ppred) k j := fun k ↦ hSJoint_eq (Sum.inr k) (Sum.inl (Sum.inr j))
        simp only [Matrix.fromRows_apply_inl, hsub]
        rw [← Matrix.mul_apply, ← Matrix.mul_assoc (G * K) A_h Ppred]
      rw [hrow, ← hGPpred, ← Matrix.sub_apply]
      dsimp only [K, Pfilt]
      rw [kalmanMeasUpdateCov_eq_sub]
      simp only [Matrix.mul_sub, Matrix.mul_assoc]
    · change SJoint (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inl j)) -
          (Matrix.fromRows (G * K) K * SJoint.submatrix Sum.inr Sum.inl)
            (Sum.inr i) (Sum.inl j) = (Pfilt * Gᵀ) i j
      rw [hSJoint_eq, Matrix.mul_apply]
      have hrow : ∑ k : ny, (Matrix.fromRows (G * K) K) (Sum.inr i) k *
          SJoint.submatrix Sum.inr Sum.inl k (Sum.inl j) =
          (K * A_h * (A_f * P₀)) i j := by
        have hsub : ∀ k : ny, SJoint.submatrix Sum.inr Sum.inl k (Sum.inl j) =
            (A_h * A_f * P₀) k j := fun k ↦ hSJoint_eq (Sum.inr k) (Sum.inl (Sum.inl j))
        simp only [Matrix.fromRows_apply_inr, hsub]
        rw [← Matrix.mul_apply, Matrix.mul_assoc A_h A_f P₀, ← Matrix.mul_assoc K A_h (A_f * P₀)]
      rw [hrow, ← hPpredGT, ← Matrix.sub_apply]
      dsimp only [K, Pfilt]
      rw [kalmanMeasUpdateCov_eq_sub]
      simp only [Matrix.sub_mul, Matrix.mul_assoc]
    · change SJoint (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inr j)) -
          (Matrix.fromRows (G * K) K * SJoint.submatrix Sum.inr Sum.inl)
            (Sum.inr i) (Sum.inr j) = Pfilt i j
      rw [hSJoint_eq, Matrix.mul_apply]
      have hrow : ∑ k : ny, (Matrix.fromRows (G * K) K) (Sum.inr i) k *
          SJoint.submatrix Sum.inr Sum.inl k (Sum.inr j) =
          (K * A_h * Ppred) i j := by
        have hsub : ∀ k : ny, SJoint.submatrix Sum.inr Sum.inl k (Sum.inr j) =
            (A_h * Ppred) k j := fun k ↦ hSJoint_eq (Sum.inr k) (Sum.inl (Sum.inr j))
        simp only [Matrix.fromRows_apply_inr, hsub]
        rw [← Matrix.mul_apply, ← Matrix.mul_assoc K A_h Ppred]
      rw [hrow, ← Matrix.sub_apply]
      dsimp only [K, Ppred, Pfilt]
      exact congrFun (congrFun (kalmanMeasUpdateCov_eq_sub A_h Rtilde Ppred).symm i) j
  have hmean_eq : ∀ y : EuclideanSpace ℝ ny,
      mJoint.gaussianCondMean SJoint y =
        EuclideanSpace.sumEquivProd.symm
          (rtsSmoothMean x₀ (A_f.toEuclideanLin x₀ + b_f)
            (kfMeasUpdateMean A_h b_h y (A_f.toEuclideanLin x₀ + b_f) K) G,
            kfMeasUpdateMean A_h b_h y (A_f.toEuclideanLin x₀ + b_f) K) := fun y ↦ by
    rw [EuclideanSpace.gaussianCondMean_of_posDef mJoint hS₂₂_pos y, hS₁₂_inv, hm₁_eq, hm₂_eq]
    ext (i | i)
    · simp only [sumEquivProd_symm_inl, Matrix.toLpLin_apply,
        rtsSmoothMean_def, kfMeasUpdateMean_def]
      change x₀ i + (Matrix.fromRows (G * K) K *ᵥ
          (y.ofLp - (A_h.toEuclideanLin (A_f.toEuclideanLin x₀ + b_f) + b_h).ofLp)) (Sum.inl i) =
        x₀ i + (G *ᵥ ((A_f.toEuclideanLin x₀ + b_f +
          K.toEuclideanLin (y - A_h.toEuclideanLin (A_f.toEuclideanLin x₀ + b_f) - b_h)) -
            (A_f.toEuclideanLin x₀ + b_f)).ofLp) i
      rw [add_sub_cancel_left, Matrix.fromRows_mulVec, Sum.elim_inl, ← Matrix.mulVec_mulVec]
      have hsub : y.ofLp - (A_h.toEuclideanLin (A_f.toEuclideanLin x₀ + b_f) + b_h).ofLp =
          (y - A_h.toEuclideanLin (A_f.toEuclideanLin x₀ + b_f) - b_h).ofLp := by
        ext k; simp [sub_sub]
      rw [hsub]
      rfl
    · simp only [sumEquivProd_symm_inr, Matrix.toLpLin_apply, kfMeasUpdateMean_def]
      change (A_f.toEuclideanLin x₀ + b_f) i +
          (Matrix.fromRows (G * K) K *ᵥ
            (y.ofLp - (A_h.toEuclideanLin (A_f.toEuclideanLin x₀ + b_f) + b_h).ofLp))
            (Sum.inr i) =
        ((A_f.toEuclideanLin x₀ + b_f) +
          WithLp.toLp 2 (K *ᵥ (y - A_h.toEuclideanLin (A_f.toEuclideanLin x₀ + b_f) - b_h).ofLp)) i
      rw [Matrix.fromRows_mulVec, Sum.elim_inr]
      have hsub : y.ofLp - (A_h.toEuclideanLin (A_f.toEuclideanLin x₀ + b_f) + b_h).ofLp =
          (y - A_h.toEuclideanLin (A_f.toEuclideanLin x₀ + b_f) - b_h).ofLp := by
        ext k; simp [sub_sub]
      rw [hsub]
      rfl
  filter_upwards [hcond] with y hy
  rw [hy, EuclideanSpace.gaussianCondKernel_apply, hmean_eq y, hcov_eq]

end MeasAndSmoothingLaws

end AffineGaussianDistributions

end Papers.arxiv_2404_15359
